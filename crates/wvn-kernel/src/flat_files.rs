//! Ordered file snapshots for historical replay. A revision clones one root,
//! then path-copies only the AVL nodes affected by its FileChangeSet. The
//! tree's shape is private and has no bearing on wire ordering or equality.

use std::cmp::Ordering;
use std::sync::Arc;

use crate::content::FlatEntry;

type Item = Arc<(String, FlatEntry)>;

#[derive(Clone, Debug)]
struct Node {
    item: Item,
    left: FlatFiles,
    right: FlatFiles,
    height: usize,
    len: usize,
}

/// A cheaply cloneable, sorted file map. Edits cost O(log n) nodes and share
/// the keys and values of unchanged entries, including large conflict records.
#[derive(Clone, Debug, Default)]
pub struct FlatFiles(Option<Arc<Node>>);

impl FlatFiles {
    pub fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |n| n.len)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }

    fn height(&self) -> usize {
        self.0.as_ref().map_or(0, |n| n.height)
    }

    fn branch(left: Self, item: Item, right: Self) -> Self {
        Self(Some(Arc::new(Node {
            len: 1 + left.len() + right.len(),
            height: 1 + left.height().max(right.height()),
            left,
            item,
            right,
        })))
    }

    // Rebuild the parent after an edit changed a child's height by at most one.
    fn balance(left: Self, item: Item, right: Self) -> Self {
        if left.height() > right.height() + 1 {
            let l = left.0.as_deref().expect("left-heavy tree");
            if l.left.height() >= l.right.height() {
                return Self::branch(
                    l.left.clone(),
                    l.item.clone(),
                    Self::branch(l.right.clone(), item, right),
                );
            }
            let mid = l.right.0.as_deref().expect("inner left child");
            return Self::branch(
                Self::branch(l.left.clone(), l.item.clone(), mid.left.clone()),
                mid.item.clone(),
                Self::branch(mid.right.clone(), item, right),
            );
        }
        if right.height() > left.height() + 1 {
            let r = right.0.as_deref().expect("right-heavy tree");
            if r.right.height() >= r.left.height() {
                return Self::branch(
                    Self::branch(left, item, r.left.clone()),
                    r.item.clone(),
                    r.right.clone(),
                );
            }
            let mid = r.left.0.as_deref().expect("inner right child");
            return Self::branch(
                Self::branch(left, item, mid.left.clone()),
                mid.item.clone(),
                Self::branch(mid.right.clone(), r.item.clone(), r.right.clone()),
            );
        }
        Self::branch(left, item, right)
    }

    pub fn get(&self, path: &str) -> Option<&FlatEntry> {
        let mut next = self.0.as_deref();
        while let Some(node) = next {
            next = match path.cmp(&node.item.0) {
                Ordering::Less => node.left.0.as_deref(),
                Ordering::Greater => node.right.0.as_deref(),
                Ordering::Equal => return Some(&node.item.1),
            };
        }
        None
    }

    pub fn contains_key(&self, path: &str) -> bool {
        self.get(path).is_some()
    }

    pub(crate) fn insert(&mut self, path: String, entry: FlatEntry) {
        let Some(root) = &mut self.0 else {
            *self = Self::branch(Self::default(), Arc::new((path, entry)), Self::default());
            return;
        };
        // Most insertions during an initial import touch only unique nodes.
        // Clone on the first write to a shared branch within this revision.
        let node = Arc::make_mut(root);
        match path.cmp(&node.item.0) {
            Ordering::Less => node.left.insert(path, entry),
            Ordering::Greater => node.right.insert(path, entry),
            Ordering::Equal => {
                node.item = Arc::new((path, entry));
                return;
            }
        }
        let (left, right) = (node.left.height(), node.right.height());
        if left.abs_diff(right) > 1 {
            *self = Self::balance(node.left.clone(), node.item.clone(), node.right.clone());
        } else {
            node.len = 1 + node.left.len() + node.right.len();
            node.height = 1 + left.max(right);
        }
    }

    pub(crate) fn remove(&mut self, path: &str) -> Option<()> {
        *self = self.without(path)?;
        Some(())
    }

    fn without(&self, path: &str) -> Option<Self> {
        let n = self.0.as_deref()?;
        Some(match path.cmp(&n.item.0) {
            Ordering::Less => Self::balance(n.left.without(path)?, n.item.clone(), n.right.clone()),
            Ordering::Greater => {
                Self::balance(n.left.clone(), n.item.clone(), n.right.without(path)?)
            }
            Ordering::Equal if n.left.is_empty() => n.right.clone(),
            Ordering::Equal if n.right.is_empty() => n.left.clone(),
            Ordering::Equal => {
                let (successor, right) = n.right.pop_first();
                Self::balance(n.left.clone(), successor, right)
            }
        })
    }

    fn pop_first(&self) -> (Item, Self) {
        let n = self.0.as_deref().expect("nonempty subtree");
        if n.left.is_empty() {
            return (n.item.clone(), n.right.clone());
        }
        let (first, left) = n.left.pop_first();
        (first, Self::balance(left, n.item.clone(), n.right.clone()))
    }

    pub fn keys(&self) -> impl Iterator<Item = &String> {
        self.iter().map(|(key, _)| key)
    }

    pub fn iter(&self) -> Iter<'_> {
        self.iter_from("")
    }

    pub(crate) fn iter_from(&self, start: &str) -> Iter<'_> {
        let mut pending = Vec::with_capacity(self.height());
        let mut next = self.0.as_deref();
        while let Some(n) = next {
            if n.item.0.as_str() < start {
                next = n.right.0.as_deref();
            } else {
                pending.push(n);
                next = n.left.0.as_deref();
            }
        }
        Iter { pending }
    }
}

impl FromIterator<(String, FlatEntry)> for FlatFiles {
    fn from_iter<I: IntoIterator<Item = (String, FlatEntry)>>(entries: I) -> Self {
        let mut files = Self::default();
        for (path, entry) in entries {
            files.insert(path, entry);
        }
        files
    }
}

impl PartialEq for FlatFiles {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}
impl Eq for FlatFiles {}

#[derive(Debug)]
pub struct Iter<'a> {
    pending: Vec<&'a Node>,
}

impl<'a> Iterator for Iter<'a> {
    type Item = (&'a String, &'a FlatEntry);

    fn next(&mut self) -> Option<Self::Item> {
        let node = self.pending.pop()?;
        let mut next = node.right.0.as_deref();
        while let Some(n) = next {
            self.pending.push(n);
            next = n.left.0.as_deref();
        }
        Some((&node.item.0, &node.item.1))
    }
}

impl<'a> IntoIterator for &'a FlatFiles {
    type Item = (&'a String, &'a FlatEntry);
    type IntoIter = Iter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    fn assert_balanced(tree: &FlatFiles) {
        if let Some(n) = tree.0.as_deref() {
            assert!(n.left.height().abs_diff(n.right.height()) <= 1);
            assert_eq!(n.len, 1 + n.left.len() + n.right.len());
            assert_eq!(n.height, 1 + n.left.height().max(n.right.height()));
            assert_balanced(&n.left);
            assert_balanced(&n.right);
        }
    }

    #[test]
    fn edits_and_prefix_scans_match_ordered_map() {
        let mut files = FlatFiles::default();
        let mut reference = BTreeMap::new();
        // Exercise ascending, descending and interleaved insertions, then
        // remove interior and fringe nodes while retaining the old snapshot.
        for i in (0..256)
            .chain((256..512).rev())
            .chain((0..512).map(|i| (i * 73) % 512))
        {
            let path = format!("{}/{i:03}", i % 7);
            let value = FlatEntry::Symlink(vec![i as u8]);
            files.insert(path.clone(), value.clone());
            reference.insert(path, value);
        }
        let saved = files.clone();
        let original = reference.clone();
        for i in (0..512).map(|i| (i * 43) % 512) {
            let path = format!("{}/{i:03}", i % 7);
            assert_eq!(files.get(&path), reference.get(&path));
            assert_eq!(files.remove(&path), reference.remove(&path).map(|_| ()));
            assert_eq!(files.remove(&path), None);
            assert_balanced(&files);
            assert!(files.iter().eq(reference.iter()));
            assert!(files.iter_from("3/").eq(reference.range("3/".to_owned()..)));
        }
        assert!(files.is_empty());
        assert!(saved.iter().eq(original.iter()));
    }

    #[test]
    fn one_file_edit_shares_unchanged_subtrees_and_values() {
        let mut parent = FlatFiles::default();
        for i in 0..1024 {
            parent.insert(format!("{i:04}"), FlatEntry::Symlink(vec![1]));
        }
        let mut child = parent.clone();
        child.insert("0000".into(), FlatEntry::Symlink(vec![2]));
        let before = parent.0.as_ref().unwrap();
        let after = child.0.as_ref().unwrap();
        assert!(Arc::ptr_eq(
            before.right.0.as_ref().unwrap(),
            after.right.0.as_ref().unwrap()
        ));
        assert!(Arc::ptr_eq(&before.item, &after.item));
        assert_eq!(parent.get("0000"), Some(&FlatEntry::Symlink(vec![1])));
        assert_eq!(child.get("0000"), Some(&FlatEntry::Symlink(vec![2])));
    }
}
