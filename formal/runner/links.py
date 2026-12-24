"""Portable Markdown references in the pinned documents and verification guides."""

from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

from . import ROOT

LINK = re.compile(r"\[([^]\n]+)\]\(([^)\n]+)\)")


def resolve_link(doc: Path, target: str):
    """Return a project path and fragment, or None for an external web link."""
    if target.startswith(("https://", "http://")):
        if not urlsplit(target).hostname:
            raise RuntimeError(f"Bad external link in {doc.name}")
        return None
    local = unquote(target, errors="strict")
    path, _, anchor = local.partition("#")
    if (
        not local
        or any(ord(c) < 32 for c in local)
        or "\\" in local
        or ":" in path
        or "?" in path
        or "%" in path
        or path.startswith(("/", "~"))
        or path.strip() != path
        or any(p.casefold() == ".git" for p in Path(path).parts)
    ):
        raise RuntimeError(f"Nonportable link {target} in {doc.name}")
    destination = (doc.parent / path).resolve() if path else doc.resolve()
    if not destination.is_relative_to(ROOT.parent) or destination.is_relative_to(
        ROOT.parent / ".git"
    ):
        raise RuntimeError(f"Bad project link {target} in {doc.name}")
    return destination, anchor


def portable(doc, source):
    for _, target in LINK.findall(source):
        resolve_link(doc, target)
