---------------- MODULE BundleVerifyMachine ----------------
EXTENDS Naturals
CONSTANT Mode
\* PS-PROJ-08. 1..4 = anchor, signer, leaf and Pack faults.
\* 5 hides a required local entry. 6 exposes a foreign name in a token
\* chain where the grammar requires keyed commitments. 7 hides a global
\* entry. 8 fails writer verification, 9 omits a metadata page and 10
\* lacks the local seed. 11 is a legitimate opaque foreign stub.
\* 12 drops a RetiredPackRef. 13 has no lossless u32 length.
\* 14 exceeds 16 MiB only after wrapping. 15 has 65,536 batches of
\* 65,536 redactions. Filtering adds eleven bytes to the first pack
\* column. 16 substitutes a plaintext upstream record for a Digest.
\* 17 is one row over the column limit. 18 is the exact frame cap.
VARIABLES filtered, fault, step, anchor, signer, merkle, packs, localOnly, visible, audited, pages, seeded
v == <<filtered,fault,step,anchor,signer,merkle,packs,localOnly,visible,audited,pages,seeded>>
Init == filtered \in BOOLEAN /\ fault \in (IF filtered THEN 0..18 ELSE (0..4 \cup {8,9,12,13,14,15,16,17,18}))
        /\ step=0 /\ anchor=FALSE /\ signer=FALSE /\ merkle=FALSE
        /\ packs=FALSE /\ localOnly=FALSE /\ visible=FALSE /\ audited=FALSE /\ pages=FALSE /\ seeded=FALSE
Valid == anchor /\ signer /\ merkle /\ packs /\ localOnly /\ visible /\ audited /\ pages /\ seeded
Done == step>=6
Anchor ==
  /\ step=0
  /\ step' = 1
  /\ anchor' = (fault#1)
  /\ UNCHANGED <<filtered,fault,signer,merkle,packs,localOnly,visible,audited,pages,seeded>>
Manifest ==
  /\ step=1
  /\ step' = 2
  /\ signer' = (fault#2)
  /\ UNCHANGED <<filtered,fault,anchor,merkle,packs,localOnly,visible,audited,pages,seeded>>
Prove ==
  /\ step=2
  /\ step' = 3
  /\ merkle' = (fault#3)
  /\ UNCHANGED <<filtered,fault,anchor,signer,packs,localOnly,visible,audited,pages,seeded>>
Budget == 16777216
Wrapped == (IF fault=14 THEN Budget-1 ELSE Budget-2)+2
FirstPage == 14 + (IF filtered THEN 206+65535*209 ELSE 198+206+65534*209) + 65536*47
ColumnFits == fault#17
Fits == ColumnFits /\ Wrapped<=Budget /\ (fault#15 \/ FirstPage<=Budget)
Catalog ==
  /\ step=3
  /\ step' = 4
  /\ packs' = (fault#4 /\ fault#12)
  /\ pages' = (fault#9 /\ fault#13 /\ Fits)
  /\ UNCHANGED <<filtered,fault,anchor,signer,merkle,localOnly,visible,audited,seeded>>
Audience ==
  /\ step=4
  /\ step' = 5
  /\ localOnly' = (fault#6 /\ fault#16)
  /\ visible' = (fault#5 /\ fault#7)
  /\ audited' = (fault#8)
  /\ seeded' = (fault#10)
  /\ UNCHANGED <<filtered,fault,anchor,signer,merkle,packs,pages>>
Accept ==
  /\ step=5 /\ (anchor \/ Mode="NewRoot") /\ (signer \/ Mode="AnySigner")
  /\ (merkle \/ Mode="SkipRoot") /\ (packs \/ Mode="SkipPacks" \/ (Mode="UseActiveOnly" /\ fault=12))
  /\ (localOnly \/ Mode="ScopeOnly" \/ (Mode="PlainBinding" /\ fault=16)) /\ (visible \/ Mode="DigestOnly")
  /\ (audited \/ Mode="AnyWriter")
  /\ (pages \/ Mode="SkipPages" \/ (Mode="WrapLength" /\ fault=13)
      \/ (Mode="RawLength" /\ fault=14) \/ (Mode="SubsetFits" /\ fault=15)
      \/ (Mode="OverColumn" /\ fault=17))
  /\ (seeded \/ Mode="NoSeed")
  /\ step' = 6
  /\ UNCHANGED <<filtered,fault,anchor,signer,merkle,packs,localOnly,visible,audited,pages,seeded>>
Reject ==
  /\ step=5 /\ ~Valid
  /\ step' = 7
  /\ UNCHANGED <<filtered,fault,anchor,signer,merkle,packs,localOnly,visible,audited,pages,seeded>>
Work == Anchor \/ Manifest \/ Prove \/ Catalog \/ Audience \/ Accept \/ Reject
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK == fault \in 0..18 /\ step \in 0..7
          /\ {filtered,anchor,signer,merkle,packs,localOnly,visible,audited,pages,seeded} \subseteq BOOLEAN
AnchorOK == step=6 => anchor
Authority == step=6 => signer
Chain == step=6 => merkle
Closure == step=6 => packs
Privacy == step=6 => localOnly
Completeness == step=6 => visible
OfflineAudit == step=6 => audited
CanExport == step=7 => fault#0 /\ fault#11 /\ fault#18 /\ (fault#15 \/ filtered)
NoFrameBoundary == ~(step=6 /\ fault=18)
NoRepack == ~(step=7 /\ fault=15 /\ filtered)
NoFullBoundary == ~(step=6 /\ fault=15 /\ ~filtered)
NoUpstream == ~(step=7 /\ fault=16)
MetaOK == step=6 => pages
SeedOK == step=6 => seeded
NoMissingStamp == ~(step=7 /\ fault=12)
NoLengthOverflow == ~(step=7 /\ fault=13)
NoOpaque == ~(step=6 /\ fault=11)
NoPageLoss == ~(step=7 /\ fault=9)
NoLostSeed == ~(step=7 /\ fault=10)
Finish == <>Done
NoFull == ~(step=6 /\ ~filtered)
NoOne == ~(step=6 /\ filtered)
NoOmission == ~(step=7 /\ merkle /\ fault=5)
NoMixed == ~(step=7 /\ merkle /\ fault=6)
NoMissing == ~(step=7 /\ fault=7)
NoUnaudited == ~(step=7 /\ fault=8)
===========================================================================
