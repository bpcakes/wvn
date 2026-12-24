--------------------------- MODULE Watched ---------------------------
EXTENDS Naturals
CONSTANT Mode
Ops == {"read","submit","checkpoint","ephemeral","reset"}
VARIABLES op, hint, change, path, scanned, hashed, kept, logged, done
v == <<op,hint,change,path,scanned,hashed,kept,logged,done>>
Init ==
  /\ op \in Ops /\ hint \in {"event","dropped","overflow","differentLease"}
  /\ change \in {"stat","mtimeEqual","ctimeEqual","hardlink","clean"}
  /\ path \in {"visible","denied","excluded","outside"}
  /\ scanned = FALSE /\ hashed = FALSE /\ kept = FALSE /\ logged = FALSE /\ done = FALSE
Explicit == op \in {"checkpoint","submit"}
Target == path = "visible"
Force == (op = "ephemeral" /\ Mode # "ReuseCapture") \/ (op = "reset" /\ Mode # "LeaseCache")
Dirty == change = "stat" \/ (change \in {"mtimeEqual","ctimeEqual"} /\ Mode # "SkipRacy")
          \/ hint = "differentLease"
          \/ (change = "hardlink" /\ Mode # "SkipLink")
          \/ (hint = "overflow" /\ Mode # "SkipHash")
Visit ==
  /\ ~done /\ done' = TRUE
  /\ scanned' = ((op # "read" /\ Mode # "TrustWatcher") \/ hint \in {"event","differentLease"}
                 \/ (hint = "overflow" /\ Mode # "NoOverflow"))
  /\ kept' = (Target \/ (Mode = "SparseOnly" /\ path = "denied")
                  \/ (Mode = "IncludeExcluded" /\ path = "excluded"))
  /\ hashed' = (scanned' /\ kept' /\ (Force \/ Dirty))
  /\ logged' = (Explicit \/ (Mode = "EditRead" /\ op = "read") \/
                      (Mode = "AdvanceCapture" /\ op = "ephemeral"))
  /\ UNCHANGED <<op,hint,change,path>>
Work == Visit
Next == Work \/ (done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ op \in Ops /\ hint \in {"event","dropped","overflow","differentLease"}
  /\ change \in {"stat","mtimeEqual","ctimeEqual","hardlink","clean"}
  /\ path \in {"visible","denied","excluded","outside"}
  /\ {scanned,hashed,kept,logged,done} \subseteq BOOLEAN
Walked == done /\ op # "read" => scanned
Projected == done /\ path \in {"denied","outside"} => ~kept
Excluded == done /\ path = "excluded" => ~kept /\ ~hashed
Racy == done /\ Explicit /\ Target /\ change \in {"stat","mtimeEqual","ctimeEqual"} => hashed
Link == done /\ scanned /\ Target /\ change = "hardlink" => hashed
Rehash == done /\ scanned /\ Target /\ hint = "overflow" => hashed
Fallback == done /\ op = "read" /\ hint \in {"differentLease","overflow"} => scanned
ResetBytes == done /\ op = "reset" /\ Target => hashed
EphemeralBytes == done /\ op = "ephemeral" /\ Target => hashed
ReadOnly == done => logged = Explicit
Completes == <>done
NoLink == ~(done /\ Target /\ Explicit /\ change = "hardlink" /\ hint = "dropped" /\ hashed)
NoRehash == ~(done /\ Target /\ op = "read" /\ change = "clean" /\ hint = "overflow" /\ hashed)
NoDropped == ~(done /\ Explicit /\ change = "stat" /\ hint = "dropped" /\ hashed)
NoOverflow == ~(done /\ op = "read" /\ hint = "overflow" /\ scanned)
NoEqualTime == ~(done /\ op = "submit" /\ change = "ctimeEqual" /\ hashed)
NoFresh == ~(done /\ Target /\ Explicit /\ scanned /\ ~hashed)
NoHidden == ~(done /\ ~kept /\ path = "denied")
NoCross == ~(done /\ op = "reset" /\ hint = "dropped" /\ change = "clean" /\ hashed)
NoSparse == ~(done /\ op = "ephemeral" /\ path = "outside" /\ ~kept)
==============================================================================
