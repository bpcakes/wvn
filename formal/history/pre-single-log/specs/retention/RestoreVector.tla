--------------------------- MODULE RestoreVector ---------------------------
EXTENDS Naturals
CONSTANT Mode
Repos == {"a","b"}
\* The pinned backup contains a:0. Control suffix is CreateRepository(b),
\* BeginRevoke at ordinal 2 and BeginRestoreBarrier at C_b = 3.
Cut == [r \in Repos |-> IF r = "a" THEN 1 ELSE 0]
Zero == [r \in Repos |-> 0]
Base == [r \in Repos |-> Cut[r]+1]
Targets == IF Mode = "OldRoster" THEN {"a"} ELSE Repos
VARIABLES phase, length, scan, sent, landed, applied, synced, barrier, installed, control, late
v == <<phase,length,scan,sent,landed,applied,synced,barrier,installed,control,late>>
Init ==
  /\ late = FALSE /\ phase = "begin" /\ length = Base /\ scan = Cut /\ sent = {} /\ landed = {}
  /\ applied = Zero /\ synced = {} /\ barrier = Zero /\ installed = Zero /\ control = 1
Begin ==
  /\ phase = "begin" /\ phase' = "repos" /\ control' = 4
  /\ UNCHANGED <<length,scan,sent,landed,applied,synced,barrier,installed,late>>
\* Each old L1 validated exactly Base[r], once, before the quiesce.
Deliver(r) ==
  /\ r \notin sent /\ sent' = sent \cup {r}
  /\ LET won == length[r] = Base[r] \/ (Mode = "ChooseNewSlot" /\ barrier[r] > 0)
     IN /\ late' = (late \/ (won /\ barrier[r] > 0))
        /\ landed' = IF won THEN landed \cup {r} ELSE landed
        /\ length' = IF won THEN [length EXCEPT ![r] = @ + 1] ELSE length
  /\ UNCHANGED <<phase,scan,applied,synced,barrier,installed,control>>
Read(r) ==
  /\ phase = "repos" /\ barrier[r] = 0 /\ scan[r] < length[r]
  /\ scan' = [scan EXCEPT ![r] = @ + 1]
  /\ applied' = [applied EXCEPT ![r] = @ +
       (IF Mode = "SkipWinner" /\ scan[r] = Base[r] THEN 0
        ELSE IF Mode = "OnceMore" THEN 2 ELSE 1)]
  /\ UNCHANGED <<phase,length,sent,landed,synced,barrier,installed,control,late>>
\* A colliding winner must be read before any retry can win.
Sync(r) ==
  /\ phase = "repos" /\ r \notin synced /\ scan[r] = length[r]
  /\ (Mode = "SyncAfterBarrier") = (barrier[r] > 0)
  /\ synced' = synced \cup {r} /\ length' = [length EXCEPT ![r] = @ + 1]
  /\ scan' = [scan EXCEPT ![r] = @ + 1]
  /\ UNCHANGED <<phase,sent,landed,applied,barrier,installed,control,late>>
Close(r) ==
  /\ phase = "repos" /\ barrier[r] = 0 /\ scan[r] = length[r]
  /\ r \in synced \/ Mode \in {"SyncAfterBarrier","SkipRevoke"}
  /\ barrier' = [barrier EXCEPT ![r] = length[r]]
  /\ length' = [length EXCEPT ![r] = @ + 1] /\ scan' = [scan EXCEPT ![r] = @ + 1]
  /\ UNCHANGED <<phase,sent,landed,applied,synced,installed,control,late>>
FinalizeBoth ==
  /\ phase = "repos" /\ (Targets \subseteq synced \/ Mode = "SkipRevoke")
  /\ (Mode = "FinalizeEarly" \/ \A r \in Targets : barrier[r] > 0)
  /\ phase' = "sealed" /\ control' = 6
  /\ UNCHANGED <<length,scan,sent,landed,applied,synced,barrier,installed,late>>
Install ==
  /\ phase = "sealed" /\ phase' = "live"
  /\ installed' = [r \in Repos |-> IF r \in Targets THEN barrier[r]+1 ELSE 0]
  /\ control' = IF Mode = "StaleCursor" THEN 5 ELSE control
  /\ UNCHANGED <<length,scan,sent,landed,applied,synced,barrier,late>>
Work == Begin \/ FinalizeBoth \/ Install \/ (\E r \in Repos : Deliver(r))
     \/ (\E r \in Targets : Read(r) \/ Sync(r) \/ Close(r))
Done == phase = "live" /\ sent = Repos
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"begin","repos","sealed","live"}
  /\ {length,scan,applied,barrier,installed} \subseteq [Repos -> 0..7]
  /\ {sent,landed,synced} \subseteq SUBSET Repos /\ control \in 1..6
Complete == phase \in {"sealed","live"} => Targets = Repos
Closed == phase \in {"sealed","live"} => \A r \in Targets : barrier[r] > 0
Revoked == phase \in {"sealed","live"} => Targets \subseteq synced
NoLateLanding == ~late
Suffix == \A r \in Targets : barrier[r] > 0 => applied[r] >= (IF r \in landed THEN 2 ELSE 1)
Once == \A r \in Targets : applied[r] <= (IF r \in landed THEN 2 ELSE 1)
Exact == phase = "live" => \A r \in Targets : installed[r] = scan[r] /\ scan[r] = length[r]
Bounded == phase = "live" => control = 6
Converges == <>Done
NoBothBefore == ~(Done /\ landed = Repos)
NoBothAfter == ~(Done /\ landed = {})
NoSplit == ~(Done /\ landed = {"a"})
NoLateRepo == ~(Done /\ installed["b"] = 4 /\ Cut["b"] = 0)
==============================================================================
