--------------------------- MODULE PendingOwner ---------------------------
EXTENDS Naturals
\* sharded MUT-PUB-01. extended is the bounded refresh-attempt flag, including equality.
CONSTANT Mode
Keys == {"data","tree"}
All == Keys \cup {"plan"}
Times == {0,500,900,1750,1800,86400,86401}
NextTime(t) == CASE t = 0 -> 500 [] t = 500 -> 900 [] t = 900 -> 1750
                 [] t = 1750 -> 1800 [] t = 1800 -> 86400 [] OTHER -> 86401
VARIABLES phase, time, expiry, rows, lost, extended, revived, fenced, active, used,
          timely, planHeld, hadTree
v == <<phase,time,expiry,rows,lost,extended,revived,fenced,active,used,timely,planHeld,hadTree>>
Init ==
  /\ phase = "stage" /\ time = 0 /\ expiry = 900 /\ rows = [k \in Keys |-> 0]
  /\ lost = FALSE /\ extended = FALSE /\ revived = FALSE /\ fenced = {} /\ active = {}
  /\ used = {} /\ timely = TRUE /\ planHeld = TRUE /\ hadTree = FALSE
Stage ==
  /\ phase = "stage" /\ phase' = "ready"
  /\ rows' = [k \in Keys |-> IF Mode = "DataOnly" /\ k = "tree" THEN 0 ELSE expiry]
  /\ hadTree' = (rows'["tree"] = expiry)
  /\ UNCHANGED <<time,expiry,lost,extended,revived,fenced,active,used,timely,planHeld>>
Tick ==
  /\ phase = "ready" /\ time < 86401 /\ time' = NextTime(time)
  /\ UNCHANGED <<phase,expiry,rows,lost,extended,revived,fenced,active,used,timely,planHeld,hadTree>>
Lose ==
  /\ phase = "ready" /\ ~lost /\ lost' = TRUE /\ rows' = [rows EXCEPT !["tree"] = 0]
  /\ UNCHANGED <<phase,time,expiry,extended,revived,fenced,active,used,timely,planHeld,hadTree>>
Refresh ==
  /\ phase = "ready" /\ time \in {500,900,1750} /\ ~extended /\ ~lost
  /\ (time < expiry \/ Mode = "StaleOwner")
  /\ extended' = TRUE /\ revived' = (time >= expiry)
  /\ expiry' \in (IF Mode = "Sliding" THEN {time + 1800} ELSE
            IF Mode = "Shorter" THEN {899} ELSE {expiry,1800})
  /\ rows' = IF Mode = "SessionOnly" THEN rows ELSE [k \in Keys |-> expiry']
  /\ UNCHANGED <<phase,time,lost,fenced,active,used,timely,planHeld,hadTree>>
Scrub(k) ==
  /\ phase = "ready" /\ k \in All \ fenced /\ (time > 86400 \/ (time = 86400 /\ Mode = "ExactDay"))
  /\ (k \in Keys \/ Mode = "PlanIdOnly") /\ k \notin active
  /\ fenced' = fenced \cup {k} /\ planHeld' = (planHeld /\ k # "plan")
  /\ UNCHANGED <<phase,time,expiry,rows,lost,extended,revived,active,used,timely,hadTree>>
Publish ==
  /\ phase = "ready"
  /\ LET live == {k \in Keys : time < rows[k] /\ k \notin fenced}
         ok == ((time < expiry \/ (Mode = "IgnoreExpiry" /\ fenced = {})) /\
            (live = Keys \/ (lost /\ Mode = "MissingRow") \/ (Mode = "IgnoreExpiry" /\ ~lost)))
               \/ (Mode = "CrossFence" /\ fenced # {})
     IN /\ phase' = IF ok THEN "published" ELSE "refused"
        /\ active' = IF ok THEN Keys ELSE {}
        /\ used' = live /\ timely' = (time < expiry)
        /\ rows' = IF ok THEN [k \in Keys |-> 0] ELSE rows
  /\ UNCHANGED <<time,expiry,lost,extended,revived,fenced,planHeld,hadTree>>
Done == phase \in {"published","refused"}
Work == Stage \/ Tick \/ Lose \/ Refresh \/ Publish \/ (\E k \in All : Scrub(k))
Next == Work \/ (Done /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"stage","ready","published","refused"} /\ time \in Times /\ expiry \in 0..3550
  /\ rows \in [Keys -> 0..3550] /\ {used,active} \subseteq SUBSET Keys /\ fenced \subseteq All
  /\ {extended,lost,revived,timely,planHeld,hadTree} \subseteq BOOLEAN
TreeCustody == phase # "stage" => hadTree
Coupled == phase = "ready" => \A k \in Keys : rows[k] > 0 => rows[k] = expiry
Bounded == expiry <= 1800
Monotone == expiry >= 900
NoEqual == ~(extended /\ expiry=900 /\ phase="published")
NoRevival == ~revived
LiveAtUse == phase = "published" /\ timely => used = Keys
Deadline == phase = "published" => timely
PlanProtected == planHeld /\ "plan" \notin fenced
OldEnough == fenced # {} => time > 86400
Disjoint == active \cap fenced = {}
Settles == <>Done
NoRenewed == ~(active = Keys /\ time = 1750 /\ extended)
NoGap == ~(phase = "refused" /\ lost /\ timely)
NoExpired == ~(phase = "refused" /\ time = 1800 /\ extended)
NoClean == ~(fenced = Keys /\ Done /\ planHeld)
NoInitial == ~(active = Keys /\ ~extended)
NoCollision == ~(phase = "refused" /\ fenced = {"tree"})
==============================================================================
