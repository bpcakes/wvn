----------------------------- MODULE DeleteRestore -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* One old physical key. Two delete attempts may be outstanding. Replacement
\* uploads have the same digest. The SQLite cut predates the delete claim.
\* issued/applied are observers. Recovery cannot read them from the store.
Attempts == {1,2}
VARIABLES phase, due, intent, issued, applied, definitive, lost, copy, present
v == <<phase,due,intent,issued,applied,definitive,lost,copy,present>>
Init ==
    /\ phase = "online" /\ due = {} /\ intent = {} /\ issued = {}
    /\ applied = {} /\ definitive = {} /\ lost = {}
    /\ copy = FALSE /\ present = FALSE

\* Reserve in the Write-Actor. Persist each unresolved attempt off-lock
\* before dispatch, or in the weak model only once a timeout is classified.
Log(i) ==
    /\ phase = "online" /\ i \notin due \cup issued
    /\ due' = due \cup {i}
    /\ UNCHANGED <<phase,intent,issued,applied,definitive,lost,copy,present>>
Mirror(i) ==
    /\ phase = "online" /\ i \in due \ intent
    /\ (Mode # "OnlyAfterTimeout" \/ i \in lost)
    /\ intent' = intent \cup {i}
    /\ UNCHANGED <<phase,due,issued,applied,definitive,lost,copy,present>>
Send(i) ==
    /\ phase = "online" /\ i \in due \ issued
    /\ (i \in intent \/ Mode = "OnlyAfterTimeout")
    /\ issued' = issued \cup {i}
    /\ UNCHANGED <<phase,due,intent,applied,definitive,lost,copy,present>>
Complete(i) ==
    /\ i \in issued \ applied
    /\ applied' = applied \cup {i}
    /\ present' = IF Mode = "ReusedKey" THEN FALSE ELSE present
    /\ UNCHANGED <<phase,due,intent,issued,definitive,lost,copy>>
Record(i) ==
    /\ phase = "online" /\ i \in applied \ (definitive \cup lost)
    /\ definitive' = definitive \cup {i}
    /\ due' = IF Mode = "OneReplyClears" THEN {} ELSE due \ {i}
    /\ UNCHANGED <<phase,intent,issued,applied,lost,copy,present>>
Timeout(i) ==
    /\ phase = "online" /\ i \in issued \ (lost \cup definitive)
    /\ lost' = lost \cup {i}
    /\ UNCHANGED <<phase,due,intent,issued,applied,definitive,copy,present>>

\* Destroy the local journal before a lost reply can necessarily be classified.
InstallOldCut ==
    /\ phase = "online" /\ phase' = "offline" /\ due' = {}
    /\ UNCHANGED <<intent,issued,applied,definitive,lost,copy,present>>
Replay ==
    /\ phase = "offline" /\ phase' = "ready"
    /\ due' = IF Mode = "LocalOnly" THEN {} ELSE intent \ definitive
    /\ UNCHANGED <<intent,issued,applied,definitive,lost,copy,present>>
Upload ==
    /\ phase = "ready" /\ ~copy /\ copy' = TRUE /\ present' = TRUE
    /\ UNCHANGED <<phase,due,intent,issued,applied,definitive,lost>>
Progress == InstallOldCut \/ Replay \/ Upload
LogAny == \E i \in Attempts: Log(i)
MirrorAny == \E i \in Attempts: Mirror(i)
SendAny == \E i \in Attempts: Send(i)
CompleteAny == \E i \in Attempts: Complete(i)
RecordAny == \E i \in Attempts: Record(i)
TimeoutAny == \E i \in Attempts: Timeout(i)
Work == LogAny \/ MirrorAny \/ SendAny \/ CompleteAny \/ RecordAny \/ TimeoutAny \/ InstallOldCut \/ Replay \/ Upload
Next == Work \/ (copy /\ applied = issued /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Progress)

TypeOK ==
    /\ phase \in {"online","offline","ready"}
    /\ due \subseteq Attempts /\ intent \subseteq Attempts /\ issued \subseteq Attempts
    /\ applied \subseteq issued /\ definitive \subseteq applied /\ lost \subseteq issued
    /\ definitive \cap lost = {} /\ copy \in BOOLEAN /\ present \in BOOLEAN
Counted == phase # "offline" => (issued \ definitive) \subseteq due
Fresh == copy => present
Reopens == <>copy
NoDelayed == ~(copy /\ issued = Attempts /\ definitive = {2} /\ applied = {2} /\ due = {1})
NoAmbiguous == ~(copy /\ lost = {1} /\ 1 \in due /\ 1 \in applied)
NoDrained == ~(copy /\ definitive = Attempts /\ due = {})
=============================================================================
