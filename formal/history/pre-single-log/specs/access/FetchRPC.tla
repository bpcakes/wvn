--------------------------- MODULE FetchRPC ---------------------------
EXTENDS Naturals
CONSTANT Mode
Paths == {"a","b"}
Routes == {"id","path","nested","issued","otherToken","otherRepo","otherBlob","otherRoot","otherPath","sponsor","expired","expiredToken"}
VARIABLES full, uniform, empty, dict, route, phase, raw, names, digest, edge, chunks, revoked, late, supported
v == <<full,uniform,empty,dict,route,phase,raw,names,digest,edge,chunks,revoked,late,supported>>
Init ==
  /\ full \in BOOLEAN /\ uniform \in BOOLEAN /\ empty \in BOOLEAN
  /\ dict \in {"none","approved","hidden","foreign","nested"} /\ route \in Routes /\ phase = "tree"
  /\ raw = FALSE /\ names = {} /\ digest = FALSE /\ edge = FALSE /\ chunks = 0
  /\ revoked = FALSE /\ late = FALSE /\ supported = FALSE
Scope == IF full THEN Paths ELSE {"a"}
Desc == IF empty THEN {} ELSE IF uniform THEN {"a"} ELSE Paths
Whole == Desc \subseteq Scope /\ (full \/ ~empty) /\
         (dict \in {"none","approved"} \/ (full /\ dict = "hidden"))
Tree ==
  /\ phase = "tree" /\ phase' = "blob" /\ raw' = (Whole \/ Mode = "RawTree" \/
           (Mode = "EmptyRaw" /\ empty) \/ (Mode = "IgnoreDict" /\ uniform /\ ~empty))
  /\ names' = IF raw' THEN Desc ELSE Desc \cap Scope
  /\ digest' = (Whole \/ Mode = "KeepDigest")
  /\ edge' = (full \/ Mode = "RestrictedEdge")
  /\ UNCHANGED <<full,uniform,empty,dict,route,chunks,revoked,late,supported>>
\* The publication root and token are stable per request. A restricted
\* caller obtains an issued proof for a through the projected directory.
Authorized ==
  CASE route = "id" -> full \/ Mode = "BareBlob"
    [] route = "nested" -> Mode = "ReRoot"
    [] route = "otherToken" -> Mode = "AnyToken"
    [] route = "otherRepo" -> Mode = "OtherRepo"
    [] route = "otherBlob" -> Mode = "OtherBlob"
    [] route = "expired" -> Mode = "EqualExpiry"
    [] route = "otherRoot" -> Mode = "WrongRoot"
    [] route = "otherPath" -> Mode = "WrongPath"
    [] route = "sponsor" -> Mode = "IgnoreSponsor"
    [] route = "expiredToken" -> Mode = "LateToken"
    [] OTHER -> "a" \in names
Chunk ==
  /\ phase = "blob"
  /\ LET send == Authorized /\ (~revoked \/ (Mode = "NoRecheck" /\ chunks > 0))
     IN /\ chunks' = IF send THEN chunks+1 ELSE chunks
        /\ phase' = IF send /\ chunks = 0 THEN "blob" ELSE "done"
        /\ late' = (late \/ (send /\ revoked))
        /\ supported' = (supported \/ send)
  /\ UNCHANGED <<full,uniform,empty,dict,route,raw,names,digest,edge,revoked>>
Revoke ==
  /\ phase = "blob" /\ ~revoked /\ revoked' = TRUE
  /\ UNCHANGED <<full,uniform,empty,dict,route,phase,raw,names,digest,edge,chunks,late,supported>>
Work == Tree \/ Chunk \/ Revoke
Next == Work \/ (phase = "done" /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ dict \in {"none","approved","hidden","foreign","nested"}
  /\ {full,uniform,empty,raw,digest,edge,revoked,late,supported} \subseteq BOOLEAN
  /\ route \in Routes /\ phase \in {"tree","blob","done"} /\ names \subseteq Paths /\ chunks \in 0..2
Visible == phase # "tree" /\ ~raw => names = Desc \cap Scope
Mixed == raw => Whole /\ names \subseteq Scope
HiddenDigest == digest => Whole
Recipient == supported => route # "otherToken"
PathRequired == supported /\ ~full => route # "id"
Anchored == supported => route # "nested"
Repository == supported => route # "otherRepo"
ExactBlob == supported => route # "otherBlob"
Fresh == supported => route # "expired"
IssuedRoot == supported => route # "otherRoot"
IssuedPath == supported => route # "otherPath"
ActiveSponsor == supported => route # "sponsor"
TokenTime == supported => route # "expiredToken"
Current == ~late
Direct == edge => full
DoneEventually == <>(phase = "done")
NoEmpty == ~(~full /\ empty /\ phase = "done" /\ ~raw /\ ~digest /\ names = {})
NoDictionary == ~(~full /\ ~empty /\ uniform /\ dict = "hidden" /\ phase = "done" /\ ~raw)
NoFull == ~(edge /\ full /\ chunks = 2 /\ route = "id")
NoMixed == ~(~full /\ ~raw /\ ~uniform /\ names = {"a"} /\ ~digest)
NoClean == ~(~full /\ raw /\ chunks = 2)
NoWithdrawal == ~(phase = "done" /\ revoked /\ chunks = 1)
NoPath == ~(~full /\ route = "path" /\ chunks = 2)
NoIssued == ~(~full /\ route = "issued" /\ chunks = 2)
NoDenial == ~(phase = "done" /\ ~full /\ route = "id" /\ chunks = 0)
==============================================================================
