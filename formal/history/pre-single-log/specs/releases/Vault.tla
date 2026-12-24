--------------------------- MODULE Vault ---------------------------
EXTENDS Naturals
CONSTANT Mode
Use == {"sign","production","dev","otherEnv","check","untrusted","oidc","agent"}
Sources == {"native","noKek","noEnvelope","otherRepo","otherScope","external","noVersion"}
\* Symbolic authenticated fields. The control audit stores a version
\* reference only. Neither external keys nor plaintext enter the state.
Envelope(r,n,s) == [repo |-> r, secret |-> 7, version |-> n, kek |-> n+3,
  wrapped |-> n+5, ciphertext |-> n+10, scope |-> s, digest |-> n+20]
VARIABLES phase, action, source, rotation, scoped, runner, dev, guest, cleaned, filtered,
          audit, recorded, restored, used
inputs == <<action,source,rotation>>
projections == <<audit,recorded,restored,used>>
v == <<phase,inputs,scoped,runner,dev,guest,cleaned,filtered,projections>>
Version == IF rotation THEN 2 ELSE 1
Native == source \notin {"external","noVersion"}
Authentic == Envelope(1,Version,9)
Cut == {Envelope(1,1,9)}
Mutation ==
  CASE ~Native \/ source = "noEnvelope" -> {}
    [] source = "otherRepo" -> {Envelope(2,Version,9)}
    [] source = "otherScope" -> {Envelope(1,Version,8)}
    [] OTHER -> {Authentic}
Init ==
  /\ phase = "audit" /\ action \in Use /\ source \in Sources /\ rotation \in BOOLEAN
  /\ scoped = FALSE /\ runner = FALSE /\ dev = FALSE /\ guest = FALSE
  /\ cleaned = FALSE /\ filtered = FALSE /\ audit = 0 /\ used = 0
  /\ recorded = {} /\ restored = {}
Bind ==
  /\ phase = "audit" /\ audit' = Version
  /\ recorded' = IF rotation THEN Mutation ELSE {}
  /\ phase' = "restore"
  /\ UNCHANGED <<inputs,scoped,runner,dev,guest,cleaned,filtered,restored,used>>
Restore ==
  /\ phase = "restore"
  /\ restored' = IF Mode = "DropMutation" THEN Cut ELSE Cut \cup recorded
  /\ LET stored == Authentic \in restored'
         wrong  == (Mode = "IgnoreRepo" /\ source = "otherRepo") \/
                   (Mode = "IgnoreScope" /\ source = "otherScope")
         available == IF Native THEN
                         (stored \/ wrong \/ Mode = "AuditAsValue") /\
                         (source # "noKek" \/ Mode = "OfflineKey")
                      ELSE source = "external" \/ Mode = "OfflineProvider"
     IN /\ used' = IF Mode = "Fallback" /\ rotation /\ source = "native" THEN 1
                   ELSE IF available THEN Version ELSE 0
        /\ phase' = IF used' # 0 THEN "plan" ELSE "refused"
  /\ UNCHANGED <<inputs,scoped,runner,dev,guest,cleaned,filtered,audit,recorded>>
Allowed ==
  CASE action = "otherEnv" -> Mode = "NoBinding"
    [] action = "agent" -> Mode = "Direct"
    [] action = "check" -> Mode = "WrongJob"
    [] action = "untrusted" -> Mode = "Unpinned"
    [] OTHER -> TRUE
Plan ==
  /\ phase = "plan" /\ phase' = (IF Allowed THEN "using" ELSE "refused")
  /\ scoped' = (Allowed /\ action # "otherEnv")
  /\ dev' = (Allowed /\ (action = "dev" \/ (Mode = "OptDown" /\ action = "production")))
  /\ runner' = (Allowed /\ ~dev' /\ action \notin {"agent","untrusted"})
  /\ guest' = (Allowed /\ action = "sign")
  /\ filtered' = (Allowed /\ Mode # "NoFilter")
  /\ UNCHANGED <<inputs,cleaned,projections>>
Cleanup ==
  /\ phase = "using" /\ phase' = "done" /\ cleaned' = (Mode # "NoCleanup")
  /\ guest' = (guest /\ Mode = "KeepGuest")
  /\ UNCHANGED <<inputs,scoped,runner,dev,filtered,projections>>
Live == phase \in {"using","done"}
Work == Bind \/ Restore \/ Plan \/ Cleanup
Next == Work \/ (phase \in {"done","refused"} /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
  /\ phase \in {"audit","restore","plan","using","done","refused"} /\ action \in Use
  /\ {rotation,scoped,runner,dev,guest,cleaned,filtered} \subseteq BOOLEAN
  /\ {audit,used} \subseteq 0..2 /\ source \in Sources
  /\ recorded \subseteq Mutation /\ restored \subseteq (Cut \cup Mutation)
Recoverable == phase = "plan" /\ Native => Authentic \in restored /\ audit = Version
Durable == phase \notin {"audit","restore"} => restored = (Cut \cup recorded)
Exact == used # 0 => used = Version
Available == used # 0 => source \notin {"noKek","noVersion"}
NoAgent == Live => action # "agent"
Context == Live => scoped
HighTrust == Live /\ action \in {"sign","production","oidc"} => ~dev
Protected == Live /\ action # "agent" /\ ~dev => runner
Kinds == Live => action # "check"
Hygiene == Live => filtered
Destroyed == phase = "done" => cleaned /\ ~guest
Settled == <>(phase \in {"done","refused"})
NoSigner == ~(phase = "using" /\ guest /\ runner)
NoDev == ~(phase = "done" /\ dev /\ filtered)
NoRefusal == ~(phase = "refused" /\ used = 0 /\ source = "noEnvelope" /\ rotation)
NoRetained == ~(phase = "done" /\ action = "sign" /\ cleaned /\ ~guest)
NoOidc == ~(phase = "done" /\ action = "oidc" /\ runner)
NoRotated == ~(phase = "done" /\ audit = 2 /\ Native)
NoExternal == ~(phase = "done" /\ source = "external" /\ used = 2)
NoUnavailable == ~(phase = "refused" /\ source = "noKek" /\ Authentic \in restored /\ used = 0)
NoOld == ~(phase = "done" /\ ~rotation /\ Native /\ used = 1)
==============================================================================
