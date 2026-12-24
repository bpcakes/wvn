----------------------------- MODULE Hydration -----------------------------
EXTENDS Naturals
CONSTANT Mode
\* Two overlapping requests, one denied, one cold cache generation.
\* A grant may be revoked before fetch, before streaming, between the
\* server and the host, or after delivery. The authorization snapshots
\* below are observers. A revocation does not erase prior knowledge.
Clients == {"a","b","c"}
Pack == {"common","aOnly","bOnly","gap"}
Allowed(i) == CASE i = "a" -> {"common","aOnly"}
                [] i = "b" -> {"common","bOnly"}
                [] OTHER -> {}
VARIABLES boot, lock, io, phase, cache, requests, out, fault, revoked,
          sent, atStream, atRelease, leader
v == <<boot,lock,io,phase,cache,requests,out,fault,revoked,sent,atStream,atRelease,leader>>
policy == <<revoked,sent,atStream,atRelease>>
Current(i) == IF i \in revoked THEN {} ELSE Allowed(i)
Host == UNION {sent[i] : i \in Clients}
Init ==
    /\ boot = "sanitize" /\ lock = TRUE /\ io = "none"
    /\ phase = [i \in Clients |-> "new"] /\ cache = "cold" /\ requests = 0
    /\ out = [i \in Clients |-> {}] /\ fault \in BOOLEAN
    /\ sent = out /\ atStream = out /\ atRelease = out /\ revoked = {} /\ leader = "none"

Sanitize ==
    /\ boot = "sanitize" /\ boot' = "rebuild"
    /\ lock' = (Mode = "OneRestoreTransaction")
    /\ UNCHANGED <<io,phase,cache,requests,out,fault,policy,leader>>
ReadIndex ==
    /\ boot = "rebuild" /\ boot' = "verify" /\ io' = "server"
    /\ UNCHANGED <<lock,phase,cache,requests,out,fault,policy,leader>>
Verify ==
    /\ boot = "verify" /\ io' = "none" /\ lock' = FALSE
    /\ boot' = IF fault /\ Mode # "SkipClosure" THEN "offline" ELSE "ready"
    /\ UNCHANGED <<phase,cache,requests,out,fault,policy,leader>>

Revoke(i) ==
    /\ boot = "ready" /\ Current(i) # {}
    /\ revoked' = revoked \cup {i}
    /\ UNCHANGED <<boot,lock,io,phase,cache,requests,out,fault,sent,atStream,atRelease,leader>>
Authorize(i) ==
    /\ boot = "ready" /\ phase[i] = "new"
    /\ phase' = [phase EXCEPT ![i] = IF Current(i) = {} THEN "denied" ELSE "waiting"]
    /\ UNCHANGED <<boot,lock,io,cache,requests,out,fault,policy,leader>>
Fetch(i) ==
    /\ phase[i] = "waiting"
    /\ (cache = "cold" \/ (Mode = "NoCoalescing" /\ cache = "loading" /\ requests = 1))
    /\ cache' = "loading" /\ requests' = requests + 1 /\ leader' = i
    /\ io' = IF Mode = "ClientStore" THEN "client" ELSE "server"
    /\ UNCHANGED <<boot,lock,phase,out,fault,policy>>
Finish ==
    /\ cache = "loading" /\ cache' = "warm" /\ io' = "none"
    /\ UNCHANGED <<boot,lock,phase,requests,out,fault,policy,leader>>

\* Coalescing at wvnd cannot grant access to another caller's frames.
Stream(i) ==
    /\ cache = "warm" /\ phase[i] = "waiting"
    /\ phase' = [phase EXCEPT ![i] = "staged"]
    /\ atStream' = [atStream EXCEPT ![i] = Current(i)]
    /\ sent' = [sent EXCEPT ![i] = CASE Mode = "RawPack" -> Pack
                   [] Mode = "FirstCaller" -> Current(leader)
                   [] Mode = "StaleGrant" -> Allowed(i)
                   [] OTHER -> Pack \cap Current(i)]
    /\ UNCHANGED <<boot,lock,io,cache,requests,out,fault,revoked,atRelease,leader>>

\* The trusted local supervisor checks again when granting the Slot.
Release(i) ==
    /\ phase[i] = "staged"
    /\ phase' = [phase EXCEPT ![i] = IF Current(i) = {} THEN "denied" ELSE "done"]
    /\ atRelease' = [atRelease EXCEPT ![i] = Current(i)]
    /\ out' = [out EXCEPT ![i] = CASE Mode = "WholeHost" -> IF Current(i) = {} THEN {} ELSE Host
                [] Mode = "NoRecheck" -> sent[i]
                [] OTHER -> sent[i] \cap Current(i)]
    /\ UNCHANGED <<boot,lock,io,cache,requests,fault,revoked,atStream,sent,leader>>

End == boot = "offline" \/ (\A i \in Clients : phase[i] \in {"done","denied"})
Work == Sanitize \/ ReadIndex \/ Verify \/ Finish
        \/ (\E i \in Clients : Authorize(i) \/ Fetch(i) \/ Stream(i) \/ Release(i))
Next == Work \/ (\E i \in Clients : Revoke(i)) \/ (End /\ UNCHANGED v)
Spec == Init /\ [][Next]_v /\ WF_v(Work)
TypeOK ==
    /\ boot \in {"sanitize","rebuild","verify","ready","offline"}
    /\ io \in {"none","server","client"} /\ cache \in {"cold","loading","warm"}
    /\ {fault,lock} \subseteq BOOLEAN /\ requests \in 0..2
    /\ phase \in [Clients -> {"new","waiting","staged","done","denied"}]
    /\ {sent,out,atStream,atRelease} \subseteq [Clients -> SUBSET Pack]
    /\ revoked \subseteq Clients /\ leader \in Clients \cup {"none"}
NoIOUnderLock == lock => io = "none"
OnlyServer == io # "client"
Verified == boot = "ready" => ~fault
Projected == \A i \in Clients : sent[i] = atStream[i] \cap Pack
HostProjection == \A i \in Clients : out[i] = sent[i] \cap atRelease[i]
SingleFlight == requests <= 1
Terminates == <>End
NoShared == ~(End /\ boot = "ready" /\ requests = 1 /\ phase["c"] = "denied" /\ out["a"] = Allowed("a") /\ out["b"] = Allowed("b"))
NoJoin == ~(cache = "loading" /\ phase["a"] = "waiting" /\ phase["b"] = "waiting")
NoRejected == ~(boot = "offline" /\ fault)
NoRevoked == ~(phase["a"] = "denied" /\ sent["a"] # {} /\ out["a"] = {} /\ phase["b"] = "done")
NoEarlierRelease == ~(phase["a"] = "done" /\ "a" \in revoked /\ out["a"] = Allowed("a"))
=============================================================================
