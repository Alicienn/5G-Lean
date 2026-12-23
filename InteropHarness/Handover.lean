/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Ngap
import FiveGLean.TS38413.Mobility.Gnb
import FiveGLean.Crypto.Kdf

/-!
# Handover across the two NG-RAN nodes of a capture

Two things are checked on the messages of N2 and Xn handovers.

* What one message must carry over from another, whatever the implementation: the transparent
  containers, the handover type, the PDU sessions and their S-NSSAI, the source UE NGAP ID of a
  path switch, and the {NCC, NH} chain of TS 33.501 annex A.10.
* The NG-RAN node of the model (`TS38413.Mobility.gnb`) in the place of the captured source and
  target nodes: it receives what the AMF sent, takes the decisions of the captured node as inputs
  of its environment, and must send the same messages.
-/

namespace InteropCheck.Handover

open FiveGLean.Core FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Crypto FiveGLean.Interop
open FiveGLean.TS38413.Mobility

/-- The PER codec of the schema, for the transfers and containers that the model opens. -/
def codec : Codec where
  dec name os := typeIndex name >>= (decodeAt · os)
  enc name v := (typeIndex name >>= fun i => PER.aperEncode ngapEnv (.ref i) v).getD []

/-- The configuration of the model node: the optional content that the captured nodes do not
send is not supported, the algorithms are those that the test UE offers. -/
def cfg : Cfg where
  codec := codec
  supports k := !["hoAckPduSetHandling", "prPduSetHandling", "prEcn"].contains k
  supportsIe _ := true
  tPrep := 10
  tOverall := 10
  allowedEnc := [0, 1, 2, 3]
  allowedInt := [1, 2, 3]
  plmnDeterminable _ := true
  plmnSupported _ := true
  accessAllowed _ := true
  cause _ := .radioNetwork 0
  receiver := { epOf := fun _ => none, spec := fun _ _ => [], sufficient := fun _ => true }

abbrev NodeState := TState GnbState GTimer

/-- What has been seen so far. -/
structure State where
  /-- One model node per NG-RAN node and AMF UE NGAP ID. -/
  machines : List ((String × Nat) × NodeState) := []
  /-- The last value of each transparent container and of the handover type, by IE id. -/
  carried : List (Nat × Val) := []
  /-- The S-NSSAI of each PDU session, as the AMF first gave it. -/
  snssai : List (Nat × Val) := []
  /-- The PDU sessions of the handover in progress. -/
  required : List Nat := []
  admitted : List Nat := []
  /-- The AMF UE NGAP ID of the connection that serves the UE. -/
  serving : Option Nat := none
  /-- The last next hop of the AS security context and its chaining counter. -/
  chain : Option (List UInt8 × Nat) := none

def State.machine (s : State) (node : String) (amf ran : Nat) : NodeState :=
  match s.machines.find? (·.1 == (node, amf)) with
  | some m => m.2
  | none => (gnb cfg amf ran .canonical).init

def State.set (s : State) (node : String) (amf : Nat) (st : NodeState) : State :=
  { s with machines := ((node, amf), st) :: s.machines.filter (·.1 != (node, amf)) }

/-- Give the model node one input: its new state and what it emits. -/
def State.feed (s : State) (node : String) (amf ran : Nat) (i : NgMsg ⊕ GnbEnv) :
    State × List (NgMsg ⊕ GnbOut) :=
  let (st, outs) := (gnb cfg amf ran .canonical).step (s.machine node amf ran) (.input i)
  (s.set node amf st, outs)

def sent (outs : List (NgMsg ⊕ GnbOut)) : List NgMsg :=
  outs.filterMap fun
    | .inl m => some m
    | _ => none

/-- The model node ignored the message, or applied an error handling of clause 10. -/
def refused (outs : List (NgMsg ⊕ GnbOut)) : Bool :=
  outs.any fun
    | .inr (.ignored _) => true
    | .inr (.clause10 _) => true
    | _ => false

/-- The same message: procedure, outcome, UE NGAP IDs and the IEs in order. -/
def sameMsg (a b : NgMsg) : Bool :=
  let ies (m : NgMsg) := (m.ies.filter fun i => i.id != 10 && i.id != 85).map fun i => (i.id, i.val)
  a.ep == b.ep && a.kind == b.kind && a.amfUeId == b.amfUeId && a.ranUeId == b.ranUeId &&
    ies a == ies b

def check (rule : String) (packet : Nat) (ok : Bool) (detail : String) : Check :=
  ⟨rule, packet, ok, if ok then "" else detail⟩

/-- The items of a PDU session list: identifier and transfer, which is the component
`transfer` of the item. -/
def sessions (m : NgMsg) (id transfer : Nat) : List (Nat × List UInt8) :=
  ((m.find? id).map items |>.getD []).filterMap fun it => do
    let i ← field it 0 >>= natOf
    let t ← field it transfer >>= octetsOf
    pure (i, t)

/-- A value that a later message must carry unchanged. -/
def State.carry (s : State) (m : NgMsg) (id : Nat) : State :=
  match m.find? id with
  | some v => { s with carried := (id, v) :: s.carried.filter (·.1 != id) }
  | none => s

def State.carriedOver (s : State) (packet : Nat) (m : NgMsg) (id : Nat) : List Check :=
  match m.find? id with
  | some v => [check "ngap.ho-carried" packet (s.carried.lookup id == some v)
      s!"IE {id} is not the one that was sent"]
  | none => []

/-- The S-NSSAI of the items of the list `id` (component `snssai` of the item): recorded the
first time, then compared. -/
def State.slices (s : State) (packet : Nat) (m : NgMsg) (id snssai : Nat) : State × List Check :=
  ((m.find? id).map items |>.getD []).foldl (fun (s, checks) it =>
    match field it 0 >>= natOf, field it snssai with
    | some i, some v =>
      match s.snssai.lookup i with
      | some w => (s, checks ++ [check "ngap.s-nssai" packet (v == w)
          s!"another S-NSSAI for PDU session {i}"])
      | none => ({ s with snssai := (i, v) :: s.snssai }, checks)
    | _, _ => (s, checks)) (s, [])

/-- TS 33.501 6.9.2.1.1 and 6.9.2.3: the chain starts with K_gNB at NCC 0 and a first NH at
NCC 1, derived from it and never sent; each {NCC, NH} that the AMF then gives at a handover or a
path switch is the next one (A.10: NH from K_AMF and the previous one). -/
def State.nextHop (s : State) (packet : Nat) (m : NgMsg) (kamf : Option (List UInt8)) :
    State × List Check :=
  match m.find? 93 with
  | none => (s, [])
  | some v =>
    let ncc := field v 0 >>= natOf
    let nh := field v 1 >>= fun x => match x with
      | .bits bs => some bs
      | _ => none
    match ncc, nh, s.chain, kamf with
    | some ncc, some nh, some (key, prev), some kamf =>
      let next := Kdf.nextHop kamf key
      let bits := next.flatMap fun o => (List.range 8).map fun i => o.toNat.testBit (7 - i)
      ({ s with chain := some (next, ncc) },
        [check "ngap.nh" packet (ncc == (prev + 1) % 8 && nh == bits)
          s!"not the next hop of the chain (NCC {ncc} after {prev})"])
    | _, _, _, _ => (s, [check "ngap.nh" packet false "no chain to continue"])

/-- What one message carries over from the others. -/
def carriedChecks (s : State) (packet : Nat) (name : String) (m : NgMsg) : State × List Check :=
  let ids (l : List (Nat × List UInt8)) := l.map (·.1)
  if name == "InitialContextSetupRequest" then
    s.slices packet m 71 2
  else if name == "PDUSessionResourceSetupRequest" then
    s.slices packet m 74 2
  else if name == "HandoverRequired" then
    (((s.carry m 101).carry m 29).carry m 29 |> fun s =>
      { s with required := ids (sessions m 61 1) }, [])
  else if name == "HandoverRequest" then
    let (s', cs) := s.slices packet m 73 1
    let asked := ids (sessions m 73 2)
    (s', cs ++ s.carriedOver packet m 101 ++ s.carriedOver packet m 29 ++
      [check "ngap.ho-sessions" packet (asked == s.required) "not the sessions of the source"])
  else if name == "HandoverRequestAcknowledge" then
    let admitted := ids (sessions m 53 1)
    let failed := ids (sessions m 56 1)
    ({ s.carry m 106 with admitted },
      [check "ngap.ho-sessions" packet (s.required.all fun i => admitted.contains i != failed.contains i)
        "a requested session is not in exactly one list"])
  else if name == "HandoverCommand" then
    (s, s.carriedOver packet m 106 ++ s.carriedOver packet m 29 ++
      [check "ngap.ho-sessions" packet ((ids (sessions m 59 1)).all s.admitted.contains)
        "a session that the target did not admit"])
  else if name == "UplinkRANStatusTransfer" then
    (s.carry m 99, [])
  else if name == "DownlinkRANStatusTransfer" then
    (s, s.carriedOver packet m 99)
  else if name == "PathSwitchRequest" then
    (s, [check "ngap.ps-source-id" packet ((m.find? 100 >>= natOf) == s.serving)
      "not the AMF UE NGAP ID of the source connection"])
  else (s, [])

/-- The model node in the place of the captured node. -/
def modelStep (s : State) (node : String) (packet : Nat) (name : String) (m : NgMsg) :
    State × List Check :=
  let amf := m.amfUeId.getD ((m.find? 100 >>= natOf).getD 0)
  let ran := m.ranUeId.getD 0
  let same (s : State × List (NgMsg ⊕ GnbOut)) : State × List Check :=
    (s.1, [check "machine.handover" packet
      ((sent s.2).length == 1 && (sent s.2).all (sameMsg m)) s!"{name}: {repr (sent s.2 |>.map
        fun x => x.ies.map (·.id))}"])
  let accepts (good : GnbOut → Bool) (s : State × List (NgMsg ⊕ GnbOut)) : State × List Check :=
    (s.1, [check "machine.handover" packet
      (!refused s.2 && (sent s.2).isEmpty && s.2.any fun
        | .inr o => good o
        | _ => false) s!"{name}: not accepted"])
  if name == "HandoverRequired" then
    -- the node takes the source role for the connection that the message names
    let s := { s with machines := s.machines.filter (·.1 != (node, amf)) }
    match m.find? 29 >>= natOf, m.find? 15 >>= Cause.ofVal?, m.find? 105,
        m.find? 101 >>= octetsOf with
    | some handoverType, some cause, some targetId, some container =>
      same (s.feed node amf ran (.inr (.startHandover
        { handoverType, cause, targetId, container, sessions := sessions m 61 1
          directFwd := m.find? 22 >>= natOf })))
    | _, _, _, _ => (s, [check "machine.handover" packet false "unreadable HANDOVER REQUIRED"])
  else if name == "HandoverCommand" then
    accepts (fun | .handoverCommand .. => true | _ => false) (s.feed node amf ran (.inl m))
  else if name == "HandoverRequest" then
    accepts (fun | .admit .. => true | _ => false) (s.feed node amf 0 (.inl m))
  else if name == "HandoverRequestAcknowledge" then
    match m.find? 106 >>= octetsOf with
    | some container =>
      let results :=
        (sessions m 53 1).map (fun (i, t) => (i, SessionResult.admitted t)) ++
        (sessions m 56 1).map (fun (i, t) => (i, SessionResult.failed t))
      same (s.feed node amf 0 (.inr (.allocation
        { ran, outcome := .done results container [] })))
    | none => (s, [check "machine.handover" packet false "no container"])
  else if name == "HandoverNotify" then
    match m.find? 121 with
    | some uli => same (s.feed node amf ran (.inr (.ueArrived uli (m.has 269))))
    | none => (s, [check "machine.handover" packet false "no location"])
  else if name == "PathSwitchRequest" then
    match m.find? 121, m.find? 119 with
    | some uli, some ueSecCap =>
      same (s.feed node amf ran (.inr (.startPathSwitch
        { ran, srcAmf := amf, uli, ueSecCap, switched := sessions m 76 1
          failedSetup := sessions m 57 1 })))
    | _, _ => (s, [check "machine.handover" packet false "unreadable PATH SWITCH REQUEST"])
  else if name == "PathSwitchRequestAcknowledge" then
    accepts (fun | .pathSwitched => true | _ => false) (s.feed node amf ran (.inl m))
  else (s, [])

/-- One NGAP message between the AMF and the node `node`; `kamf` and `kgnb` are those of the NAS
security context. -/
def step (s : State) (node : String) (packet : Nat) (name : String) (m : NgMsg)
    (kamf kgnb : Option (List UInt8)) : State × List Check :=
  -- a key given by the AMF starts a new chain
  let s := match m.find? 94, kamf, kgnb with
    | some _, some kamf, some k => { s with chain := some (Kdf.nextHop kamf k, 1) }
    | _, _, _ => s
  let (s, hop) := s.nextHop packet m kamf
  let (s, carried) := carriedChecks s packet name m
  let (s, model) := modelStep s node packet name m
  -- the connection that serves the UE, for the next path switch
  let s := if name == "InitialContextSetupRequest" || name == "HandoverNotify" ||
      name == "PathSwitchRequestAcknowledge" then { s with serving := m.amfUeId } else s
  (s, hop ++ carried ++ model)

end InteropCheck.Handover
