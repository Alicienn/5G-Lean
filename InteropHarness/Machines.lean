/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Ngap
import FiveGLean.TS38413.UeContext.Machine

/-!
# The NG-RAN node machine against the NG-RAN node of a capture

The UE context management machine of the NG-RAN node (TS 38.413 8.3) receives the messages
that the AMF sent in the capture, decoded from their octets. When the captured NG-RAN node
answers, the machine gets the same outcome from its environment (which PDU sessions were set
up, that resources are released) and must send the same message: same procedure, outcome, UE
NGAP IDs and IEs.
-/

namespace InteropCheck

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Interop FiveGLean.TS38413.UeContext

/-- The configuration of the model node: every optional function supported, the algorithms
that the test UE offers. -/
def ranCfg : GnbCfg :=
  { params := ⟨fun _ => true, fun _ => true⟩
    allowedEnc := [0, 1, 2, 3]
    allowedInt := [1, 2, 3]
    views :=
      { traceView := fun _ => {}, allowedPniNpn := fun _ => false, arpExempt := fun _ => false,
        pagingCapComplete := fun _ => true } }

abbrev RanMachine := FiveGLean.Core.Machine
  (FiveGLean.Core.TState UeContext.GnbState Tm) (NgMsg ⊕ GnbEnv) (NgMsg ⊕ GnbOut)

def ranMachine : RanMachine := UeContext.gnb ranCfg .canonical

/-- One machine per NG-RAN node and RAN UE NGAP ID. -/
abbrev Ran := List ((String × Nat) × FiveGLean.Core.TState UeContext.GnbState Tm)

def Ran.stateOf (s : Ran) (id : String × Nat) :
    Option (FiveGLean.Core.TState UeContext.GnbState Tm) :=
  (s.find? (·.1 == id)).map (·.2)

def Ran.set (s : Ran) (id : String × Nat) (st : FiveGLean.Core.TState UeContext.GnbState Tm) :
    Ran :=
  (id, st) :: s.filter (·.1 != id)

/-- The items `(PDU session ID, transfer)` of a PDU session list IE. -/
def sessionItems (v : Val) : List (Nat × List UInt8) :=
  (items v).filterMap fun it => do
    let id ← field it 0 >>= natOf
    let t ← field it 1 >>= octetsOf
    pure (id, t)

/-- The same message, leaving aside the two UE NGAP ID IEs, which the header carries. -/
def sameMsg (a b : NgMsg) : Bool :=
  let ies (m : NgMsg) := (m.ies.filter fun i => i.id != 10 && i.id != 85).map fun i => (i.id, i.val)
  a.ep == b.ep && a.kind == b.kind && a.amfUeId == b.amfUeId && a.ranUeId == b.ranUeId &&
    ies a == ies b

def sent (outs : List (NgMsg ⊕ GnbOut)) : List NgMsg :=
  outs.filterMap fun
    | .inl m => some m
    | _ => none

def refused (outs : List (NgMsg ⊕ GnbOut)) : Bool :=
  outs.any fun
    | .inr (.protocolError _) => true
    | .inr (.notApplicable _) => true
    | _ => false

/-- What the environment of the machine does when the captured node sends `m`. -/
def triggerOf (m : Ngap) : Option GnbEnv :=
  let list (id : Nat) := ((m.msg.find? id).map sessionItems).getD []
  if m.name == "InitialContextSetupResponse" then
    some (.icsResult { ok := true, setup := list 72, failed := list 55 })
  else if m.name == "UEContextReleaseComplete" then
    some (.releaseDone (m.msg.ies.filter fun i => i.id != 10 && i.id != 85))
  else if m.name == "UEContextReleaseRequest" then
    -- the items of this list carry only the PDU session ID
    let pdus := (((m.msg.find? 133).map UeContext.pduIds).getD []).map (·, [])
    ((m.msg.find? 15).bind Val.toCause?).map fun c => .requestRelease c pdus false none
  else none

/-- Whether `m` is a message of the AMF that the UE context machine handles. -/
def toRan (m : Ngap) : Bool :=
  m.name == "InitialContextSetupRequest" || m.name == "UEContextReleaseCommand"

/-- Replay one message of the NG-U side of the capture. -/
def ranStep (s : Ran) (node : String) (packet : Nat) (m : Ngap) : Ran × List Check :=
  if toRan m then
    -- a release command names the UE in its UE NGAP IDs IE
    let id := m.msg.ranUeId.orElse fun _ =>
      match (m.msg.find? 114).bind Val.toUeIds? with
      | some (.pair _ r) => some r
      | _ => none
    match id with
    | none =>
      -- a target without a UE context: checked by `Handover.outcomeChecks`
      match (m.msg.find? 114).bind Val.toUeIds? with
      | some (.amfOnly _) => (s, [])
      | _ => (s, [⟨"machine.ran-id", packet, false, m.name⟩])
    | some r =>
      let st := (s.stateOf (node, r)).getD ranMachine.init
      -- a UE-associated connection opened by another procedure
      let st := match s.stateOf (node, r), m.name == "InitialContextSetupRequest",
          (m.msg.find? 114).bind Val.toUeIds? with
        | none, false, some (.pair a _) => (ranMachine.step st (.inr (.attach a r))).1
        | _, _, _ => st
      let (st, outs) := ranMachine.step st (.inl m.msg)
      let rule := if m.name == "InitialContextSetupRequest" then "machine.ics-accepted"
        else "machine.release-accepted"
      (s.set (node, r) st, [⟨rule, packet, !refused outs && (sent outs).isEmpty, m.name⟩])
  else
    match triggerOf m, m.msg.ranUeId with
    | some e, some r =>
      match s.stateOf (node, r) with
      | none => (s, [⟨"machine.response", packet, false, s!"{m.name}: no connection"⟩])
      | some st =>
        let (st, outs) := ranMachine.step st (.inr e)
        (s.set (node, r) st, [⟨"machine.response", packet,
          (sent outs).length == 1 && (sent outs).all (sameMsg m.msg), m.name⟩])
    | _, _ => (s, [])

end InteropCheck
