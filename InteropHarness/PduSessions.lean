/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Machines
import FiveGLean.TS38413.PduSession.Machine

/-!
# The PDU session machine of the NG-RAN node against the NG-RAN node of a capture

The machine of TS 38.413 8.2 receives the PDU SESSION RESOURCE SETUP REQUEST of the AMF, with a
codec that reads the transfer from its PER octets. The environment of the machine answers as
the captured node did (DL tunnel and QoS flows of the captured response transfer), and the
machine must then send the captured response, whose transfers are compared octet for octet.

The codec maps what the captures hold. Anything else in a request transfer (another information
element, a dynamic 5QI, a 5QI that is neither one of 5 to 9 nor has GBR information) makes it
undecodable, which the replay reports.
-/

namespace InteropCheck.PduSessions

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Interop FiveGLean.TS38413.PduSession

/-! ## Transport layer information

A `Tnl` of the model is a number: here the IPv4 address and the TEID of a GTP tunnel. -/

def bytesValue (bs : List UInt8) : Nat := bs.foldl (fun a x => a * 256 + x.toNat) 0

def bitsValue (bs : List Bool) : Nat := bs.foldl (fun a b => a * 2 + if b then 1 else 0) 0

def tnlOf : Val → Option Tnl
  | .choice 0 t =>
    match field t 0, field t 1 >>= octetsOf with
    | some (.bits address), some teid =>
      if address.length == 32 && teid.length == 4 then
        some (bitsValue address * 2 ^ 32 + bytesValue teid)
      else none
    | _, _ => none
  | _ => none

def tnlVal (t : Tnl) : Val :=
  let address := (List.range 32).map fun i => (t / 2 ^ 32).testBit (31 - i)
  let teid := (List.range 4).map fun i => UInt8.ofNat (t / 2 ^ (8 * (3 - i)) % 256)
  .choice 0 (.seq [some (.bits address), some (.octets teid), none] [])

/-! ## PDU Session Resource Setup Request Transfer -/

/-- A QoS flow of the request: non-dynamic 5QI, allocation and retention priority, and whether
GBR QoS flow information is present. -/
def flowOf (item : Val) : Option QosFlow := do
  let qfi ← field item 0 >>= natOf
  let parameters ← field item 1
  let .choice 0 descriptor ← field parameters 0 | none
  let fiveQi ← field descriptor 0 >>= natOf
  let arp ← field parameters 1
  let prio ← field arp 0 >>= natOf
  let capability ← field arp 1 >>= natOf
  let vulnerability ← field arp 2 >>= natOf
  let gbr := (field parameters 2).isSome
  if !gbr && !(5 ≤ fiveQi && fiveQi ≤ 9) then none else
  some { qfi, gbr, gbrInfo := gbr, arp := ⟨prio, capability == 1, vulnerability == 1⟩ }

def pduTypeOf : Nat → Option PduType
  | 0 => some .ipv4
  | 1 => some .ipv6
  | 2 => some .ipv4v6
  | 3 => some .ethernet
  | 4 => some .unstructured
  | _ => none

/-- The information elements that the codec reads: aggregate maximum bit rate, UL tunnel, PDU
session type and QoS flow list. -/
def readIes : List Nat := [130, 139, 134, 136]

/-- Optional information elements that the model node may leave unused: additional UL tunnels
(TS 38.413 clause 8.2.1.2), used only if the node splits the session. -/
def unusedIes : List Nat := [126]

def setupOf (os : Octets) : Option SetupTransfer := do
  let v ← (decodeTransfer 0 "PDUSessionResourceSetupRequestTransfer" os).1
  let ies := (decodeIes 0 "PDUSessionResourceSetupRequestTransfer" v).1
  if !ies.all (fun i => readIes.contains i.id || unusedIes.contains i.id) then none else
  let ie (id : Nat) := (ies.find? (·.id == id)).map (·.val)
  let ulTnl ← ie 139 >>= tnlOf
  let pduType ← ie 134 >>= natOf >>= pduTypeOf
  let flows ← (items (← ie 136)).mapM flowOf
  some { ulTnl, pduType, aggMbr := (ie 130).isSome, flows }

/-! ## PDU Session Resource Setup Response Transfer -/

def encodeTransfer (name : String) (v : Val) : Option Octets := do
  let i ← typeIndex name
  PER.aperEncode ngapEnv (.ref i) v

def associated (flows : List Qfi) : Val :=
  .seqOf (flows.map fun q => .seq [some (.int (Int.ofNat q)), none, none] [])

def failedList (failed : List (Qfi × Cause)) : Option Val :=
  if failed.isEmpty then none
  else some (.seqOf (failed.map fun (q, c) => .seq [some (.int (Int.ofNat q)), some (causeToVal c), none] []))

/-- One DL tunnel and the list of failed flows; other contents are not mapped. -/
def setupResOctets (r : SetupRes) : Octets :=
  match r.bearers, r.redBearers, r.ies with
  | [b], [], [] =>
    let perTnl : Val := .seq [some (tnlVal b.tnl), some (associated b.flows), none] []
    (encodeTransfer "PDUSessionResourceSetupResponseTransfer"
      (.seq [some perTnl, none, none, failedList r.failed, none] [])).getD []
  | _, _, _ => []

/-- The DL tunnel and the QoS flows that the captured node answered with. -/
def answerOf (os : Octets) : Option SetupOk := do
  let v ← (decodeTransfer 0 "PDUSessionResourceSetupResponseTransfer" os).1
  let perTnl ← field v 0
  let tnl ← field perTnl 0 >>= tnlOf
  let flows ← (items (← field perTnl 1)).mapM fun f => field f 0 >>= natOf
  some { bearers := [⟨tnl, flows⟩], drb := flows.map fun q => (q, 1) }

def codec : Codec where
  decSetup := setupOf
  decMod := fun _ => none
  decRel := fun _ => none
  decCfm := fun _ => none
  decModIndUnsucc := fun _ => none
  encSetupRes := setupResOctets
  encSetupUnsucc := fun c =>
    (encodeTransfer "PDUSessionResourceSetupUnsuccessfulTransfer"
      (.seq [some (causeToVal c), none, none] [])).getD []
  encModRes := fun _ => []
  encModUnsucc := fun _ => []
  encRelRes := fun _ => []
  encNotify := fun _ => []
  encNotifyRel := fun _ => []
  encModInd := fun _ => []

/-! ## The capture -/

def nodeCfg : GnbCfg := { codec, supportsUli := false }

/-- A setup request that the model node is working on: the connection, the tag of the resource
allocation that it asked its environment for, and its state. -/
structure Waiting where
  ran : Nat
  tag : Nat
  state : GnbState

def step (waiting : List Waiting) (checks : Array Check) (packet : Nat) (m : Ngap) :
    List Waiting × Array Check :=
  match m.msg.amfUeId, m.msg.ranUeId with
  | some amf, some ran =>
    if m.name == "PDUSessionResourceSetupRequest" then
      let (state, outs) := gnbStep nodeCfg { ids := ⟨amf, ran⟩ } (.inl m.msg)
      let requested := (SetupReq.ofMsg m.msg).map fun r => r.items.map (·.id)
      let allocation := outs.findSome? fun
        | .inr (.allocateSetup tag req) => some (tag, req.map (·.1))
        | _ => none
      match allocation with
      | some (tag, ids) =>
        let ok := requested == some ids
        (⟨ran, tag, state⟩ :: waiting,
          checks.push ⟨"model.pdu-setup-request", packet, ok,
            if ok then "" else s!"the model admits only {ids}"⟩)
      | none =>
        (waiting, checks.push ⟨"model.pdu-setup-request", packet, false,
          "the model asks for no resources"⟩)
    else if m.name == "PDUSessionResourceSetupResponse" then
      match waiting.find? (·.ran == ran) with
      | none => (waiting, checks)
      | some w =>
        let answers : List (Nat × Option SetupOk) :=
          (((m.msg.find? 75).map sessionItems).getD []).map fun (id, t) => (id, answerOf t)
        let answer (id : PsId) : SetupAns :=
          match answers.lookup id with
          | some (some o) => .ok o
          | _ => .fail nodeCfg.causes.noResources
        let (_, outs) := gnbStep nodeCfg w.state (.inr (.setupDone w.tag answer))
        let responses := outs.filterMap fun
          | .inl r => some r
          | _ => none
        let ok := responses.length == 1 && responses.all (sameMsg m.msg)
        (waiting.filter (·.ran != ran),
          checks.push ⟨"model.pdu-setup-response", packet, ok,
            if ok then "" else "the model sends another response"⟩)
    else (waiting, checks)
  | _, _ => (waiting, checks)

def checksOf (messages : List (Nat × Ngap)) : Array Check :=
  (messages.foldl (fun (w, c) (packet, m) => step w c packet m) ([], #[])).2

end InteropCheck.PduSessions
