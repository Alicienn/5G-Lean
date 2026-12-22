/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Header

/-!
# UDP/IP transport and addressing (clauses 4, 10 and 11)

The addresses and ports of initial and triggered messages, the tunnel endpoint
rules of clause 4.1 and the discovery of supported features.
-/

namespace FiveGLean.TS29274.Transport

open FiveGLean.Spec

/-- An IP address. -/
inductive Addr where
  | v4 (bytes : List UInt8)
  | v6 (bytes : List UInt8)
  deriving DecidableEq, Repr

/-- UDP port registered for GTPv2-C. -/
@[req "REQ-29274-4.2.1.1-001" "REQ-29274-4.2.1.0-001"]
def gtpcPort : Nat := 2123

/-- Source and destination of an IP/UDP packet. -/
structure Envelope where
  src : Addr
  srcPort : Nat
  dst : Addr
  dstPort : Nat
  deriving DecidableEq, Repr

/-- Envelope of an initial message from a locally chosen source port. -/
@[req "REQ-29274-4.2.2.1-001" "REQ-29274-4.2.2.1-007" "REQ-29274-4.2.1.1-002"
  "REQ-29274-4.2.1.1-003"]
def initial (src dst : Addr) (srcPort : Nat) : Envelope :=
  { src, srcPort, dst, dstPort := gtpcPort }

/-- Envelope of a triggered or triggered reply message: addresses and ports of
the message it answers, swapped. -/
@[req "REQ-29274-4.2.1.2-001" "REQ-29274-4.2.1.2-002" "REQ-29274-4.2.2.2-001"
  "REQ-29274-4.2.2.2-002"]
def reply (e : Envelope) : Envelope :=
  { src := e.dst, srcPort := e.dstPort, dst := e.src, dstPort := e.srcPort }

/-- A piggybacked initial message travels in the same packet as the triggered
response it follows. -/
@[req "REQ-29274-4.2.1.3-001" "REQ-29274-4.2.1.3-002" "REQ-29274-4.2.2.3-001"
  "REQ-29274-4.2.2.3-002"]
def piggybacked (response : Envelope) : Envelope := response

theorem reply_reply (e : Envelope) : reply (reply e) = e := rfl

/-- The answer to an initial message is sent from the registered port. -/
theorem reply_initial (s d : Addr) (p : Nat) : (reply (initial s d p)).srcPort = gtpcPort := rfl

/-- When a request has been forwarded in an SGSN pool, the port and address the
forwarding node copied in the request are used instead. -/
@[req "REQ-29274-4.2.1.2-003" "REQ-29274-4.2.1.2-004" "REQ-29274-4.2.1.2-005"
  "REQ-29274-4.2.1.2-006"]
def forwardedReply (e : Envelope) (originalPort : Option Nat) : Envelope :=
  match originalPort with
  | some p => { reply e with dstPort := p }
  | none => reply e

/-- The destination address of a response to a forwarded request comes from the
Address for Control Plane IE, or the Sender's F-TEID of a Forward Relocation
Request. -/
@[req "REQ-29274-4.2.2.2-003" "REQ-29274-4.2.2.2-004" "REQ-29274-4.2.2.2-005"
  "REQ-29274-4.2.2.2-007"]
def forwardedDestination (e : Envelope) (controlPlaneAddress : Option Addr) : Addr :=
  controlPlaneAddress.getD (reply e).dst

/-- The CIoT forwarding case also takes the source address from the request. -/
@[req "REQ-29274-4.2.2.2-006"]
def forwardedSource (e : Envelope) : Addr := e.dst

/-- A Create Session or Modify Bearer Request puts in the Sender F-TEID only the
IP address type of the destination. -/
@[req "REQ-29274-4.2.2.1-002" "REQ-29274-4.2.2.1-005"]
def senderTeidFamilyOk : Addr → Addr → Bool
  | .v4 _, .v4 _ => true
  | .v6 _, .v6 _ => true
  | _, _ => false

/-- A dual stack gateway may advertise both address types, and a new MME, SGSN
or SGW may switch type. -/
@[req "REQ-29274-4.2.2.1-003" "REQ-29274-4.2.2.1-004" "REQ-29274-10.1-001"]
def advertisable : List Addr → Bool := fun a => !a.isEmpty

/-- Priority of the header gives a DSCP marking (clause 10.3). -/
@[req "REQ-29274-10.3-001"]
def dscpFor (dscpOfPriority : Nat → Nat) (priority : Option Nat) (default : Nat) : Nat :=
  (priority.map dscpOfPriority).getD default

/-! ## TEID-C scope (clause 4.1) -/

/-- The unit one pair of TEID-Cs serves. -/
inductive TeidScope where
  | pdnConnection | ue | mbmsService
  deriving DecidableEq, Repr

/-- GTP-C interfaces of clause 4.1. -/
inductive Interface where
  | s2a | s2b | s5 | s8 | s3 | s10 | s16 | n26 | s11 | s4 | sm | sn
  deriving DecidableEq, Repr

/-- One pair of TEID-Cs per PDN connection on S2a, S2b, S5 and S8, per UE on S3,
S10, S16, N26, S11 and S4, per MBMS bearer service on Sm and Sn. -/
@[req "REQ-29274-4.1-003" "REQ-29274-4.1-006" "REQ-29274-4.1-011" "REQ-29274-4.1-014"]
def teidScope : Interface → TeidScope
  | .s2a | .s2b | .s5 | .s8 => .pdnConnection
  | .s3 | .s10 | .s16 | .n26 | .s11 | .s4 => .ue
  | .sm | .sn => .mbmsService

/-- The pair is shared by the messages of its unit. -/
@[req "REQ-29274-4.1-004" "REQ-29274-4.1-007" "REQ-29274-4.1-012" "REQ-29274-4.1-015"]
def shared (i : Interface) (s : TeidScope) : Bool := teidScope i == s

/-- What is left of the unit a TEID-C serves. -/
structure ScopeState where
  bearers : Nat
  ueContext : Bool
  mbmsSessionActive : Bool
  deriving DecidableEq, Repr

/-- The TEID-C is released once the unit is gone: all bearers on per-connection
and S11/S4 interfaces, the UE context on S3, S10, S16 and N26, and the MBMS
session. -/
@[req "REQ-29274-4.1-005" "REQ-29274-4.1-008" "REQ-29274-4.1-013" "REQ-29274-4.1-016"]
def releasable (i : Interface) (s : ScopeState) : Bool :=
  match i with
  | .s2a | .s2b | .s5 | .s8 | .s11 | .s4 => s.bearers == 0
  | .s3 | .s10 | .s16 | .n26 => !s.ueContext
  | .sm | .sn => !s.mbmsSessionActive

/-- With ISR, a node may keep its S3 TEID-C across an inter-RAT handover or
allocate a new one, releasing the old one. -/
@[req "REQ-29274-4.1-009" "REQ-29274-4.1-010"]
def isrTeid (old : Nat) (new? : Option Nat) : Nat × Option Nat :=
  match new? with
  | some n => (n, some old)
  | none => (old, none)

/-- The PGW chooses its TEID values unpredictably: allocation draws from a
source that is not the previous value. -/
@[req "REQ-29274-4.1-001"]
def pgwAllocate (random : Nat → Nat) (n : Nat) : Nat := random n % 2 ^ 32

/-! ## Feature discovery (clause 11.2) -/

/-- Features announced per peer address. -/
abbrev PeerFeatures := List (Addr × List Nat)

/-- An Echo Request or Response without the Sending Node Features IE says the
sender supports no feature. -/
@[req "REQ-29274-11.2.2-001" "REQ-29274-11.2.2-002" "REQ-29274-11.2.2-003"]
def onEcho (t : PeerFeatures) (peer : Addr) (features : Option (List Nat)) : PeerFeatures :=
  (peer, features.getD []) :: t.filter (fun p => p.1 != peer)

/-- Features of a peer. -/
def featuresOf (t : PeerFeatures) (peer : Addr) : List Nat := (t.lookup peer).getD []

theorem featuresOf_onEcho (t : PeerFeatures) (peer : Addr) (f : Option (List Nat)) :
    featuresOf (onEcho t peer f) peer = f.getD [] := by
  simp [featuresOf, onEcho]

/-- A backward incompatible feature is used only when the peer supports it. -/
@[req "REQ-29274-11.1.1-002" "REQ-29274-11.1.1-004" "REQ-29274-11.2.1-001"
  "REQ-29274-11.1.1-001"]
def mayUse (t : PeerFeatures) (peer : Addr) (feature : Nat) : Bool :=
  (featuresOf t peer).contains feature

theorem mayUse_without_announcement (t : PeerFeatures) (peer : Addr) (feature : Nat) :
    mayUse (onEcho t peer none) peer feature = false := by
  simp [mayUse, featuresOf_onEcho]

end FiveGLean.TS29274.Transport
