/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.8.3.3: contents of `SidelinkUEInformationNR`

The per-destination entries for sidelink DRX and for SL-PRS positioning, and
how the message is submitted.
-/

namespace FiveGLean.TS38331.SidelinkReport

open FiveGLean.Spec

inductive Cast where
  | unicast
  | groupcast
  | broadcast
  deriving Repr, DecidableEq

/-- What upper layers and the peer UE say about a destination. -/
structure Destination where
  id : Nat
  cast : Cast := .unicast
  drxAssistance : Option Nat := none
  drxRejected : Bool := false
  drxOn : Option Bool := none
  qosProfile : Option Nat := none
  frequency : Nat := 0
  syncReference : Nat := 0
  peerCapability : Option Nat := none
  deriving Repr, DecidableEq

structure RxEntry where
  destination : Nat
  drxAssistance : Option Nat := none
  failure : Option String := none
  drxIndication : Option Bool := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.3.3-064" "REQ-38331-5.8.3.3-065" "REQ-38331-5.8.3.3-066"]
def drxEntry (d : Destination) : RxEntry :=
  { destination := d.id
    drxAssistance := if d.cast == .unicast then d.drxAssistance else none
    failure := if d.drxRejected then some "drxReject-v1710" else none
    drxIndication := if d.cast == .groupcast then d.drxOn else none }

theorem broadcast_has_no_drx_details (d : Destination) (h : d.cast = .broadcast) :
    (drxEntry d).drxAssistance = none ∧ (drxEntry d).drxIndication = none := by
  simp [drxEntry, h]

/-- Only groupcast and broadcast destinations are named for reception. -/
@[req "REQ-38331-5.8.3.3-063"]
def rxDestinations (destinations : List Destination) : List Nat :=
  (destinations.filter fun d => d.cast != .unicast).map (·.id)

theorem unicast_not_named_for_reception (d : Destination) (h : d.cast = .unicast) :
    rxDestinations [d] = [] := by
  simp [rxDestinations, h]

structure PosRequest where
  destination : Nat
  cast : Cast
  txFrequencies : List Nat
  syncTypes : List Nat
  qos : Option Nat
  capability : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.3.3-068" "REQ-38331-5.8.3.3-069" "REQ-38331-5.8.3.3-075"
  "REQ-38331-5.8.3.3-076"]
def posRequest (frequency : Nat) (d : Destination) : PosRequest :=
  { destination := d.id, cast := d.cast, txFrequencies := [frequency],
    syncTypes := [d.syncReference], qos := d.qosProfile, capability := d.peerCapability }

/-- On a shared SL-PRS resource pool the frequency is that of the pool. -/
@[req "REQ-38331-5.8.3.3-070" "REQ-38331-5.8.3.3-071" "REQ-38331-5.8.3.3-072"
  "REQ-38331-5.8.3.3-074"]
def sharedPoolRequests (poolFrequency : Nat) (destinations : List Destination) :
    List PosRequest :=
  destinations.map (posRequest poolFrequency)

/-- On dedicated pools it is that of the destination. -/
@[req "REQ-38331-5.8.3.3-077" "REQ-38331-5.8.3.3-078" "REQ-38331-5.8.3.3-079"
  "REQ-38331-5.8.3.3-080"]
def dedicatedRequests (destinations : List Destination) : List PosRequest :=
  destinations.map fun d => posRequest d.frequency d

theorem one_request_per_destination (f : Nat) (ds : List Destination) :
    (sharedPoolRequests f ds).map (·.destination) = ds.map (·.id) := by
  simp [sharedPoolRequests, posRequest, Function.comp_def]

@[req "REQ-38331-5.8.3.3-067" "REQ-38331-5.8.3.3-081"]
def rxInterestedFrequency (measures : Bool) (frequency : Nat) : Option Nat :=
  if measures then some frequency else none

/-- With SL-PRS on a shared pool, the positioning destinations are named in
`sl-TxResourceReqList` too. -/
@[req "REQ-38331-5.8.3.3-073"]
def txRequestDestinations (sharedPool : Bool) (positioning : List Destination) : List Nat :=
  if sharedPool then positioning.map (·.id) else []

inductive Submission where
  | srb1
  /-- Embedded in E-UTRA `ULInformationTransferIRAT`. -/
  | srb1Irat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.8.3.3-082" "REQ-38331-5.8.3.3-083"]
def submission (connectedViaEutra : Bool) : Submission :=
  if connectedViaEutra then .srb1Irat else .srb1

/-! ## Examples -/

#guard (drxEntry { id := 1, drxRejected := true }).failure = some "drxReject-v1710"
#guard (dedicatedRequests [{ id := 4, frequency := 7 }]).map (·.txFrequencies) = [[7]]

end FiveGLean.TS38331.SidelinkReport
