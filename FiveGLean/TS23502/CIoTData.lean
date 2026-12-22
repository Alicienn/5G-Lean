/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: CIoT data transport over the control plane and NIDD through the NEF
(clauses 4.24 and 4.25)
-/

namespace FiveGLean.TS23502.CIoT

open FiveGLean.Spec

/-- NAS Release Assistance Information with uplink data. -/
inductive ReleaseAssistance where
  | noFurtherData
  | oneDownlinkExpected
  | unspecified
  deriving DecidableEq, Repr

/-- What the AMF does after an uplink data transfer. -/
inductive AfterUplink where
  | endIndication
  | keepConnection
  deriving DecidableEq, Repr

/-- The AMF ends the connection only when the release assistance and its own state
say nothing more is expected; otherwise it answers without End Indication. -/
@[req "REQ-23502-4.24.1-006" "REQ-23502-4.24.1-007"]
def afterUplink (rai : ReleaseAssistance) (otherSignalling : Bool) : AfterUplink :=
  if rai == .noFurtherData && !otherSignalling then .endIndication else .keepConnection

/-- Pending signalling keeps the connection. -/
theorem keep_with_signalling (r : ReleaseAssistance) :
    afterUplink r true = .keepConnection := by
  simp [afterUplink]

/-- The UE may send release assistance, but never through the MAC buffer status
report. -/
@[req "REQ-23502-4.24.1-001" "REQ-23502-4.24.1-005"]
def raiSources : List String := ["NAS RAI"]

/-- The NG-RAN may retrieve NB-IoT priority, expected behaviour and capabilities,
and prioritise requests. -/
@[req "REQ-23502-4.24.1-002" "REQ-23502-4.24.1-003" "REQ-23502-4.24.1-004"]
def prioritise (ues : List (Nat × Nat)) : List (Nat × Nat) :=
  ues.mergeSort fun a b => a.2 ≤ b.2

/-- Prioritisation keeps every request. -/
theorem prioritise_length (u : List (Nat × Nat)) : (prioritise u).length = u.length := by
  simp [prioritise]

/-- The same applies to mobile terminated transport. -/
@[req "REQ-23502-4.24.2-011" "REQ-23502-4.24.2-012" "REQ-23502-4.24.2-013"]
def retrievedParameters (configured alreadyKnown : Bool) : Bool := configured && !alreadyKnown

/-- With exception data from NB-IoT the AMF may tell the SMFs, immediately if it
sends the counter. -/
@[req "REQ-23502-4.24.1-008" "REQ-23502-4.24.1-009" "REQ-23502-4.24.1-010"]
def reportException (nbIot exceptionCause : Bool) (counter : Nat) : Option Nat :=
  if nbIot && exceptionCause then some counter else none

/-- Downlink data state at the SMF after a paging rejection by the AMF. -/
structure Buffering where
  subscribedReachability : Bool
  extendedTime : Nat
  suggestedPackets : Nat
  deriving DecidableEq, Repr

/-- On rejection the SMF subscribes to UE reachability, buffers at least the
estimated wait time and may follow the suggested packet count. -/
@[req "REQ-23502-4.24.2-001" "REQ-23502-4.24.2-003" "REQ-23502-4.24.2-004"
  "REQ-23502-4.24.2-005"]
def onRejection (estimatedWait localTime : Nat) (suggested : Option Nat) (localCount : Nat) :
    Buffering :=
  ⟨true, max localTime estimatedWait, suggested.getD localCount⟩

/-- The extended buffering time covers the estimated maximum wait. -/
@[req "REQ-23502-4.24.2-007" "REQ-23502-4.25.5-003"]
theorem buffering_covers_wait (w l : Nat) (s : Option Nat) (c : Nat) :
    w ≤ (onRejection w l s c).extendedTime := Nat.le_max_right l w

/-- Paging is blocked by stored Paging Restriction Information, and may carry wake
up signal assistance. -/
@[req "REQ-23502-4.24.2-002" "REQ-23502-4.24.2-006" "REQ-23502-4.24.2-008"]
def page (restricted : Bool) (wus : Option Nat) : Option (Option Nat) :=
  if restricted then none else some wus

/-- Cells where NG-RAN broadcasts the Wake Up Signal. -/
@[req "REQ-23502-4.24.2-009" "REQ-23502-4.24.2-010"]
def wakeUpCells (recommendedCells : Option (List Nat)) (lastUsed : Nat) : List Nat :=
  match recommendedCells with
  | some _ => [lastUsed]
  | none => []

/-- After paging the UE for data transport, the AMF assigns a new 5G-GUTI. -/
@[req "REQ-23502-4.24.2-014" "REQ-23502-4.25.5-005"]
def reassignGuti (paged : Bool) (old new : Nat) : Nat := if paged then new else old

/-- A PDU Session towards the NEF is created for a NEF Identity for NIDD, with
Serving PLMN rate control when the VPLMN enforces it. -/
@[req "REQ-23502-4.25.2-001" "REQ-23502-4.25.2-002"]
def nefSession (nefId : Option Nat) (rateControl : Option Nat) : Option (Nat × Option Nat) :=
  nefId.map fun n => (n, rateControl)

/-- NIDD configuration: serialization formats per port for Reliable Data Service. -/
structure ReliableData where
  mtFormats : List (Nat × Nat) := []
  moFormats : List (Nat × Nat) := []
  ackRequested : Bool := false
  deriving DecidableEq, Repr

/-- The configuration may be present and name formats by port. -/
@[req "REQ-23502-4.25.3-001" "REQ-23502-4.25.5-001"]
def formatFor (c : Option ReliableData) (port : Nat) : Option Nat :=
  c.bind fun r => (r.mtFormats.find? (·.1 == port)).map (·.2)

/-- The NEF and the UDM may change the NIDD Duration and report the new value. -/
@[req "REQ-23502-4.25.3-002" "REQ-23502-4.25.3-004" "REQ-23502-4.25.3-005"]
def niddDuration (requested : Nat) (limit : Option Nat) : Nat :=
  match limit with
  | some l => min requested l
  | none => requested

/-- The UDM segments a list over the message capacity. -/
@[req "REQ-23502-4.25.3-003"]
def segment (capacity : Nat) (l : List Nat) : List (List Nat) :=
  if _h : capacity = 0 ∨ l.length ≤ capacity then [l]
  else l.take capacity :: segment capacity (l.drop capacity)
termination_by l.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Segmentation loses nothing. -/
theorem segment_flatten (c : Nat) (l : List Nat) : (segment c l).flatten = l := by
  fun_induction segment c l with
  | case1 l h => simp
  | case2 l h ih => simp [ih, List.take_append_drop]

/-- The AMF may say that no further N1N2 request is needed when the SMF has not
subscribed to reachability. -/
@[req "REQ-23502-4.25.5-002"]
def suppressRetry (subscribed : Bool) : Bool := !subscribed

/-- A downlink datum that requests acknowledgement is acknowledged by the UE. -/
@[req "REQ-23502-4.25.5-004"]
def acknowledge (requested : Bool) (sequence : Nat) : Option Nat :=
  if requested then some sequence else none

/-- Reasons to release the SMF to NEF connection. -/
inductive ReleaseReason where
  | authorizationRemoved
  | configurationDeleted
  | authorizationUpdate
  deriving DecidableEq, Repr

/-- A removed or updated NIDD authorization, or the deletion of the configuration
by the AF, releases the connection. -/
@[req "REQ-23502-4.25.6-001" "REQ-23502-4.25.6-002" "REQ-23502-4.25.8-001"
  "REQ-23502-4.25.8-002"]
def releaseConnection (r : ReleaseReason) (needed : Bool) : Bool :=
  match r with
  | .authorizationRemoved | .configurationDeleted => true
  | .authorizationUpdate => !needed

/-- Result of group delivery for one UE. -/
inductive Delivery where
  | delivered
  | unreachable (expected : Option Nat)
  | failed (cause : Nat)
  deriving DecidableEq, Repr

/-- Group NIDD by unicast: no acknowledgement request, no buffering for unreachable
UEs, whose expected reachability may be reported, and causes for failures. -/
@[req "REQ-23502-4.25.9-001" "REQ-23502-4.25.9-002" "REQ-23502-4.25.9-003"]
def groupDeliver (reach : Nat → Delivery) (ues : List Nat) : List (Nat × Delivery) :=
  ues.map fun u => (u, reach u)

/-- Every UE of the group gets a result. -/
theorem groupDeliver_complete (r : Nat → Delivery) (u : List Nat) :
    (groupDeliver r u).map (·.1) = u := by
  induction u with
  | nil => rfl
  | cons a t ih => simpa [groupDeliver] using ih

end FiveGLean.TS23502.CIoT
