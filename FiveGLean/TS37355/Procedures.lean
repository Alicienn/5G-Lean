/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.Errors
import FiveGLean.TS37355.Transactions

/-!
# TS 37.355 clauses 5.1 to 5.3: capability, assistance data and location information transfer

Messages carry lists of items (positioning methods, assistance data or information elements).
The functions build the answers of each procedure and the theorems say what they may contain.
-/

namespace FiveGLean.TS37355.Procedures

open FiveGLean.Spec

/-- The positioning methods of LPP. -/
inductive Method where
  | aGnss
  | otdoa
  | ecid
  | sensor
  | tbs
  | wlan
  | bluetooth
  | nrEcid
  | nrDlTdoa
  | nrDlAod
  | nrMultiRtt
  | nrDlAiml
  deriving DecidableEq, Repr

/-- A message of a procedure: its transaction, whether it ends it, and the items it carries. -/
structure PMsg (α : Type) where
  transaction : TransactionId
  endTransaction : Bool
  items : List α
  deriving Repr, DecidableEq

variable {α : Type} [DecidableEq α]

/-! ## Capability transfer (5.1) -/

/-- The server asks for capabilities, possibly naming the types it needs. -/
@[req "REQ-37355-5.1.1-001"]
structure CapabilityRequest where
  transaction : TransactionId
  types : Option (List Method) := none
  deriving Repr

/-- The capabilities answering a request: those of the requested types (all supported ones when no
type is named), with the identifier of the request, ending the transaction. -/
@[req "REQ-37355-5.1.1-002" "REQ-37355-5.1.1-003" "REQ-37355-5.1.3-003"
  "REQ-37355-5.1.3-004"]
def provideCapabilities (supported : List Method) (r : CapabilityRequest) : PMsg Method :=
  ⟨r.transaction, true,
    match r.types with
    | some types => types.filter supported.contains
    | none => supported⟩

/-- Every type in the answer was requested (when types were named) and is supported. -/
@[req "REQ-37355-5.1.1-002"]
theorem provideCapabilities_subset (supported : List Method) (r : CapabilityRequest)
    (m : Method) (h : m ∈ (provideCapabilities supported r).items) :
    m ∈ supported ∧ ∀ t, r.types = some t → m ∈ t := by
  cases ht : r.types with
  | none => simp_all [provideCapabilities]
  | some t =>
    simp only [provideCapabilities, ht, List.mem_filter, List.contains_iff_mem] at h
    exact ⟨h.2, fun u hu => by cases hu; exact h.1⟩

/-- A request is always answered: the response is handed to the lower layers. -/
@[req "REQ-37355-5.1.3-001" "REQ-37355-5.1.3-002" "REQ-37355-5.1.3-005"]
def onRequestCapabilities (supported : List Method) (r : CapabilityRequest) :
    List (PMsg Method) := [provideCapabilities supported r]

/-- Capabilities sent on the device's own initiative end their transaction. -/
@[req "REQ-37355-5.1.2-001" "REQ-37355-5.1.4-001" "REQ-37355-5.1.4-002"
  "REQ-37355-5.1.4-004"]
def capabilityIndication (t : TransactionId) (supported : List Method) : PMsg Method :=
  ⟨t, true, supported⟩

/-- The unsolicited E-UTRA capabilities include the list of supported bands. -/
@[req "REQ-37355-5.1.4-003"]
structure EutraCapabilityIndication where
  methods : List Method
  supportedBands : List Nat
  deriving Repr

/-! ## Assistance data transfer (5.2) -/

/-- The assistance data a server sends: what was requested and is available, followed by what it
considers useful although not requested. -/
@[req "REQ-37355-5.2.1-001" "REQ-37355-5.2.1-002" "REQ-37355-5.2.1-005"
  "REQ-37355-5.2.1-006"]
def transferred (requested useful available : List α) : List α :=
  requested.filter available.contains ++ useful

theorem transferred_sound (requested useful available : List α) (x : α)
    (h : x ∈ transferred requested useful available) :
    (x ∈ requested ∧ x ∈ available) ∨ x ∈ useful := by
  simpa [transferred, or_comm, List.mem_filter, List.contains_iff_mem] using h

/-- Splits the items over several messages of one transaction, the last one ending it. -/
@[req "REQ-37355-5.2.1-003" "REQ-37355-5.2.1-004" "REQ-37355-5.2.1-007"]
def deliver (t : TransactionId) : List (List α) → List (PMsg α)
  | [] => []
  | [x] => [⟨t, true, x⟩]
  | x :: y :: l => ⟨t, false, x⟩ :: deliver t (y :: l)

omit [DecidableEq α] in
@[req "REQ-37355-5.2.1-007"]
theorem deliver_ends_last (t : TransactionId) :
    ∀ (l : List (List α)), l ≠ [] →
      (deliver t l).map (·.endTransaction) = List.replicate (l.length - 1) false ++ [true]
  | [], h => absurd rfl h
  | [x], _ => rfl
  | x :: y :: l, _ => by
    have ih := deliver_ends_last t (y :: l) (by simp)
    simp only [deliver, List.map_cons, ih]
    rfl

omit [DecidableEq α] in
theorem deliver_items (t : TransactionId) :
    ∀ (l : List (List α)), (deliver t l).flatMap (·.items) = l.flatten
  | [] => rfl
  | [x] => by simp [deliver]
  | x :: y :: l => by
    have ih := deliver_items t (y :: l)
    simp only [deliver, List.flatMap_cons, ih, List.flatten_cons]

/-- Unsolicited assistance data delivery uses the same rule: the transaction ends with the only
message, or with the last of several. -/
@[req "REQ-37355-5.2.2-001" "REQ-37355-5.2.2-002" "REQ-37355-5.2.2-003"]
def deliverUnsolicited (t : TransactionId) (parts : List (List α)) : List (PMsg α) :=
  deliver t parts

/-! ### Periodic assistance data (5.2.1a and 5.2.2a) -/

/-- A server's answer to a periodic request: it uses the transaction of the request, ends it,
may carry what was asked once only and confirms or redefines the periodic part. -/
structure ControlResponse (α : Type) where
  transaction : TransactionId
  endTransaction : Bool
  periodicSession : Nat
  nonPeriodic : List α
  confirmedPeriodic : List α
  deriving Repr

@[req "REQ-37355-5.2.1-008" "REQ-37355-5.2.1-009"]
def controlResponse (t1 : TransactionId) (session : Nat) (periodic nonPeriodic supported :
    List α) : ControlResponse α :=
  ⟨t1, true, session, nonPeriodic.filter supported.contains, periodic.filter supported.contains⟩

/-- A data transaction has its own identifier, which may differ from that of the control
transaction, and repeats one message per periodicity condition. -/
@[req "REQ-37355-5.2.1-010" "REQ-37355-5.2.1-011" "REQ-37355-5.2.2-005"
  "REQ-37355-5.2.2-006"]
def dataTransaction (t2 : TransactionId) (deliveries : List (List α)) : List (PMsg α) :=
  deliver t2 deliveries

/-- Unsolicited periodic delivery: the first message may also carry non periodic data, never
periodic data, which comes later in the data transaction. -/
@[req "REQ-37355-5.2.2-004"]
def announce (nonPeriodic : List α) (periodic : List α) : List α :=
  nonPeriodic.filter (!periodic.contains ·)

theorem announce_no_periodic (nonPeriodic periodic : List α) (x : α)
    (h : x ∈ announce nonPeriodic periodic) : x ∉ periodic := by
  simp only [announce, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  exact h.2

/-- Ends a data transaction: the target or the server sends Abort for it, with an optional
cause, after which no further data message is sent. -/
@[req "REQ-37355-5.2.1-012" "REQ-37355-5.2.1-013" "REQ-37355-5.2.2-007"
  "REQ-37355-5.2.2-008"]
def stopOnAbort (ongoing : List TransactionId) (t2 : TransactionId) : List TransactionId :=
  Errors.onAbort ongoing t2

/-! ### Requests and receptions (5.2.3 and 5.2.4) -/

/-- The request asks for the data the upper layers indicate. -/
@[req "REQ-37355-5.2.3-001" "REQ-37355-5.2.3-002"]
def requestAssistanceData (t : TransactionId) (fromUpperLayers : List α) : PMsg α :=
  ⟨t, false, fromUpperLayers⟩

/-- Received assistance data goes to the upper layers. -/
@[req "REQ-37355-5.2.4-001" "REQ-37355-5.2.4-002"]
def onProvideAssistanceData (m : PMsg α) : List α := m.items

/-! ## Location information transfer (5.3) -/

/-- What a target returns for a request: the available items among the requested ones, plus other
available ones only if the server explicitly allows additional information. -/
@[req "REQ-37355-5.3.1-001" "REQ-37355-5.3.1-003"]
def locationContent (requested : List α) (allowAdditional : Bool) (available : List α) : List α :=
  if allowAdditional then available else requested.filter available.contains

theorem locationContent_requested (requested available : List α) (x : α)
    (h : x ∈ locationContent requested false available) : x ∈ requested := by
  simp [locationContent] at h
  exact h.1

/-- The response to a request: one or more messages with the identifier of the request, the last
one ending the transaction. -/
@[req "REQ-37355-5.3.1-002" "REQ-37355-5.3.1-004" "REQ-37355-5.3.3-003"]
def provideLocationInformation (t : TransactionId) (parts : List (List α)) : List (PMsg α) :=
  deliver t parts

/-- Unsolicited location information also ends its transaction with the last message. -/
@[req "REQ-37355-5.3.2-001" "REQ-37355-5.3.2-002" "REQ-37355-5.3.2-003"]
def locationDelivery (t : TransactionId) (parts : List (List α)) : List (PMsg α) :=
  deliver t parts

/-- On a request, the available requested information is put in a response and handed to the lower
layers. -/
@[req "REQ-37355-5.3.3-001" "REQ-37355-5.3.3-002" "REQ-37355-5.3.3-004"]
def onRequestLocationInformation (t : TransactionId) (requested available : List α) :
    List (PMsg α) :=
  provideLocationInformation t [locationContent requested false available]

/-- A request naming unsupported methods is processed as if it named only the supported ones, and
the unsupported ones are left to error detection, which reports them. -/
@[req "REQ-37355-5.3.3-005" "REQ-37355-5.3.3-006"]
def splitMethods (supported requested : List Method) : List Method × List Method :=
  (requested.filter supported.contains, requested.filter (!supported.contains ·))

theorem splitMethods_partition (supported requested : List Method) (m : Method)
    (h : m ∈ requested) :
    m ∈ (splitMethods supported requested).1 ↔ m ∉ (splitMethods supported requested).2 := by
  simp [splitMethods, h]

/-- Unsolicited information is what is available, handed to the lower layers. -/
@[req "REQ-37355-5.3.4-001" "REQ-37355-5.3.4-002" "REQ-37355-5.3.4-003"]
def transmitLocationInformation (t : TransactionId) (available : List α) : List (PMsg α) :=
  locationDelivery t [available]

end FiveGLean.TS37355.Procedures
