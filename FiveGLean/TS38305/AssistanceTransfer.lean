/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38305.Gnss

/-!
# TS 38.305 clause 8, assistance data transfer: LMF-initiated, UE-initiated and periodic

The same LPP exchanges serve every method. Method by method, this module states which data
an LMF-initiated delivery may contain and what the UE concludes from a partial answer; then
the periodic delivery session and the storage of pre-configured DL-PRS assistance data.

Main properties: `not_provided_means_unsupported`, `delivery_from_method` (a delivery only
contains data of the method), `ended_session_sends_nothing`, `messages_bounded` and
`store_keeps_other_trps`.
-/

namespace FiveGLean.TS38305.AssistanceTransfer

open FiveGLean.Spec
open FiveGLean.TS38305.Methods
open FiveGLean.TS38305.Transactions

/-! ## Delivery started by the LMF -/

/-- A Provide Assistance Data message of a method, with the data it carries, taken from those
the method defines. -/
structure Provide (α : Type) where
  method : Method
  data : List α
  /-- Cause given when some requested data cannot be provided. -/
  cause : Option String := none
  endOfTransaction : Bool := true

/-- What the LMF sends of its own: any of the data the method defines. -/
def deliver {α : Type} [BEq α] (m : Method) (defined wanted : List α) : Provide α :=
  { method := m, data := wanted.filter defined.contains }

/-- A delivery contains only data of the method. -/
theorem delivery_from_method {α : Type} [BEq α] [LawfulBEq α] (m : Method) (d w : List α)
    (x : α) (h : x ∈ (deliver m d w).data) : x ∈ d := by
  simp only [deliver, List.mem_filter, List.contains_iff_mem] at h
  exact h.2

/-- The LMF initiated deliveries of the positioning methods based on LTE signals and satellite
systems, which may carry any of the data of their clause. -/
@[req "REQ-38305-8.1.3.2.1-001" "REQ-38305-8.2.3.2.1.1-001"]
def satelliteAndOtdoaDeliveries : List Method := [.agnss, .otdoa]

/-- The deliveries of the sensor, local area and beacon methods. -/
@[req "REQ-38305-8.4.3.2.1-001" "REQ-38305-8.5.3.2.1-001" "REQ-38305-8.6.3.2.1-001"
  "REQ-38305-8.7.3.2.1-001"]
def localDeliveries : List Method := [.barometer, .wlan, .bluetooth, .tbs]

/-- The deliveries of the NR downlink methods, with their tables. -/
@[req "REQ-38305-8.10.3.1.2.1.1-001" "REQ-38305-8.11.3.1.2.1-001"
  "REQ-38305-8.12.3.1.2.1-001" "REQ-38305-8.16.3.1.2.1-001"]
def nrDeliveries : List Method := [.multiRtt, .dlAod, .dlTdoa, .dlAiml]

/-! ## Request started by the UE -/

/-- A request of the UE: the specific data asked, with, for the NR and LTE downlink methods, its
approximate location, serving and neighbour cells and E-CID measurements to help the LMF. -/
structure Request (α : Type) where
  items : List α
  lastKnownLocation : Option (Int × Int) := none
  cellIds : List Nat := []
  ecidMeasurements : List Int := []

/-- The additional information that may help the LMF choose the data. -/
@[req "REQ-38305-8.2.3.2.1.2-001" "REQ-38305-8.2.3.2.1.2-002"]
def Request.helps {α : Type} (r : Request α) : Bool :=
  r.lastKnownLocation.isSome || !r.cellIds.isEmpty || !r.ecidMeasurements.isEmpty

/-- The NR downlink methods send the same help, with NR E-CID measurements. -/
@[req "REQ-38305-8.10.3.1.2.1.2-001" "REQ-38305-8.10.3.1.2.1.2-002"
  "REQ-38305-8.11.3.1.2.2-001" "REQ-38305-8.11.3.1.2.2-002"]
def nrRequestHelp {α : Type} (items : List α) (loc : Option (Int × Int)) (cells : List Nat)
    (ecid : List Int) : Request α :=
  { items, lastKnownLocation := loc, cellIds := cells, ecidMeasurements := ecid }

/-- The DL-TDOA and AI/ML requests carry the same help. -/
@[req "REQ-38305-8.12.3.1.2.2-001" "REQ-38305-8.12.3.1.2.2-002" "REQ-38305-8.16.3.1.2.2-001"
  "REQ-38305-8.16.3.1.2.2-002"]
theorem request_keeps_items {α : Type} (i : List α) (l : Option (Int × Int)) (c : List Nat)
    (e : List Int) : (nrRequestHelp i l c e).items = i := rfl

/-- The answer of the LMF: the requested data it has; when some cannot be given, a cause; the
data may take several messages of at most `k + 1` elements. -/
def answer {α : Type} [BEq α] (m : Method) (available : List α) (req : Request α) (k : Nat) :
    List (Provide α) :=
  let got := serve available { items := req.items }
  let missing := decide (got.length < req.items.length)
  let cause := if missing then some "not supported or not available" else none
  if got.isEmpty then [{ method := m, data := [], cause := cause }]
  else (chunk k got).map (fun d => { method := m, data := d, cause := cause })

/-- The data of all messages of an answer. -/
def answerData {α : Type} (a : List (Provide α)) : List α := a.flatMap (·.data)

theorem answerData_eq {α : Type} [BEq α] (m : Method) (a : List α) (r : Request α) (k : Nat) :
    answerData (answer m a r k) = serve a { items := r.items } := by
  have h : ∀ (l : List (List α)) (c : Option String),
      (l.map (fun d => ({ method := m, data := d, cause := c } : Provide α))).flatMap (·.data)
        = l.flatten := by
    intro l c
    induction l with
    | nil => rfl
    | cons x t ih => simp [ih]
  unfold answerData answer
  simp only
  split
  · rename_i he
    rw [List.isEmpty_iff] at he
    rw [he]
    rfl
  · rw [h, chunk_flatten]

/-- Data requested and not given is assumed not supported or not available at the LMF; the
rest is in the answer. -/
@[req "REQ-38305-8.1.3.2.2-005" "REQ-38305-8.2.3.2.1.2-003" "REQ-38305-8.4.3.2.2-003"
  "REQ-38305-8.5.3.2.2-003"]
theorem not_provided_means_unsupported {α : Type} [BEq α] [LawfulBEq α] (m : Method)
    (a : List α) (r : Request α) (k : Nat) (x : α) (hx : x ∈ r.items) :
    x ∉ answerData (answer m a r k) ↔
      x ∈ assumedUnsupported { items := r.items } (serve a { items := r.items }) := by
  rw [answerData_eq]
  simp [assumedUnsupported, hx]

/-- The same rule for the Bluetooth, TBS and NR methods: an item not in the answer is not
available at the LMF. -/
@[req "REQ-38305-8.6.3.2.2-003" "REQ-38305-8.7.3.2.2-003" "REQ-38305-8.10.3.1.2.1.2-003"
  "REQ-38305-8.11.3.1.2.2-003"]
theorem absent_not_available {α : Type} [BEq α] [LawfulBEq α] (m : Method) (a : List α)
    (r : Request α) (k : Nat) (x : α) (hx : x ∈ r.items) (h : x ∉ answerData (answer m a r k)) :
    x ∉ a := by
  intro ha
  rw [answerData_eq] at h
  exact h (by simp [serve, hx, ha])

/-- The DL-TDOA and AI/ML answers follow the same rule. -/
@[req "REQ-38305-8.12.3.1.2.2-003" "REQ-38305-8.16.3.1.2.2-003"]
theorem everything_requested_is_accounted {α : Type} [BEq α] [LawfulBEq α] (m : Method)
    (a : List α) (r : Request α) (k : Nat) (x : α) (hx : x ∈ r.items) :
    x ∈ answerData (answer m a r k) ∨ x ∈ assumedUnsupported { items := r.items }
      (serve a { items := r.items }) := by
  by_cases h : x ∈ answerData (answer m a r k)
  · exact Or.inl h
  · exact Or.inr ((not_provided_means_unsupported m a r k x hx).1 h)

/-- The entire set may be delivered in one or several messages (for GNSS, for example one per
system): the step is repeated, and nothing is lost. -/
@[req "REQ-38305-8.1.3.2.2-003" "REQ-38305-8.1.3.2.2-004" "REQ-38305-8.4.3.2.2-001"
  "REQ-38305-8.4.3.2.2-002"]
theorem several_messages_complete {α : Type} [BEq α] (m : Method) (a : List α) (r : Request α)
    (k : Nat) : answerData (answer m a r k) = serve a { items := r.items } :=
  answerData_eq m a r k

/-- The same for WLAN and Bluetooth: each message carries at most `k + 1` elements. -/
@[req "REQ-38305-8.5.3.2.2-001" "REQ-38305-8.5.3.2.2-002" "REQ-38305-8.6.3.2.2-001"
  "REQ-38305-8.6.3.2.2-002"]
theorem messages_small {α : Type} [BEq α] (m : Method) (a : List α) (r : Request α) (k : Nat)
    (p : Provide α) (h : p ∈ answer m a r k) : p.data.length ≤ k + 1 := by
  unfold answer at h
  simp only at h
  split at h
  · simp only [List.mem_singleton] at h
    subst h
    exact Nat.zero_le _
  · simp only [List.mem_map] at h
    obtain ⟨d, hd, rfl⟩ := h
    exact chunk_size k _ d hd

/-- And for TBS. -/
@[req "REQ-38305-8.7.3.2.2-001" "REQ-38305-8.7.3.2.2-002"]
theorem tbs_complete {α : Type} [BEq α] (a : List α) (r : Request α) (k : Nat) :
    answerData (answer .tbs a r k) = serve a { items := r.items } :=
  answerData_eq _ _ _ _

/-- The request may be complemented with the UE's approximate location and its cells, to help
the LMF. -/
@[req "REQ-38305-8.1.3.2.2-001" "REQ-38305-8.1.3.2.2-002"]
def gnssRequestHelp {α : Type} (items : List α) (loc : Option (Int × Int)) (cells : List Nat)
    (ecid : List Int) : Request α :=
  { items, lastKnownLocation := loc, cellIds := cells, ecidMeasurements := ecid }

/-! ## Periodic delivery -/

/-- A periodic delivery session: the data announced, the periodicity and the number of periodic
messages left until the duration expires. -/
structure Periodic (α : Type) where
  announced : List α
  remaining : Nat
  ended : Bool := false

/-- An event of the session: a periodic condition occurs, or one side aborts. -/
inductive PeriodicEvent where
  | condition
  | abort
  deriving DecidableEq, Repr

/-- The step: each occurrence of the periodicity condition sends the announced data; the last
one, when the duration ends, marks the end of the transaction; an abort by the UE or LMF ends
the session. -/
def Periodic.step {α : Type} (s : Periodic α) : PeriodicEvent → Periodic α × Option (List α × Bool)
  | .condition =>
    if s.ended || s.remaining = 0 then ({ s with ended := true }, none)
    else
      let last := s.remaining = 1
      ({ s with remaining := s.remaining - 1, ended := last }, some (s.announced, last))
  | .abort => ({ s with ended := true }, none)

/-- The LMF may keep sending the announced data at each further periodicity condition. -/
@[req "REQ-38305-8.1.3.2.1-002" "REQ-38305-8.11.3.1.2.1-002" "REQ-38305-8.12.3.1.2.1-002"]
theorem periodic_sends_announced {α : Type} (s : Periodic α) (h : s.ended = false)
    (hr : 0 < s.remaining) :
    (s.step .condition).2 = some (s.announced, decide (s.remaining = 1)) := by
  simp [Periodic.step, h, Nat.pos_iff_ne_zero.1 hr]

/-- After the end nothing more is sent. -/
theorem ended_session_sends_nothing {α : Type} (s : Periodic α) (e : PeriodicEvent)
    (h : s.ended = true) : (s.step e).2 = none := by
  cases e <;> simp [Periodic.step, h]

/-- The messages sent along a list of events. -/
def Periodic.run {α : Type} (s : Periodic α) : List PeriodicEvent → List (List α × Bool)
  | [] => []
  | e :: es => (s.step e).2.toList ++ (s.step e).1.run es

/-- A session never sends more periodic messages than its duration allows. -/
theorem messages_bounded {α : Type} (s : Periodic α) (es : List PeriodicEvent) :
    (s.run es).length ≤ s.remaining := by
  induction es generalizing s with
  | nil => simp [Periodic.run]
  | cons e t ih =>
    simp only [Periodic.run, List.length_append]
    cases e with
    | condition =>
      by_cases h : s.ended || s.remaining = 0
      · have h1 : s.step .condition = ({ s with ended := true }, none) := by
          simp [Periodic.step, h]
        rw [h1]
        exact Nat.le_trans (by simp) (ih { s with ended := true })
      · have h1 : s.step .condition =
            ({ s with remaining := s.remaining - 1, ended := decide (s.remaining = 1) },
              some (s.announced, decide (s.remaining = 1))) := by
          simp [Periodic.step, h]
        rw [h1]
        have h0 : s.remaining ≠ 0 := by
          intro h0
          simp [h0] at h
        have := ih { s with remaining := s.remaining - 1, ended := decide (s.remaining = 1) }
        simp only [Option.toList_some, List.length_cons, List.length_nil] at this ⊢
        omega
    | abort =>
      have h1 : s.step .abort = ({ s with ended := true }, none) := rfl
      rw [h1]
      exact Nat.le_trans (by simp) (ih { s with ended := true })

/-- A UE initiated periodic transfer: the LMF's first answer may confirm or redefine what was
asked and ends the control transaction. -/
@[req "REQ-38305-8.1.3.2.2-006" "REQ-38305-8.11.3.1.2.2-004" "REQ-38305-8.12.3.1.2.2-004"]
def confirm {α : Type} [BEq α] (supported requested : List α) (periods : Nat)
    (redefined : Option Nat) : Periodic α :=
  { announced := requested.filter supported.contains, remaining := redefined.getD periods }

/-- The LMF may then send the confirmed or redefined data in additional messages. -/
@[req "REQ-38305-8.1.3.2.2-007" "REQ-38305-8.11.3.1.2.2-005" "REQ-38305-8.12.3.1.2.2-005"]
theorem periodic_data_is_confirmed {α : Type} [BEq α] [LawfulBEq α] (sup req : List α)
    (n : Nat) (r : Option Nat) (x : α) (h : x ∈ (confirm sup req n r).announced) :
    x ∈ req ∧ x ∈ sup := by
  simp only [confirm, List.mem_filter, List.contains_iff_mem] at h
  exact h

/-! ## Pre-configured DL-PRS assistance data -/

/-- A TRP is identified by its PRS identifier and cell identifier. -/
structure TrpKey where
  prsId : Nat
  cellId : Nat
  deriving DecidableEq, Repr

/-- One instance of pre-configured assistance data: the area it applies to and the data per
TRP, with a validity criterion. -/
structure Instance where
  area : Nat
  trps : List (TrpKey × List Nat)
  validUntil : Nat
  deriving Repr

/-- The LMF may give pre-configured DL-PRS data, in one or more instances, each for a different
area, to use for measurements at a later time. -/
@[req "REQ-38305-8.10.3.1.2.1.0-001" "REQ-38305-8.10.3.1.2.1.0-002"
  "REQ-38305-8.10.3.1.2.1.0-003" "REQ-38305-8.11.3.1.2.0-001"]
def preconfigured (instances : List Instance) (area now : Nat) : List Instance :=
  instances.filter (fun i => i.area == area && decide (now < i.validUntil))

/-- The data used is for the current area and still valid. -/
@[req "REQ-38305-8.11.3.1.2.0-002" "REQ-38305-8.11.3.1.2.0-003" "REQ-38305-8.12.3.1.2.0-001"
  "REQ-38305-8.12.3.1.2.0-002"]
theorem preconfigured_applicable (l : List Instance) (a now : Nat) (i : Instance)
    (h : i ∈ preconfigured l a now) : i.area = a ∧ now < i.validUntil := by
  simp [preconfigured] at h
  exact ⟨h.2.1, h.2.2⟩

/-- One or more instances may be provided. -/
@[req "REQ-38305-8.12.3.1.2.0-003" "REQ-38305-8.16.3.1.2.0-001" "REQ-38305-8.16.3.1.2.0-002"
  "REQ-38305-8.16.3.1.2.0-003"]
def addInstances (stored new : List Instance) : List Instance :=
  new ++ stored.filter (fun i => !new.any (fun n => n.area == i.area))

/-- Storing data for a TRP overwrites the data stored for it and keeps the others. -/
def storeTrp (store : List (TrpKey × List Nat)) (k : TrpKey) (d : List Nat) :
    List (TrpKey × List Nat) :=
  (k, d) :: store.filter (fun p => p.1 != k)

/-- The other TRPs keep their data, and the TRP gets the new data. -/
theorem store_keeps_other_trps (s : List (TrpKey × List Nat)) (k : TrpKey) (d : List Nat)
    (k' : TrpKey) (d' : List Nat) (h : (k', d') ∈ s) (hne : k' ≠ k) :
    (k', d') ∈ storeTrp s k d := by
  simp only [storeTrp, List.mem_cons, List.mem_filter]
  exact Or.inr ⟨h, by simpa using hne⟩

end FiveGLean.TS38305.AssistanceTransfer
