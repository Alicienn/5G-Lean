/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29520.Events
import FiveGLean.TS29520.Analytics
import FiveGLean.TS29520.RoamingAnalytics

/-!
# TS 29.520: executable behaviour of the NWDAF (clause 4)

The parts of the service descriptions that compute something: how a request is
answered, the subscription store, event muting, periodic reporting with an
offset, the storage lifetime and the exception identifiers derived from an
analytics type.
-/

namespace FiveGLean.TS29520

open FiveGLean.Spec FiveGLean.TS29518.Data

/-! ## Answering a request -/

/-- An error reply takes precedence over a success reply. -/
def serve (rs : List Reply) (i : Instance) : Option Reply :=
  (answer (rs.filter fun r => 400 ≤ r.status) i).or (answer (rs.filter fun r => r.status < 400) i)

/-- When the situation of some error reply holds, the request is rejected. -/
theorem serve_error {rs i} (r : Reply) (hr : r ∈ rs) (hs : 400 ≤ r.status)
    (hc : r.when_.eval i = true) : ∃ e, serve rs i = some e ∧ 400 ≤ e.status := by
  unfold serve answer
  have hmem : r ∈ rs.filter fun r => 400 ≤ r.status := List.mem_filter.mpr ⟨hr, by simpa using hs⟩
  cases h : (rs.filter fun r => 400 ≤ r.status).find? (·.when_.eval i) with
  | none => exact absurd hc (List.find?_eq_none.mp h r hmem)
  | some e =>
    refine ⟨e, rfl, ?_⟩
    simpa using (List.mem_filter.mp (List.mem_of_find?_eq_some h)).2

/-! ## Subscriptions -/

/-- The individual subscription resources of a service, by identifier. -/
structure Store (α : Type) where
  items : List (Nat × α) := []
  next : Nat := 0

/-- Every identifier in use is below the next one to be assigned. -/
def Store.WellFormed {α} (s : Store α) : Prop := ∀ p ∈ s.items, p.1 < s.next

def Store.get {α} (s : Store α) (id : Nat) : Option α :=
  (s.items.find? (·.1 == id)).map (·.2)

/-- Create a subscription: assign an identifier and store it. -/
@[req "REQ-29520-4.2.2.2.2-242" "REQ-29520-4.2.2.2.2-243" "REQ-29520-4.2.2.2.2-244"]
def Store.create {α} (s : Store α) (v : α) : Store α × Nat :=
  ({ items := (s.next, v) :: s.items, next := s.next + 1 }, s.next)

/-- Replace a stored subscription; `none` when it does not exist. -/
@[req "REQ-29520-4.2.2.2.3-007" "REQ-29520-4.2.2.2.3-008"]
def Store.update {α} (s : Store α) (id : Nat) (v : α) : Option (Store α) :=
  if s.items.any (·.1 == id) then
    some { s with items := s.items.map fun p => if p.1 == id then (id, v) else p }
  else none

/-- Remove a subscription; `none` when it does not exist. -/
@[req "REQ-29520-4.2.2.3.2-004"]
def Store.delete {α} (s : Store α) (id : Nat) : Option (Store α) :=
  if s.items.any (·.1 == id) then
    some { s with items := s.items.filter (·.1 != id) }
  else none

/-- The URI of a created resource, returned in the `Location` header. -/
@[req "REQ-29520-4.2.2.2.2-248"]
def resourceLocation (apiRoot collection : String) (id : Nat) : String :=
  apiRoot ++ collection ++ "/" ++ toString id

/-- A created subscription can be read back. -/
theorem Store.get_create {α} (s : Store α) (v : α) : (s.create v).1.get (s.create v).2 = some v := by
  simp [Store.create, Store.get]

/-- The identifier of a new subscription is not one already in use. -/
theorem Store.create_fresh {α} (s : Store α) (v : α) (h : s.WellFormed) :
    s.get (s.create v).2 = none := by
  unfold Store.get Store.create
  rw [List.find?_eq_none.mpr]
  · rfl
  · intro p hp
    have := h p hp
    simp only [beq_iff_eq]
    omega

theorem Store.create_wellFormed {α} (s : Store α) (v : α) (h : s.WellFormed) :
    (s.create v).1.WellFormed := by
  intro p hp
  simp only [Store.create, List.mem_cons] at hp ⊢
  rcases hp with rfl | hp
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (h p hp)

/-- A deleted subscription no longer exists. -/
theorem Store.get_delete {α} {s s' : Store α} {id} (h : s.delete id = some s') :
    s'.get id = none := by
  unfold Store.delete at h
  split at h
  · cases h
    unfold Store.get
    rw [List.find?_eq_none.mpr]
    · rfl
    · intro p hp
      simpa using (List.mem_filter.mp hp).2
  · cases h

/-! ## Muting of notifications -/

/-- The values of the notification flag. -/
inductive NotifFlag where
  | activate
  | deactivate
  | retrieval
  deriving DecidableEq, Repr

/-- State of the notifications of one subscription. -/
structure Muting (α : Type) where
  muted : Bool := false
  /-- Events kept while muted, oldest first. -/
  stored : List α := []
  /-- Events sent to the consumer, oldest first. -/
  sent : List α := []

/-- A new event is stored while muted and sent otherwise. -/
def Muting.event {α} (m : Muting α) (e : α) : Muting α :=
  if m.muted then { m with stored := m.stored ++ [e] } else { m with sent := m.sent ++ [e] }

/-- Applying a notification flag: deactivation mutes; retrieval sends the stored
events and mutes again; activation unmutes and sends what was stored. -/
@[req "REQ-29520-4.2.2.2.2-250" "REQ-29520-4.4.2.2.3-018" "REQ-29520-4.8.2.2.3-008"
  "REQ-29520-4.9.2.2.3-016"]
def Muting.flag {α} (m : Muting α) : NotifFlag → Muting α
  | .deactivate => { m with muted := true }
  | .retrieval => { muted := true, stored := [], sent := m.sent ++ m.stored }
  | .activate => { muted := false, stored := [], sent := m.sent ++ m.stored }

/-- Events never overtake one another and none is lost: what has been sent
followed by what is stored is unchanged by any flag. -/
theorem Muting.flag_preserves {α} (m : Muting α) (f : NotifFlag) :
    (m.flag f).sent ++ (m.flag f).stored = m.sent ++ m.stored := by
  cases f <;> simp [Muting.flag]

/-- A new event is appended to the history, provided nothing is stored while
notifications are active. -/
theorem Muting.event_appends {α} (m : Muting α) (e : α) (h : m.muted = false → m.stored = []) :
    (m.event e).sent ++ (m.event e).stored = m.sent ++ m.stored ++ [e] := by
  unfold Muting.event
  cases hm : m.muted
  · simp [h hm]
  · simp

/-- While muted, nothing is sent. -/
theorem Muting.muted_sends_nothing {α} (m : Muting α) (e : α) (h : m.muted = true) :
    (m.event e).sent = m.sent := by
  simp [Muting.event, h]

/-! ## Periodic reporting with an offset -/

/-- The time interval covered by a periodic report at time `now`: statistics of
the past for a negative offset, a prediction for a positive one. -/
@[req "REQ-29520-4.2.2.4.2-003" "REQ-29520-4.9.2.4.2-002"]
def reportWindow (now offset : Int) : Int × Int :=
  if offset < 0 then (now + offset, now) else (now, now + offset)

/-- The window is well ordered and its length is the size of the offset. -/
theorem reportWindow_length (now offset : Int) :
    (reportWindow now offset).1 ≤ (reportWindow now offset).2 ∧
      (reportWindow now offset).2 - (reportWindow now offset).1 = offset.natAbs := by
  unfold reportWindow
  split <;> constructor <;> omega

/-! ## Storage lifetime -/

/-- The storage approach follows the longest lifetime that was requested. -/
@[req "REQ-29520-4.2.2.2.2-259" "REQ-29520-4.2.2.3.2-010" "REQ-29520-4.4.2.2.2-034"
  "REQ-29520-4.4.2.2.3-016"]
def storageLifetime (requested : List Nat) : Nat := requested.foldr max 0

/-- No consumer gets a shorter lifetime than it asked for. -/
theorem le_storageLifetime {l : List Nat} {x} (h : x ∈ l) : x ≤ storageLifetime l := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [storageLifetime, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-! ## Exception identifiers derived from the expected analytics type -/

/-- Values of `exptAnaType`. -/
inductive AnalyticsType where
  | mobility
  | commun
  | mobilityAndCommun
  deriving DecidableEq, Repr

def mobilityExceptions : List String :=
  ["UNEXPECTED_UE_LOCATION", "PING_PONG_ACROSS_CELLS", "UNEXPECTED_WAKEUP",
    "UNEXPECTED_RADIO_LINK_FAILURES"]

def communicationExceptions : List String :=
  ["UNEXPECTED_LONG_LIVE_FLOW", "UNEXPECTED_LARGE_RATE_FLOW", "SUSPICION_OF_DDOS_ATTACK",
    "WRONG_DESTINATION_ADDRESS", "TOO_FREQUENT_SERVICE_ACCESS"]

/-- The exception identifiers derived by the NWDAF. -/
@[req "REQ-29520-4.2.2.2.2-117" "REQ-29520-4.3.2.2.2-098"]
def deriveExceptionIds : AnalyticsType → List String
  | .mobility => mobilityExceptions
  | .commun => communicationExceptions
  | .mobilityAndCommun => mobilityExceptions ++ communicationExceptions

/-- No exception is both mobility and communication related. -/
theorem exceptions_disjoint : ∀ e ∈ mobilityExceptions, e ∉ communicationExceptions := by
  decide

/-- Whether a list of exception identifiers mixes the two kinds, which a
request must not do. -/
@[req "REQ-29520-4.2.2.2.2-118" "REQ-29520-4.3.2.2.2-099"]
def mixesKinds (ids : List String) : Bool :=
  ids.any mobilityExceptions.contains && ids.any communicationExceptions.contains

theorem mobility_not_mixed : mixesKinds (deriveExceptionIds .mobility) = false := by decide

theorem commun_not_mixed : mixesKinds (deriveExceptionIds .commun) = false := by decide

end FiveGLean.TS29520
