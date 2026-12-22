/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38473.Base

/-!
# Warning message transmission (TS 38.473 clause 8.5)

The warning messages that a gNB-DU broadcasts in its cells: Write-Replace Warning (which
message is added, which replaced) and PWS Cancel, with the list of areas where a broadcast
was stopped.
-/

namespace FiveGLean.TS38473.Warning

/-- The Notification Information: Message Identifier and Serial Number. -/
structure NotificationId where
  messageId : Nat
  serial : Nat
  deriving DecidableEq, Repr, Inhabited

/-- One warning broadcast in one cell. -/
structure Broadcast where
  cell : Nat
  id : NotificationId
  sib : Nat
  indefinite : Bool := false
  deriving DecidableEq, Repr, Inhabited

abbrev State := List Broadcast

/-- A WRITE-REPLACE WARNING REQUEST. The segments are the SIB message and the additional
SIB message list. -/
structure Request where
  notification : Option NotificationId
  sib : Nat
  sibMessage : List UInt8 := []
  additional : List (List UInt8) := []
  repetitionPeriod : Nat := 0
  numberRequested : Nat := 0
  cells : List Nat := []
  deriving Repr, Inhabited

/-- SIB type 8 with "0" broadcasts requested and a non zero period is broadcast
indefinitely. -/
@[req "REQ-38473-8.5.1.2-007"]
def indefinite (r : Request) : Bool :=
  r.sib == 8 && r.numberRequested == 0 && r.repetitionPeriod != 0

/-- The segments of the message: the SIB message first, then the additional ones in
segmentation sequence order. -/
@[req "REQ-38473-8.5.1.2-008"]
def segments (r : Request) : List (List UInt8) := r.sibMessage :: r.additional

/-- Broadcast one warning in one cell: a duplicate changes nothing, a message of SIB type 8
runs concurrently with the others, another one replaces the broadcast of the same SIB
type. -/
def writeCell (s : State) (id : NotificationId) (sib cell : Nat) (forever : Bool) : State :=
  if s.any (fun b => b.cell == cell && b.id == id) then s
  else
    let kept := if sib == 8 then s
      else s.filter (fun b => !(b.cell == cell && b.sib == sib))
    kept ++ [{ cell, id, sib, indefinite := forever }]

/-- A request without Notification Information is a logical error; otherwise the warning is
broadcast in each of the requested cells. -/
@[req "REQ-38473-8.5.1.4-001"]
def writeReplace (s : State) (r : Request) : Option State :=
  r.notification.map fun id =>
    r.cells.foldl (fun s c => writeCell s id r.sib c (indefinite r)) s

theorem writeReplace_no_notification (s : State) (r : Request) (h : r.notification = none) :
    writeReplace s r = none := by
  simp [writeReplace, h]

/-- A duplicate of an ongoing broadcast does not trigger a new one. -/
@[req "REQ-38473-8.5.1.2-004"]
theorem writeCell_duplicate (s : State) (id : NotificationId) (sib cell : Nat) (f : Bool)
    (h : ∃ b ∈ s, b.cell = cell ∧ b.id = id) : writeCell s id sib cell f = s := by
  obtain ⟨b, hb, hc, hi⟩ := h
  have : s.any (fun b => b.cell == cell && b.id == id) = true :=
    List.any_eq_true.mpr ⟨b, hb, by simp [hc, hi]⟩
  simp [writeCell, this]

/-- A new message of SIB type 8 is broadcast concurrently: none is replaced. -/
@[req "REQ-38473-8.5.1.2-005"]
theorem writeCell_sib8_keeps (s : State) (id : NotificationId) (cell : Nat) (f : Bool) :
    ∀ b ∈ s, b ∈ writeCell s id 8 cell f := by
  intro b hb
  unfold writeCell
  split
  · exact hb
  · exact List.mem_append.mpr (Or.inl hb)

/-- A new message of another SIB type replaces the ongoing one of the same type in the
cell. -/
@[req "REQ-38473-8.5.1.2-006"]
theorem writeCell_replaces (s : State) (id : NotificationId) (sib cell : Nat) (f : Bool)
    (hs : sib ≠ 8) (hn : ∀ b ∈ s, ¬ (b.cell = cell ∧ b.id = id)) :
    ∀ b ∈ writeCell s id sib cell f, b.cell = cell → b.sib = sib → b.id = id := by
  intro b hb hc hsib
  have ha : s.any (fun b => b.cell == cell && b.id == id) = false := by
    rw [List.any_eq_false]
    intro x hx
    simpa using hn x hx
  have h8 : (sib == 8) = false := by simpa using hs
  simp only [writeCell, ha, h8, Bool.false_eq_true, ite_false] at hb
  rcases List.mem_append.mp hb with h | h
  · have := (List.mem_filter.mp h).2
    simp [hc, hsib] at this
  · simp only [List.mem_singleton] at h
    rw [h]

/-! ## PWS Cancel -/

/-- A PWS CANCEL REQUEST. -/
structure CancelReq where
  cancelAll : Bool := false
  notification : Option NotificationId := none
  /-- The Cell Broadcast To Be Cancelled List, when included. -/
  areas : Option (List Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- Whether this request stops a broadcast. -/
def stops (r : CancelReq) (b : Broadcast) : Bool :=
  (r.areas.map (·.contains b.cell)).getD true &&
    (r.cancelAll || r.notification == some b.id)

/-- Without the indicator of "cancel all" and without Notification Information the request is
a logical error. -/
@[req "REQ-38473-8.5.2.3-001"]
def cancelLogicalError (r : CancelReq) : Bool := !r.cancelAll && r.notification.isNone

/-- The PWS CANCEL RESPONSE: the areas where a broadcast was stopped, with the number of
broadcasts set to 0; the list is absent when there is none. -/
structure CancelResp where
  cancelled : Option (List (Nat × Nat)) := none
  deriving DecidableEq, Repr, Inhabited

/-- The gNB-DU stops and discards the designated warnings and acknowledges. -/
@[req "REQ-38473-8.5.2.2-001" "REQ-38473-8.5.2.2-002" "REQ-38473-8.5.2.2-004"
  "REQ-38473-8.5.2.2-005"]
def cancel (s : State) (r : CancelReq) : State × CancelResp :=
  (s.filter (fun b => !stops r b),
   let stopped := ((s.filter (stops r)).map (·.cell)).eraseDups.map (·, 0)
   { cancelled := if stopped.isEmpty then none else some stopped })

/-- A "cancel all" without an area list leaves no broadcast. -/
theorem cancel_all_empty (s : State) : (cancel s { cancelAll := true }).1 = [] := by
  simp [cancel, stops]

/-- Cancelling a warning in all cells leaves no broadcast with its identifiers. -/
theorem cancel_notification (s : State) (id : NotificationId) :
    ∀ b ∈ (cancel s { notification := some id }).1, b.id ≠ id := by
  intro b hb he
  have := (List.mem_filter.mp hb).2
  simp [stops, he] at this

/-- Every cell listed as cancelled had a broadcast that the request stopped, and the listed
number of broadcasts is 0. -/
@[req "REQ-38473-8.5.2.2-003"]
theorem cancel_reports (s : State) (r : CancelReq) (l : List (Nat × Nat))
    (h : (cancel s r).2.cancelled = some l) :
    ∀ x ∈ l, x.2 = 0 ∧ ∃ b ∈ s, b.cell = x.1 ∧ stops r b = true := by
  intro x hx
  simp only [cancel] at h
  split at h
  · cases h
  · cases h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have hc' : c ∈ (s.filter (stops r)).map (·.cell) := List.mem_eraseDups.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc'
    exact ⟨rfl, b, (List.mem_filter.mp hb).1, rfl, (List.mem_filter.mp hb).2⟩

/-- The gNB-CU takes an area of its request that is not in the response as one without any
ongoing broadcast to stop. -/
@[req "REQ-38473-8.5.2.2-006" "REQ-38473-8.5.2.2-007"]
def noOngoing (resp : CancelResp) (area : Nat) : Bool :=
  match resp.cancelled with
  | none => true
  | some l => !l.any (·.1 == area)

end FiveGLean.TS38473.Warning
