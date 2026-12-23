/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.2.2.19: assembling CMAS warning messages (SIB12)

A warning message, identified by its message identifier and serial number, may
come in segments. The UE collects them and forwards the message once all of
them were received. Several messages may be assembled at the same time.

Not modelled: the discarding after three
hours and the ETWS primary notification of SIB10 (SIB11 is in `WarningEtws.lean`).
-/

namespace FiveGLean.TS36331.Warning

/-- One received segment. `count` is the number of segments of the message,
known from the last one. -/
structure Segment where
  msgId : Nat
  serial : Nat
  index : Nat
  last : Bool
  data : List Nat
  /-- `dataCodingScheme`, carried by the first segment. -/
  dcs : Option Nat := none
  /-- `warningAreaCoordinatesSegment`, if any. -/
  area : List Nat := []
  deriving Repr, DecidableEq

/-- Whether two segments belong to the same message. -/
def sameMsg (a b : Segment) : Bool := a.msgId == b.msgId && a.serial == b.serial

/-- The stored segment of a message with a given index. -/
def find (store : List Segment) (s : Segment) (i : Nat) : Option Segment :=
  store.find? fun x => sameMsg x s && x.index == i

/-- What is handed to upper layers. -/
structure Delivered where
  msgId : Nat
  serial : Nat
  dcs : Option Nat
  data : List Nat
  /-- The geographical area coordinates, empty when there are none. -/
  area : List Nat
  deriving Repr, DecidableEq

/-- The message of a single complete segment. -/
def deliver (s : Segment) : Delivered := ⟨s.msgId, s.serial, s.dcs, s.data, s.area⟩

/-- The assembled message, when the last segment and all before it are
stored. -/
@[req "REQ-36331-5.2.2.19-006" "REQ-36331-5.2.2.19-007"]
def assemble (store : List Segment) (s : Segment) : Option Delivered :=
  match store.find? fun x => sameMsg x s && x.last with
  | none => none
  | some l =>
    let parts := (List.range (l.index + 1)).map (find store s)
    if parts.all Option.isSome then
      let got := parts.filterMap id
      some ⟨s.msgId, s.serial, got.findSome? (·.dcs), got.flatMap (·.data),
        got.flatMap (·.area)⟩
    else none

/-- Reception of a segment: a complete message is forwarded at once; otherwise
the segment is stored (a new message is started for a new identity) and the
message is forwarded, and its storage deleted, when complete. -/
@[req "REQ-36331-5.2.2.19-002" "REQ-36331-5.2.2.19-004" "REQ-36331-5.2.2.19-008"
  "REQ-36331-5.2.2.19-009"]
def receive (store : List Segment) (s : Segment) : List Segment × Option Delivered :=
  if s.index == 0 && s.last then (store, some (deliver s))
  else
    let store' := store ++ [s]
    match assemble store' s with
    | some m => (store'.filter fun x => !sameMsg x s, some m)
    | none => (store', none)

/-- After a message was forwarded from segments, nothing of it stays stored. -/
theorem forwarded_cleared (store : List Segment) (s : Segment) (m : Delivered)
    (h : (receive store s).2 = some m) (hs : (s.index == 0 && s.last) = false) :
    ∀ x ∈ (receive store s).1, sameMsg x s = false := by
  unfold receive at h ⊢
  simp only [hs, Bool.false_eq_true, ite_false] at h ⊢
  cases heq : assemble (store ++ [s]) s with
  | none => simp [heq] at h
  | some a =>
    intro x hx
    simpa using (List.mem_filter.mp hx).2

-- Two segments received in reverse order are assembled in order.
example : (receive (receive [] ⟨1, 7, 1, true, [3, 4], none, [9]⟩).1
    ⟨1, 7, 0, false, [1, 2], some 15, [8]⟩).2 =
    some ⟨1, 7, some 15, [1, 2, 3, 4], [8, 9]⟩ := by decide

end FiveGLean.TS36331.Warning
