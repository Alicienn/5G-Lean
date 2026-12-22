/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37355.Wire

/-!
# TS 37.355 clause 4.3.5: LPP message segmentation

A large message body is sent in several LPP messages of the same transaction. All but the last
say that more messages are on the way, and only the last may end the transaction.

`reassemble` says that the receiver rebuilds exactly the sent parts, and `interleaved` that this
stays true when segments of other transactions arrive in between.
-/

namespace FiveGLean.TS37355.Segmentation

open FiveGLean.Spec

/-- The values of the segmentation information element. -/
@[req "REQ-37355-4.3.5-002"]
inductive SegInfo where
  | noMoreMessages
  | moreMessagesOnTheWay
  deriving DecidableEq, Repr

/-- One message of a segmented body: a part of type `β` with its transaction and flags. -/
structure Segment (β : Type) where
  transaction : TransactionId
  info : SegInfo
  endTransaction : Bool
  part : β
  deriving Repr

variable {β : Type}

/-- The sender marks every part, all but the last with "more messages on the way", and ends the
transaction only on the last one. -/
@[req "REQ-37355-4.3.5-002" "REQ-37355-4.3.5-003" "REQ-37355-4.3.5-007"
  "REQ-37355-6.2-002"]
def segment (t : TransactionId) (ends : Bool) : List β → List (Segment β)
  | [] => []
  | [p] => [⟨t, .noMoreMessages, ends, p⟩]
  | p :: q :: l => ⟨t, .moreMessagesOnTheWay, false, p⟩ :: segment t ends (q :: l)

/-- Splits a body into parts of at most `size` octets, for a lower layer with a size limit. -/
@[req "REQ-37355-4.3.5-001"]
def chunks (size : Nat) (body : List UInt8) : List (List UInt8) :=
  if _h : size = 0 ∨ body.length ≤ size then [body]
  else body.take size :: chunks size (body.drop size)
termination_by body.length
decreasing_by
  simp only [List.length_drop]
  omega

theorem chunks_flatten (size : Nat) (body : List UInt8) : (chunks size body).flatten = body := by
  fun_induction chunks size body with
  | case1 body _ => simp
  | case2 body _ ih => simp [ih]

theorem chunks_length_le {size : Nat} (hs : 0 < size) (body : List UInt8) :
    ∀ c ∈ chunks size body, c.length ≤ size := by
  fun_induction chunks size body with
  | case1 body h =>
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    omega
  | case2 body h ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · simp [Nat.min_le_left]
    · exact ih c hc

/-! ## The receiver -/

/-- The parts stored per transaction of a session. -/
abbrev Store (β : Type) := TransactionId → List β

/-- Changes the parts stored for one transaction. -/
def Store.set (s : Store β) (t : TransactionId) (v : List β) : Store β :=
  fun u => if u = t then v else s u

theorem Store.set_same (s : Store β) (t : TransactionId) (v : List β) : s.set t v t = v := by
  simp [Store.set]

theorem Store.set_other (s : Store β) {t u : TransactionId} (v : List β) (h : u ≠ t) :
    s.set t v u = s u := by
  simp [Store.set, h]

/-- A segment with more to come is stored; the last one is processed together with the stored
segments of the same transaction, and the store is emptied. The result is the complete body, if
there is one. -/
@[req "REQ-37355-4.3.5-004" "REQ-37355-4.3.5-005" "REQ-37355-4.3.5-006"]
def accept (s : Store β) (m : Segment β) : Store β × Option (List β) :=
  match m.info with
  | .moreMessagesOnTheWay => (s.set m.transaction (s m.transaction ++ [m.part]), none)
  | .noMoreMessages => (s.set m.transaction [], some (s m.transaction ++ [m.part]))

/-- The receiver processing a stream of segments; returns the bodies completed, in order. -/
def feed (s : Store β) : List (Segment β) → Store β × List (TransactionId × List β)
  | [] => (s, [])
  | m :: l =>
    let r := accept s m
    let rest := feed r.1 l
    (rest.1, (r.2.map fun b => (m.transaction, b)).toList ++ rest.2)

/-- Feeding the segments of a body yields the body, once, and leaves nothing stored. -/
@[req "REQ-37355-4.3.5-006"]
theorem reassemble (t : TransactionId) (ends : Bool) :
    ∀ (parts : List β) (s : Store β), parts ≠ [] →
      (feed s (segment t ends parts)).2 = [(t, s t ++ parts)] ∧
        (feed s (segment t ends parts)).1 t = []
  | [], _, h => absurd rfl h
  | [p], s, _ => by simp [segment, feed, accept, Store.set_same]
  | p :: q :: l, s, _ => by
    have ih := reassemble t ends (q :: l) (s.set t (s t ++ [p])) (by simp)
    simp only [segment, feed, accept, Option.map_none, Option.toList_none, List.nil_append]
    refine ⟨?_, ih.2⟩
    rw [ih.1, Store.set_same, List.append_assoc]
    rfl

/-- Segments of other transactions do not change what is completed for a transaction. -/
theorem feed_project (t : TransactionId) :
    ∀ (l : List (Segment β)) (s s' : Store β), s t = s' t →
      (feed s l).2.filter (·.1 = t) = (feed s' (l.filter (·.transaction = t))).2 := by
  intro l
  induction l with
  | nil => simp [feed]
  | cons m l ih =>
    intro s s' h
    by_cases hm : m.transaction = t
    · have hacc : (accept s m).2 = (accept s' m).2 ∧ (accept s m).1 t = (accept s' m).1 t := by
        cases hi : m.info <;> simp [accept, hi, hm, h, Store.set_same]
      rw [List.filter_cons_of_pos (by simpa using hm)]
      simp only [feed, List.filter_append]
      rw [ih _ _ hacc.2, hacc.1]
      congr 1
      cases (accept s' m).2 <;> simp [hm]
    · have hkeep : (accept s m).1 t = s' t := by
        cases hi : m.info <;> simp [accept, hi, Store.set_other _ _ (Ne.symm hm), h]
      rw [List.filter_cons_of_neg (by simpa using hm)]
      simp only [feed, List.filter_append]
      rw [ih _ _ hkeep]
      cases (accept s m).2 <;> simp [hm]

/-- Whatever other transactions send in between, the segments of one transaction deliver its
body exactly once. -/
@[req "REQ-37355-4.3.5-005" "REQ-37355-4.3.5-006"]
theorem interleaved (t : TransactionId) (ends : Bool) (parts : List β) (hp : parts ≠ [])
    (stream : List (Segment β))
    (h : stream.filter (·.transaction = t) = segment t ends parts) :
    (feed (fun _ => []) stream).2.filter (·.1 = t) = [(t, parts)] := by
  rw [feed_project t stream _ (fun _ => []) rfl, h,
    (reassemble t ends parts (fun _ => []) hp).1]
  rfl

-- Two interleaved segmented bodies.
#guard
  let a : TransactionId := ⟨.locationServer, 1⟩
  let b : TransactionId := ⟨.targetDevice, 1⟩
  let l := [Segment.mk a .moreMessagesOnTheWay false 1, ⟨b, .moreMessagesOnTheWay, false, 2⟩,
    ⟨a, .noMoreMessages, true, 3⟩, ⟨b, .noMoreMessages, true, 4⟩]
  (feed (fun _ => []) l).2 == [(a, [1, 3]), (b, [2, 4])]

end FiveGLean.TS37355.Segmentation
