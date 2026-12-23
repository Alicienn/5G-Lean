/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23040.Concat
import FiveGLean.TS23040.Elements

/-!
# Where header elements and e-mail data go in a concatenated message

Clauses 9.2.3.24.2 to 9.2.3.24.11: some elements concern the whole message and are
repeated in the segments, and the RFC 5322 e-mail header of an e-mail message may run
over several segments, each announcing how much of it it holds.
-/

namespace FiveGLean.TS23040

/-! ## Repetition of whole-message elements -/

/-- How an element that concerns the whole message appears in the segments. -/
inductive Repetition where
  /-- In the first segment and in every subsequent one ("shall"). -/
  | everySegment
  /-- In the first segment, and in subsequent ones when the sender chooses to ("should"). -/
  | everySegmentRecommended
  /-- Whatever is not about the whole message stays in the segment it applies to. -/
  | ownSegment
  deriving DecidableEq, Repr

/-- The repetition of an element identifier: ports, SMSC control, wireless control message
protocol and e-mail header are repeated; the special SMS message indication and the UDH
source indicator should be. -/
@[req "REQ-23040-9.2.3.24.2-014" "REQ-23040-9.2.3.24.3-002" "REQ-23040-9.2.3.24.4-002"
  "REQ-23040-9.2.3.24.6-001"]
def repetition (iei : UInt8) : Repetition :=
  match iei.toNat with
  | 0x04 | 0x05 | 0x06 | 0x09 | 0x20 => .everySegment
  | 0x01 | 0x07 => .everySegmentRecommended
  | _ => .ownSegment

/-- Whether an element of the whole message goes into segment number `i` (from 0);
`repeatRecommended` is the sender's choice for the "should" elements. -/
@[req "REQ-23040-9.2.3.24.2-015" "REQ-23040-9.2.3.24.3-003" "REQ-23040-9.2.3.24.4-003"
  "REQ-23040-9.2.3.24.6-002"]
def inSegment (repeatRecommended : Bool) (iei : UInt8) (i : Nat) : Bool :=
  match repetition iei with
  | .everySegment => true
  | .everySegmentRecommended => i == 0 || repeatRecommended
  | .ownSegment => i == 0

/-- The whole-message elements of each of `n` segments. -/
def segmentElements (repeatRecommended : Bool) (elements : List IE) (n : Nat) :
    List (List IE) :=
  (List.range n).map fun i => elements.filter fun e => inSegment repeatRecommended e.iei i

/-- The first segment has all of them. -/
theorem inSegment_first (r : Bool) (iei : UInt8) : inSegment r iei 0 = true := by
  unfold inSegment
  cases repetition iei <;> rfl

/-- An element that shall be repeated is in every segment. -/
@[req "REQ-23040-9.2.3.24.9-003" "REQ-23040-9.2.3.24.9-004" "REQ-23040-9.2.3.24.11-010"]
theorem inSegment_everySegment (r : Bool) {iei : UInt8} (h : repetition iei = .everySegment)
    (i : Nat) : inSegment r iei i = true := by
  simp [inSegment, h]

/-- A sender that follows the "should" loses nothing when the first segment is not
delivered: each segment then holds every whole-message element. -/
@[req "REQ-23040-9.2.3.24.2-016" "REQ-23040-9.2.3.24.6-003"]
theorem segment_self_contained {elements : List IE}
    (h : ∀ e ∈ elements, repetition e.iei ≠ .ownSegment) {n : Nat} {s : List IE}
    (hs : s ∈ segmentElements true elements n) : s = elements := by
  simp only [segmentElements, List.mem_map] at hs
  obtain ⟨i, _, rfl⟩ := hs
  apply List.filter_eq_self.mpr
  intro e he
  have := h e he
  unfold inSegment
  cases hr : repetition e.iei <;> simp_all

/-! ## The e-mail data -/

/-- The e-mail header: its fields unfolded, so no field holds the line separator, and
separated by the line feed of the character set of the message rather than the CR LF of
RFC 5322. -/
@[req "REQ-23040-9.2.3.24.11-002" "REQ-23040-9.2.3.24.11-003" "REQ-23040-9.2.3.24.11-005"
  "REQ-23040-9.2.3.24.11-006"]
def emailHeader {α : Type} (lineFeed : α) (fields : List (List α)) : List α :=
  fields.flatMap (· ++ [lineFeed])

/-- The data of the message: the header at the very beginning and the body, in the same
character set, right after it. -/
@[req "REQ-23040-9.2.3.24.11-001" "REQ-23040-9.2.3.24.11-004" "REQ-23040-9.2.3.24.11-007"]
def emailData {α : Type} (lineFeed : α) (fields : List (List α)) (body : List α) : List α :=
  emailHeader lineFeed fields ++ body

/-- How many characters of each segment belong to the header, when the header is
`headerLength` characters long: the header starts in the first segment and continues in
the following ones. -/
@[req "REQ-23040-9.2.3.24.11-008" "REQ-23040-9.2.3.24.11-009"]
def headerFractions {α : Type} : Nat → List (List α) → List Nat
  | _, [] => []
  | left, s :: rest => min left s.length :: headerFractions (left - s.length) rest

/-- The fractions add up to the header, when the segments hold it. -/
theorem sum_headerFractions {α : Type} (segs : List (List α)) (n : Nat) :
    (headerFractions n segs).sum = min n segs.flatten.length := by
  induction segs generalizing n with
  | nil => simp [headerFractions]
  | cons s rest ih =>
    simp only [headerFractions, List.sum_cons, ih, List.flatten_cons, List.length_append]
    omega

/-- Cutting each segment at its announced fraction gives back the header, then the body. -/
theorem header_of_fractions {α : Type} (segs : List (List α)) (n : Nat) :
    (List.zipWith List.take (headerFractions n segs) segs).flatten = segs.flatten.take n := by
  induction segs generalizing n with
  | nil => simp [headerFractions]
  | cons s rest ih =>
    simp only [headerFractions, List.zipWith_cons_cons, List.flatten_cons, ih, List.take_append]
    congr 1
    by_cases h : n ≤ s.length
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), List.take_of_length_le (Nat.le_refl _),
        List.take_of_length_le (by omega)]

/-- The receiver finds the e-mail header of a segmented message from the fractions. -/
theorem header_of_segments {α : Type} (lineFeed : α) (fields : List (List α)) (body : List α)
    {segs : List (List α)} (h : segs.flatten = emailData lineFeed fields body) :
    (List.zipWith List.take
      (headerFractions (emailHeader lineFeed fields).length segs) segs).flatten =
      emailHeader lineFeed fields := by
  rw [header_of_fractions, h, emailData, List.take_left]

end FiveGLean.TS23040
