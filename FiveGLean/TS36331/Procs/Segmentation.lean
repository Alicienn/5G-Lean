/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.6.22 and 5.6.25: RRC message segmentation

The sender cuts an encoded message into numbered segments, the receiver stores
them until all have arrived and assembles the message. The end to end theorem
says that the receiver recovers exactly the message that was sent.
-/

namespace FiveGLean.TS36331.Procs.Segmentation

/-- A segment: its number, its part of the message and the last segment mark
(`rrc-MessageSegmentType`). -/
structure Segment where
  number : Nat
  data : List UInt8
  last : Bool
  deriving Repr, DecidableEq

/-- The segments of `message` from number `n`, each of at most `size + 1`
octets. -/
def cut (size n : Nat) (message : List UInt8) : List Segment :=
  if h : message.length ≤ size + 1 then [⟨n, message, true⟩]
  else ⟨n, message.take (size + 1), false⟩ :: cut size (n + 1) (message.drop (size + 1))
termination_by message.length
decreasing_by simp only [List.length_drop]; omega

/-- The UE cuts the encoded RRC PDU on the maximum PDCP SDU size (here
`size + 1` octets), with as few segments as possible, numbered from 0. -/
@[req "REQ-36331-5.6.22.3-001" "REQ-36331-5.6.22.3-002" "REQ-36331-5.6.22.3-003"]
def segment (size : Nat) (message : List UInt8) : List Segment := cut size 0 message

/-- The segments carry the whole message, in order. -/
theorem cut_data (size n : Nat) (m : List UInt8) :
    (cut size n m).flatMap (·.data) = m := by
  induction n, m using cut.induct size with
  | case1 n m h => rw [cut, dite_eq_left h]; simp
  | case2 n m h ih => rw [cut, dite_eq_right h]; simp [ih, List.take_append_drop]

/-- Every segment fits in the PDCP SDU size. -/
theorem cut_fits (size n : Nat) (m : List UInt8) :
    ∀ s ∈ cut size n m, s.data.length ≤ size + 1 := by
  induction n, m using cut.induct size with
  | case1 n m h =>
    rw [cut, dite_eq_left h]
    intro s hs
    rw [List.mem_singleton] at hs
    subst hs
    exact h
  | case2 n m h ih =>
    rw [cut, dite_eq_right h]
    intro s hs
    rcases List.mem_cons.mp hs with hs | hs
    · subst hs
      simp only [List.length_take]
      omega
    · exact ih s hs

/-- The segment numbers are consecutive from the first one. -/
theorem cut_numbers (size n : Nat) (m : List UInt8) :
    (cut size n m).map (·.number) = List.range' n (cut size n m).length := by
  induction n, m using cut.induct size with
  | case1 n m h => rw [cut, dite_eq_left h]; rfl
  | case2 n m h ih =>
    rw [cut, dite_eq_right h]
    simp [ih, List.range'_succ]

/-- The last segment, and only it, is marked `lastSegment`. -/
@[req "REQ-36331-5.6.22.3-004" "REQ-36331-5.6.22.3-005"]
theorem cut_last_marks (size n : Nat) (m : List UInt8) :
    ∃ front final, cut size n m = front ++ [final] ∧ final.last = true ∧
      ∀ s ∈ front, s.last = false := by
  induction n, m using cut.induct size with
  | case1 n m h =>
    refine ⟨[], ⟨n, m, true⟩, ?_, rfl, ?_⟩
    · rw [cut, dite_eq_left h]; rfl
    · simp
  | case2 n m h ih =>
    obtain ⟨front, final, he, hl, hf⟩ := ih
    refine ⟨⟨n, m.take (size + 1), false⟩ :: front, final, ?_, hl, ?_⟩
    · rw [cut, dite_eq_right h, he]; rfl
    · intro s hs
      rcases List.mem_cons.mp hs with hs | hs
      · subst hs; rfl
      · exact hf s hs

/-! ## Initiation and submission -/

/-- The segmented transfer replaces the direct one when segmentation is enabled
and the encoded message exceeds the PDCP SDU size. -/
@[req "REQ-36331-5.6.22.2-001" "REQ-36331-5.6.22.2-002"]
def usesSegments (enabled : Bool) (encodedOctets pdcpSduLimit : Nat) : Bool :=
  enabled && pdcpSduLimit < encodedOctets

/-- All segments are submitted together, in ascending segment number. -/
@[req "REQ-36331-5.6.22.3-006"]
def submit (enabled : Bool) (size : Nat) (message : List UInt8) : List Segment :=
  if usesSegments enabled message.length (size + 1) then segment size message else []

theorem segment_numbers_ascend (size : Nat) (m : List UInt8) :
    (segment size m).map (·.number) = List.range' 0 (segment size m).length :=
  cut_numbers size 0 m

/-! ## Reception (DL) -/

/-- The result of receiving a segment: what is stored, and the assembled
message when complete. -/
structure Reception where
  stored : List Segment
  assembled : Option (List UInt8)
  deriving Repr, DecidableEq

/-- On a `DLDedicatedMessageSegment` the UE stores the segment; with the last
one, and all numbers before it, it assembles the message and discards all
segments. -/
@[req "REQ-36331-5.6.25.3-001" "REQ-36331-5.6.25.3-002" "REQ-36331-5.6.25.3-003"
  "REQ-36331-5.6.25.3-004"]
def receive (stored : List Segment) (s : Segment) : Reception :=
  let all := stored ++ [s]
  if s.last && all.length == s.number + 1 then ⟨[], some (all.flatMap (·.data))⟩
  else ⟨all, none⟩

/-- Receive the segments in order, returning the last result. -/
def receiveAll : List Segment → List Segment → Reception
  | stored, [] => ⟨stored, none⟩
  | stored, s :: rest =>
    match (receive stored s).assembled with
    | some m => ⟨[], some m⟩
    | none => receiveAll (receive stored s).stored rest

theorem receiveAll_cut (size n : Nat) (m : List UInt8) (stored : List Segment)
    (h : stored.length = n) :
    receiveAll stored (cut size n m) =
      ⟨[], some (stored.flatMap (·.data) ++ m)⟩ := by
  induction n, m using cut.induct size generalizing stored with
  | case1 n m hm =>
    rw [cut, dite_eq_left hm]
    have : (stored ++ [(⟨n, m, true⟩ : Segment)]).length = n + 1 := by simp [h]
    simp [receiveAll, receive, this]
  | case2 n m hm ih =>
    rw [cut, dite_eq_right hm]
    simp only [receiveAll, receive, Bool.false_and, Bool.false_eq_true, ite_false]
    rw [ih _ (by simp [h])]
    simp [List.take_append_drop]

/-- End to end: a receiver that gets the segments in order recovers the message
and keeps nothing. -/
theorem assembled_is_sent (size : Nat) (m : List UInt8) :
    receiveAll [] (segment size m) = ⟨[], some m⟩ := by
  unfold segment
  rw [receiveAll_cut size 0 m [] rfl]
  simp

end FiveGLean.TS36331.Procs.Segmentation
