/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Wire

/-!
# TS 24.526: nested length-delimited structures

The ANDSP coding (clause 5.3) nests length-delimited fields, counted lists and lists that
run to the end of their frame. These combinators carry their round-trip proofs.

Status: formalized.
-/

namespace FiveGLean.TS24526

open FiveGLean.Core FiveGLean.Core.Bytes

/-- A value in a frame whose length is on `k` octets, filling the frame. -/
def framed {α : Type} (k : Nat) (c : Codec α) : Codec α where
  encode x := (lp k).encode (c.encode x)
  decode := do
    let bs ← (lp k).decode
    match c.decode bs with
    | .ok (x, []) => pure x
    | .ok _ => Decoder.fail (.invalid "octets left in a frame")
    | .error e => Decoder.fail e
  wf x := c.wf x ∧ (c.encode x).length < 256 ^ k

theorem framed_roundTrip {α : Type} {k : Nat} {c : Codec α} (h : c.RoundTrip) :
    (framed k c).RoundTrip := by
  intro x rest ⟨w, l⟩
  simp only [framed]
  rw [Decoder.bind_ok (lp_roundTrip k (c.encode x) rest l)]
  have := h x [] w
  rw [List.append_nil] at this
  simp only [this]
  rfl

/-- Decodes `n` values in a row. -/
def times {α : Type} (d : Decoder α) : Nat → Decoder (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← d
    let r ← times d n
    pure (x :: r)

theorem times_encode {α : Type} {c : Codec α} (h : c.RoundTrip) (rest : Bytes) :
    ∀ l : List α, (∀ x ∈ l, c.wf x) →
      times c.decode l.length (l.flatMap c.encode ++ rest) = .ok (l, rest) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro w
    simp only [List.length_cons, times, List.flatMap_cons, List.append_assoc]
    rw [Decoder.bind_ok (h x _ (w x (by simp))),
      Decoder.bind_ok (ih fun y hy => w y (by simp [hy]))]
    rfl

/-- A count octet, then that many values. -/
def counted {α : Type} (c : Codec α) : Codec (List α) where
  encode l := UInt8.ofNat l.length :: l.flatMap c.encode
  decode := do
    let n ← Decoder.byte
    times c.decode n.toNat
  wf l := l.length < 256 ∧ ∀ x ∈ l, c.wf x

theorem counted_roundTrip {α : Type} {c : Codec α} (h : c.RoundTrip) : (counted c).RoundTrip := by
  intro l rest ⟨n, w⟩
  simp only [counted, List.cons_append]
  rw [Decoder.bind_ok (Decoder.byte_cons _ _), UInt8.toNat_ofNat_of_lt' n]
  exact times_encode h rest l w

/-- A value that ends its frame: its decoder consumes all the octets it is given. -/
def Codec.EndsFrame {α : Type} (c : Codec α) : Prop :=
  ∀ x, c.wf x → c.decode (c.encode x) = .ok (x, [])

theorem endsFrame_of_roundTrip {α : Type} {c : Codec α} (h : c.RoundTrip) : Codec.EndsFrame c := by
  intro x w
  simpa using h x [] w

/-- Values one after the other up to the end of the frame. -/
def many {α : Type} (c : Codec α) : Codec (List α) where
  encode l := l.flatMap c.encode
  decode := fun bs =>
    match parseList (fun _ => true) c.decode bs with
    | .ok (l, _) => .ok (l, [])
    | .error e => .error e
  wf l := ∀ x ∈ l, c.wf x ∧ c.encode x ≠ []

theorem many_endsFrame {α : Type} {c : Codec α} (h : c.RoundTrip) : Codec.EndsFrame (many c) := by
  intro l w
  have := parseList_encode (known := fun _ => true) (d := c.decode) (enc := c.encode) l none
    (fun x hx => ⟨by
        obtain ⟨t, r, e⟩ := List.exists_cons_of_ne_nil (w x hx).2
        exact ⟨t, r, e, rfl⟩,
      fun rest => h x rest (w x hx).1⟩) trivial
  simp only [Unknown.encode, List.append_nil] at this
  simp only [many]
  change (match parseList (fun _ => true) c.decode (encodeItems c.encode l) with
    | .ok (l, _) => Except.ok (l, [])
    | .error e => .error e) = _
  rw [this]

/-- A frame around a value that ends it. -/
theorem framed_roundTrip' {α : Type} {k : Nat} {c : Codec α} (h : Codec.EndsFrame c) :
    (framed k c).RoundTrip := by
  intro x rest ⟨w, l⟩
  simp only [framed]
  rw [Decoder.bind_ok (lp_roundTrip k (c.encode x) rest l)]
  simp only [h x w]
  rfl

theorem framed_ne_nil {α : Type} (k : Nat) (c : Codec α) (x : α) (hk : 0 < k) :
    (framed k c).encode x ≠ [] := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [framed, lp, beEncode]

/-- A codec followed by one that ends the frame. -/
theorem seq_endsFrame {α β : Type} {c₁ : Codec α} {c₂ : Codec β} (h₁ : c₁.RoundTrip)
    (h₂ : Codec.EndsFrame c₂) : Codec.EndsFrame (c₁.seq c₂) := by
  intro ⟨a, b⟩ ⟨wa, wb⟩
  simp only [Codec.seq]
  rw [Decoder.bind_ok (h₁ a _ wa), Decoder.bind_ok (h₂ b wb)]
  rfl

end FiveGLean.TS24526
