/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 6.1.1.1: codebook based PUSCH with two SRS resource sets

Which SRI and TPMI fields are used for each codepoint of the SRS resource set indicator, and the
restrictions on the two sets.
-/

namespace FiveGLean.TS38214.PuschCodebook

/-- The SRS resource set indicator codepoints. -/
inductive Codepoint where
  | c00 | c01 | c10 | c11
  deriving DecidableEq, Repr

/-- Which of the first and second SRI and TPMI fields are used: with `00` or `01` only the
first ones (the second are reserved), with `10` both; `11` is reserved. -/
@[req "REQ-38214-6.1.1.1-033"]
def fieldsUsed : Codepoint → Option (List Nat)
  | .c00 | .c01 => some [1]
  | .c10 => some [1, 2]
  | .c11 => none

/-- The rank is within `maxRank` (or `maxRankDCI-0-2`). -/
def rankValid (maxRank rank : Nat) : Bool := decide (1 ≤ rank ∧ rank ≤ maxRank)

/-- Codebook and non-codebook transmission need an SRS resource, and two sets have as many
resources each. -/
@[req "REQ-38214-6.1.1.1-017" "REQ-38214-6.1.1.1-019" "REQ-38214-6.1.1.2-013"
  "REQ-38214-6.1.1.2-027"]
def setsValid (first : Nat) (second : Option Nat) : Bool :=
  decide (1 ≤ first) && second.all (· == first)

/-- The codebook of a TPMI has as many ports as the SRS resource indicated by its SRI, and two
indicated SRIs have the same number of ports. -/
@[req "REQ-38214-6.1.1.1-034" "REQ-38214-6.1.1.1-036"]
def codebookPorts (srsPorts : List Nat) : Option Nat :=
  match srsPorts with
  | [p] => some p
  | [p, q] => if p = q then some p else none
  | _ => none

theorem codebookPorts_mem (l : List Nat) (p : Nat) (h : codebookPorts l = some p) :
    ∀ q ∈ l, q = p := by
  unfold codebookPorts at h
  split at h
  · cases h
    simp
  · split at h
    · rename_i e
      cases h
      simp [e]
    · cases h
  · cases h

/-- Two indicated precoders are mapped to different antenna ports. -/
@[req "REQ-38214-6.1.1.1-025" "REQ-38214-6.1.1.1-035" "REQ-38214-6.1.1.2-016"]
def distinctAntennaPorts (first second : List Nat) : Bool := first.all (!second.contains ·)

/-- An SRI in slot `n` refers to the latest transmission of that SRS resource before the PDCCH
that carries it. -/
@[req "REQ-38214-6.1.1.1-028" "REQ-38214-6.1.1.1-038" "REQ-38214-6.1.1.2-026"]
def referredTransmission (pdcchStart : Nat) (transmissions : List Nat) : Option Nat :=
  (transmissions.filter fun t => decide (t < pdcchStart)).max?

/-- With two PDCCH candidates from two search space sets, the one that starts earlier counts for
the most recent SRS transmission. -/
@[req "REQ-38214-6.1.1.2-028"]
def pdcchStartForSri (candidateStarts : List Nat) : Nat := candidateStarts.min?.getD 0

theorem referredTransmission_before (p t : Nat) (l : List Nat)
    (h : referredTransmission p l = some t) : t < p := by
  have := (List.max?_eq_some_iff.mp h).1
  exact of_decide_eq_true (List.mem_filter.mp this).2

/-- One SRI indicates one SRS resource of its set. -/
@[req "REQ-38214-6.1.1.1-057"]
def indicatedResource (set : List Nat) (sri : Nat) : Option Nat := set[sri]?

/-! ### Tests -/

example : setsValid 2 (some 2) = true := by decide
example : setsValid 2 (some 1) = false := by decide
example : codebookPorts [4, 4] = some 4 := by decide
example : referredTransmission 10 [2, 8, 12] = some 8 := by decide

end FiveGLean.TS38214.PuschCodebook
