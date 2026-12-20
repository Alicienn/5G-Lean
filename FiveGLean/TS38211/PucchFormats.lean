/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.211 Table 6.3.2.1-1: PUCCH formats

Length range in OFDM symbols and payload class (at most 2 bits, or more than 2 bits).
Transcribed from the converted specification text.
-/

namespace FiveGLean.TS38211.PucchFormats

/-- A row: format number, minimum and maximum length in symbols, and whether the payload is
at most two bits. -/
structure Row where
  fmt : Nat
  minLen : Nat
  maxLen : Nat
  smallPayload : Bool
  deriving DecidableEq, Repr

/-- Table 6.3.2.1-1, formats 0 to 3. -/
@[req "REQ-38211-6.3.2.1-005" "REQ-38211-6.3.2.1-006" "REQ-38211-6.3.2.1-007" "REQ-38211-6.3.2.1-008"]
def formats03 : List Row := [⟨0, 1, 2, true⟩, ⟨1, 4, 14, true⟩, ⟨2, 1, 2, false⟩, ⟨3, 4, 14, false⟩]

/-- Table 6.3.2.1-1, format 4. -/
@[req "REQ-38211-6.3.2.1-009"]
def format4 : List Row := [⟨4, 4, 14, false⟩]

/-- Table 6.3.2.1-1. -/
def table : List Row := formats03 ++ format4

/-- Lookup of the length range of a format. -/
def lengthRange (f : Nat) : Option (Nat × Nat) :=
  (table.find? (·.fmt == f)).map fun r => (r.minLen, r.maxLen)

/-- Whether a length is allowed for a format. -/
def lengthOk (f len : Nat) : Bool :=
  match lengthRange f with
  | some (a, b) => decide (a ≤ len ∧ len ≤ b)
  | none => false

theorem table_length : table.length = 5 := by decide
theorem long_formats : (table.filter (·.minLen == 4)).map (·.fmt) = [1, 3, 4] := by decide
theorem format4_len14 : lengthOk 4 14 = true := by decide
theorem format0_len3 : lengthOk 0 3 = false := by decide

end FiveGLean.TS38211.PucchFormats
