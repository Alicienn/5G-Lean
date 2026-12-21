/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.211 Table 6.3.3.2-1: PRACH subcarrier spacing combinations

Supported combinations of the random access subcarrier spacing `Δf_RA` and the uplink
subcarrier spacing `Δf`, the corresponding allocation `N_RB^RA` in resource blocks for PUSCH
and the offset `k̄`. Rows are transcribed from the converted specification text (not from
memory). `Δf_RA` is stored in units of 0.01 kHz so that 1.25 kHz is exact.
-/

namespace FiveGLean.TS38211.PrachTable1

/-- One row of Table 6.3.3.2-1: sequence length `L_RA`, `Δf_RA` in 0.01 kHz, `Δf` in kHz,
allocation in resource blocks and the offset `k̄`. -/
structure Row where
  lRa : Nat
  dfRa : Nat
  df : Nat
  nRb : Nat
  kBar : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Rows 1 to 4 of Table 6.3.3.2-1. -/
@[req "REQ-38211-6.3.3.2-035" "REQ-38211-6.3.3.2-036" "REQ-38211-6.3.3.2-037" "REQ-38211-6.3.3.2-038"]
def chunk0 : List Row := [
  ⟨839, 125, 15, 6, 7⟩,
  ⟨839, 125, 30, 3, 1⟩,
  ⟨839, 125, 60, 2, 133⟩,
  ⟨839, 500, 15, 24, 12⟩]

/-- Rows 5 to 8 of Table 6.3.3.2-1. -/
@[req "REQ-38211-6.3.3.2-039" "REQ-38211-6.3.3.2-040" "REQ-38211-6.3.3.2-041" "REQ-38211-6.3.3.2-042"]
def chunk1 : List Row := [
  ⟨839, 500, 30, 12, 10⟩,
  ⟨839, 500, 60, 6, 7⟩,
  ⟨139, 1500, 15, 12, 2⟩,
  ⟨139, 1500, 30, 6, 2⟩]

/-- Rows 9 to 12 of Table 6.3.3.2-1. -/
@[req "REQ-38211-6.3.3.2-043" "REQ-38211-6.3.3.2-044" "REQ-38211-6.3.3.2-045" "REQ-38211-6.3.3.2-046"]
def chunk2 : List Row := [
  ⟨139, 1500, 60, 3, 2⟩,
  ⟨139, 3000, 15, 24, 2⟩,
  ⟨139, 3000, 30, 12, 2⟩,
  ⟨139, 3000, 60, 6, 2⟩]

/-- Rows 13 to 16 of Table 6.3.3.2-1. -/
@[req "REQ-38211-6.3.3.2-047" "REQ-38211-6.3.3.2-048" "REQ-38211-6.3.3.2-049" "REQ-38211-6.3.3.2-050"]
def chunk3 : List Row := [
  ⟨139, 6000, 60, 12, 2⟩,
  ⟨139, 6000, 120, 6, 2⟩,
  ⟨139, 12000, 60, 24, 2⟩,
  ⟨139, 12000, 120, 12, 2⟩]

/-- Rows 17 to 20 of Table 6.3.3.2-1. -/
@[req "REQ-38211-6.3.3.2-051" "REQ-38211-6.3.3.2-052" "REQ-38211-6.3.3.2-053" "REQ-38211-6.3.3.2-054"]
def chunk4 : List Row := [
  ⟨139, 12000, 480, 3, 1⟩,
  ⟨139, 12000, 960, 2, 23⟩,
  ⟨139, 48000, 120, 48, 2⟩,
  ⟨139, 48000, 480, 12, 2⟩]

/-- Rows 21 to 24 of Table 6.3.3.2-1. -/
@[req "REQ-38211-6.3.3.2-055" "REQ-38211-6.3.3.2-056" "REQ-38211-6.3.3.2-057" "REQ-38211-6.3.3.2-058"]
def chunk5 : List Row := [
  ⟨139, 48000, 960, 6, 2⟩,
  ⟨139, 96000, 120, 96, 2⟩,
  ⟨139, 96000, 480, 24, 2⟩,
  ⟨139, 96000, 960, 12, 2⟩]

/-- Rows 25 to 28 of Table 6.3.3.2-1. -/
@[req "REQ-38211-6.3.3.2-059" "REQ-38211-6.3.3.2-060" "REQ-38211-6.3.3.2-061" "REQ-38211-6.3.3.2-062"]
def chunk6 : List Row := [
  ⟨571, 3000, 15, 96, 2⟩,
  ⟨571, 3000, 30, 48, 2⟩,
  ⟨571, 3000, 60, 24, 2⟩,
  ⟨571, 12000, 120, 48, 2⟩]

/-- Rows 29 to 32 of Table 6.3.3.2-1. -/
@[req "REQ-38211-6.3.3.2-063" "REQ-38211-6.3.3.2-064" "REQ-38211-6.3.3.2-065" "REQ-38211-6.3.3.2-066"]
def chunk7 : List Row := [
  ⟨571, 12000, 480, 12, 1⟩,
  ⟨571, 12000, 960, 7, 47⟩,
  ⟨571, 48000, 120, 192, 2⟩,
  ⟨571, 48000, 480, 48, 2⟩]

/-- Rows 33 to 36 of Table 6.3.3.2-1. -/
@[req "REQ-38211-6.3.3.2-067" "REQ-38211-6.3.3.2-068" "REQ-38211-6.3.3.2-069" "REQ-38211-6.3.3.2-070"]
def chunk8 : List Row := [
  ⟨571, 48000, 960, 24, 2⟩,
  ⟨1151, 1500, 15, 96, 1⟩,
  ⟨1151, 1500, 30, 48, 1⟩,
  ⟨1151, 1500, 60, 24, 1⟩]

/-- Rows 37 to 39 of Table 6.3.3.2-1. -/
@[req "REQ-38211-6.3.3.2-071" "REQ-38211-6.3.3.2-072" "REQ-38211-6.3.3.2-073"]
def chunk9 : List Row := [
  ⟨1151, 12000, 120, 97, 6⟩,
  ⟨1151, 12000, 480, 25, 23⟩,
  ⟨1151, 12000, 960, 13, 45⟩]

/-- Table 6.3.3.2-1. -/
def table : List Row :=
  chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9

theorem table_length : table.length = 39 := by decide

/-- The allocation always covers the preamble bandwidth `L_RA · Δf_RA`. -/
theorem allocation_covers : table.all (fun r => decide (r.lRa * r.dfRa ≤ r.nRb * 12 * r.df * 100)) = true := by
  decide

/-- Lookup of `k̄`. -/
def kBar (l dfRa df : Nat) : Option Nat :=
  (table.find? fun r => r.lRa == l && r.dfRa == dfRa && r.df == df).map (·.kBar)

theorem kBar_long : kBar 839 125 15 = some 7 := by decide

theorem kBar_short : kBar 139 1500 15 = some 2 := by decide

theorem kBar_absent : kBar 139 1500 960 = none := by decide

end FiveGLean.TS38211.PrachTable1
