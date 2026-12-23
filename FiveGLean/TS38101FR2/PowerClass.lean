/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.Coverage

/-!
# TS 38.101-2 clause 6.2.1: radiated output power of the power classes

For each power class the specification bounds the output of a UE from both
sides: a minimum peak EIRP, a minimum EIRP over the sphere (spherical
coverage), and a maximum TRP and EIRP. This module holds those limits and the
rules that derive the applicable limit from the bands the UE supports and its
RRC mode. The checks take measured values, so they can be run on test results.
-/

namespace FiveGLean.TS38101FR2

/-- Minimum peak EIRP (Tables 6.2.1.x-1); `none` when the power class is not
defined in the band. -/
def minPeakEirp : PowerClass → Band → Option Db
  | .pc1, .n257 => some 400
  | .pc1, .n258 => some 400
  | .pc1, .n260 => some 380
  | .pc1, .n261 => some 400
  | .pc1, .n262 => some 342
  | .pc1, .n263 => some 306
  | .pc2, .n257 => some 290
  | .pc2, .n258 => some 290
  | .pc2, .n259 => some 250
  | .pc2, .n261 => some 290
  | .pc2, .n262 => some 229
  | .pc2, .n263 => some 227
  | .pc3, .n257 => some 224
  | .pc3, .n258 => some 224
  | .pc3, .n259 => some 187
  | .pc3, .n260 => some 206
  | .pc3, .n261 => some 224
  | .pc3, .n262 => some 160
  | .pc3, .n263 => some 141
  | .pc4, .n257 => some 340
  | .pc4, .n258 => some 340
  | .pc4, .n260 => some 310
  | .pc4, .n261 => some 340
  | .pc4, .n262 => some 283
  | .pc5, .n257 => some 300
  | .pc5, .n258 => some 304
  | .pc5, .n259 => some 277
  | .pc6, .n257 => some 300
  | .pc6, .n258 => some 304
  | .pc6, .n261 => some 300
  | .pc7, .n257 => some 164
  | .pc7, .n258 => some 164
  | .pc7, .n261 => some 164
  | _, _ => none

/-- Percentile of the EIRP distribution on which spherical coverage is stated.
Power class 6 uses evaluation areas instead of a percentile. -/
def sphericalPercentile : PowerClass → Option Nat
  | .pc1 => some 85
  | .pc2 => some 60
  | .pc3 => some 50
  | .pc4 => some 20
  | .pc5 => some 85
  | .pc6 => none
  | .pc7 => some 50

/-- Minimum EIRP for spherical coverage (Tables 6.2.1.x-3). -/
def minSpherical : PowerClass → Band → Option Db
  | .pc1, .n257 => some 320
  | .pc1, .n258 => some 320
  | .pc1, .n260 => some 300
  | .pc1, .n261 => some 320
  | .pc1, .n262 => some 260
  | .pc1, .n263 => some 191
  | .pc2, .n257 => some 180
  | .pc2, .n258 => some 180
  | .pc2, .n259 => some 125
  | .pc2, .n261 => some 180
  | .pc2, .n262 => some 110
  | .pc2, .n263 => some 76
  | .pc3, .n257 => some 115
  | .pc3, .n258 => some 115
  | .pc3, .n259 => some 58
  | .pc3, .n260 => some 80
  | .pc3, .n261 => some 115
  | .pc3, .n262 => some 29
  | .pc3, .n263 => some 23
  | .pc4, .n257 => some 250
  | .pc4, .n258 => some 250
  | .pc4, .n260 => some 190
  | .pc4, .n261 => some 250
  | .pc4, .n262 => some 162
  | .pc5, .n257 => some 220
  | .pc5, .n258 => some 224
  | .pc5, .n259 => some 197
  | .pc6, .n257 => some 200
  | .pc6, .n258 => some 204
  | .pc6, .n261 => some 200
  | .pc7, .n257 => some 55
  | .pc7, .n258 => some 55
  | .pc7, .n261 => some 55
  | _, _ => none

/-- Maximum output power limits (Tables 6.2.1.x-2). `eirpPerMHz` is the extra
density limit of power class 3 in band n263 under `NS_204`. -/
structure MaxLimits where
  trp : Db
  eirp : Db
  eirpPerMHz : Option Db := none
  deriving DecidableEq, Repr

/-- The maximum limits of a power class in a band; `ns204` tells whether the
cell indicates `NS_204`. -/
def maxLimits (pc : PowerClass) (b : Band) (ns204 : Bool) : Option MaxLimits :=
  if (minPeakEirp pc b).isNone then none
  else some <| match pc, b with
    | .pc1, .n263 => ⟨250, 400, none⟩
    | .pc1, _ => ⟨350, 550, none⟩
    | .pc3, .n263 => if ns204 then ⟨250, 400, some 230⟩ else ⟨250, 430, none⟩
    | _, _ => ⟨230, 430, none⟩

/-- A measured output respects the maximum limits. `psd` is the EIRP in any
MHz. -/
def withinMaxLimits (l : MaxLimits) (trp eirp psd : Db) : Bool :=
  decide (trp ≤ l.trp) && decide (eirp ≤ l.eirp) &&
    (l.eirpPerMHz.map fun m => decide (psd ≤ m)).getD true

/-- Consistency of the three tables for one class and band: they are defined
together and `spherical ≤ peak ≤ maximum EIRP`, `maximum TRP ≤ maximum EIRP`. -/
def tablesConsistent (pc : PowerClass) (b : Band) (ns204 : Bool) : Bool :=
  match minPeakEirp pc b, minSpherical pc b, maxLimits pc b ns204 with
  | some p, some s, some m => decide (s ≤ p ∧ p ≤ m.eirp ∧ m.trp ≤ m.eirp)
  | none, none, none => true
  | _, _, _ => false

theorem tables_consistent (pc : PowerClass) (b : Band) (ns204 : Bool) :
    tablesConsistent pc b ns204 = true := by
  cases pc <;> cases b <;> cases ns204 <;> rfl

/-- The limits can be met together: wherever a class is defined, an output equal
to the minimum peak EIRP stays within the maximum limits. -/
theorem minPeak_within_max (pc : PowerClass) (b : Band) (ns204 : Bool) (p : Int)
    (hp : minPeakEirp pc b = some p) :
    ∃ m, maxLimits pc b ns204 = some m ∧ p ≤ m.eirp := by
  have h := tables_consistent pc b ns204
  unfold tablesConsistent at h
  rw [hp] at h
  split at h
  · next p' s m h1 h2 h3 =>
    cases h1
    rw [decide_eq_true_eq] at h
    exact ⟨m, h3, h.2.1⟩
  · next h1 _ _ => cases h1
  · cases h

/-! ## Measurement period -/

/-- RRC mode of the UE during a measurement. -/
inductive RrcMode
  | connected | initialAccess | inactive
  deriving DecidableEq, Repr, Inhabited

/-- Whether the segments measured, in microseconds, form a valid measurement
period: in `RRC_CONNECTED` one period of at least one subframe (1 ms), in
initial access and `RRC_INACTIVE` a cumulative period of at least 1 ms. -/
@[req "REQ-38101-2-6.2.1.1-001" "REQ-38101-2-6.2.1.2-001" "REQ-38101-2-6.2.1.3-001"
  "REQ-38101-2-6.2.1.4-001"]
def measurementPeriodOk (mode : RrcMode) (segmentsUs : List Nat) : Bool :=
  match mode with
  | .connected =>
    match segmentsUs with
    | [d] => decide (1000 ≤ d)
    | _ => false
  | .initialAccess | .inactive => decide (1000 ≤ segmentsUs.sum)

/-- The single-period rule of power classes 5, 6 and 7 is the same one. -/
@[req "REQ-38101-2-6.2.1.5-001" "REQ-38101-2-6.2.1.6-001" "REQ-38101-2-6.2.1.7-001"]
theorem connectedPeriod_iff (d : Nat) :
    measurementPeriodOk .connected [d] = true ↔ 1000 ≤ d := by
  simp [measurementPeriodOk]

/-- In initial access only the cumulated duration counts. -/
@[req "REQ-38101-2-6.2.1.1-002" "REQ-38101-2-6.2.1.3-002" "REQ-38101-2-6.2.1.5-002"
  "REQ-38101-2-6.2.1.6-002"]
theorem initialAccessPeriod_iff (mode : RrcMode) (h : mode ≠ .connected)
    (segmentsUs : List Nat) :
    measurementPeriodOk mode segmentsUs = true ↔ 1000 ≤ segmentsUs.sum := by
  cases mode with
  | connected => exact absurd rfl h
  | initialAccess => simp [measurementPeriodOk]
  | inactive => simp [measurementPeriodOk]

/-- A period valid in `RRC_CONNECTED` is valid in the other modes too. -/
@[req "REQ-38101-2-6.2.1.7-002"]
theorem measurementPeriodOk_of_connected (mode : RrcMode) (segmentsUs : List Nat)
    (h : measurementPeriodOk .connected segmentsUs = true) :
    measurementPeriodOk mode segmentsUs = true := by
  match segmentsUs, h with
  | [d], h =>
    have hd : 1000 ≤ d := (connectedPeriod_iff d).1 h
    cases mode <;> simp [measurementPeriodOk, hd]
  | [], h => simp [measurementPeriodOk] at h
  | _ :: _ :: _, h => simp [measurementPeriodOk] at h

/-! ## Multi-band relaxation -/

/-- Relaxations `(∆MB_P, ∆MB_S)` of peak and spherical requirements for a UE
that supports several FR2 bands (Tables 6.2.1.3-4, 6.2.1.5-4 and 6.2.1.6-4;
power class 7 uses the table of power class 3). `multi` says several bands are
supported; `only261260` and `only261257` say the supported set is exactly
{n261, n260} or {n261, n257}, the cases of the table notes. -/
def relaxationOf (pc : PowerClass) (b : Band) (multi only261260 only261257 : Bool) :
    Db × Db :=
  if !multi then (0, 0) else
  match pc with
  | .pc3 | .pc7 =>
    match b with
    | .n257 => if only261257 then (0, 0) else (7, 7)
    | .n258 => (6, 7)
    | .n259 => (5, 4)
    | .n260 => if only261260 then (0, 0) else (5, 4)
    | .n261 =>
      if only261257 then (0, 0) else if only261260 then (0, 7) else (5, 7)
    | .n262 => (7, 7)
    | .n263 => (10, 10)
  | .pc5 =>
    match b with
    | .n257 | .n258 => (7, 7)
    | .n259 => (5, 5)
    | _ => (0, 0)
  | .pc6 =>
    match b with
    | .n257 | .n258 | .n261 => (7, 7)
    | _ => (0, 0)
  | .pc1 | .pc2 | .pc4 => (0, 0)

/-- The supported bands are exactly those of `xs`. -/
def supportsExactly (supported xs : List Band) : Bool :=
  supported.all (xs.contains ·) && xs.all (supported.contains ·)

/-- The relaxation that applies in band `b` to a UE supporting `supported`. -/
@[req "REQ-38101-2-6.2.1.3-003" "REQ-38101-2-6.2.1.5-003" "REQ-38101-2-6.2.1.6-003"
  "REQ-38101-2-6.2.1.7-003"]
def relaxation (pc : PowerClass) (supported : List Band) (b : Band) : Db × Db :=
  relaxationOf pc b (supported.any (· != b)) (supportsExactly supported [.n261, .n260])
    (supportsExactly supported [.n261, .n257])

/-- A relaxation never tightens a requirement. -/
theorem relaxation_nonneg (pc : PowerClass) (supported : List Band) (b : Band) :
    0 ≤ (relaxation pc supported b).1 ∧ 0 ≤ (relaxation pc supported b).2 := by
  unfold relaxation
  generalize supported.any (· != b) = m
  generalize supportsExactly supported [.n261, .n260] = x
  generalize supportsExactly supported [.n261, .n257] = y
  cases pc <;> cases b <;> cases m <;> cases x <;> cases y <;> decide

/-- A UE that supports a single FR2 band gets no relaxation. -/
theorem relaxation_single (pc : PowerClass) (b : Band) :
    relaxation pc [b] b = (0, 0) := by
  simp [relaxation, relaxationOf]

/-! ## Applicable minimum limits -/

/-- The minimum peak EIRP that applies; it does not apply in initial access nor
in `RRC_INACTIVE`. -/
def requiredPeak (pc : PowerClass) (supported : List Band) (b : Band) (mode : RrcMode) :
    Option Db :=
  match mode with
  | .connected => (minPeakEirp pc b).map (· - (relaxation pc supported b).1)
  | .initialAccess | .inactive => none

/-- Whether the specification states spherical coverage for initial access and
`RRC_INACTIVE` for the class. -/
def hasIdleCoverage : PowerClass → Bool
  | .pc1 | .pc3 | .pc5 | .pc6 | .pc7 => true
  | .pc2 | .pc4 => false

/-- The minimum spherical coverage EIRP that applies: 2 dB lower in initial
access and `RRC_INACTIVE`. -/
def requiredSpherical (pc : PowerClass) (supported : List Band) (b : Band)
    (mode : RrcMode) : Option Db :=
  let relaxed := (minSpherical pc b).map (· - (relaxation pc supported b).2)
  match mode with
  | .connected => relaxed
  | .initialAccess | .inactive =>
    if hasIdleCoverage pc then relaxed.map (· - 20) else none

/-- A measured peak EIRP meets the requirement that applies, if any. -/
def peakCompliant (pc : PowerClass) (supported : List Band) (b : Band) (mode : RrcMode)
    (peak : Db) : Bool :=
  (requiredPeak pc supported b mode).all (decide <| · ≤ peak)

/-- An EIRP sample of the spherical coverage grid; angles are in tenths of a
degree. -/
structure GridSample where
  theta : Int
  phi : Int
  eirp : Db
  deriving DecidableEq, Repr

/-- The evaluation areas of power class 6 (Table 6.2.1.6-3a): θ from 60° to 90°
and φ within 37.5° of 0° (Area-1) or of 180° (Area-2). -/
def inEvalArea (g : GridSample) : Bool :=
  decide (600 ≤ g.theta ∧ g.theta ≤ 900) &&
    decide (g.phi % 3600 ≤ 375 ∨ 3225 ≤ g.phi % 3600 ∨
      (1425 ≤ g.phi % 3600 ∧ g.phi % 3600 ≤ 2175))

/-- Grid samples meet the spherical coverage requirement that applies, if any:
a percentile bound, or for power class 6 a bound on every sample of the
evaluation areas. -/
def sphericalCompliant (pc : PowerClass) (supported : List Band) (b : Band)
    (mode : RrcMode) (grid : List GridSample) : Bool :=
  match requiredSpherical pc supported b mode with
  | none => true
  | some r =>
    match sphericalPercentile pc with
    | some p => percentileAtLeast p r (grid.map (·.eirp))
    | none =>
      !(grid.filter inEvalArea).isEmpty &&
        (grid.filter inEvalArea).all fun g => decide (r ≤ g.eirp)

/-- No RRC mode asks for more spherical coverage than `RRC_CONNECTED` does. -/
theorem requiredSpherical_le_connected (pc : PowerClass) (supported : List Band)
    (b : Band) (mode : RrcMode) (r : Int)
    (hr : requiredSpherical pc supported b mode = some r) (r' : Int)
    (hc : requiredSpherical pc supported b .connected = some r') : r ≤ r' := by
  unfold requiredSpherical at hr hc
  generalize (minSpherical pc b).map (· - (relaxation pc supported b).2) = x at hr hc
  cases x with
  | none => cases mode <;> simp at hc
  | some v =>
    have hv : v = r' := Option.some.inj hc
    cases mode with
    | connected =>
      have : v = r := Option.some.inj hr
      omega
    | initialAccess | inactive =>
      cases hidle : hasIdleCoverage pc <;> simp [hidle] at hr
      change v - 20 = r at hr
      omega

/-- Spherical coverage is never stricter than the peak requirement. -/
theorem requiredSpherical_le_requiredPeak (pc : PowerClass) (supported : List Band)
    (b : Band) (s p : Int) (hs : requiredSpherical pc supported b .connected = some s)
    (hp : requiredPeak pc supported b .connected = some p) : s ≤ p := by
  unfold requiredSpherical requiredPeak relaxation at *
  revert hs hp
  generalize supported.any (· != b) = m
  generalize supportsExactly supported [.n261, .n260] = x
  generalize supportsExactly supported [.n261, .n257] = y
  cases pc <;> cases b <;> cases m <;> cases x <;> cases y <;>
    simp [minSpherical, minPeakEirp, relaxationOf] <;> intros <;> omega

end FiveGLean.TS38101FR2
