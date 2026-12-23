/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 10.1: search space set parameters

DCI format indications, the monitoring pattern of a group of slots, frequency domain monitoring
locations, carrier indicator values and linked search space sets.
-/

namespace FiveGLean.TS38213.SsParams

/-- DCI formats. -/
inductive Dci
  | f00 | f01 | f02 | f03 | f10 | f11 | f12 | f13 | f20 | f21 | f22 | f23 | f24 | f26 | f28
  | f29 | f30 | f31 | f40 | f41 | f42
  deriving Repr, DecidableEq

/-- The RRC indications of the DCI formats of a search space set. -/
inductive Indication
  | fallback | f20 | f21 | f22 | f23 | f24 | f26 | f29 | f40 | f41 | f42 | f41And42
  | ncr
  | formats01 | formats10
  deriving Repr, DecidableEq

/-- The CSS indications and the DCI formats they make the UE monitor. -/
@[req "REQ-38213-10.1-144" "REQ-38213-10.1-145" "REQ-38213-10.1-146" "REQ-38213-10.1-147"]
def cssFormatsA : Indication → List Dci
  | .fallback => [.f00, .f10]
  | .f20 => [.f20]
  | .f21 => [.f21]
  | .f22 => [.f22]
  | _ => []

@[req "REQ-38213-10.1-148" "REQ-38213-10.1-149" "REQ-38213-10.1-150" "REQ-38213-10.1-151"]
def cssFormatsB : Indication → List Dci
  | .f23 => [.f23]
  | .f24 => [.f24]
  | .f26 => [.f26]
  | .f29 => [.f29]
  | _ => []

@[req "REQ-38213-10.1-152" "REQ-38213-10.1-153" "REQ-38213-10.1-160"]
def cssFormatsC : Indication → List Dci
  | .f40 => [.f40]
  | .f41 => [.f41]
  | .f42 => [.f42]
  | .f41And42 => [.f41, .f42]
  | .ncr => [.f28]
  | _ => []

def formatsOf (i : Indication) : List Dci :=
  cssFormatsA i ++ cssFormatsB i ++ cssFormatsC i ++
    match i with
    | .formats01 => [.f01, .f11]
    | .formats10 => [.f00, .f10]
    | _ => []

/-- The formats of a USS set: `dci-Formats` (fallback or non-fallback), `dci-FormatsExt`,
`dci-FormatsMC` and `dci-FormatsSL`. -/
@[req "REQ-38213-10.1-156"]
def ussDciFormats (nonFallback : Bool) : List Dci :=
  if nonFallback then [.f01, .f11] else [.f00, .f10]

@[req "REQ-38213-10.1-157"]
def ussDciFormatsExt (both : Bool) : List Dci :=
  if both then [.f01, .f11, .f02, .f12] else [.f02, .f12]

@[req "REQ-38213-10.1-158"]
def ussDciFormatsMc (up down : Bool) : List Dci :=
  (if up then [.f03] else []) ++ (if down then [.f13] else [])

@[req "REQ-38213-10.1-159"]
def ussDciFormatsSl (fallback nonFallback sl30 sl31 : Bool) : List Dci :=
  (if fallback then [.f00, .f10] else []) ++ (if nonFallback then [.f01, .f11] else []) ++
    (if sl30 then [.f30] else []) ++ (if sl31 then [.f31] else [])

/-! ### Monitoring pattern of a group of slots -/

/-- Kind of search space set for the pattern restriction. -/
inductive PatternKind
  | dedicatedType1OrType3OrUss
  | type1Sib1
  | type0Or0AOr2
  deriving Repr, DecidableEq

/-- The pattern is one bit per slot of the group: whether it has monitoring occasions. -/
def slots (pattern : List Bool) : List Nat :=
  (List.range pattern.length).filter fun i => pattern[i]?.getD false

/-- Whether the slots are consecutive. -/
def consecutive (l : List Nat) : Bool :=
  match l with
  | [] => true
  | a :: _ => l == List.range' a l.length

/-- The restriction of the pattern for each kind; `ys` is the `Y_s` of a combination indicated
by the UE. -/
@[req "REQ-38213-10.1-138" "REQ-38213-10.1-139" "REQ-38213-10.1-140" "REQ-38213-10.1-136"]
def patternOk (k : PatternKind) (ys : Nat) (pattern : List Bool) : Bool :=
  match k with
  | .dedicatedType1OrType3OrUss => consecutive (slots pattern) && (slots pattern).length ≤ ys
  | .type1Sib1 => (slots pattern).length ≤ 1
  | .type0Or0AOr2 => (slots pattern).length ≤ pattern.length

theorem patternOk_type0 (ys : Nat) (p : List Bool) : patternOk .type0Or0AOr2 ys p = true := by
  have h : (slots p).length ≤ p.length := by
    unfold slots
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  simp [patternOk, h]

/-- The group of slots has the size of the bitmap. -/
@[req "REQ-38213-10.1-137"]
def groupSize (pattern : List Bool) : Nat := pattern.length

/-- A duration `T_s` shorter than the periodicity `k_s`. -/
@[req "REQ-38213-10.1-135"]
def durationOk (t k : Nat) : Bool := decide (t < k)

/-- With slot groups of `l` slots, the first slot of the period starts `T_s / L_s` groups that
carry occasions according to the bitmap. -/
@[req "REQ-38213-10.1-170" "REQ-38213-10.1-171"]
def monitoredInGroups (k o t l : Nat) (pattern : List Bool) (slot : Nat) : Bool :=
  let phase := (slot + k - o % k) % k
  decide (phase < t / l * l) && pattern[phase % l]?.getD false

theorem monitoredInGroups_outside (k o t l : Nat) (p : List Bool) (s : Nat)
    (h : t / l * l ≤ (s + k - o % k) % k) : monitoredInGroups k o t l p s = false := by
  simp [monitoredInGroups, Nat.not_lt.2 h]

/-! ### Occasions within a slot -/

/-- With monitoring symbols of a span of up to three symbols that reaches beyond the third one,
the PDCCH SCS is 15 kHz. -/
@[req "REQ-38213-10.1-164"]
def lateSpanOk (lastSymbol scsKhz : Nat) : Bool := lastSymbol < 3 || scsKhz == 15

/-- A PDCCH candidate maps to symbols of one slot. -/
@[req "REQ-38213-10.1-165"]
def coresetFitsInSlot (first duration : Nat) : Bool := first + duration ≤ 14

/-- Two occasions in a CORESET are either at the same symbol or at least its duration apart. -/
@[req "REQ-38213-10.1-166"]
def occasionsSeparated (duration : Nat) (starts : List Nat) : Bool :=
  starts.all fun a => starts.all fun b => a == b || duration ≤ max a b - min a b

/-! ### Frequency domain monitoring locations -/

/-- The most significant bit `k` of `freqMonitorLocations` is the RB set `k - 1`. -/
@[req "REQ-38213-10.1-161"]
def monitoringRbSets (bitmap : List Bool) : List Nat :=
  (List.range bitmap.length).filter fun k => bitmap[k]?.getD false

/-- The first PRB of the location in RB set `k`: its first common RB plus `rb-Offset`. -/
@[req "REQ-38213-10.1-162"]
def locationStart (rbSetStart : Nat) (rbOffset : Option Nat) : Nat :=
  rbSetStart + rbOffset.getD 0

/-- The allocation of each location is that of the first `N` bits of
`frequencyDomainResources`. -/
@[req "REQ-38213-10.1-163"]
def locationPattern (n : Nat) (frequencyDomainResources : List Bool) : List Bool :=
  frequencyDomainResources.take n

/-! ### Carrier indicator field value -/

/-- `n_CI`: the `cif-InSchedulingCell` value (0 when the cell schedules itself), else the
`nCI-Value` of a set of cells, else 0, and always 0 in a CSS. -/
@[req "REQ-38213-10.1-173" "REQ-38213-10.1-174" "REQ-38213-10.1-190" "REQ-38213-10.1-191"]
def nCi (css selfScheduled : Bool) (cif setValue : Option Nat) : Nat :=
  if css then 0
  else match cif, setValue with
    | some c, _ => if selfScheduled then 0 else c
    | none, some v => v
    | none, none => 0

@[req "REQ-38213-10.1-189" "REQ-38213-10.1-192"]
theorem nCi_css (s : Bool) (c v : Option Nat) : nCi true s c v = 0 := rfl

/-- `M_max`: that of `n_CI = 0` for a CSS, the largest configured one for a USS. -/
@[req "REQ-38213-10.1-194" "REQ-38213-10.1-195"]
def mMax (css : Bool) (m0 : Nat) (perCi : List Nat) : Nat :=
  if css then m0 else perCi.foldl max 0

/-! ### Linked search space sets -/

/-- The parameters that two linked search space sets share. -/
structure Linked where
  period : Nat
  offset : Nat
  duration : Nat
  candidates : List Nat
  occasionsPerSlot : Nat
  deriving Repr, DecidableEq

/-- Linked sets have equal periodicity, offset, duration, candidates and number of occasions. -/
@[req "REQ-38213-10.1-198"]
def linkedOk (a b : Linked) : Bool := a == b

theorem linkedOk_symm (a b : Linked) : linkedOk a b = linkedOk b a := by
  unfold linkedOk
  exact BEq.comm

/-- Candidate `m` of one linked set is paired with candidate `m` of the other. -/
@[req "REQ-38213-10.1-197" "REQ-38213-10.1-154"]
def linkedCandidate (m : Nat) : Nat × Nat := (m, m)

end FiveGLean.TS38213.SsParams
