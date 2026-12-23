/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SidelinkSync
import FiveGLean.TS38213.SidelinkCodebook

/-!
# TS 38.213 clauses 16.1, 16.5 and 16.5.2.1: S-SS/PSBCH reception, slot period tables and
HARQ-ACK reporting on the uplink
-/

namespace FiveGLean.TS38213.SlRules

/-! ### S-SS/PSBCH blocks -/

/-- S-PSS, S-SSS and PSBCH are received in consecutive symbols that form an S-SS/PSBCH
block. -/
@[req "REQ-38213-16.1-001" "REQ-38213-16.1-002" "REQ-38213-16.1-003"]
def consecutive (symbols : List Nat) : Bool :=
  match symbols with
  | [] => true
  | s :: rest => rest == (List.range rest.length).map (· + s + 1)

theorem consecutive_three : consecutive [4, 5, 6] = true := by decide

/-- The frequency of the block: `sl-AbsoluteFrequencySSB` on the anchor RB set or without shared
spectrum, the value of the non-anchor list on other RB sets. -/
@[req "REQ-38213-16.1-004" "REQ-38213-16.1-005" "REQ-38213-16.1-006"]
def frequency (anchor : Bool) (absolute nonAnchor : Nat) : Nat :=
  Sidelink.fStart anchor absolute nonAnchor

/-- With shared spectrum the UE first tries the anchor RB set, and only a channel access failure
there lets it use non-anchor RB sets alone. -/
@[req "REQ-38213-16.1-014" "REQ-38213-16.1-015" "REQ-38213-16.1-029" "REQ-38213-16.1-030"]
def rbSetsUsed (anchorAccess : Bool) (nonAnchor : List Nat) (anchor : Nat) : List Nat :=
  if anchorAccess then anchor :: nonAnchor else nonAnchor

/-- The CP extension before the first symbol follows `sl-CPE-StartingPositionS-SSB`, and intra
cell guard band PRBs are not used. -/
@[req "REQ-38213-16.1-016" "REQ-38213-16.1-017"]
def usablePrbs (prbs guard : List Nat) : List Nat := prbs.filter fun p => !guard.contains p

/-- S-PSS, S-SSS and PSBCH have the same power, the numerology of the SL BWP, a bandwidth inside
it and subcarrier 0 aligned with subcarrier 0 of an RB. -/
structure Ssb where
  pss : Int
  sss : Int
  psbch : Int
  mu : Nat
  bwpMu : Nat
  firstSubcarrier : Nat

@[req "REQ-38213-16.1-018" "REQ-38213-16.1-019" "REQ-38213-16.1-020"]
def Ssb.assumed (b : Ssb) : Bool :=
  b.pss == b.sss && b.sss == b.psbch && b.mu == b.bwpMu && b.firstSubcarrier % 12 == 0

/-- For paired spectrum, or without TDD configurations on a PC5-only spectrum, every slot can
carry the block. -/
@[req "REQ-38213-16.1-038"]
def everySlot (paired pc5OnlyUnconfigured : Bool) : Bool := paired || pc5OnlyUnconfigured

/-! ### Slot configuration period tables -/

/-- Table 16.1-1: periods of `pattern1` in microseconds for `a1..a4`. -/
@[req "REQ-38213-16.1-057" "REQ-38213-16.1-058" "REQ-38213-16.1-059" "REQ-38213-16.1-060"]
def onePattern : List Nat := [500, 625, 1000, 1250, 2000, 2500, 4000, 5000, 10000]

@[req "REQ-38213-16.1-061" "REQ-38213-16.1-062"]
def onePatternAt (index : Nat) : Option Nat := onePattern[index]?

theorem onePatternAt_reserved (i : Nat) (h : 9 ≤ i) : onePatternAt i = none := by
  simp [onePatternAt, onePattern, h]

/-- Table 16.1-2: `(P, P₂)` in microseconds. -/
@[req "REQ-38213-16.1-063" "REQ-38213-16.1-064" "REQ-38213-16.1-065" "REQ-38213-16.1-066"]
def twoPatterns : List (Nat × Nat) :=
  [(500, 500), (625, 625), (1000, 1000), (500, 2000), (1250, 1250), (2000, 500), (1000, 3000),
    (2000, 2000), (3000, 1000), (1000, 4000), (2000, 3000), (2500, 2500), (3000, 2000),
    (4000, 1000), (5000, 5000), (10000, 10000)]

theorem twoPatterns_length : twoPatterns.length = 16 := rfl

/-- Both periods of a row divide 20 ms together, as clause 11.1 requires of `P + P₂`. -/
@[req "REQ-38213-16.1-067" "REQ-38213-16.1-068"]
theorem twoPatterns_divide :
    twoPatterns.all (fun p => 20000 % (p.1 + p.2) == 0) = true := by decide

/-- The granularity `w` of the slot indication for the sidelink SCS `mu` and row `index`: a
larger one for long periods and high SCS. -/
@[req "REQ-38213-16.1-069" "REQ-38213-16.1-070" "REQ-38213-16.1-071" "REQ-38213-16.1-072"]
def granularity (index mu : Nat) : Nat :=
  if index < 6 then 1
  else if index < 14 then (if mu = 3 then 2 else 1)
  else if index = 14 then (if mu = 2 then 2 else if mu = 3 then 4 else 1)
  else 2 ^ mu

@[req "REQ-38213-16.1-073"]
theorem granularity_rows :
    [0, 1, 2, 3].map (granularity 5) = [1, 1, 1, 1] ∧
      [0, 1, 2, 3].map (granularity 6) = [1, 1, 1, 2] ∧
      [0, 1, 2, 3].map (granularity 14) = [1, 1, 2, 4] ∧
      [0, 1, 2, 3].map (granularity 15) = [1, 2, 4, 8] := by decide

/-! ### Uplink reporting (clause 16.5) -/

/-- HARQ-ACK derived from PSFCH receptions can be reported on configured PUCCH or PUSCH
resources, on the primary cell of the PUCCH group of the cell of DCI format 3_0 monitoring. -/
@[req "REQ-38213-16.5-001" "REQ-38213-16.5-002"]
def reportCell (primaryOfGroup : Nat → Nat) (monitoringCell : Nat) : Nat :=
  primaryOfGroup monitoringCell

/-- With `HARQ feedback disabled` the UE generates ACK. -/
@[req "REQ-38213-16.5-022"]
def disabledValue : Bool := true

/-- PUCCH resource of a configured grant: Type 1 from `sl-N1PUCCH-AN`, Type 2 from the
activation. -/
@[req "REQ-38213-16.5-056" "REQ-38213-16.5-057"]
def cgResource {α : Type} (type1 : Bool) (n1PucchAn activation : Option α) : Option α :=
  if type1 then n1PucchAn else activation

/-- The PUCCH resource set is chosen from the number of HARQ-ACK bits and the resource from the
indicator of the last DCI format 3_0; the formats are those of clause 9.2.3. -/
@[req "REQ-38213-16.5-059" "REQ-38213-16.5-060" "REQ-38213-16.5-061" "REQ-38213-16.5-062"]
def resourceFromIndicator (set : List Nat) (indicator : Nat) : Option Nat := set[indicator]?

/-- HARQ-ACK of more than one configured grant is not multiplexed in one PUCCH. -/
@[req "REQ-38213-16.5-063"]
def oneGrantPerPucch (grants : List Nat) : Bool := grants.eraseDups.length ≤ 1

/-- The DCI format 3_0 CRC is scrambled with SL-RNTI or SL-CS-RNTI. -/
@[req "REQ-38213-16.5-065"]
def dci30Rnti : List String := ["SL-RNTI", "SL-CS-RNTI"]

/-! ### Monitoring occasions of the semi-static and dynamic codebooks (clause 16.5.2.1) -/

/-- The set of monitoring occasions depends on the PSFCH-to-HARQ timing values, the time gap and
time resource assignment fields, the resource pool bitmap, the PSFCH period and the minimum
time gap. -/
structure OccasionInputs where
  timingValues : List Nat
  timeGap : Nat
  timeResource : Nat
  poolBitmap : List Bool
  psfchPeriod : Nat
  minGap : Nat

@[req "REQ-38213-16.5.2.1-001" "REQ-38213-16.5.2.1-002" "REQ-38213-16.5.2.1-003"
  "REQ-38213-16.5.2.1-004"]
def feedbackSlot (i : OccasionInputs) (n k : Nat) : Nat :=
  if i.timingValues.contains k then n + k else n

/-- Occasions are indexed in ascending order of start time, then ascending cell index; `M` is
their number. -/
@[req "REQ-38213-16.5.2.1-005" "REQ-38213-16.5.2.1-006" "REQ-38213-16.5.2.1-007"
  "REQ-38213-16.5.2.1-008"]
def occasionIndex (starts : List Nat) : List Nat := starts.mergeSort (· ≤ ·)

@[req "REQ-38213-16.5.2.1-009" "REQ-38213-16.5.2.1-018"]
def nOccasions (starts : List Nat) : Nat := (occasionIndex starts).length

theorem nOccasions_eq (s : List Nat) : nOccasions s = s.length := by
  simp [nOccasions, occasionIndex, List.length_mergeSort]

/-- A UE does not receive two DCI formats 3_0 for retransmission of configured grants of both
RNTIs for the same occasion. -/
@[req "REQ-38213-16.5.2.1-010"]
def retransmissionsOk (bySl byCs : Bool) : Bool := !(bySl && byCs)

/-- An occasion before an active UL BWP change ends the loop, else an occasion with a PSFCH
reception occasion is processed. -/
@[req "REQ-38213-16.5.2.1-020" "REQ-38213-16.5.2.1-023"]
def processed (beforeBwpChange hasPsfch : Bool) : Bool := !beforeBwpChange && hasPsfch

/-- `N_m^received` counts the DCI formats 3_0 of the occasion that schedule PSSCH with PSFCH,
except the configured grant activations. -/
@[req "REQ-38213-16.5.2.1-047"]
def received (dcis : List (Bool × Bool)) : Nat := (dcis.filter fun d => d.1 && !d.2).length

/-- Table 16.5.2.1-1: the 2 bit counter SAI is `((Y − 1) mod 4) + 1`. -/
@[req "REQ-38213-16.5.2.1-049" "REQ-38213-16.5.2.1-050" "REQ-38213-16.5.2.1-051"
  "REQ-38213-16.5.2.1-053"]
def counterSai (y : Nat) : Nat := Sidelink.saiValue y

theorem counterSai_range (y : Nat) : 1 ≤ counterSai y ∧ counterSai y ≤ 4 := by
  simp [counterSai, Sidelink.saiValue]
  omega

end FiveGLean.TS38213.SlRules
