/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.SensitivityVariants

/-!
# TS 38.101-1 clauses 7.4A to 7.4M: maximum input level of the other UE types

Carrier aggregation, UL MIMO, sidelink, air to ground and the low power wake-up
receiver. Levels are in tenths of dBm.
-/

namespace FiveGLean.TS38101

/-! ## Carrier aggregation (clause 7.4A) -/

/-- Table 7.4A.1-1: power in the carrier of the largest transmission bandwidth
configuration, by CA bandwidth class (`classD` for class D) and modulation
(`highOrder` for 256QAM and 1024QAM). -/
def caMaxInputLargest (classD highOrder : Bool) : Int :=
  (if classD then -250 else -230) - (if highOrder then 20 else 0)

/-- The power of another carrier, in linear units: the same power spectral density
as the largest one, `P_c N_L SCS_L = P_L N_c SCS_c`. -/
def samePsd (pLargest bwLargest pOther bwOther : Nat) : Bool :=
  pOther * bwLargest == pLargest * bwOther

/-- A narrower carrier gets no more power than the largest one. -/
theorem samePsd_le (pL bL pO bO : Nat) (h : samePsd pL bL pO bO = true) (hb : bO ≤ bL)
    (h0 : 0 < bL) : pO ≤ pL := by
  unfold samePsd at h
  rw [beq_iff_eq] at h
  exact Nat.le_of_mul_le_mul_right (h ▸ Nat.mul_le_mul_left pL hb) h0

/-- Intra-band contiguous CA: every component carrier reaches 95 % at the levels
of Table 7.4A.1-1. -/
@[req "REQ-38101-1-7.4A.1-001"]
def contiguousCaMaxInputMet (classD highOrder : Bool) (largest : Int)
    (carriers : List (Nat × Nat)) : Bool :=
  !decide (largest ≤ caMaxInputLargest classD highOrder) || caThroughputMet carriers

/-- Intra-band non-contiguous CA: a sub-block of one carrier uses Table 7.4-1 and
one of two carriers Table 7.4A.1-1, all downlink carriers active. -/
@[req "REQ-38101-1-7.4A.2-001" "REQ-38101-1-7.4A.2-002"]
def nonContiguousCaMaxInputMet (subBlocks : List (Nat × Bool)) (carriers : List (Nat × Nat)) :
    Bool :=
  subBlocks.all (fun s => (s.1 == 1 || s.1 == 2) && s.2) && caThroughputMet carriers

/-- Inter-band CA: the requirement of clause 7.4 on each component carrier, all
downlinks active and one uplink carrier in each band able to transmit. Each
carrier is (uplink capable, uplink carriers on it, throughput, maximum). -/
@[req "REQ-38101-1-7.4A.3-001" "REQ-38101-1-7.4A.3-002" "REQ-38101-1-7.4A.3-003"]
def interBandCaMaxInputMet (carriers : List (Bool × Nat × Nat × Nat)) : Bool :=
  carriers.all fun c => (!c.1 || c.2.1 == 1) && throughputMet c.2.2.1 c.2.2.2

/-- With UL MIMO the requirement of clause 7.4 is verified with the UL MIMO
configurations of clauses 6.2D.1 and 6.2F.1D. -/
@[req "REQ-38101-1-7.4D-001"]
def ulMimoMaxInputConfig (ulMimoConfigured met : Bool) : Bool := ulMimoConfigured && met

/-! ## Sidelink (clause 7.4E) -/

/-- Table 7.4E.1-1: maximum input level of NR V2X. -/
def v2xMaxInput (highOrder : Bool) (bw : Nat) : Option Int :=
  if [5, 10, 20].contains bw then some (if highOrder then -270 else -250)
  else if bw = 30 then some (if highOrder then -250 else -230)
  else if bw = 40 then some (if highOrder then -240 else -220)
  else none

/-- A wider channel never lowers the maximum input level. -/
theorem v2xMaxInput_monotone (h : Bool) :
    ([5, 10, 20, 30, 40].filterMap (v2xMaxInput h)).Pairwise (· ≤ ·) := by
  cases h <;> decide

/-- Non-concurrent V2X reception reaches 95 % up to the maximum input level. -/
@[req "REQ-38101-1-7.4E.1-001" "REQ-38101-1-7.4E.1-002" "REQ-38101-1-7.4E.1F-001"]
def v2xMaxInputMet (highOrder : Bool) (bw : Nat) (power : Db) (throughput maximum : Nat) :
    Bool :=
  match v2xMaxInput highOrder bw with
  | some level => !decide (power ≤ level) || throughputMet throughput maximum
  | none => true

/-- Table 7.4E.1A-1: the largest carrier of sidelink CA bandwidth class B,
`-25 + 10 log10 (BW / 20)` (nearest 0.5 dB, `-27` for 256QAM), `bw ≥ 20`. -/
def slCaMaxInput (highOrder : Bool) (bw : Nat) : Int :=
  (if highOrder then -270 else -250) + 5 * nearestHalfSteps bw

/-- Each sidelink CC reaches 95 % at the maximum input level of class B. -/
@[req "REQ-38101-1-7.4E.1A-001" "REQ-38101-1-7.4E.1A-002" "REQ-38101-1-7.4E.1A-003"]
def slCaMaxInputMet (highOrder : Bool) (bw : Nat) (power : Db) (carriers : List (Nat × Nat)) :
    Bool :=
  !decide (power ≤ slCaMaxInput highOrder bw) || caThroughputMet carriers

/-- Concurrent sidelink (V2X or unlicensed) and licensed downlink: each part with
its own clause, all downlink carriers active. -/
@[req "REQ-38101-1-7.4E.2-001" "REQ-38101-1-7.4E.2F-001"]
def concurrentSlMaxInputMet (sidelink : Bool) (downlink : List (Nat × Nat)) : Bool :=
  sidelink && caThroughputMet downlink

/-! ## Air to ground (clause 7.4J) -/

/-- Tables 7.4J.1-1 and 7.4J.2A-1: the maximum input level of an ATG UE, at the
antenna connector or at the TAB connectors of an antenna array. -/
def atgMaxInput (antennaArray highOrder : Bool) : Int :=
  (if antennaArray then -300 else -420) - (if highOrder then 20 else 0)

/-- The array receiver accepts 12 dB more than the omni-directional one. -/
theorem atgMaxInput_array (h : Bool) : atgMaxInput true h = atgMaxInput false h + 120 := by
  cases h <;> decide

/-- ATG reception up to the maximum input level of its antenna type. -/
@[req "REQ-38101-1-7.4J.1-001" "REQ-38101-1-7.4J.1-002"]
def atgMaxInputMet (antennaArray highOrder : Bool) (power : Db) (throughput maximum : Nat) :
    Bool :=
  !decide (power ≤ atgMaxInput antennaArray highOrder) || throughputMet throughput maximum

/-- ATG intra-band contiguous CA with the levels of Table 7.4J.2A-1. -/
@[req "REQ-38101-1-7.4J.2A.1-001"]
def atgContiguousCaMaxInputMet (antennaArray highOrder : Bool) (largest : Db)
    (carriers : List (Nat × Nat)) : Bool :=
  !decide (largest ≤ atgMaxInput antennaArray highOrder) || caThroughputMet carriers

/-- ATG inter-band CA: clause 7.4A.1 per component carrier with all downlinks
active and one uplink carrier in each band able to transmit. -/
@[req "REQ-38101-1-7.4J.2A.1-002" "REQ-38101-1-7.4J.2A.1-003" "REQ-38101-1-7.4J.2A.1-004"]
def atgInterBandCaMaxInputMet (carriers : List (Bool × Nat × Nat × Nat)) : Bool :=
  interBandCaMaxInputMet carriers

/-! ## Low power wake-up receiver (clause 7.4M) -/

/-- Table 7.4M-1: both receiver types take `-25 dBm` of LP-WUS (case 1) or of the
whole carrier (case 2). -/
def lpWusMaxInput : Int := -250

/-- The MDR criterion of clause 7.1M is met up to the maximum input level. -/
@[req "REQ-38101-1-7.4M-001" "REQ-38101-1-7.4M-002"]
def lpWusMaxInputMet (power : Db) (mdrMet : Bool) : Bool :=
  !decide (power ≤ lpWusMaxInput) || mdrMet

end FiveGLean.TS38101
