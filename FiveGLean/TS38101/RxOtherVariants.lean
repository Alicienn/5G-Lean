/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.BlockingVariants

/-!
# TS 38.101-1 clauses 7.7A to 7.10A: spurious response, intermodulation and power
imbalance of the other UE types

Wanted levels are tenths of dB above the reference sensitivity, powers tenths of
dBm, frequencies kHz.
-/

namespace FiveGLean.TS38101

/-! ## Spurious response (clauses 7.7A to 7.7F) -/

/-- Non-contiguous CA: sub-blocks of one or two carriers meet clauses 7.7 or
7.7A.1; 95 % on each carrier. -/
@[req "REQ-38101-1-7.7A.2-001" "REQ-38101-1-7.7A.2-002"]
def nonContiguousCaSpuriousMet (subBlocks : List (Nat × Bool)) (carriers : List (Nat × Nat)) :
    Bool :=
  nonContiguousCaIbbMet subBlocks carriers

/-- Inter-band CA: clause 7.7 per carrier with all downlinks active. -/
@[req "REQ-38101-1-7.7A.3-001" "REQ-38101-1-7.7A.3-002"]
def interBandCaSpuriousMet (perCarrier : List Bool) : Bool := perCarrier.all id

/-- With UL MIMO the requirement of clause 7.7 (7.8) is verified with the UL MIMO
configurations. -/
@[req "REQ-38101-1-7.7D-001" "REQ-38101-1-7.8D-001"]
def ulMimoRxConfig (ulMimoConfigured met : Bool) : Bool := ulMimoConfigured && met

/-- Tables 7.7E.1-1: V2X wanted level above `PREFSENS_V2X`, that of out-of-band
blocking, with a -44 dBm CW interferer at spurious response frequencies. -/
@[req "REQ-38101-1-7.7E.1-001"]
def v2xSpuriousResponseMet (bw : Nat) (refsens wanted interferer : Db)
    (throughput maximum : Nat) : Bool :=
  match v2xOobWanted bw with
  | some w =>
      !(decide (refsens + w ≤ wanted) && decide (interferer ≤ spuriousResponseInterferer)) ||
        throughputMet throughput maximum
  | none => true

/-- The requirement holds for every subcarrier spacing of the bandwidth. -/
@[req "REQ-38101-1-7.7E.1-002" "REQ-38101-1-7.8E.2.1-002"]
def v2xRxEveryScs (scsList : List Nat) (met : Nat → Bool) : Bool := metForEveryScs scsList met

/-- Sidelink CA: contiguous per carrier (REFSENS + 9 dB in class B), and
non-contiguous per sub-block. -/
@[req "REQ-38101-1-7.7E.1A-001" "REQ-38101-1-7.7E.1A-002" "REQ-38101-1-7.7E.1A-003"]
def slCaRxSpuriousMet (subBlocks : List Bool) (carriers : List (Nat × Nat)) : Bool :=
  subBlocks.all id && caThroughputMet carriers

/-- Concurrent sidelink (V2X or SL-U) and licensed downlink. -/
@[req "REQ-38101-1-7.7E.2-001" "REQ-38101-1-7.7E.2F-001"]
def concurrentSlSpuriousMet (sidelink : Bool) (downlink : List Bool) : Bool :=
  sidelink && downlink.all id

/-- Table 7.7F.1-1: shared spectrum wanted level REFSENS + 9 dB, CW interferer at
-44 dBm; also for SL-U and intra-band shared spectrum CA. -/
@[req "REQ-38101-1-7.7F.1-001" "REQ-38101-1-7.7E.1F-001" "REQ-38101-1-7.7F.1A.1-001"]
def sharedSpuriousResponseMet (refsens wanted interferer : Db) (carriers : List (Nat × Nat)) :
    Bool :=
  !(decide (refsens + 90 ≤ wanted) && decide (interferer ≤ spuriousResponseInterferer)) ||
    caThroughputMet carriers

/-- A frequency where the out-of-band limit of clause 7.6F.3 is not met is a
spurious response: the throughput is then met with the parameters of this clause
for every subcarrier spacing. -/
@[req "REQ-38101-1-7.7F.1-002" "REQ-38101-1-7.7F.1A.1-002"]
def sharedSpuriousAtResponses (oobFails : List Nat) (scsList : List Nat)
    (met : Nat → Nat → Bool) : Bool :=
  oobFails.all fun f => metForEveryScs scsList (met f)

/-! ## Wide band intermodulation (clauses 7.8A to 7.8F) -/

/-- Table 7.8A.2.1-1: wanted level above REFSENS of contiguous CA from 3300 MHz
(classes B, C and D); interferers at -46 dBm. -/
def caIntermodWanted : CaBwClass → Int
  | .B => 100
  | .C => 60
  | .D => 138

/-- First interferer offset (kHz) from the channel edge; the second is twice it. -/
def caIntermodOffsetKHz (cls : CaBwClass) (bwChannelCaKHz foffsetKHz : Nat) : Nat × Nat :=
  let f1 := match cls with
    | .B => foffsetKHz + 30000
    | .C => 2 * bwChannelCaKHz
    | .D => foffsetKHz + 75000
  (f1, 2 * f1)

/-- The third order product falls back on the wanted channel. -/
theorem caIntermod_product (cls : CaBwClass) (bw f : Nat) :
    2 * (caIntermodOffsetKHz cls bw f).1 = (caIntermodOffsetKHz cls bw f).2 := by
  simp [caIntermodOffsetKHz]

/-- Non-contiguous CA intermodulation: sub-blocks of one or two carriers. -/
@[req "REQ-38101-1-7.8A.2.2-001" "REQ-38101-1-7.8A.2.2-002"]
def nonContiguousCaIntermodMet (subBlocks : List (Nat × Bool)) (carriers : List (Nat × Nat)) :
    Bool :=
  nonContiguousCaIbbMet subBlocks carriers

/-- Inter-band CA: clause 7.8 per carrier with all downlinks active. -/
@[req "REQ-38101-1-7.8A.2.3-001" "REQ-38101-1-7.8A.2.3-002"]
def interBandCaIntermodMet (perCarrier : List Bool) : Bool := perCarrier.all id

/-- V2X wide band intermodulation at the given wanted level. -/
@[req "REQ-38101-1-7.8E.2.1-001"]
def v2xIntermodMet (refsens wanted : Db) (wantedAboveRefsens : Int)
    (throughput maximum : Nat) : Bool :=
  !decide (refsens + wantedAboveRefsens ≤ wanted) || throughputMet throughput maximum

/-- Sidelink CA intermodulation, per carrier or per sub-block. -/
@[req "REQ-38101-1-7.8E.2.2A-001" "REQ-38101-1-7.8E.2.2A-002" "REQ-38101-1-7.8E.2.2A-003"]
def slCaRxIntermodMet (subBlocks : List Bool) (carriers : List (Nat × Nat)) : Bool :=
  slCaRxSpuriousMet subBlocks carriers

/-- Concurrent sidelink (V2X or SL-U) and licensed downlink. -/
@[req "REQ-38101-1-7.8E.2.2-001" "REQ-38101-1-7.8E.2.2F-001"]
def concurrentSlIntermodMet (sidelink : Bool) (downlink : List Bool) : Bool :=
  concurrentSlSpuriousMet sidelink downlink

/-- Table 7.8F.2-1: shared spectrum wanted level `9 + 10 log10 (BW / 20)` dB
above REFSENS, replacing clause 7.8.2 (also for SL-U). -/
def sharedIntermodWanted (bw : Nat) : Int := 90 + 5 * nearestHalfSteps bw

/-- Interferer offsets (kHz) from the channel centre of the shared spectrum
test. -/
def sharedIntermodOffsetsKHz (bwKHz : Nat) : Nat × Nat :=
  (bwKHz / 2 + 30000, 2 * (bwKHz / 2 + 30000))

/-- Shared spectrum and SL-U wide band intermodulation. -/
@[req "REQ-38101-1-7.8F.2-001" "REQ-38101-1-7.8E.2F-001"]
def sharedIntermodMet (bw : Nat) (refsens wanted : Db) (carriers : List (Nat × Nat)) : Bool :=
  !decide (refsens + sharedIntermodWanted bw ≤ wanted) || caThroughputMet carriers

/-- Every subcarrier spacing of the channel bandwidth meets it. -/
@[req "REQ-38101-1-7.8F.2-002" "REQ-38101-1-7.8E.2F-002"]
def sharedIntermodEveryScs (scsList : List Nat) (met : Nat → Bool) : Bool :=
  metForEveryScs scsList met

/-! ## Power imbalance (clause 7.10A) -/

/-- The test configuration of Table 7.10A.2-1: 3 when the other carrier is at
least `max (5/2 BW_other) 50 MHz` from the wanted one, else 1 or 2 by the
relative bandwidths. -/
def imbalanceTest (bwWanted bwOther offset : Nat) : Nat :=
  if max (5 * bwOther / 2) 50000 ≤ offset then 3
  else if bwWanted ≤ bwOther then 1 else 2

/-- The power of the other carrier above the wanted one (tenths of dB), with
`logRatio = 10 log10 (BW_wanted / BW_other)` in tenths. -/
def imbalanceExcess (test : Nat) (logRatio : Int) : Int := if test = 2 then 250 - logRatio else 250

/-- In test 2 the other carrier has 25 dB more power spectral density than the
wanted one: power minus the log of its bandwidth. -/
theorem imbalance_test2_psd (pWanted logWanted logOther : Int) :
    (pWanted + imbalanceExcess 2 (logWanted - logOther) - logOther) - (pWanted - logWanted) =
      250 := by
  simp [imbalanceExcess]
  omega

/-- The wanted carrier at REFSENS + 1 dB and the other one above it by the excess
of its test configuration: 95 % on the wanted carrier. -/
@[req "REQ-38101-1-7.10A.2-001"]
def powerImbalanceMet (bwWanted bwOther offset : Nat) (logRatio : Int) (refsens wanted other : Db)
    (throughput maximum : Nat) : Bool :=
  !(decide (refsens + 10 ≤ wanted) &&
      decide (other ≤ wanted + imbalanceExcess (imbalanceTest bwWanted bwOther offset) logRatio)) ||
    throughputMet throughput maximum

end FiveGLean.TS38101
