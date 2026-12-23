/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38104.Data.Performance

/-!
# TS 38.104 clauses 8 and 11: conducted and radiated performance requirements

A performance requirement says that at the SNR printed in a table, a measured probability or
throughput fraction is on the right side of a limit. Probabilities and fractions are in parts per
million (1 % is 10000). The receiver under test is a function of the table number, the row and the
applied SNR, so that requirements can be evaluated on recorded measurements.
-/

namespace FiveGLean.TS38104.Perf

/-- The quantity measured by a performance requirement. -/
inductive Metric where
  /-- Fraction of the maximum throughput of the reference channel. -/
  | throughput
  /-- Block error probability of a transport block. -/
  | blockError
  /-- Probability of missing a transmitted ACK. -/
  | ackMissed
  /-- Probability of receiving a transmitted NACK as ACK. -/
  | nackToAck
  /-- Block error probability of the UCI. -/
  | uciBlockError
  /-- Probability of detection of a preamble. -/
  | detection
  deriving DecidableEq, Repr

/-- A measured value satisfies the limit: throughput and detection must reach it, the error
probabilities must not exceed it. -/
def Metric.Meets : Metric → Nat → Nat → Prop
  | .throughput, limit, measured => limit ≤ measured
  | .detection, limit, measured => limit ≤ measured
  | _, limit, measured => measured ≤ limit

instance (m : Metric) (a b : Nat) : Decidable (m.Meets a b) := by
  cases m <;> unfold Metric.Meets <;> infer_instance

/-- The requirement of one clause: a metric, the limit of each row and the tables. -/
structure Requirement where
  /-- What is measured. -/
  metric : Metric
  /-- Limit of a row, in parts per million. -/
  limit : PerfRow → Nat
  /-- The tables of the clause. -/
  tables : List PerfTable

/-- All rows of a requirement. -/
def Requirement.rows (q : Requirement) : List PerfRow :=
  q.tables.flatMap PerfTable.rows

/-- Measured value (ppm) of a receiver for a table number and a row, at an applied SNR in
tenths of a dB. -/
abbrev Receiver := Nat → PerfRow → Int → Nat

/-- The receiver meets the requirement on every row it has to support: the specification only
applies the requirements to the reference channels the base station supports. -/
def Requirement.Met (q : Requirement) (supported : PerfRow → Bool) (bs : Receiver) : Prop :=
  ∀ t ∈ q.tables, ∀ r ∈ t.rows, supported r → q.metric.Meets (q.limit r) (bs t.number r r.snrDdB)

/-- Supporting fewer reference channels can only make a requirement easier to meet. -/
theorem Requirement.met_mono {q : Requirement} {s s' : PerfRow → Bool} {bs : Receiver}
    (h : ∀ r, s' r → s r) (hm : q.Met s bs) : q.Met s' bs :=
  fun t ht r hr hs => hm t ht r hr (h r hs)

/-- Limit of the UCI multiplexed on PUSCH: 0.1 % for CSI part 1, 1 % for CSI part 2. -/
def csiLimit (r : PerfRow) : Nat :=
  if "csiPart=1" ∈ r.other then 1000 else 10000

/-! ## Conducted requirements (clause 8) -/

/-- PUSCH, one to four layers. -/
@[req "REQ-38104-8.2.1.2-001"]
def pusch : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables8_2_1_2⟩

/-- PUSCH with transform precoding. -/
@[req "REQ-38104-8.2.2.2-001"]
def puschTransformPrecoding : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables8_2_2_2⟩

/-- UCI multiplexed on PUSCH: CSI part 1 and CSI part 2 block error. -/
@[req "REQ-38104-8.2.3.2-001"]
def uciOnPusch : Requirement :=
  ⟨.blockError, csiLimit, tables8_2_3_2⟩

/-- PUSCH for high speed train. -/
@[req "REQ-38104-8.2.4.2-001"]
def puschHighSpeed : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables8_2_4_2⟩

/-- UL timing adjustment for high speed train: 70 % of the maximum throughput. -/
@[req "REQ-38104-8.2.5.1-001"]
def ulTimingAdjustmentHighSpeed : Requirement :=
  ⟨.throughput, fun _ => 700000, tables8_2_5_1⟩

/-- UL timing adjustment in normal mode: 70 % of the maximum throughput. -/
@[req "REQ-38104-8.2.5.2-001"]
def ulTimingAdjustment : Requirement :=
  ⟨.throughput, fun _ => 700000, tables8_2_5_2⟩

/-- PUSCH with a very low block error target (ultra reliability). -/
@[req "REQ-38104-8.2.6.2-001"]
def puschLowBler : Requirement :=
  ⟨.blockError, (·.targetPpm.getD 0), tables8_2_6_2⟩

/-- PUSCH repetition Type A. -/
@[req "REQ-38104-8.2.7.2-001"]
def puschRepetitionA : Requirement :=
  ⟨.blockError, (·.targetPpm.getD 0), tables8_2_7_2⟩

/-- PUSCH mapping Type B with two symbols. -/
@[req "REQ-38104-8.2.8.2-001"]
def puschTwoSymbols : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables8_2_8_2⟩

/-- PUSCH of MsgA in two-step random access: block error at most 1 %. -/
@[req "REQ-38104-8.2.9.2-001"]
def msgA : Requirement :=
  ⟨.blockError, fun _ => 10000, tables8_2_9_2⟩

/-- Interlaced PUSCH. -/
@[req "REQ-38104-8.2.10.2-001"]
def puschOfdmInterlaced : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables8_2_10_2⟩

/-- CG-UCI multiplexed on interlaced PUSCH: at most 1 % incorrectly decoded. -/
@[req "REQ-38104-8.2.11.2-001"]
def cgUci : Requirement :=
  ⟨.blockError, fun _ => 10000, tables8_2_11_2⟩

/-- PUSCH transport block processing over multiple slots. -/
@[req "REQ-38104-8.2.12.2-001"]
def puschTboms : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables8_2_12_2⟩

/-- PUSCH with DM-RS bundling. -/
@[req "REQ-38104-8.2.13.2-001"]
def puschDmrsBundling : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables8_2_13_2⟩

/-- PUSCH for air-to-ground operation. -/
@[req "REQ-38104-8.2.14.2-001"]
def puschAtg : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables8_2_14_2⟩

/-- PUSCH with one or two layers and two transmit antennas. -/
@[req "REQ-38104-8.2.15.1-001"]
def puschMultiPanel : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables8_2_15_2⟩

/-- PUSCH with an interfering signal. -/
@[req "REQ-38104-8.2.16.2-001"]
def puschInterference : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables8_2_16_2⟩

/-- PUCCH format 0: missed ACK at most 1 %. -/
@[req "REQ-38104-8.3.2.2-001"]
def pucchFormat0 : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables8_3_2_2⟩

/-- PUCCH format 1: NACK to ACK at most 0.1 %. -/
@[req "REQ-38104-8.3.3.1.2-001"]
def pucchFormat1Nack : Requirement :=
  ⟨.nackToAck, fun _ => 1000, tables8_3_3_1_2⟩

/-- PUCCH format 1: missed ACK at most 1 %. -/
@[req "REQ-38104-8.3.3.2.2-001"]
def pucchFormat1Ack : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables8_3_3_2_2⟩

/-- PUCCH format 2 with 4 UCI bits: missed ACK at most 1 %. -/
@[req "REQ-38104-8.3.4.1.2-001"]
def pucchFormat2Ack : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables8_3_4_1_2⟩

/-- PUCCH format 2 with 22 UCI bits: block error at most 1 %. -/
@[req "REQ-38104-8.3.4.2.2-001"]
def pucchFormat2Uci : Requirement :=
  ⟨.uciBlockError, fun _ => 10000, tables8_3_4_2_2⟩

/-- PUCCH format 3: UCI block error at most 1 %. -/
@[req "REQ-38104-8.3.5.2-001"]
def pucchFormat3 : Requirement :=
  ⟨.uciBlockError, fun _ => 10000, tables8_3_5_2⟩

/-- PUCCH format 4: UCI block error at most 1 %. -/
@[req "REQ-38104-8.3.6.2-001"]
def pucchFormat4 : Requirement :=
  ⟨.uciBlockError, fun _ => 10000, tables8_3_6_2⟩

/-- Multi-slot PUCCH format 1: NACK to ACK at most 0.1 %. -/
@[req "REQ-38104-8.3.7.2.1.2-001"]
def pucchMultiSlotNack : Requirement :=
  ⟨.nackToAck, fun _ => 1000, tables8_3_7_2_1_2⟩

/-- Multi-slot PUCCH format 1: missed ACK at most 1 %. -/
@[req "REQ-38104-8.3.7.2.2.2-001"]
def pucchMultiSlotAck : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables8_3_7_2_2_2⟩

/-- Interlaced PUCCH format 0: missed ACK at most 1 %. -/
@[req "REQ-38104-8.3.8.2-001"]
def pucchInterlaced0 : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables8_3_8_2⟩

/-- Interlaced PUCCH format 1: NACK to ACK at most 0.1 %. -/
@[req "REQ-38104-8.3.9.1.2-001"]
def pucchInterlaced1Nack : Requirement :=
  ⟨.nackToAck, fun _ => 1000, tables8_3_9_1_2⟩

/-- Interlaced PUCCH format 1: missed ACK at most 1 %. -/
@[req "REQ-38104-8.3.9.2.2-001"]
def pucchInterlaced1Ack : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables8_3_9_2_2⟩

/-- Interlaced PUCCH format 2: UCI block error at most 1 %. -/
@[req "REQ-38104-8.3.10.2-001"]
def pucchInterlaced2 : Requirement :=
  ⟨.uciBlockError, fun _ => 10000, tables8_3_10_2⟩

/-- Interlaced PUCCH format 3: missed ACK at most 1 %. -/
@[req "REQ-38104-8.3.11.2-001"]
def pucchInterlaced3 : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables8_3_11_2⟩

/-- PUCCH format 1 with DM-RS bundling: NACK to ACK at most 0.1 %. -/
@[req "REQ-38104-8.3.12.1.2-001"]
def pucchBundlingNack : Requirement :=
  ⟨.nackToAck, fun _ => 1000, tables8_3_12_1_2⟩

/-- PUCCH format 1 with DM-RS bundling: missed ACK at most 1 %. -/
@[req "REQ-38104-8.3.12.2.2-001"]
def pucchBundlingAck : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables8_3_12_2_2⟩

/-- PUCCH format 3 with DM-RS bundling: UCI block error at most 1 %. -/
@[req "REQ-38104-8.3.13.2-001"]
def pucchBundling3 : Requirement :=
  ⟨.uciBlockError, fun _ => 10000, tables8_3_13_2⟩

/-- Sub-slot repetition of PUCCH format 0: missed ACK at most 1 %. -/
@[req "REQ-38104-8.3.14.2-001"]
def pucchSubSlot : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables8_3_14_2⟩

/-- PRACH detection in normal mode: at least 99 %. -/
@[req "REQ-38104-8.4.2.2-001"]
def prach : Requirement :=
  ⟨.detection, fun _ => 990000, tables8_4_2_2⟩

/-- PRACH detection for high speed train: at least 99 %. -/
@[req "REQ-38104-8.4.2.3-001"]
def prachHighSpeed : Requirement :=
  ⟨.detection, fun _ => 990000, tables8_4_2_3⟩

/-- PRACH detection with long sequences (L_RA 571 and 1151): at least 99 %. -/
@[req "REQ-38104-8.4.2.4-001"]
def prachLongSequence : Requirement :=
  ⟨.detection, fun _ => 990000, tables8_4_2_4⟩

/-! ## Radiated requirements (clause 11) -/

/-- Radiated PUSCH, one or two layers. -/
@[req "REQ-38104-11.2.2.1.2-001"]
def otaPusch : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables11_2_2_1_2⟩

/-- Radiated PUSCH with transform precoding. -/
@[req "REQ-38104-11.2.2.2.2-001"]
def otaPuschTransformPrecoding : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables11_2_2_2_2⟩

/-- Radiated UCI multiplexed on PUSCH: CSI part 1 and CSI part 2 block error. -/
@[req "REQ-38104-11.2.2.3.2-001" "REQ-38104-11.2.2.3.2-002"]
def otaUciOnPusch : Requirement :=
  ⟨.blockError, csiLimit, tables11_2_2_3_2⟩

/-- Radiated PUSCH of MsgA: block error at most 1 %. -/
@[req "REQ-38104-11.2.2.4.2-001"]
def otaMsgA : Requirement :=
  ⟨.blockError, fun _ => 10000, tables11_2_2_4_2⟩

/-- Radiated PUSCH repetition Type A. -/
@[req "REQ-38104-11.2.2.5.2-001"]
def otaPuschRepetitionA : Requirement :=
  ⟨.blockError, (·.targetPpm.getD 0), tables11_2_2_5_2⟩

/-- Radiated PUSCH mapping Type B with non-slot transmission. -/
@[req "REQ-38104-11.2.2.6.2-001"]
def otaPuschTypeB : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables11_2_2_6_2⟩

/-- Radiated PUSCH for high speed train. -/
@[req "REQ-38104-11.2.2.7.2-001"]
def otaPuschHighSpeed : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables11_2_2_7_2⟩

/-- Radiated UL timing adjustment for high speed train: 70 % of the maximum throughput. -/
@[req "REQ-38104-11.2.2.8.2-001"]
def otaUlTimingAdjustment : Requirement :=
  ⟨.throughput, fun _ => 700000, tables11_2_2_8_2⟩

/-- Radiated PUSCH transport block processing over multiple slots. -/
@[req "REQ-38104-11.2.2.9.2-001"]
def otaPuschTboms : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables11_2_2_9_2⟩

/-- Radiated PUSCH with DM-RS bundling. -/
@[req "REQ-38104-11.2.2.10.2-001"]
def otaPuschDmrsBundling : Requirement :=
  ⟨.throughput, (·.targetPpm.getD 0), tables11_2_2_10_2⟩

/-- Radiated PUCCH format 0: missed ACK at most 1 %. -/
@[req "REQ-38104-11.3.2.2.2-001"]
def otaPucchFormat0 : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables11_3_2_2_2⟩

/-- Radiated PUCCH format 1: NACK to ACK at most 0.1 %. -/
@[req "REQ-38104-11.3.2.3.1.2-001"]
def otaPucchFormat1Nack : Requirement :=
  ⟨.nackToAck, fun _ => 1000, tables11_3_2_3_1_2⟩

/-- Radiated PUCCH format 1: missed ACK at most 1 %. -/
@[req "REQ-38104-11.3.2.3.2.2-001"]
def otaPucchFormat1Ack : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables11_3_2_3_2_2⟩

/-- Radiated PUCCH format 2 with 4 UCI bits: missed ACK at most 1 %. -/
@[req "REQ-38104-11.3.2.4.1.2-001"]
def otaPucchFormat2Ack : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables11_3_2_4_1_2⟩

/-- Radiated PUCCH format 2 with 22 UCI bits: block error at most 1 %. -/
@[req "REQ-38104-11.3.2.4.2.2-001"]
def otaPucchFormat2Uci : Requirement :=
  ⟨.uciBlockError, fun _ => 10000, tables11_3_2_4_2_2⟩

/-- Radiated PUCCH format 3: UCI block error at most 1 %. -/
@[req "REQ-38104-11.3.2.5.2-001"]
def otaPucchFormat3 : Requirement :=
  ⟨.uciBlockError, fun _ => 10000, tables11_3_2_5_2⟩

/-- Radiated PUCCH format 4: UCI block error at most 1 %. -/
@[req "REQ-38104-11.3.2.6.2-001"]
def otaPucchFormat4 : Requirement :=
  ⟨.uciBlockError, fun _ => 10000, tables11_3_2_6_2⟩

/-- Radiated PUCCH format 1 with DM-RS bundling: NACK to ACK at most 0.1 %. -/
@[req "REQ-38104-11.3.2.7.1.2-001"]
def otaPucchBundlingNack : Requirement :=
  ⟨.nackToAck, fun _ => 1000, tables11_3_2_7_1_2⟩

/-- Radiated PUCCH format 1 with DM-RS bundling: missed ACK at most 1 %. -/
@[req "REQ-38104-11.3.2.7.2.2-001"]
def otaPucchBundlingAck : Requirement :=
  ⟨.ackMissed, fun _ => 10000, tables11_3_2_7_2_2⟩

/-- Radiated PUCCH format 3 with DM-RS bundling: UCI block error at most 1 %. -/
@[req "REQ-38104-11.3.2.8.2-001"]
def otaPucchBundling3 : Requirement :=
  ⟨.uciBlockError, fun _ => 10000, tables11_3_2_8_2⟩

/-- Radiated PRACH detection in normal mode: at least 99 %. -/
@[req "REQ-38104-11.4.2.2.2-001"]
def otaPrach : Requirement :=
  ⟨.detection, fun _ => 990000, tables11_4_2_2_2⟩

/-- Radiated PRACH detection for high speed train: at least 99 %. -/
@[req "REQ-38104-11.4.2.2.3-001"]
def otaPrachHighSpeed : Requirement :=
  ⟨.detection, fun _ => 990000, tables11_4_2_2_3⟩

/-- Radiated PRACH detection with long sequences: at least 99 %. -/
@[req "REQ-38104-11.4.2.2.4-001"]
def otaPrachLongSequence : Requirement :=
  ⟨.detection, fun _ => 990000, tables11_4_2_2_4⟩

/-- Radiated detection of multiple PRACH transmissions: at least 99 %. -/
@[req "REQ-38104-11.4.2.2.5-001"]
def otaPrachRepetition : Requirement :=
  ⟨.detection, fun _ => 990000, tables11_4_2_2_5⟩

/-- The requirements of clause 8. -/
def conductedRequirements : List Requirement :=
  [pusch, puschTransformPrecoding, uciOnPusch, puschHighSpeed, ulTimingAdjustmentHighSpeed,
   ulTimingAdjustment, puschLowBler, puschRepetitionA, puschTwoSymbols, msgA,
   puschOfdmInterlaced, cgUci, puschTboms, puschDmrsBundling, puschAtg, puschMultiPanel,
   puschInterference, pucchFormat0, pucchFormat1Nack, pucchFormat1Ack, pucchFormat2Ack,
   pucchFormat2Uci, pucchFormat3, pucchFormat4, pucchMultiSlotNack, pucchMultiSlotAck,
   pucchInterlaced0, pucchInterlaced1Nack, pucchInterlaced1Ack, pucchInterlaced2,
   pucchInterlaced3, pucchBundlingNack, pucchBundlingAck, pucchBundling3, pucchSubSlot, prach,
   prachHighSpeed, prachLongSequence]

/-- The requirements of clause 11. -/
def radiatedRequirements : List Requirement :=
  [otaPusch, otaPuschTransformPrecoding, otaUciOnPusch, otaMsgA, otaPuschRepetitionA,
   otaPuschTypeB, otaPuschHighSpeed, otaUlTimingAdjustment, otaPuschTboms, otaPuschDmrsBundling,
   otaPucchFormat0, otaPucchFormat1Nack, otaPucchFormat1Ack, otaPucchFormat2Ack,
   otaPucchFormat2Uci, otaPucchFormat3, otaPucchFormat4, otaPucchBundlingNack,
   otaPucchBundlingAck, otaPucchBundling3, otaPrach, otaPrachHighSpeed, otaPrachLongSequence,
   otaPrachRepetition]

/-! ## Consistency of the tables -/

/-- Every clause 8 and clause 11 requirement. -/
def allRequirements : List Requirement :=
  conductedRequirements ++ radiatedRequirements

/-- Every row has a positive limit of at most 100 %: no table lacks the target column that its
clause relies on. -/
theorem limits_in_range :
    ∀ q ∈ allRequirements, ∀ r ∈ q.rows, 0 < q.limit r ∧ q.limit r ≤ 1000000 := by
  decide +kernel

/-- All required SNRs lie between -30 dB and 30 dB. -/
theorem snr_in_range :
    ∀ q ∈ allRequirements, ∀ r ∈ q.rows, -300 ≤ r.snrDdB ∧ r.snrDdB ≤ 300 := by
  decide +kernel

/-- Two rows describe the same test apart from the number of receive antennas. -/
def SameTest (a b : PerfRow) : Prop :=
  a.tx = b.tx ∧ a.bwMHz = b.bwMHz ∧ a.scsHz = b.scsHz ∧ a.channel = b.channel ∧
    a.frc = b.frc ∧ a.other = b.other ∧ a.targetPpm = b.targetPpm

instance (a b : PerfRow) : Decidable (SameTest a b) := by unfold SameTest; infer_instance

/-- In every table, more receive antennas never ask for a higher SNR: the required SNR strictly
decreases with the number of antennas, for the same test. -/
theorem more_rx_lower_snr :
    ∀ q ∈ allRequirements, ∀ t ∈ q.tables, ∀ a ∈ t.rows, ∀ b ∈ t.rows,
      SameTest a b → a.rx < b.rx → b.snrDdB < a.snrDdB := by
  decide +kernel

/-- No table states two different SNRs for one test. -/
theorem snr_unique :
    ∀ q ∈ allRequirements, ∀ t ∈ q.tables, ∀ a ∈ t.rows, ∀ b ∈ t.rows,
      SameTest a b → a.rx = b.rx → a.snrDdB = b.snrDdB := by
  decide +kernel

/-- Radiated requirements are only specified for one or two demodulation branches. -/
theorem radiated_at_most_two_branches :
    ∀ q ∈ radiatedRequirements, ∀ r ∈ q.rows, 1 ≤ r.rx ∧ r.rx ≤ 2 := by
  decide +kernel

/-- Rows of UCI on PUSCH are all for one of the two CSI parts. -/
theorem csi_part_stated :
    ∀ r ∈ uciOnPusch.rows ++ otaUciOnPusch.rows,
      "csiPart=1" ∈ r.other ∨ "csiPart=2" ∈ r.other := by
  decide +kernel

end FiveGLean.TS38104.Perf
