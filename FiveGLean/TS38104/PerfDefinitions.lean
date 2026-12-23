/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38104.Performance

/-!
# TS 38.104 clauses 8 and 11: test setup and the definitions of the measured probabilities

The requirements that are not read from a table: how the probabilities are counted, the false
alarm and DTX limits, and the conditions under which the performance requirements apply.
-/

namespace FiveGLean.TS38104.Perf

/-! ## Test setup -/

/-- What matters about a performance test setup. -/
structure PerfSetup where
  /-- FDD operation. -/
  fdd : Bool
  /-- BS type 1-O, tested over the air. -/
  type1O : Bool
  /-- The transmitter units (at the antenna connectors, TAB connectors or RIB) of the operating
  band are turned on. -/
  txUnitsOn : Bool
  /-- The base station gives the signal generator a synchronization signal. -/
  syncSignal : Bool
  /-- Number of demodulation branches. -/
  demodBranches : Nat
  /-- Number of physical antenna elements of the array. -/
  antennaElements : Nat
  deriving DecidableEq, Repr

/-- Conducted requirements in FDD are met with the transmitter units turned on. -/
@[req "REQ-38104-8.1.1-001"]
def ConductedSetupOk (s : PerfSetup) : Prop :=
  s.fdd = true → s.txUnitsOn = true

/-- Radiated requirements of BS type 1-O in FDD are met with the transmitter units turned on. -/
@[req "REQ-38104-11.1.1-001"]
def RadiatedSetupOk (s : PerfSetup) : Prop :=
  s.fdd = true → s.type1O = true → s.txUnitsOn = true

instance (s : PerfSetup) : Decidable (ConductedSetupOk s) := by
  unfold ConductedSetupOk; infer_instance

instance (s : PerfSetup) : Decidable (RadiatedSetupOk s) := by
  unfold RadiatedSetupOk; infer_instance

/-- A synchronization signal is optional: providing it or not does not change whether a setup is
acceptable. -/
@[req "REQ-38104-11.1.1-002"]
theorem radiatedSetupOk_syncSignal (s : PerfSetup) (b : Bool) :
    RadiatedSetupOk { s with syncSignal := b } ↔ RadiatedSetupOk s :=
  Iff.rfl

/-- What "RX antennas" counts in the radiated requirements: the demodulation branches, whatever
the number of physical antenna elements. -/
@[req "REQ-38104-11.1.1-003"]
def rxAntennas (s : PerfSetup) : Nat :=
  s.demodBranches

/-- A row of a radiated table applies to a setup with the same number of RX antennas. -/
def RowApplies (s : PerfSetup) (r : PerfRow) : Prop :=
  r.rx = rxAntennas s

/-- The number of antenna elements never decides which rows apply. -/
theorem rowApplies_antennaElements (s : PerfSetup) (n : Nat) (r : PerfRow) :
    RowApplies { s with antennaElements := n } r ↔ RowApplies s r :=
  Iff.rfl

/-! ## NACK to ACK -/

/-- One NACK bit position observed by the receiver. -/
structure NackTrial where
  /-- The position was mapped from DTX: nothing was sent. -/
  fromDtx : Bool
  /-- The receiver decoded it as ACK. -/
  decodedAsAck : Bool
  deriving DecidableEq, Repr

/-- NACK bits decoded as ACK and NACK bits transmitted. Bits mapped from DTX are not counted. -/
@[req "REQ-38104-8.3.3.1.1-001" "REQ-38104-8.3.7.2.1.1-001" "REQ-38104-8.3.9.1.1-001"
  "REQ-38104-8.3.12.1.1-001"]
def nackToAckCount (trials : List NackTrial) : Nat × Nat :=
  let sent := trials.filter (!·.fromDtx)
  (sent.countP (·.decodedAsAck), sent.length)

/-- DTX positions change neither count, in conducted and in radiated tests. -/
@[req "REQ-38104-11.3.2.3.1.1-001" "REQ-38104-11.3.2.7.1.1-001"]
theorem nackToAckCount_append_dtx (trials dtx : List NackTrial)
    (h : ∀ x ∈ dtx, x.fromDtx = true) :
    nackToAckCount (trials ++ dtx) = nackToAckCount trials := by
  have : dtx.filter (!·.fromDtx) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    simp [h x hx]
  simp [nackToAckCount, this]

/-- The count of errors never exceeds the count of transmitted bits. -/
theorem nackToAckCount_le (trials : List NackTrial) :
    (nackToAckCount trials).1 ≤ (nackToAckCount trials).2 := by
  exact List.countP_le_length

/-! ## DTX to ACK and false alarm -/

/-- Counts of a DTX to ACK test on PUCCH. -/
structure DtxCount where
  /-- Detected ACK bits although nothing was sent. -/
  falseAckBits : Nat
  /-- Number of DTX occasions. -/
  occasions : Nat
  /-- Number of encoded ACK/NACK bits per slot. -/
  bitsPerSlot : Nat
  deriving DecidableEq, Repr

/-- DTX to ACK probability, `falseAckBits / (occasions * bitsPerSlot)`, at most 1 %, for every
PUCCH format carrying ACK/NACK bits. -/
@[req "REQ-38104-8.3.1.2-001"]
def DtxToAckOk (c : DtxCount) : Prop :=
  100 * c.falseAckBits ≤ c.occasions * c.bitsPerSlot

instance (c : DtxCount) : Decidable (DtxToAckOk c) := by unfold DtxToAckOk; infer_instance

/-- PRACH false alarm probability (ppm) at most 0.1 %, conducted and radiated. -/
@[req "REQ-38104-8.4.1.2-001" "REQ-38104-11.4.2.1.2-001"]
def FalseAlarmOk (pfaPpm : Nat) : Prop :=
  pfaPpm ≤ 1000

instance (p : Nat) : Decidable (FalseAlarmOk p) := by unfold FalseAlarmOk; infer_instance

/-- A receiver that reports ACK on 2 of 100 DTX occasions of a one bit PUCCH fails. -/
theorem dtxToAck_example : ¬ DtxToAckOk ⟨2, 100, 1⟩ := by decide

end FiveGLean.TS38104.Perf
