/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.CaPower
import FiveGLean.TS38101.Data.PowerClass
import FiveGLean.TS38101.UlMimo

/-!
# How the maximum output power is measured

Measurement period, powers summed over carriers, rated power of air to ground
UEs, the antenna connector that applies to V2X, and the test configurations of
the remaining clauses.
-/

namespace FiveGLean.TS38101

/-! ## Measurement period: at least one subframe (1 ms) -/

/-- A measurement period, in microseconds, of at least one subframe. -/
def periodAccepted (periodUs : Nat) : Bool := decide (1000 ≤ periodUs)

@[req "REQ-38101-1-6.2.1-001" "REQ-38101-1-6.2A.1.3-002" "REQ-38101-1-6.2B.1-002"
  "REQ-38101-1-6.2E.1.1-003"]
def singleLinkPeriodAccepted : Nat → Bool := periodAccepted

@[req "REQ-38101-1-6.2E.1.2-001" "REQ-38101-1-6.2E.1.2-002" "REQ-38101-1-6.2E.1F.1-001"
  "REQ-38101-1-6.2E.1F.2-001"]
def sidelinkPeriodAccepted : Nat → Bool := periodAccepted

@[req "REQ-38101-1-6.2F.1-001" "REQ-38101-1-6.2F.1A.1-002" "REQ-38101-1-6.2F.1B-002"
  "REQ-38101-1-6.2F.1D-002"]
def sharedSpectrumPeriodAccepted : Nat → Bool := periodAccepted

@[req "REQ-38101-1-6.2G.1-001" "REQ-38101-1-6.2H.3.1-001" "REQ-38101-1-6.2L.3.1-001"]
def multiAntennaCaPeriodAccepted : Nat → Bool := periodAccepted

@[req "REQ-38101-1-6.2J.1-001" "REQ-38101-1-6.2J.1D-001"]
def atgPeriodAccepted : Nat → Bool := periodAccepted

/-! ## Power of several carriers -/

/-- The maximum output power of several component carriers is the linear sum of
their powers. -/
@[req "REQ-38101-1-6.2A.1.3-001" "REQ-38101-1-6.2B.1-001" "REQ-38101-1-6.2F.1A.1-001"
  "REQ-38101-1-6.2F.1B-001"]
def totalOutputPower (L : Linear) (carriers : List Db) : Nat := L.sum carriers

theorem totalOutputPower_append (L : Linear) (a b : List Db) :
    totalOutputPower L (a ++ b) = totalOutputPower L a + totalOutputPower L b := by
  simp [totalOutputPower, Linear.sum]

/-! ## Rated power of air to ground UEs -/

/-- The measured maximum power stays within 2 dB of the rated one. -/
def withinRated (rated measured : Db) : Bool :=
  decide (rated - 20 ≤ measured) && decide (measured ≤ rated + 20)

/-- Single antenna connector: `maxOutputPowerATG-r18` with multiple omni
antennas (AC) or an antenna array (TABC). -/
@[req "REQ-38101-1-6.2J.1-002" "REQ-38101-1-6.2J.1-003"]
def atgRatedWithin : Db → Db → Bool := withinRated

/-- UL MIMO: the measured power is that of all connectors together. -/
@[req "REQ-38101-1-6.2J.1D-002" "REQ-38101-1-6.2J.1D-003"]
def atgMimoRatedWithin : Db → Db → Bool := withinRated

theorem withinRated_iff (rated measured : Db) :
    withinRated rated measured = true ↔ rated - 20 ≤ measured ∧ measured ≤ rated + 20 := by
  simp [withinRated]

/-! ## V2X power class table -/

/-- Transmitting on one antenna connector at a time, the single antenna table
applies to the active connector, otherwise the SL MIMO one. -/
@[req "REQ-38101-1-6.2E.1.1-004"]
def v2xClassTable (oneConnectorAtATime : Bool) : List PowerRow :=
  if oneConnectorAtATime then v2xPowerTable else v2xMimoPowerTable

/-! ## Test configurations -/

/-- Inter-band uplink CA with UL MIMO: 2 layer and ULFPTx configurations. -/
@[req "REQ-38101-1-6.2H.3.1-002"]
def interBandMimoSetup : MimoSetup := .codebookAndFullPower

/-- Shared spectrum UL MIMO maximum output power tests. -/
@[req "REQ-38101-1-6.2F.1D-001" "REQ-38101-1-6.2F.1D-005"]
def sharedMimoPowerSetup : MimoSetup := .codebookAndFullPower

/-- The two layer precoders of the UL MIMO tests, scheduled by DCI format 0_1. -/
@[req "REQ-38101-1-6.2F.1D-003" "REQ-38101-1-6.2F.1D-004"]
def twoLayerPrecoders : List (Nat × Nat) := ulMimoPrecoders.filter (·.1 == 2)

theorem twoLayerPrecoders_eq : twoLayerPrecoders = [(2, 0)] := by decide

/-- Air to ground UL MIMO rated power tests. -/
@[req "REQ-38101-1-6.2J.1D-004" "REQ-38101-1-6.2J.1D-007"]
def atgMimoPowerSetup : MimoSetup := .atgCodebookAndFullPower

/-- The precoders of the air to ground UL MIMO tests. -/
@[req "REQ-38101-1-6.2J.1D-005" "REQ-38101-1-6.2J.1D-006"]
def atgPrecoders : List (Nat × Nat) := atgUlMimoConfigs.map fun c => (c.layers, c.tpmi)

/-- With uplink full power, single antenna port transmissions meet the rated
power requirement on one of the connectors. -/
@[req "REQ-38101-1-6.2J.1D-008"]
def atgSinglePortMet : List Bool → Bool := singlePortMet

end FiveGLean.TS38101
