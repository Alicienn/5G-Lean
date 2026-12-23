/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.MinOffPower
import FiveGLean.TS38101.PowerControl

/-!
# TS 38.101-1 clauses 6.3E to 6.5E: sidelink with uplink operation

For each topic (minimum power, OFF power, time mask, ...) the specification says
which clause the NR uplink (Uu) takes and which clause the sidelink takes while
both are configured. The functions below record those choices; the theorems
show which ones keep the single-link uplink clause.
-/

namespace FiveGLean.TS38101

/-- How the sidelink operates together with the uplink. -/
inductive SlOperation
  | interBand
  | intraBand
  | unlicensed
  deriving DecidableEq, Repr, Inhabited

/-- The clauses that apply to the two links. -/
structure LinkClauses where
  uu : String
  sl : List String
  deriving DecidableEq, Repr

/-- Minimum output power. -/
@[req "REQ-38101-1-6.3E.1.2-001" "REQ-38101-1-6.3E.1F.1-001"]
def slMinPowerClauses : SlOperation → LinkClauses
  | .interBand => ⟨"6.3.1", ["6.3E.1.1"]⟩
  | .intraBand => ⟨"6.3.1", ["6.3E.1"]⟩
  | .unlicensed => ⟨"6.3.1", ["6.3E.1F"]⟩

/-- Transmit OFF power. -/
@[req "REQ-38101-1-6.3E.2.2-001" "REQ-38101-1-6.3E.2F.1-001"]
def slOffPowerClauses : SlOperation → LinkClauses
  | .interBand => ⟨"6.3.2", ["6.3E.2.1"]⟩
  | .intraBand => ⟨"6.3.2", ["6.3E.2"]⟩
  | .unlicensed => ⟨"6.3.2", ["6.3E.2F"]⟩

/-- ON/OFF time mask. -/
@[req "REQ-38101-1-6.3E.3.4-001" "REQ-38101-1-6.3E.3F.4-001"]
def slTimeMaskClauses : SlOperation → LinkClauses
  | .interBand => ⟨"6.3.3", ["6.3E.3.2", "6.3E.3.3"]⟩
  | .intraBand => ⟨"6.3.3.1", ["6.3E.3.1"]⟩
  | .unlicensed => ⟨"6.3.3", ["6.3E.3F.2", "6.3E.3F.3"]⟩

/-- Output power control. -/
@[req "REQ-38101-1-6.3E.4.3-001" "REQ-38101-1-6.3E.4.3-002" "REQ-38101-1-6.3E.4F.3-001"]
def slPowerControlClauses : SlOperation → LinkClauses
  | .interBand => ⟨"6.3.4", ["6.3E.4.1", "6.3E.4.2"]⟩
  | .intraBand => ⟨"6.3.4", ["6.3E.4"]⟩
  | .unlicensed => ⟨"6.3.4", ["6.3E.4F.1", "6.3E.4F.2"]⟩

/-- Frequency error. -/
@[req "REQ-38101-1-6.4E.1.2-001" "REQ-38101-1-6.4E.1.2-002" "REQ-38101-1-6.4E.1F.1-001"]
def slFrequencyClauses : SlOperation → LinkClauses
  | .interBand => ⟨"6.4.1", ["6.4E.1.1"]⟩
  | .intraBand => ⟨"6.4.1", ["6.4E.1"]⟩
  | .unlicensed => ⟨"6.4.1", ["6.4E.1"]⟩

/-- Transmit modulation quality. -/
@[req "REQ-38101-1-6.4E.2.6-001" "REQ-38101-1-6.4E.2.6-002" "REQ-38101-1-6.4E.2F.5-001"]
def slModulationClauses : SlOperation → LinkClauses
  | .interBand => ⟨"6.4.2", ["6.4E.2.1", "6.4E.2.2", "6.4E.2.3", "6.4E.2.4", "6.4E.2.5"]⟩
  | .intraBand => ⟨"6.4.2", ["6.4E.2"]⟩
  | .unlicensed => ⟨"6.4.2", ["6.4E.2F.0", "6.4E.2F.1", "6.4E.2F.2", "6.4E.2F.3", "6.4E.2F.4"]⟩

/-- Occupied bandwidth. -/
@[req "REQ-38101-1-6.5E.1.2-001" "REQ-38101-1-6.5E.1.2-002" "REQ-38101-1-6.5E.1F.1-001"]
def slObwClauses : SlOperation → LinkClauses
  | .interBand => ⟨"6.5.1", ["6.5E.1.1"]⟩
  | .intraBand => ⟨"6.5.1", ["6.5E.1"]⟩
  | .unlicensed => ⟨"6.5.1", ["6.5E.1F"]⟩

/-- Spectrum emission mask (general and additional). The specification states
it for inter-band and unlicensed operation. -/
@[req "REQ-38101-1-6.5E.2.2.2-001" "REQ-38101-1-6.5E.2F.2.1-001"]
def slSemClauses : SlOperation → Option LinkClauses
  | .interBand => some ⟨"6.5.2", ["6.5E.2.2.1"]⟩
  | .intraBand => none
  | .unlicensed => some ⟨"6.5.2", ["6.5E.2F"]⟩

/-- Adjacent channel leakage ratio. In intra-band operation with overlapping Uu
and sidelink transmissions (bandwidth class B) both take the CA requirement. -/
@[req "REQ-38101-1-6.5E.2.4.2-001" "REQ-38101-1-6.5E.2.4.2-002" "REQ-38101-1-6.5E.2F.4.1-001"]
def slAclrClauses : SlOperation → LinkClauses
  | .interBand => ⟨"6.5.2.4", ["6.5E.2.4.1"]⟩
  | .intraBand => ⟨"6.5A.2.4.1", ["6.5A.2.4.1"]⟩
  | .unlicensed => ⟨"6.5.2.4", ["6.5E.2F.4"]⟩

/-- Transmit intermodulation. -/
@[req "REQ-38101-1-6.5E.4.2-001" "REQ-38101-1-6.5E.4.2-002" "REQ-38101-1-6.5E.4.2-003"]
def slIntermodClauses : SlOperation → LinkClauses
  | .interBand => ⟨"6.5.4", ["6.5E.4.1"]⟩
  | .intraBand => ⟨"6.5A.4", ["6.5A.4"]⟩
  | .unlicensed => ⟨"6.5.4", ["6.5E.4F"]⟩

/-- Inter-band and unlicensed operation keep the uplink clause of the single
carrier for every power and signal quality topic. -/
theorem uu_unchanged_interBand :
    (slMinPowerClauses .interBand).uu = "6.3.1" ∧ (slFrequencyClauses .unlicensed).uu = "6.4.1" ∧
    (slAclrClauses .interBand).uu = "6.5.2.4" ∧ (slIntermodClauses .unlicensed).uu = "6.5.4" := by
  decide

/-- Only the intra-band ACLR and intermodulation rules move the uplink to the
CA clauses, where both links take the same requirement. -/
theorem intraBand_shared_clause :
    (slAclrClauses .intraBand).sl = [(slAclrClauses .intraBand).uu] ∧
    (slIntermodClauses .intraBand).sl = [(slIntermodClauses .intraBand).uu] := by
  decide

/-! ## One or several transmit antenna connectors -/

/-- A UE that transmits on one antenna connector at a time is measured on the
active connector only, with the single carrier requirement. -/
@[req "REQ-38101-1-6.3E.4.1-002" "REQ-38101-1-6.4E.1.1-003" "REQ-38101-1-6.5E.1.1-003"
  "REQ-38101-1-6.5E.2.4.1-002"]
def activeConnectorMet {α : Type} (check : α → Bool) (connectors : List (Bool × α)) : Bool :=
  connectors.all fun c => !c.1 || check c.2

theorem activeConnectorMet_idle {α : Type} (check : α → Bool) (l : List (Bool × α))
    (h : ∀ c ∈ l, c.1 = false) : activeConnectorMet check l = true := by
  simp only [activeConnectorMet, List.all_eq_true]
  intro c hc
  simp [h c hc]

/-- With two transmit antenna connectors the single carrier requirement applies
to each of them. -/
@[req "REQ-38101-1-6.5E.2.1-001" "REQ-38101-1-6.5E.2.4.1-001" "REQ-38101-1-6.5E.3.1-002"
  "REQ-38101-1-6.5E.4.1-001"]
def eachConnectorMet {α : Type} (check : α → Bool) (connectors : List α) : Bool :=
  connectors.all check

theorem eachConnectorMet_iff {α : Type} (check : α → Bool) (l : List α) :
    eachConnectorMet check l = true ↔ ∀ c ∈ l, check c = true := by
  simp [eachConnectorMet]

/-- A sidelink terminal that transmits on one connector at a time meets the
single carrier minimum output power on the active connector. Each element is
whether the connector is active and its mean power. -/
@[req "REQ-38101-1-6.3E.1.1-002"]
def slMinPowerActiveMet (bw : Nat) (connectors : List (Bool × Db)) : Bool :=
  activeConnectorMet (minPowerMet bw) connectors

end FiveGLean.TS38101
