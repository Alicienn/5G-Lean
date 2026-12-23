/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.2.5.1: the DM-RS and precoder assumptions of a CQI

The PDSCH that the UE imagines in the CSI reference resource takes its DM-RS from the configured
downlink DM-RS, bundles two PRBs, and is precoded by a matrix whose origin depends on what is
reported.
-/

namespace FiveGLean.TS38214.CqiAssumptions

/-! ### DM-RS and transmission scheme -/

/-- The configured `DMRS-DownlinkConfig`, as far as the assumptions use it. -/
structure DmrsConfig where
  /-- `maxLength`: 1 or 2 front-loaded symbols. -/
  maxLength : Nat
  /-- `dmrs-AdditionalPosition`: the number of additional DM-RS. -/
  additionalPosition : Nat
  deriving DecidableEq, Repr

/-- The assumed PDSCH of the reference resource. -/
structure AssumedPdsch where
  frontLoadedSymbols : Nat
  additionalSymbols : Nat
  bundlingPrbs : Nat
  maxLayers : Nat
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.2.5.1-016" "REQ-38214-5.2.2.5.1-018" "REQ-38214-5.2.2.5.1-021"
  "REQ-38214-5.2.2.5.1-022"]
def assumedPdsch (c : DmrsConfig) : AssumedPdsch := ⟨c.maxLength, c.additionalPosition, 2, 8⟩

/-! ### The precoder `W(i)` -/

/-- The `reportQuantity` values that carry a CQI, as far as the precoder depends on them. -/
inductive ReportQuantity where
  | criRiPmiCqi | criRiLiPmiCqi | criRiCqi | criRiI1Cqi
  deriving DecidableEq, Repr

/-- Where `W(i)` comes from. -/
inductive Precoder where
  /-- A single port: `W = 1`. -/
  | one
  /-- The reported PMI. -/
  | reportedPmi
  /-- The procedure of clause 5.2.1.4.2 without a PMI report. -/
  | nonPmi
  /-- The reported `i1` by the procedure of clause 5.2.1.4.2. -/
  | reportedI1
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.2.5.1-034" "REQ-38214-5.2.2.5.1-035" "REQ-38214-5.2.2.5.1-036"
  "REQ-38214-5.2.2.5.1-037"]
def precoder (ports : Nat) (q : ReportQuantity) : Precoder :=
  if ports = 1 then .one
  else
    match q with
    | .criRiPmiCqi | .criRiLiPmiCqi => .reportedPmi
    | .criRiCqi => .nonPmi
    | .criRiI1Cqi => .reportedI1

/-- With one port the report quantity does not matter. -/
theorem precoder_onePort (q : ReportQuantity) : precoder 1 q = .one := rfl

/-- A reported PMI is only used when the quantity includes it. -/
theorem precoder_reportedPmi_iff (ports : Nat) (q : ReportQuantity) :
    precoder ports q = .reportedPmi ↔ ports ≠ 1 ∧ (q = .criRiPmiCqi ∨ q = .criRiLiPmiCqi) := by
  unfold precoder
  by_cases h : ports = 1
  · simp [h]
  · cases q <;> simp [h]

end FiveGLean.TS38214.CqiAssumptions
