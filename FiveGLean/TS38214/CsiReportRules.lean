/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.1.4.2: restrictions on CSI report configurations

Interference association, resource lists of sub-configurations, the report quantities allowed
with sub-configurations, codebook types and resource counts per report quantity, and the layer
indicators of a resource pair report.
-/

namespace FiveGLean.TS38214.CsiReportRules

/-- The values of `reportQuantity` and `reportQuantity-r19`. -/
inductive ReportQuantity where
  | none | criRiPmiCqi | criRiI1 | criRiI1Cqi | criRiCqi | criRiLiPmiCqi
  | criRsrp | criSinr | criRsrpIndex | criSinrIndex
  | ssbIndexRsrp | ssbIndexSinr | ssbIndexRsrpIndex | ssbIndexSinrIndex
  | tdcp | cjtcDd | cjtcF | cjtcDdF | cjtcP
  | pCri | pCriRsrp | pSsbIndex | pSsbIndexRsrp | rsPai | csiPai | noneCsi | noneBm
  deriving DecidableEq, Repr

/-! ### Interference measurement -/

/-- With CSI-IM the channel resources are associated with the CSI-IM resources in order, so both
lists have the same length. -/
@[req "REQ-38214-5.2.1.4.2-094"]
def imAssociation {α β : Type} (channel : List α) (csiIm : List β) : Option (List (α × β)) :=
  if channel.length = csiIm.length then some (channel.zip csiIm) else none

/-- Every channel resource gets an interference resource. -/
theorem imAssociation_covers {α β : Type} (c : List α) (i : List β) (l : List (α × β))
    (h : imAssociation c i = some l) : l.map Prod.fst = c ∧ l.map Prod.snd = i := by
  unfold imAssociation at h
  split at h
  · next hlen =>
    cases h
    exact ⟨List.map_fst_zip (by omega), List.map_snd_zip (by omega)⟩
  · cases h

/-- NZP CSI-RS interference measurement uses a single resource. -/
@[req "REQ-38214-5.2.1.4.2-095"]
def nzpImValid (resources : Nat) : Bool := resources == 1

/-! ### Sub-configurations -/

/-- A sub-configuration: its NZP CSI-RS resource list and whether it has a `powerOffset`. -/
structure SubConfig where
  resources : Option (List Nat)
  powerOffset : Bool
  deriving DecidableEq, Repr

def disjoint (a b : List Nat) : Bool := a.all fun x => !b.contains x

/-- Without any `powerOffset` two resource lists do not intersect; otherwise they are identical
or do not intersect. -/
@[req "REQ-38214-5.2.1.4.2-176"]
def listsValid (anyPowerOffset : Bool) (a b : List Nat) : Bool :=
  disjoint a b || (anyPowerOffset && a == b)

/-- With `typeI-SinglePanel-r19` a sub-configuration has no resource list. -/
@[req "REQ-38214-5.2.1.4.2-177"]
def resourceListAllowed (singlePanelR19 : Bool) (s : SubConfig) : Bool :=
  !singlePanelR19 || s.resources.isNone

/-- The report quantities a configuration with sub-configurations does not use. -/
def excludedWithSubConfigs : List ReportQuantity :=
  [.criRsrp, .criSinr, .criSinrIndex, .criRsrpIndex, .none, .ssbIndexRsrp, .ssbIndexSinr,
    .ssbIndexRsrpIndex, .ssbIndexSinrIndex, .tdcp, .cjtcDd, .cjtcF, .cjtcDdF, .cjtcP, .pCri,
    .pCriRsrp, .pSsbIndex, .pSsbIndexRsrp, .rsPai, .csiPai, .noneCsi, .noneBm]

@[req "REQ-38214-5.2.1.4.2-181"]
def allowedWithSubConfigs (q : ReportQuantity) : Bool := !excludedWithSubConfigs.contains q

/-- Exactly the five quantities with RI are left. -/
theorem allowedWithSubConfigs_iff (q : ReportQuantity) : allowedWithSubConfigs q = true ↔
    q = .criRiPmiCqi ∨ q = .criRiI1 ∨ q = .criRiI1Cqi ∨ q = .criRiCqi ∨ q = .criRiLiPmiCqi := by
  cases q <;> decide

/-! ### Resource counts and codebook types -/

/-- At most 8 resources in a set for the quantities with RI, unless one of the exceptions
(Doppler with `vectorLengthDD`, or inference prediction) with 12 aperiodic resources holds. -/
@[req "REQ-38214-5.2.1.4.2-186"]
def riResourcesValid (q : ReportQuantity) (predictedPmi aperiodic : Bool) (resources : Nat) :
    Bool :=
  !allowedWithSubConfigs q || decide (resources ≤ 8) ||
    (predictedPmi && aperiodic && resources == 12)

/-- At most 16 aperiodic resources in a set for the beam and `none` quantities, when the
resource setting is not one for channel prediction. -/
@[req "REQ-38214-5.2.1.4.2-188"]
def beamResourcesValid (q : ReportQuantity) (aperiodic forPrediction : Bool) (resources : Nat) :
    Bool :=
  let beam := [ReportQuantity.criRsrp, .criSinr, .none, .criRsrpIndex, .criSinrIndex, .pCri,
    .pCriRsrp, .pSsbIndex, .pSsbIndexRsrp, .rsPai].contains q
  !(beam && aperiodic && !forPrediction) || decide (resources ≤ 16)

/-- Codebook types that the layer indicator is not reported with. -/
inductive Codebook where
  | typeI | typeII | typeIIr16 | typeIIPortSelectionR16 | typeIIPortSelectionR17 | typeIICjtR18
  | typeIICjtPortSelectionR18 | typeIIDopplerR18 | typeIIDopplerPortSelectionR18 | eTypeIIr19
  | valueOfNr19 | typeIIDopplerR19
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.1.4.2-187"]
def liCodebookAllowed : Codebook → Bool
  | .typeI | .typeII => true
  | _ => false

/-! ### Resource pair reports -/

/-- With a rank combination `{ν1, ν2}` the first LI picks a column among the first `ν1` layers
and the second LI among the last `ν2`: the codeword layers each indicator ranges over. -/
def liLayers (nu1 nu2 : Nat) : List Nat × List Nat :=
  (List.range nu1, List.range' nu1 nu2)

/-- The two indicators cover all layers, each once. -/
theorem liLayers_partition (nu1 nu2 : Nat) :
    (liLayers nu1 nu2).1 ++ (liLayers nu1 nu2).2 = List.range (nu1 + nu2) := by
  simp only [liLayers]
  rw [List.range_eq_range', List.range_eq_range']
  simpa using List.range'_append_1 (s := 0) (m := nu1) (n := nu2)

/-! ### SSB of additional cells -/

/-- One report holds at most four SSBRIs. -/
@[req "REQ-38214-5.2.1.4.2-197"]
def ssbriReportValid (servingPci : Nat) (configuredPcis reportedPcis : List Nat) : Bool :=
  decide (reportedPcis.length ≤ 4) &&
    reportedPcis.all fun p => p == servingPci || configuredPcis.contains p

/-! ### Tests -/

example : listsValid false [1, 2] [2, 1] = false := by decide
example : listsValid true [1, 2] [1, 2] = true := by decide
example : beamResourcesValid .criRsrp true false 17 = false := by decide
example : liLayers 2 2 = ([0, 1], [2, 3]) := by decide

end FiveGLean.TS38214.CsiReportRules
