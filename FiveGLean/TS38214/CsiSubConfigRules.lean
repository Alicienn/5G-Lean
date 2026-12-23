/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiReportRules

/-!
# TS 38.214 clauses 5.2.1.4, 5.2.3 and 5.2.4: sub-configurations and report support

Which codebooks and parameters a sub-configuration accepts, the candidate resources of
`ltm-CSI-ReportConfig`, the two codebook subset restrictions of a resource group
report, and the CSI types each PUSCH reporting mode carries.
-/

namespace FiveGLean.TS38214.CsiSubConfigRules

/-! ### Codebooks of sub-configurations -/

/-- The codebook types relevant to sub-configurations. -/
inductive Codebook where
  | singlePanel | multiPanel | singlePanelR19 | other
  deriving DecidableEq, Repr

/-- With a list of sub-configurations the codebook is a Type I one (single panel, multi
panel or the Release 19 single panel) and `valueOfM` is not configured. -/
@[req "REQ-38214-5.2.1.4.2-160"]
def reportValid (c : Codebook) (valueOfM : Bool) : Bool :=
  (c == .singlePanel || c == .multiPanel || c == .singlePanelR19) && !valueOfM

/-- With the capability for mixed codebooks, every sub-configuration with a port subset
is single panel or multi panel. -/
@[req "REQ-38214-5.2.1.4.2-161"]
def mixedCodebooksValid (subsetCodebooks : List Codebook) : Bool :=
  subsetCodebooks.all fun c => c == .singlePanel || c == .multiPanel

/-- The parameters a sub-configuration with a port subset can carry. -/
inductive SubParam where
  | riRestriction | codebookMode | n1n2 | ngN1N2 | twoTxRestriction
  | codebookModeR19 | riRestrictionR19 | subsetRestrictionR19 | softScalingRankR19
  deriving DecidableEq, Repr

/-- The parameters of a port subset of `ports` ports: the antenna geometry only above
two ports, the two-port restriction only for two ports, and the Release 19 names for the
Release 19 codebook. -/
@[req "REQ-38214-5.2.1.4.2-170" "REQ-38214-5.2.1.4.2-172"]
def subsetParams (c : Codebook) (ports : Nat) : List SubParam :=
  match c with
  | .singlePanel =>
    [.riRestriction, .codebookMode] ++ (if 2 < ports then [.n1n2] else []) ++
      (if ports = 2 then [.twoTxRestriction] else [])
  | .multiPanel =>
    [.riRestriction, .codebookMode] ++ (if 2 < ports then [.ngN1N2] else []) ++
      (if ports = 2 then [.twoTxRestriction] else [])
  | .singlePanelR19 =>
    [.codebookModeR19, .riRestrictionR19, .subsetRestrictionR19, .softScalingRankR19]
  | .other => []

/-- The geometry parameter and the two-port restriction never come together. -/
theorem subsetParams_exclusive (c : Codebook) (ports : Nat) :
    ¬ (SubParam.twoTxRestriction ∈ subsetParams c ports ∧
      (SubParam.n1n2 ∈ subsetParams c ports ∨ SubParam.ngN1N2 ∈ subsetParams c ports)) := by
  by_cases h : ports = 2
  · subst h
    cases c <;> simp [subsetParams]
  · cases c <;> simp [subsetParams, h]

/-- A single panel sub-configuration reporting `cri-RI-i1-CQI` needs the `i2`
restriction. -/
@[req "REQ-38214-5.2.1.4.2-171"]
def i2RestrictionNeeded (hasPortSubset : Bool) (c : Codebook)
    (q : CsiReportRules.ReportQuantity) : Bool :=
  hasPortSubset && c == .singlePanel && q == .criRiI1Cqi

/-- In a mix of single panel and multi panel sub-configurations, those with a port
subset configure `codebookMode`. -/
@[req "REQ-38214-5.2.1.4.2-173"]
def codebookModeNeeded (all : List Codebook) (hasSubset : Bool) : Bool :=
  hasSubset && all.contains .singlePanel && all.contains .multiPanel

/-- The CRI `k` of a sub-configuration with a resource list is its `(k+1)`-th entry. -/
@[req "REQ-38214-5.2.1.4.2-178"]
def criResource (list : List Nat) (k : Nat) : Option Nat := list[k]?

/-- Each PUCCH resource of a CSI report is configured for every candidate UL BWP. -/
@[req "REQ-38214-5.2.4-024"]
def pucchResourcesValid (candidateBwps : List Nat) (configuredBwps : List (List Nat)) : Bool :=
  configuredBwps.all fun r => candidateBwps.all fun b => r.contains b

/-! ### Resource group reports -/

/-- With two codebook subset restrictions, the first applies to a PMI for a resource of
Group 1 and the second to one of Group 2. -/
@[req "REQ-38214-5.2.1.4.2-156" "REQ-38214-5.2.1.4.2-157" "REQ-38214-5.2.1.4.2-158"]
def restrictionFor {α : Type} (first second : α) (group : Fin 2) : α :=
  if group = 0 then first else second

/-- The phase offsets of `cjtc` reports: the reference resource has value zero and is not
reported. -/
def reportedOffsets (values : List Nat) (ref : Nat) : List Nat := values.eraseIdx ref

/-- With `N` resources, `N - 1` values are reported. -/
theorem length_reportedOffsets (values : List Nat) (ref : Nat) (h : ref < values.length) :
    (reportedOffsets values ref).length = values.length - 1 := by
  rw [reportedOffsets, List.length_eraseIdx]
  simp [h]

/-! ### LTM candidate resources -/

/-- The indicator `k` names the `(k+1)`-th entry of the resource list. -/
@[req "REQ-38214-5.2.1.4.2-201"]
def ltmResource (list : List Nat) (k : Nat) : Option Nat := list[k]?

/-- The cell of a candidate: its PCI and the frequency of its SSB. -/
structure CellId where
  pci : Nat
  frequency : Nat
  deriving DecidableEq, Repr

/-- With `spCellInclusion`, the resources of the current SpCell are the entries whose
candidate has the PCI and the SSB frequency of the SpCell. -/
@[req "REQ-38214-5.2.1.4.2-202" "REQ-38214-5.2.1.4.2-206"]
def spCellEntries (spCell : CellId) (entries : List (Nat × CellId)) : List Nat :=
  (entries.filter fun e => e.2 == spCell).map (·.1)

theorem mem_spCellEntries (spCell : CellId) (entries : List (Nat × CellId)) (r : Nat) :
    r ∈ spCellEntries spCell entries ↔ (r, spCell) ∈ entries := by
  simp [spCellEntries]

/-! ### CSI types of the PUSCH reporting modes -/

/-- The CSI types of clause 5.2.3. -/
inductive CsiType where
  | typeI | typeII | eTypeII | feTypeIIPs | eTypeIICjt | feTypeIIPsCjt | eTypeIIPredicted
  | feTypeIIPsPredicted | tdcp | refinedTypeI | refinedETypeII | refinedFeTypeIIPs
  | refinedETypeIIPredicted | cjtcDd | cjtcF | cjtcDdF | cjtcP
  deriving DecidableEq, Repr

/-- An aperiodic report on the PUSCH carries every CSI type; a semi-persistent one every
type except TDCP and the `cjtc` reports. -/
@[req "REQ-38214-5.2.3-006" "REQ-38214-5.2.3-009" "REQ-38214-5.2.3-013"
  "REQ-38214-5.2.3-015"]
def puschSupports (semiPersistent : Bool) : CsiType → Bool
  | .tdcp | .cjtcDd | .cjtcF | .cjtcDdF | .cjtcP => !semiPersistent
  | _ => true

/-- Every type of a semi-persistent report can also be aperiodic. -/
theorem puschSupports_aperiodic (sp : Bool) (t : CsiType) (h : puschSupports sp t = true) :
    puschSupports false t = true := by
  cases t <;> simp_all [puschSupports]

/-! ### Tests -/

#guard reportValid .singlePanel false && !reportValid .other false
#guard subsetParams .singlePanel 2 == [.riRestriction, .codebookMode, .twoTxRestriction]
#guard subsetParams .multiPanel 8 == [.riRestriction, .codebookMode, .ngN1N2]
#guard reportedOffsets [0, 5, 7] 0 == [5, 7]
#guard spCellEntries ⟨1, 2⟩ [(3, ⟨1, 2⟩), (4, ⟨1, 3⟩)] == [3]
#guard puschSupports true .typeII && !puschSupports true .tdcp && puschSupports false .tdcp
#guard pucchResourcesValid [0, 1] [[0, 1], [1, 0]] && !pucchResourcesValid [0, 1] [[0]]

end FiveGLean.TS38214.CsiSubConfigRules
