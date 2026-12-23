/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiReportRules

/-!
# TS 38.214 clauses 5.2.1.4 and 5.2.1.4.1: rules on CSI reporting settings

Allowed report types of the cross-link reports, subbands of the reporting band, on demand SSB
association, and the role of the second resource setting.
-/

namespace FiveGLean.TS38214.CsiConfigRules

/-! ### Report types -/

inductive ReportType where
  | periodic | semiPersistent | aperiodic
  deriving DecidableEq, Repr

/-- L1-SRS-RSRP reports are only aperiodic. -/
@[req "REQ-38214-5.2.1.4-012"]
def srsRsrpType (t : ReportType) : Bool := t == .aperiodic

/-- L1-CLI-RSSI reports are periodic or aperiodic. -/
@[req "REQ-38214-5.2.1.4-013"]
def cliRssiType (t : ReportType) : Bool := t != .semiPersistent

/-- A report on an on demand SS/PBCH block is aperiodic or semi-persistent. -/
@[req "REQ-38214-5.2.1.4-077"]
def odSsbType (t : ReportType) : Bool := t != .periodic

theorem odSsbType_and_cli (t : ReportType) (h : odSsbType t = true) (h' : cliRssiType t = true) :
    t = .aperiodic := by
  cases t <;> simp_all [odSsbType, cliRssiType]

/-! ### The reporting band -/

/-- A subband of the reporting band: CSI-RS density per port in it (in halves of a RE per PRB),
and whether every PRB has the CSI-IM REs. -/
structure Subband where
  csiRsDensity : Nat
  imInEveryPrb : Bool
  deriving DecidableEq, Repr

/-- No subband has a lower CSI-RS density than configured, and with a linked CSI-IM resource
every PRB of each subband has its REs. -/
@[req "REQ-38214-5.2.1.4-044" "REQ-38214-5.2.1.4-045"]
def reportingBandValid (density : Nat) (imLinked : Bool) (band : List Subband) : Bool :=
  band.all fun s => decide (density ≤ s.csiRsDensity) && (!imLinked || s.imInEveryPrb)

/-- Removing subbands keeps a valid band valid. -/
theorem reportingBandValid_sublist (d : Nat) (im : Bool) (a b : List Subband) (h : a.Sublist b)
    (v : reportingBandValid d im b = true) : reportingBandValid d im a = true := by
  rw [reportingBandValid, List.all_eq_true] at v ⊢
  exact fun x hx => v x (h.subset hx)

/-! ### Codebooks without a PMI format indicator -/

/-- No `pmi-FormatIndicator` is configured with the Release 16 and later Type II, eType II, port
selection, CJT and predicted PMI codebooks; Type I and Release 15 Type II allow it. -/
@[req "REQ-38214-5.2.1.4-055"]
def pmiFormatAllowed (codebookType : CsiReportRules.Codebook) (hasPmiFormat : Bool) : Bool :=
  match codebookType with
  | .typeIIr16 | .typeIIPortSelectionR16 | .typeIIPortSelectionR17 | .typeIICjtR18
  | .typeIICjtPortSelectionR18 | .typeIIDopplerR18 | .typeIIDopplerPortSelectionR18
  | .eTypeIIr19 | .valueOfNr19 | .typeIIDopplerR19 => !hasPmiFormat
  | .typeI | .typeII => true

/-! ### On demand SS/PBCH blocks -/

/-- The SS/PBCH blocks of a report configured on an on demand SSB: that block, plus the one of
`absoluteFrequencySSB` when provided. -/
inductive SsbSource where
  | onDemand | absoluteFrequency
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.1.4-074" "REQ-38214-5.2.1.4-075"]
def odSsbSources (absoluteFrequencyProvided : Bool) : List SsbSource :=
  if absoluteFrequencyProvided then [.onDemand, .absoluteFrequency] else [.onDemand]

/-! ### The second resource setting -/

inductive SecondSetting where
  | prediction | csiIm | nzpInterference
  deriving DecidableEq, Repr

/-- With two resource settings, the second one is for prediction with predicted report
quantities, else for interference on CSI-IM; L1-SINR may use NZP CSI-RS instead. -/
@[req "REQ-38214-5.2.1.4.1-016"]
def secondSettingAllowed (predictedQuantity l1Sinr : Bool) : List SecondSetting :=
  if predictedQuantity then [.prediction]
  else if l1Sinr then [.csiIm, .nzpInterference]
  else [.csiIm]

/-! ### Doppler resource groups -/

/-- Aperiodic CSI-RS for predicted PMI comes in 4, 8 or 12 groups of `K` resources. -/
def kDoppValid (kDopp : Nat) : Bool := [4, 8, 12].contains kDopp

/-! ### Tests -/

example : reportingBandValid 2 true [⟨2, true⟩, ⟨1, true⟩] = false := by decide

end FiveGLean.TS38214.CsiConfigRules
