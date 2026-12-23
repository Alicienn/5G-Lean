/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.13.2: initiation of the resume procedure

The access category and resume cause by trigger, the clean-up of the stored
Inactive AS context, the default configurations applied, and the start of the
resume timers.
-/

namespace FiveGLean.TS38331.ResumeInit

open FiveGLean.Spec

/-! ## Access category and cause -/

inductive Trigger where
  /-- Paging, a resume indication or multicast reception. -/
  | network
  | upperLayers
  | rnaUpdate
  | srsPositioning
  | reselectionWithValidityArea
  deriving Repr, DecidableEq

structure Request where
  trigger : Trigger
  emergency : Bool := false
  afterMpsRedirect : Bool := false
  upperCategory : Option Nat := none
  upperCause : String := "mo-Data"
  barred : Bool := false
  deriving Repr, DecidableEq

structure Choice where
  category : Option Nat := none
  cause : Option String := none
  deriving Repr, DecidableEq

/-- The choice for SRS positioning: emergency takes category 2, otherwise the
dedicated cause. -/
@[req "REQ-38331-5.3.13.2-008" "REQ-38331-5.3.13.2-009" "REQ-38331-5.3.13.2-010"]
def srsChoice (emergency : Bool) : Choice :=
  if emergency then { category := some 2, cause := some "emergency" }
  else { cause := some "srs-PosConfigOrActivationReq" }

@[req "REQ-38331-5.3.13.2-007" "REQ-38331-5.3.13.2-011"]
def upperChoice (r : Request) : Choice :=
  if r.afterMpsRedirect then
    { category := r.upperCategory, cause := some "mps-PriorityAccess" }
  else { category := r.upperCategory, cause := some r.upperCause }

@[req "REQ-38331-5.3.13.2-012" "REQ-38331-5.3.13.2-013" "REQ-38331-5.3.13.2-014"]
def rnaChoice (emergency : Bool) : Choice :=
  if emergency then { category := some 2, cause := some "emergency" } else { category := some 8 }

@[req "REQ-38331-5.3.13.2-018" "REQ-38331-5.3.13.2-019" "REQ-38331-5.3.13.2-020"
  "REQ-38331-5.3.13.2-021"]
def reselectionChoice (emergency : Bool) : Choice :=
  if emergency then { category := some 2, cause := some "emergency" }
  else { category := some 8, cause := some "srs-PosConfigOrActivationReq" }

def choice (r : Request) : Choice :=
  match r.trigger with
  | .network => { category := some 0 }
  | .upperLayers => upperChoice r
  | .rnaUpdate => rnaChoice r.emergency
  | .srsPositioning => srsChoice r.emergency
  | .reselectionWithValidityArea => reselectionChoice r.emergency

structure Outcome where
  proceed : Bool
  pendingRnaUpdate : Bool
  deriving Repr, DecidableEq

/-- A barred RNA update stays pending; a barred access ends the procedure. -/
@[req "REQ-38331-5.3.13.2-015" "REQ-38331-5.3.13.2-016" "REQ-38331-5.3.13.2-017"
  "REQ-38331-5.3.13.2-089"]
def accessControl (r : Request) : Outcome :=
  if r.barred then { proceed := false, pendingRnaUpdate := r.trigger == .rnaUpdate }
  else { proceed := true, pendingRnaUpdate := false }

theorem rna_pending_only_when_barred (r : Request) (h : (accessControl r).pendingRnaUpdate = true) :
    r.barred = true ∧ r.trigger = .rnaUpdate := by
  unfold accessControl at h
  split at h
  · rename_i b
    exact ⟨b, by simpa using h⟩
  · simp at h

theorem emergency_uses_category_two (r : Request) (e : r.emergency = true)
    (t : r.trigger ≠ .network) (u : r.trigger ≠ .upperLayers) :
    (choice r).category = some 2 := by
  unfold choice
  cases k : r.trigger <;> simp_all [rnaChoice, srsChoice, reselectionChoice]

/-! ## Clean-up of the Inactive AS context -/

structure Capabilities where
  keepsScg : Bool := false
  keepsMcgSCells : Bool := false
  dualConnectivity : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.2-022" "REQ-38331-5.3.13.2-023"]
def releasedCellGroups (c : Capabilities) : List String :=
  (if c.dualConnectivity && !c.keepsScg then ["MR-DC configurations"] else [])
    ++ (if !c.keepsMcgSCells then ["MCG SCells"] else [])

/-- One sentence of the clean-up: a stored configuration is released, a timer
is stopped, or both. -/
inductive Step where
  | release (config : String)
  | stop (timer : String)
  | releaseAndStop (config timer : String)
  deriving Repr, DecidableEq

def Step.config? : Step → Option String
  | .release c => some c
  | .stop _ => none
  | .releaseAndStop c _ => some c

def Step.timer? : Step → Option String
  | .release _ => none
  | .stop t => some t
  | .releaseAndStop _ t => some t

@[req "REQ-38331-5.3.13.2-031" "REQ-38331-5.3.13.2-032" "REQ-38331-5.3.13.2-033"
  "REQ-38331-5.3.13.2-034"]
def delayAndOverheating : List Step :=
  [.release "delayBudgetReportingConfig",
    .stop "T342",
    .release "overheatingAssistanceConfig",
    .stop "T345"]

@[req "REQ-38331-5.3.13.2-035" "REQ-38331-5.3.13.2-036" "REQ-38331-5.3.13.2-037"
  "REQ-38331-5.3.13.2-038"]
def idcAndDrx : List Step :=
  [.release "idc-AssistanceConfig",
    .release "drx-PreferenceConfig",
    .stop "T346a",
    .release "maxBW-PreferenceConfig and FR2-2"]

@[req "REQ-38331-5.3.13.2-039" "REQ-38331-5.3.13.2-040" "REQ-38331-5.3.13.2-041"
  "REQ-38331-5.3.13.2-042"]
def carriersAndLayers : List Step :=
  [.stop "T346b",
    .release "maxCC-PreferenceConfig",
    .stop "T346c",
    .release "maxMIMO-LayerPreferenceConfig and FR2-2"]

@[req "REQ-38331-5.3.13.2-043" "REQ-38331-5.3.13.2-044" "REQ-38331-5.3.13.2-045"
  "REQ-38331-5.3.13.2-046"]
def offsetsAndRlm : List Step :=
  [.stop "T346d",
    .release "minSchedulingOffsetPreferenceConfig and Ext",
    .stop "T346e",
    .release "rlm-RelaxationReportingConfig"]

@[req "REQ-38331-5.3.13.2-047" "REQ-38331-5.3.13.2-048" "REQ-38331-5.3.13.2-049"
  "REQ-38331-5.3.13.2-050"]
def bfdAndRelease : List Step :=
  [.stop "T346j",
    .release "bfd-RelaxationReportingConfig",
    .stop "T346k",
    .release "releasePreferenceConfig"]

@[req "REQ-38331-5.3.13.2-051" "REQ-38331-5.3.13.2-052" "REQ-38331-5.3.13.2-053"
  "REQ-38331-5.3.13.2-054"]
def locationLists : List Step :=
  [.release "wlanNameList",
    .release "btNameList",
    .release "sensorNameList",
    .release "obtainCommonLocation"]

@[req "REQ-38331-5.3.13.2-055" "REQ-38331-5.3.13.2-056" "REQ-38331-5.3.13.2-057"
  "REQ-38331-5.3.13.2-058"]
def scgAndSidelink : List Step :=
  [.stop "T346f",
    .stop "T346i",
    .release "referenceTimePreferenceReporting",
    .release "sl-AssistanceConfigNR"]

@[req "REQ-38331-5.3.13.2-059" "REQ-38331-5.3.13.2-060" "REQ-38331-5.3.13.2-061"
  "REQ-38331-5.3.13.2-062"]
def musim : List Step :=
  [.releaseAndStop "musim-GapAssistanceConfig" "T346h",
    .release "musim-GapConfig",
    .release "musim-GapPriorityAssistanceConfig",
    .release "musim-LeaveAssistanceConfig"]

@[req "REQ-38331-5.3.13.2-063" "REQ-38331-5.3.13.2-064" "REQ-38331-5.3.13.2-065"
  "REQ-38331-5.3.13.2-066"]
def capabilityAndRelaxation : List Step :=
  [.releaseAndStop "musim-CapabilityRestrictionConfig" "T346n",
    .release "propDelayDiffReportConfig",
    .release "ul-GapFR2-PreferenceConfig",
    .release "rrm-MeasRelaxationReportingConfig"]

@[req "REQ-38331-5.3.13.2-067" "REQ-38331-5.3.13.2-068" "REQ-38331-5.3.13.2-069"
  "REQ-38331-5.3.13.2-070"]
def multiRxAndTraffic : List Step :=
  [.releaseAndStop "multiRx-PreferenceReportingConfigFR2" "T346m",
    .release "aerial-FlightPathAvailabilityConfig",
    .release "ul-TrafficInfoReportingConfig",
    .release "applicabilityReportConfig"]

@[req "REQ-38331-5.3.13.2-071" "REQ-38331-5.3.13.2-072" "REQ-38331-5.3.13.2-073"
  "REQ-38331-5.3.13.2-074"]
def dataCollectionAndGaps : List Step :=
  [.release "dataCollectionPreferenceConfig",
    .release "assisted-SSB-MTC-MG-Config",
    .stop "T346l",
    .releaseAndStop "gapOccasionCancelRatioReportConfig" "T346o"]

@[req "REQ-38331-5.3.13.2-075" "REQ-38331-5.3.13.2-090" "REQ-38331-5.3.13.2-091"
  "REQ-38331-5.3.13.2-092"]
def sweepingAndSuccess : List Step :=
  [.releaseAndStop "fbs-PreferenceReportingConfig" "T346q",
    .release "successHO-Config",
    .release "successPSCell-Config of the PCell",
    .release "successPSCell-Config of the PSCell"]

@[req "REQ-38331-5.3.13.2-093" "REQ-38331-5.3.13.2-094"]
def lpwus : List Step :=
  [.release "lpwus-OffsetPreferenceConfig",
    .stop "T346p"]

/-- Every release and timer stop of assistance configurations, in clause order. -/
def released : List Step :=
  delayAndOverheating ++ idcAndDrx ++ carriersAndLayers ++ offsetsAndRlm ++ bfdAndRelease
    ++ locationLists ++ scgAndSidelink ++ musim ++ capabilityAndRelaxation ++ multiRxAndTraffic
    ++ dataCollectionAndGaps ++ sweepingAndSuccess ++ lpwus

theorem each_config_released_once : (released.filterMap Step.config?).Nodup := by decide

theorem each_timer_stopped_once : (released.filterMap Step.timer?).Nodup := by decide

/-- The prohibit timers T346a to T346q of the assistance configurations are all
stopped. -/
theorem prohibit_timers_stopped :
    ∀ t ∈ ["T346a", "T346b", "T346c", "T346d", "T346e", "T346f", "T346h", "T346i", "T346j",
      "T346k", "T346l", "T346m", "T346n", "T346o", "T346p", "T346q"],
      t ∈ released.filterMap Step.timer? := by decide

/-! ## Default configurations -/

/-- A remote or intermediate relay UE sets up the sidelink path for SRB1,
others the default Uu configuration. -/
@[req "REQ-38331-5.3.13.2-024" "REQ-38331-5.3.13.2-025" "REQ-38331-5.3.13.2-026"
  "REQ-38331-5.3.13.2-027"]
def sidelinkDefaults (hasSrap : Bool) : List String :=
  (if hasSrap then [] else ["establish SRAP entity"])
    ++ ["default SL-RLC1 for SRB1", "default PDCP for SRB1", "default SRAP for SRB1"]

@[req "REQ-38331-5.3.13.2-028" "REQ-38331-5.3.13.2-029" "REQ-38331-5.3.13.2-030"]
def uuDefaults : List String :=
  ["default L1 parameters not given by SIB1", "default SRB1 configuration",
    "default MAC cell group configuration"]

def defaults (remoteOrIntermediate hasSrap : Bool) : List String :=
  if remoteOrIntermediate then sidelinkDefaults hasSrap else uuDefaults

@[req "REQ-38331-5.3.13.2-076" "REQ-38331-5.3.13.2-077" "REQ-38331-5.3.13.2-078"
  "REQ-38331-5.3.13.2-079"]
def srb0 (remote : Bool) : List String :=
  if remote then ["SL-RLC0", "SDAP and PDCP for SRB0"]
  else ["CCCH configuration", "timeAlignmentTimerCommon of SIB1"]

/-! ## Small data and timers -/

structure Start where
  cgSdtStored : Bool := false
  otherCell : Bool := false
  ncdSsbStored : Bool := false
  ncdSsbOtherCell : Bool := false
  sdtAllowed : Bool := false
  taReportEnabled : Bool := false
  supportsTaReport : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.2-080" "REQ-38331-5.3.13.2-081" "REQ-38331-5.3.13.2-082"]
def staleResources (s : Start) : List String :=
  (if s.cgSdtStored && s.otherCell then
      ["release sdt-MAC-PHY-CG-Config", "stop cg-SDT-TimeAlignmentTimer"]
    else [])
    ++ (if s.ncdSsbStored && s.ncdSsbOtherCell then ["release ncd-SSB for SDT"] else [])

/-- SDT runs T319a instead of T319. -/
@[req "REQ-38331-5.3.13.2-083" "REQ-38331-5.3.13.2-084" "REQ-38331-5.3.13.2-086"]
def timer (s : Start) : String := if s.sdtAllowed then "T319a" else "T319"

@[req "REQ-38331-5.3.13.2-085" "REQ-38331-5.3.13.2-087" "REQ-38331-5.3.13.2-088"
  "REQ-38331-5.3.13.2-095"]
def finalSteps (s : Start) : List String :=
  (if s.sdtAllowed then ["SDT ongoing"] else ["stop cg-SDT-TimeAlignmentTimer"])
    ++ (if s.taReportEnabled && s.supportsTaReport then ["initiate TA report"] else [])
    ++ ["send resume request (5.3.13.3)"]

theorem request_always_sent (s : Start) : "send resume request (5.3.13.3)" ∈ finalSteps s := by
  simp [finalSteps]

/-! ## Examples -/

#guard choice { trigger := .rnaUpdate } = { category := some 8 }
#guard accessControl { trigger := .rnaUpdate, barred := true } =
  { proceed := false, pendingRnaUpdate := true }
#guard timer { sdtAllowed := true } = "T319a"
#guard releasedCellGroups { dualConnectivity := true } = ["MR-DC configurations", "MCG SCells"]

end FiveGLean.TS38331.ResumeInit
