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
@[req "REQ-38331-5.3.13.2-009" "REQ-38331-5.3.13.2-010" "REQ-38331-5.3.13.2-012"]
def srsChoice (emergency : Bool) : Choice :=
  if emergency then { category := some 2, cause := some "emergency" }
  else { cause := some "srs-PosConfigOrActivationReq" }

@[req "REQ-38331-5.3.13.2-007" "REQ-38331-5.3.13.2-008" "REQ-38331-5.3.13.2-011"]
def upperChoice (r : Request) : Choice :=
  if r.afterMpsRedirect then
    { category := r.upperCategory, cause := some "mps-PriorityAccess" }
  else { category := r.upperCategory, cause := some r.upperCause }

@[req "REQ-38331-5.3.13.2-013" "REQ-38331-5.3.13.2-014" "REQ-38331-5.3.13.2-018"]
def rnaChoice (emergency : Bool) : Choice :=
  if emergency then { category := some 2, cause := some "emergency" } else { category := some 8 }

@[req "REQ-38331-5.3.13.2-019" "REQ-38331-5.3.13.2-020" "REQ-38331-5.3.13.2-021"]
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

/-- A stored configuration released at resume, with the timer it runs. -/
structure Release where
  config : String
  timer : Option String := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.2-031" "REQ-38331-5.3.13.2-032" "REQ-38331-5.3.13.2-033"
  "REQ-38331-5.3.13.2-034"]
def delayAndOverheating : List Release :=
  [⟨"delayBudgetReportingConfig", some "T342"⟩, ⟨"overheatingAssistanceConfig", some "T345"⟩]

@[req "REQ-38331-5.3.13.2-035" "REQ-38331-5.3.13.2-036" "REQ-38331-5.3.13.2-037"
  "REQ-38331-5.3.13.2-038"]
def idcAndDrx : List Release :=
  [⟨"idc-AssistanceConfig", none⟩, ⟨"drx-PreferenceConfig", some "T346a"⟩,
    ⟨"maxBW-PreferenceConfig and FR2-2", some "T346b"⟩]

@[req "REQ-38331-5.3.13.2-039" "REQ-38331-5.3.13.2-040" "REQ-38331-5.3.13.2-041"
  "REQ-38331-5.3.13.2-042"]
def carriersAndLayers : List Release :=
  [⟨"maxCC-PreferenceConfig", some "T346c"⟩,
    ⟨"maxMIMO-LayerPreferenceConfig and FR2-2", some "T346d"⟩]

@[req "REQ-38331-5.3.13.2-043" "REQ-38331-5.3.13.2-044" "REQ-38331-5.3.13.2-045"
  "REQ-38331-5.3.13.2-046"]
def offsetsAndRlm : List Release :=
  [⟨"minSchedulingOffsetPreferenceConfig and Ext", some "T346e"⟩,
    ⟨"rlm-RelaxationReportingConfig", some "T346j"⟩]

@[req "REQ-38331-5.3.13.2-047" "REQ-38331-5.3.13.2-048" "REQ-38331-5.3.13.2-049"
  "REQ-38331-5.3.13.2-050"]
def bfdAndRelease : List Release :=
  [⟨"bfd-RelaxationReportingConfig", some "T346k"⟩, ⟨"releasePreferenceConfig", some "T346f"⟩]

@[req "REQ-38331-5.3.13.2-051" "REQ-38331-5.3.13.2-052" "REQ-38331-5.3.13.2-053"
  "REQ-38331-5.3.13.2-054"]
def locationLists : List Release :=
  [⟨"wlanNameList", none⟩, ⟨"btNameList", none⟩, ⟨"sensorNameList", none⟩,
    ⟨"obtainCommonLocation", none⟩]

@[req "REQ-38331-5.3.13.2-055" "REQ-38331-5.3.13.2-056" "REQ-38331-5.3.13.2-057"
  "REQ-38331-5.3.13.2-058"]
def scgAndSidelink : List Release :=
  [⟨"SCG deactivation", some "T346i"⟩, ⟨"referenceTimePreferenceReporting", none⟩,
    ⟨"sl-AssistanceConfigNR", none⟩]

@[req "REQ-38331-5.3.13.2-059" "REQ-38331-5.3.13.2-060" "REQ-38331-5.3.13.2-061"
  "REQ-38331-5.3.13.2-062"]
def musim : List Release :=
  [⟨"musim-GapAssistanceConfig", some "T346h"⟩, ⟨"musim-GapConfig", none⟩,
    ⟨"musim-GapPriorityAssistanceConfig", none⟩, ⟨"musim-LeaveAssistanceConfig", none⟩]

@[req "REQ-38331-5.3.13.2-063" "REQ-38331-5.3.13.2-064" "REQ-38331-5.3.13.2-065"
  "REQ-38331-5.3.13.2-066"]
def capabilityAndRelaxation : List Release :=
  [⟨"musim-CapabilityRestrictionConfig", some "T346n"⟩, ⟨"propDelayDiffReportConfig", none⟩,
    ⟨"ul-GapFR2-PreferenceConfig", none⟩, ⟨"rrm-MeasRelaxationReportingConfig", none⟩]

@[req "REQ-38331-5.3.13.2-067" "REQ-38331-5.3.13.2-068" "REQ-38331-5.3.13.2-069"
  "REQ-38331-5.3.13.2-070"]
def multiRxAndTraffic : List Release :=
  [⟨"multiRx-PreferenceReportingConfigFR2", some "T346m"⟩,
    ⟨"aerial-FlightPathAvailabilityConfig", none⟩,
    ⟨"ul-TrafficInfoReportingConfig", some "T346l"⟩, ⟨"applicabilityReportConfig", none⟩]

@[req "REQ-38331-5.3.13.2-071" "REQ-38331-5.3.13.2-072" "REQ-38331-5.3.13.2-073"
  "REQ-38331-5.3.13.2-074"]
def dataCollectionAndGaps : List Release :=
  [⟨"dataCollectionPreferenceConfig", none⟩, ⟨"assisted-SSB-MTC-MG-Config", none⟩,
    ⟨"gapOccasionCancelRatioReportConfig", some "T346o"⟩]

@[req "REQ-38331-5.3.13.2-075" "REQ-38331-5.3.13.2-090" "REQ-38331-5.3.13.2-091"
  "REQ-38331-5.3.13.2-092"]
def sweepingAndSuccess : List Release :=
  [⟨"fbs-PreferenceReportingConfig", some "T346q"⟩, ⟨"successHO-Config", none⟩,
    ⟨"successPSCell-Config of the PCell", none⟩, ⟨"successPSCell-Config of the PSCell", none⟩]

@[req "REQ-38331-5.3.13.2-093" "REQ-38331-5.3.13.2-094"]
def lpwus : List Release := [⟨"lpwus-OffsetPreferenceConfig", some "T346p"⟩]

/-- Every release of assistance configurations the clause lists. -/
def released : List Release :=
  delayAndOverheating ++ idcAndDrx ++ carriersAndLayers ++ offsetsAndRlm ++ bfdAndRelease
    ++ locationLists ++ scgAndSidelink ++ musim ++ capabilityAndRelaxation ++ multiRxAndTraffic
    ++ dataCollectionAndGaps ++ sweepingAndSuccess ++ lpwus

theorem each_config_released_once : (released.map (·.config)).Nodup := by decide

theorem each_timer_stopped_once : (released.filterMap (·.timer)).Nodup := by decide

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
@[req "REQ-38331-5.3.13.2-083" "REQ-38331-5.3.13.2-084" "REQ-38331-5.3.13.2-085"
  "REQ-38331-5.3.13.2-086"]
def timer (s : Start) : String := if s.sdtAllowed then "T319a" else "T319"

@[req "REQ-38331-5.3.13.2-087" "REQ-38331-5.3.13.2-088" "REQ-38331-5.3.13.2-095"]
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
