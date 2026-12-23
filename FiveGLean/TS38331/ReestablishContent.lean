/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.7.3: preparing reestablishment on a selected cell

When the selected cell allows an LTM recovery the UE switches to it; otherwise
it strips the dedicated configuration, cleans the conditional state, applies the
defaults and sends the reestablishment request.
-/

namespace FiveGLean.TS38331.ReestablishContent

open FiveGLean.Spec

/-! ## LTM recovery -/

inductive Failure where
  | radioLink
  | syncFailureOfLtmSwitch (candidateSecurityId : Option Nat)
  deriving Repr, DecidableEq

structure Recovery where
  failure : Failure := .radioLink
  /-- The security identity of the selected cell, and the stored one. -/
  cellSecurityId : Option Nat := none
  storedSecurityId : Option Nat := none
  deriving Repr, DecidableEq

/-- LTM recovery is allowed when the keys need no change: no identity on either
side, or the same identity as the one in use (after a radio link failure) or as
the failed candidate (after a sync failure). -/
@[req "REQ-38331-5.3.7.3-023" "REQ-38331-5.3.7.3-024"]
def keepsSecurity (r : Recovery) : Bool :=
  r.cellSecurityId.isNone && r.storedSecurityId.isNone ||
    match r.failure with
    | .radioLink => r.cellSecurityId.isSome && r.cellSecurityId == r.storedSecurityId
    | .syncFailureOfLtmSwitch c => r.cellSecurityId.isSome && r.cellSecurityId == c

@[req "REQ-38331-5.3.7.3-025"]
def recoveryAction (r : Recovery) : String :=
  if keepsSecurity r then "LTM cell switch (5.3.5.18.6)" else "reestablishment"

/-- A cell with a security identity is not used for recovery when the UE has
another one in use. -/
theorem different_identity_reestablishes (r : Recovery) (a b : Nat) (h : r.failure = .radioLink)
    (hc : r.cellSecurityId = some a) (hs : r.storedSecurityId = some b) (k : a ≠ b) :
    recoveryAction r = "reestablishment" := by
  simp [recoveryAction, keepsSecurity, h, hc, hs, k]

/-! ## Stripping the dedicated configuration -/

structure Release where
  config : String
  timer : Option String := none
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.3-026" "REQ-38331-5.3.7.3-027" "REQ-38331-5.3.7.3-028"
  "REQ-38331-5.3.7.3-031"]
def cellReleases (mrDc : Bool) : List String :=
  ["reset MAC", "spCellConfig", "MCG SCells"] ++ if mrDc then ["MR-DC (5.3.5.10)"] else []

@[req "REQ-38331-5.3.7.3-029" "REQ-38331-5.3.7.3-030" "REQ-38331-5.3.7.3-032"
  "REQ-38331-5.3.7.3-033"]
def budgetAndIdc : List Release :=
  [⟨"delayBudgetReportingConfig", some "T342"⟩, ⟨"overheatingAssistanceConfig", some "T345"⟩,
    ⟨"idc-AssistanceConfig", none⟩, ⟨"btNameList", none⟩]

@[req "REQ-38331-5.3.7.3-034" "REQ-38331-5.3.7.3-035" "REQ-38331-5.3.7.3-036"
  "REQ-38331-5.3.7.3-037"]
def namesAndDrx : List Release :=
  [⟨"wlanNameList", none⟩, ⟨"sensorNameList", none⟩, ⟨"drx-PreferenceConfig", some "T346a"⟩,
    ⟨"maxBW-PreferenceConfig", some "T346b"⟩]

@[req "REQ-38331-5.3.7.3-038" "REQ-38331-5.3.7.3-039" "REQ-38331-5.3.7.3-040"
  "REQ-38331-5.3.7.3-041"]
def carriersOffsetsRlm : List Release :=
  [⟨"maxCC-PreferenceConfig", some "T346c"⟩, ⟨"maxMIMO-LayerPreferenceConfig", some "T346d"⟩,
    ⟨"minSchedulingOffsetPreferenceConfig", some "T346e"⟩,
    ⟨"rlm-RelaxationReportingConfig", some "T346j"⟩]

@[req "REQ-38331-5.3.7.3-042" "REQ-38331-5.3.7.3-043" "REQ-38331-5.3.7.3-044"
  "REQ-38331-5.3.7.3-045"]
def bfdReleaseSib : List Release :=
  [⟨"bfd-RelaxationReportingConfig", some "T346k"⟩, ⟨"releasePreferenceConfig", some "T346f"⟩,
    ⟨"onDemandSIB-Request", some "T350"⟩, ⟨"referenceTimePreferenceReporting", none⟩]

@[req "REQ-38331-5.3.7.3-046" "REQ-38331-5.3.7.3-047" "REQ-38331-5.3.7.3-048"
  "REQ-38331-5.3.7.3-049"]
def sidelinkLocationScg : List Release :=
  [⟨"sl-AssistanceConfigNR", none⟩, ⟨"obtainCommonLocation", none⟩,
    ⟨"scg-DeactivationPreferenceConfig", some "T346i"⟩,
    ⟨"musim-GapAssistanceConfig", some "T346h"⟩]

@[req "REQ-38331-5.3.7.3-050" "REQ-38331-5.3.7.3-051" "REQ-38331-5.3.7.3-052"
  "REQ-38331-5.3.7.3-053"]
def musimAndDelay : List Release :=
  [⟨"musim-GapPriorityAssistanceConfig", none⟩, ⟨"musim-LeaveAssistanceConfig", none⟩,
    ⟨"musim-CapabilityRestrictionConfig", some "T346n"⟩, ⟨"propDelayDiffReportConfig", none⟩]

@[req "REQ-38331-5.3.7.3-054" "REQ-38331-5.3.7.3-055" "REQ-38331-5.3.7.3-056"
  "REQ-38331-5.3.7.3-057"]
def gapAndFr22 : List Release :=
  [⟨"ul-GapFR2-PreferenceConfig", none⟩, ⟨"rrm-MeasRelaxationReportingConfig", none⟩,
    ⟨"maxBW-PreferenceConfigFR2-2", none⟩, ⟨"maxMIMO-LayerPreferenceConfigFR2-2", none⟩]

@[req "REQ-38331-5.3.7.3-058" "REQ-38331-5.3.7.3-059" "REQ-38331-5.3.7.3-060"
  "REQ-38331-5.3.7.3-061"]
def offsetMultiRxFlight : List Release :=
  [⟨"minSchedulingOffsetPreferenceConfigExt", none⟩,
    ⟨"multiRx-PreferenceReportingConfigFR2", some "T346m"⟩,
    ⟨"aerial-FlightPathAvailabilityConfig", none⟩,
    ⟨"ul-TrafficInfoReportingConfig", some "T346l"⟩]

@[req "REQ-38331-5.3.7.3-062" "REQ-38331-5.3.7.3-063" "REQ-38331-5.3.7.3-064"
  "REQ-38331-5.3.7.3-065"]
def lpwusAndLogging : List Release :=
  [⟨"lpwus-OffsetPreferenceConfig", some "T346p"⟩,
    ⟨"gapOccasionCancelRatioReportConfig", some "T346o"⟩,
    ⟨"loggedDataCollectionAssistanceConfig", none⟩, ⟨"logged CSI measurement entries", none⟩]

@[req "REQ-38331-5.3.7.3-066" "REQ-38331-5.3.7.3-067" "REQ-38331-5.3.7.3-068"
  "REQ-38331-5.3.7.3-069"]
def applicabilityAndSweeping : List Release :=
  [⟨"applicabilityReportConfig", none⟩, ⟨"dataCollectionPreferenceConfig", none⟩,
    ⟨"assisted-SSB-MTC-MG-Config", none⟩, ⟨"fbs-PreferenceReportingConfig", some "T346q"⟩]

def assistanceReleases : List Release :=
  budgetAndIdc ++ namesAndDrx ++ carriersOffsetsRlm ++ bfdReleaseSib ++ sidelinkLocationScg
    ++ musimAndDelay ++ gapAndFr22 ++ offsetMultiRxFlight ++ lpwusAndLogging
    ++ applicabilityAndSweeping

theorem releases_distinct : (assistanceReleases.map (·.config)).Nodup := by decide

/-! ## Common steps -/

@[req "REQ-38331-5.3.7.3-070"]
def suspendBearers : String := "suspend RBs and BH RLC channels except SRB0 and broadcast MRBs"

structure MeasId where
  id : Nat
  object : Nat
  report : Nat
  condTrigger : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.7.3-075"]
def keptIds (ids : List MeasId) : List MeasId := ids.filter (!·.condTrigger)

@[req "REQ-38331-5.3.7.3-073"]
def removedReports (ids : List MeasId) : List Nat := (ids.filter (·.condTrigger)).map (·.report)

@[req "REQ-38331-5.3.7.3-074"]
def removedObjects (ids : List MeasId) : List Nat :=
  (ids.filter fun m => m.condTrigger &&
    ids.all fun k => k.object != m.object || k.condTrigger).map (·.object)

theorem ordinary_ids_survive (ids : List MeasId) (m : MeasId) (h : m ∈ ids)
    (k : m.condTrigger = false) : m ∈ keptIds ids := by
  simp [keptIds, h, k]

@[req "REQ-38331-5.3.7.3-071" "REQ-38331-5.3.7.3-072" "REQ-38331-5.3.7.3-076"
  "REQ-38331-5.3.7.3-077"]
def conditionalCleanup : List String :=
  ["remove MCG VarConditionalReconfig", "release LTM configuration",
    "remove servingSecurityCellSetId", "release PC5 RLC entity for SL-RLC0"]

@[req "REQ-38331-5.3.7.3-078" "REQ-38331-5.3.7.3-079" "REQ-38331-5.3.7.3-080"
  "REQ-38331-5.3.7.3-081"]
def defaults : List String :=
  ["start T301", "default L1 parameters not given by SIB1", "default MAC cell group",
    "CCCH configuration"]

@[req "REQ-38331-5.3.7.3-082" "REQ-38331-5.3.7.3-083"]
def send : List String := ["timeAlignmentTimerCommon of SIB1", "RRCReestablishmentRequest"]

structure Config where
  conditional : Bool := false
  ltm : Bool := false
  mrDc : Bool := false
  deriving Repr, DecidableEq

/-- The dedicated configuration is stripped here only when a conditional or LTM
attempt had kept it for this point. -/
def prepare (c : Config) : List String :=
  (if c.conditional || c.ltm then
      cellReleases c.mrDc ++ assistanceReleases.map (·.config) ++ [suspendBearers]
    else [])
    ++ conditionalCleanup ++ defaults ++ send

theorem request_always_sent (c : Config) : "RRCReestablishmentRequest" ∈ prepare c := by
  simp [prepare, send]

/-! ## Examples -/

#guard keepsSecurity {} = true
#guard recoveryAction { failure := .syncFailureOfLtmSwitch (some 2), cellSecurityId := some 2 } =
  "LTM cell switch (5.3.5.18.6)"
#guard (prepare {}).head? = some "remove MCG VarConditionalReconfig"

end FiveGLean.TS38331.ReestablishContent
