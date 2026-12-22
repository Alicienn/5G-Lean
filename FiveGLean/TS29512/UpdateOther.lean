/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.UpdateFeatures

/-!
# TS 29.512 clauses 4.2.3.26 to 4.2.3.34: policy decision errors and other updates
-/

namespace FiveGLean.TS29512

/-! ## Policy decision and condition data errors (4.2.3.26) -/

/-- A change of a policy decision or condition data not referred to by any rule. -/
inductive DecisionChange where
  | add (id : String) | modify (id : String) | remove (id : String)
  deriving DecidableEq, Repr

def DecisionChange.id : DecisionChange → String
  | .add i | .modify i | .remove i => i

/-- Whether storing a change fails; the removal never does. -/
@[req "REQ-29512-4.2.3.26.1-007" "REQ-29512-4.2.3.26.2-009"]
def decisionFails (fails : String → Bool) : DecisionChange → Bool
  | .remove _ => false
  | c => fails c.id

theorem decisionFails_remove (fails : String → Bool) (i : String) :
    decisionFails fails (.remove i) = false := rfl

/-- The answer of the SMF about failed decisions. -/
inductive DecisionAnswer where
  | ok
  /-- 200 with failure codes only. -/
  | failureCodes (failed : List String)
  /-- 200 with a "PartialSuccessReport" of cause "POL_DEC_ERROR". -/
  | partialSuccess (failed : List String) (invalidDetails : List String)
  /-- 400 with an "ErrorReport" holding "polDecFailureReports". -/
  | errorReport (failed : List String) (cause : Option FailureCause)
      (invalidDetails : List String)
  deriving DecidableEq, Repr

/-- Without "ExtPolicyDecisionErrorHandling": failure codes when nothing else is
to be reported, a partial success report when rules also partly failed, and an
error report when the request is rejected. -/
@[req "REQ-29512-4.2.3.26.1-001" "REQ-29512-4.2.3.26.1-002" "REQ-29512-4.2.3.26.1-003"
  "REQ-29512-4.2.3.26.1-004"]
def decisionAnswerBase (failed : List String) (otherPartial reject : Bool) : DecisionAnswer :=
  if failed.isEmpty then .ok
  else if reject then .errorReport failed none []
  else if otherPartial then .partialSuccess failed []
  else .failureCodes failed

/-- With "ExtPolicyDecisionErrorHandling": partial success or rejection with
"polDecFailureReports" and optionally "invalidPolicyDecs". -/
@[req "REQ-29512-4.2.3.26.2-001" "REQ-29512-4.2.3.26.2-002" "REQ-29512-4.2.3.26.2-003"
  "REQ-29512-4.2.3.26.2-004"]
def decisionAnswerExt (failed details : List String) (reject : Bool) : DecisionAnswer :=
  if failed.isEmpty then .ok
  else if reject then .errorReport failed none details
  else .partialSuccess failed details

/-- With "Ext2PolicyDecisionErrorHandling", a request holding only decisions, all
faulty, is rejected with cause "POL_DEC_ERROR". -/
@[req "REQ-29512-4.2.3.26.2-005" "REQ-29512-4.2.3.2-018"]
def onlyDecisionsFaulty (f : Features) (hasRules : Bool) (provided failed : List String) :
    Option DecisionAnswer :=
  if f.has "Ext2PolicyDecisionErrorHandling" && !hasRules && !provided.isEmpty &&
      provided.all failed.contains then
    some (.errorReport failed (some .polDecError) [])
  else none

/-- Reporting failed decisions: partial success keeps 200, the failed decisions
travel with rule reports when "PolicyDecisionErrorHandling" is supported, and
with "ExtPolicyDecisionErrorHandling" their invalid parameters too. -/
@[req "REQ-29512-4.2.3.2-016" "REQ-29512-4.2.3.2-017" "REQ-29512-4.2.3.2-023"]
def decisionReportContent (f : Features) (failed details : List String) :
    List String × List String :=
  if f.has "PolicyDecisionErrorHandling" then
    (failed, if f.has "ExtPolicyDecisionErrorHandling" then details else [])
  else ([], [])

/-- What the PCF holds about the decisions stored in the SMF, after an answer to
a request with the given changes. -/
@[req "REQ-29512-4.2.3.26.1-005" "REQ-29512-4.2.3.26.2-007"]
def pcfViewAfterFailure (stored : List String) (changes : List DecisionChange)
    (failed : List String) : List String :=
  let kept := stored.filter fun i => !failed.contains i
  kept.filter (fun i => !changes.any fun c => c == .remove i) ++
    (changes.filterMap fun c => match c with
      | .add i => if failed.contains i then none else some i
      | _ => none)

/-- A rejection without "polDecFailureReports" removes every decision of the
request from the PCF view of the SMF. -/
@[req "REQ-29512-4.2.3.26.1-006" "REQ-29512-4.2.3.26.2-008"]
def pcfViewAfterSilentReject (stored : List String) (changes : List DecisionChange) :
    List String :=
  stored.filter fun i => !(changes.map DecisionChange.id).contains i

/-- With the extended handling, a failed new decision is not installed, a failed
modification leaves it unmodified, and removals are applied. -/
@[req "REQ-29512-4.2.3.26.2-006" "REQ-29512-4.2.3.26.2-010" "REQ-29512-4.2.3.26.2-011"
  "REQ-29512-4.2.3.26.2-012"]
def pcfVersions (stored : List (String × Nat)) (fails : String → Bool) (newVersion : Nat) :
    DecisionChange → List (String × Nat)
  | .add i => if fails i then stored else (i, newVersion) :: stored
  | .modify i =>
    if fails i then stored else (i, newVersion) :: stored.filter (·.1 != i)
  | .remove i => stored.filter (·.1 != i)

theorem pcfVersions_failed (stored fails v i) (h : fails i = true) :
    pcfVersions stored fails v (.add i) = stored ∧
    pcfVersions stored fails v (.modify i) = stored := by
  simp [pcfVersions, h]

/-! ## Data rate, slice usage and offloading (4.2.3.27, .28, .30 to .32) -/

/-- On a PCF initiated change of Session-AMBR or a GBR rule, the PCF may check
the slice (`checkSlice`), and then applies slice data rate control to a
controlled one; it may also apply group control (`applyGroup`). -/
@[req "REQ-29512-4.2.3.27-001" "REQ-29512-4.2.3.27-002" "REQ-29512-4.2.3.28-001"]
def updateRateControl (checkSlice applyGroup : Bool) (sliceControlled : String → Bool) (groupCaps : String → Option Ambr)
    (c : SmPolicyContextData) (wanted : Ambr) (sliceCap : Ambr) : Ambr :=
  let a := if checkSlice && c.sliceInfo.any sliceControlled then wanted.cap sliceCap
    else wanted
  if applyGroup then (c.interGrpIds.filterMap groupCaps).foldl Ambr.cap a else a

/-- Slice usage control information may be provisioned, updated or removed. -/
@[req "REQ-29512-4.2.3.30-001" "REQ-29512-4.2.3.30-002"]
def updateSliceUsage (f : Features) (timer : String → Option Nat)
    (c : SmPolicyContextData) (current : Option Nat) : Option Nat :=
  if f.has "NetSliceUsageCtrl" then c.sliceInfo.bind timer else current

/-- The VPLMN specific offloading policy may be changed for a UE that indicated
HR-SBO for the current VPLMN. -/
@[req "REQ-29512-4.2.3.31-001" "REQ-29512-4.2.3.31-002"]
def updateVplmnOffload (f : Features) (previousInd : Bool) (infos : List String)
    (dlAmbr : Option Nat) : Option (List String × Option Nat) :=
  if f.has "HR-SBO" && previousInd then some (infos, dlAmbr) else none

/-- The Local Offloading Management Policy may be changed for a non-roaming UE
that indicated it. -/
@[req "REQ-29512-4.2.3.32-001"]
def updateLocalOffload (f : Features) (roaming previousInd : Bool)
    (infos : List (String × Option String)) : Option (List (String × Option String)) :=
  if f.has "LocalOffloading" && !roaming && previousInd then some infos else none

/-! ## Non-3GPP devices and health monitoring (4.2.3.33, .34) -/

/-- On updated or removed Non-3GPP device information the PCF checks its rules
and updates or removes the impacted ones. -/
@[req "REQ-29512-4.2.3.33-001" "REQ-29512-4.2.3.33-002"]
def non3gppDeviceChange (f : Features) (impacted : PccRule → Bool)
    (update : PccRule → Option PccRule) (rules : List PccRule) : List (RuleChange PccRule) :=
  if f.has "Non3gppDevice" then
    (rules.filter impacted).map fun r => match update r with
      | some r' => .provision r'
      | none => .remove r.pccRuleId
  else []

/-- The SMF updates the QoS rules towards the UE and the N4 rules in the UPF. -/
@[req "REQ-29512-4.2.3.33-003"]
def smfDeviceEnforcement (changes : List (RuleChange PccRule)) : List EnforcementTarget :=
  if changes.isEmpty then [] else [.ue, .upf]

/-- The health monitoring request of the PCF. -/
@[req "REQ-29512-4.2.3.34-001"]
def healthRequest (f : Features) (consumerRequested : Bool) : Option String :=
  if f.has "CnHealthMonitor" && consumerRequested then some "REST_REQUEST" else none

/-- State of the PDU session at the SMF when the health is checked. -/
inductive SessionRecovery where
  | beingRestored | present | unknown
  deriving DecidableEq, Repr

/-- Answer of the SMF: a restoration in progress is prioritized and reported as
triggered, an existing session as not triggered, and a lost one as
"POLICY_CONTEXT_NOT_FOUND" with 404. -/
@[req "REQ-29512-4.2.3.34-002" "REQ-29512-4.2.3.34-003" "REQ-29512-4.2.3.34-004"
  "REQ-29512-4.2.3.34-005"]
def healthAnswer : SessionRecovery → Nat × String
  | .beingRestored => (200, "REST_TRIGGERED")
  | .present => (200, "REST_NOT_TRIGGERED")
  | .unknown => (404, "POLICY_CONTEXT_NOT_FOUND")

end FiveGLean.TS29512
