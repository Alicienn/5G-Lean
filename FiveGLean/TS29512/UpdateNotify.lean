/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Create

/-!
# TS 29.512 clauses 4.2.3.2, 4.2.3.3, 4.2.3.16 and 4.2.3.20: UpdateNotify

The PCF notifies the SMF; the SMF validates and installs what it receives and
answers with success, partial success or an error report. Whether a rule can be
installed is a parameter of the SMF model.
-/

namespace FiveGLean.TS29512

/-- The "failureCause" values of a partial success or error report. -/
inductive FailureCause where
  | pccRuleEvent | pccQosFlowEvent | rulePermanentError | ruleTemporaryError | polDecError
  deriving DecidableEq, Repr

/-- Status of a rule in a report. -/
inductive RuleStatus where
  | active | inactive
  deriving DecidableEq, Repr

/-- Why the SMF could not install or modify a rule. -/
structure RuleFailure where
  failureCode : String
  /-- Whether the failure also has an impact on the already installed rule. -/
  affectsExisting : Bool := false
  temporary : Bool := false
  /-- Whether the failure is an event of the QoS flow rather than of the rule. -/
  qosFlowEvent : Bool := false
  deriving DecidableEq, Repr

/-- A "RuleReport" or "SessionRuleReport" instance. -/
structure RuleReport where
  ruleIds : List String
  ruleStatus : RuleStatus
  failureCode : String
  contVers : List Nat := []
  deriving DecidableEq, Repr

/-- A session rule, identified by its "sessRuleId". -/
structure SessRule where
  sessRuleId : String
  sessAmbr : Option Ambr := none
  authDefQos : Option DefaultQos := none
  deriving DecidableEq, Repr

/-- A change of a rule: provisioning (installation or modification) or removal. -/
inductive RuleChange (α : Type) where
  | provision (rule : α) (contVer : Option Nat := none)
  | remove (id : String)
  deriving Repr, DecidableEq

/-- The "SmPolicyNotification" data structure. -/
structure SmPolicyNotification where
  resourceUri : String
  pccRules : List (RuleChange PccRule) := []
  sessRules : List (RuleChange SessRule) := []
  /-- The provisioned triggers, when the PCF changes them; the empty list removes all. -/
  policyCtrlReqTriggers : Option (List String) := none
  /-- Policy decisions and condition data not referred to by any rule. -/
  decisions : List String := []
  deriving DecidableEq, Repr

/-- The session state of the SMF for one SM Policy Association. -/
structure SmfPolicyState where
  pccRules : List PccRule := []
  sessRules : List SessRule := []
  triggers : List String := []
  /-- Whether a procedure that collides with a policy update is ongoing. -/
  collidingProcedure : Bool := false
  deriving DecidableEq, Repr

/-- Behaviour of the SMF and its network that the model takes as given. -/
structure SmfValidation where
  pccFailure : PccRule → Option RuleFailure
  sessFailure : SessRule → Option RuleFailure := fun _ => none
  /-- Whether the colliding procedure still allows the update to be handled. -/
  safeDuringProcedure : SmPolicyNotification → Bool := fun _ => false
  /-- Whether a policy decision or condition data cannot be stored. -/
  decisionFails : String → Bool := fun _ => false
  /-- Information reported for provisioned triggers ("UeCampingRep"). -/
  campingInfo : List String → String := fun _ => ""

/-- The request URI used by the PCF for an update. -/
@[req "REQ-29512-4.2.3.2-002"]
def updateNotifyUri (notificationUri : String) : String := notificationUri ++ "/update"

/-- The notification of updated policies for one resource. The PCF may send one
on its own initiative, without a request of the SMF. -/
@[req "REQ-29512-4.2.3.2-001" "REQ-29512-4.2.3.2-003" "REQ-29512-4.2.3.2-004"
  "REQ-29512-4.2.3.2-005"]
def buildNotification (uri : String) (pcc : List (RuleChange PccRule))
    (sess : List (RuleChange SessRule)) (triggers : List String) : SmPolicyNotification :=
  { resourceUri := uri, pccRules := pcc, sessRules := sess,
    policyCtrlReqTriggers := if triggers.isEmpty then none else some triggers }

/-! ## Installation of PCC rules (4.2.3.16) -/

/-- Replace or add a rule with the same identifier. -/
def upsertPcc (l : List PccRule) (r : PccRule) : List PccRule :=
  r :: l.filter (·.pccRuleId != r.pccRuleId)

/-- Effect of one change on the installed rules, with the report of a failure.
A failed installation leaves the rule inactive; a failed modification keeps the
active rule unless the failure also affects it; a removal never fails. -/
@[req "REQ-29512-4.2.3.16-003" "REQ-29512-4.2.3.16-004" "REQ-29512-4.2.3.16-005"]
def applyPcc (v : SmfValidation) (rules : List PccRule) :
    RuleChange PccRule → List PccRule × Option RuleReport
  | .remove id => (rules.filter (·.pccRuleId != id), none)
  | .provision r ver =>
    match v.pccFailure r with
    | none => (upsertPcc rules r, none)
    | some f =>
      let existed := rules.any (·.pccRuleId == r.pccRuleId)
      let kept := existed && !f.affectsExisting
      (if kept then rules else rules.filter (·.pccRuleId != r.pccRuleId),
       some { ruleIds := [r.pccRuleId], ruleStatus := if kept then .active else .inactive,
              failureCode := f.failureCode, contVers := ver.toList })

/-- The removal of a PCC rule always succeeds. -/
theorem applyPcc_remove (v : SmfValidation) (rules : List PccRule) (id : String) :
    (applyPcc v rules (.remove id)).2 = none ∧
    ∀ r ∈ (applyPcc v rules (.remove id)).1, r.pccRuleId ≠ id := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp [applyPcc] at hr
  exact hr.2

/-- A failed modification that does not affect the installed rule leaves the
installed rules unchanged. -/
theorem applyPcc_failed_modification {v : SmfValidation} {rules : List PccRule} {r ver f}
    (hf : v.pccFailure r = some f) (ha : f.affectsExisting = false)
    (he : rules.any (·.pccRuleId == r.pccRuleId) = true) :
    (applyPcc v rules (.provision r ver)).1 = rules := by
  simp only [applyPcc, hf, ha, he]
  rfl

/-- Effect of one change of a session rule (4.2.3.20), same principles. -/
@[req "REQ-29512-4.2.3.20-003" "REQ-29512-4.2.3.20-004" "REQ-29512-4.2.3.20-005"
  "REQ-29512-4.2.3.20-006"]
def applySess (v : SmfValidation) (rules : List SessRule) :
    RuleChange SessRule → List SessRule × Option RuleReport
  | .remove id => (rules.filter (·.sessRuleId != id), none)
  | .provision r _ =>
    let others := rules.filter (·.sessRuleId != r.sessRuleId)
    match v.sessFailure r with
    | none => (r :: others, none)
    | some f =>
      let kept := rules.any (·.sessRuleId == r.sessRuleId) && !f.affectsExisting
      (if kept then rules else others,
       some { ruleIds := [r.sessRuleId], ruleStatus := if kept then .active else .inactive,
              failureCode := f.failureCode })

/-- Apply every change in order, collecting the reports. -/
def applyAll {α β : Type} (step : List β → α → List β × Option RuleReport)
    (rules : List β) : List α → List β × List RuleReport
  | [] => (rules, [])
  | c :: cs =>
    let (r1, rep) := step rules c
    let (r2, reps) := applyAll step r1 cs
    (r2, rep.toList ++ reps)

/-! ## The answer of the SMF -/

/-- Response of the SMF to the UpdateNotify request. -/
inductive UpdateResponse where
  /-- 204 No Content. -/
  | noContent
  /-- 200 OK with the "UeCampingRep" structure. -/
  | campingReport (ueCampingRep : String)
  /-- 200 OK with a "PartialSuccessReport". -/
  | partialSuccess (failureCause : FailureCause) (ruleReports sessRuleReports : List RuleReport)
      (ueCampingRep : Option String) (policyDecFailures : List String)
  /-- 400 with an "ErrorReport". -/
  | errorReport (cause : FailureCause) (ruleReports sessRuleReports : List RuleReport)
      (polDecFailures : List String)
  /-- 400 with cause "PENDING_TRANSACTION". -/
  | pendingTransaction
  deriving DecidableEq, Repr

def UpdateResponse.status : UpdateResponse → Nat
  | .noContent => 204
  | .campingReport _ | .partialSuccess .. => 200
  | .errorReport .. | .pendingTransaction => 400

/-- Number of rules that a notification asks to install or modify. -/
def provisionCount {α : Type} (l : List (RuleChange α)) : Nat :=
  l.countP fun c => match c with | .provision .. => true | .remove _ => false

/-- The failure cause: with "SessionRuleErrorHandling" a permanent or temporary
rule error, without it a PCC rule or QoS flow event. -/
@[req "REQ-29512-4.2.3.2-015" "REQ-29512-4.2.3.2-022" "REQ-29512-4.2.3.2-013"
  "REQ-29512-4.2.3.2-020"]
def failureCause (f : Features) (temporary qosFlow : Bool) : FailureCause :=
  if f.has "SessionRuleErrorHandling" then
    if temporary then .ruleTemporaryError else .rulePermanentError
  else if qosFlow then .pccQosFlowEvent else .pccRuleEvent

/-- Choice of the answer from the outcome of the installation: an error report
when every provisioned rule failed, a partial success report when only some did,
and otherwise 200 with the camping information when triggers were provisioned,
or 204. Without "SessionRuleErrorHandling" only PCC rules are considered. -/
@[req "REQ-29512-4.2.3.2-012" "REQ-29512-4.2.3.2-014" "REQ-29512-4.2.3.2-019"
  "REQ-29512-4.2.3.2-021"]
def updateAnswer (f : Features) (provisioned : Nat) (pcc sess : List RuleReport)
    (camping : Option String) (cause : FailureCause) (polDec : List String := []) :
    UpdateResponse :=
  let sess := if f.has "SessionRuleErrorHandling" then sess else []
  if pcc.length + sess.length == 0 then
    if polDec.isEmpty then
      match camping with
      | some c => .campingReport c
      | none => .noContent
    else .partialSuccess .polDecError [] [] camping polDec
  else if pcc.length + sess.length == provisioned then .errorReport cause pcc sess polDec
  else .partialSuccess cause pcc sess camping polDec

/-- Whether some failing provisioned rule has the given property. -/
def anyFailure {α : Type} (failure : α → Option RuleFailure) (p : RuleFailure → Bool)
    (l : List (RuleChange α)) : Bool :=
  l.any fun c => match c with
    | .provision r _ => (failure r).any p
    | .remove _ => false

/-- Processing of an UpdateNotify request by the SMF. Failed policy decisions
are reported with "PolicyDecisionErrorHandling" (clause 4.2.3.26). -/
@[req "REQ-29512-4.2.3.2-007" "REQ-29512-4.2.3.2-008" "REQ-29512-4.2.3.2-011"
  "REQ-29512-4.2.3.2-024"]
def smfUpdateNotify (v : SmfValidation) (f : Features) (s : SmfPolicyState)
    (n : SmPolicyNotification) : SmfPolicyState × UpdateResponse :=
  if s.collidingProcedure && !v.safeDuringProcedure n then (s, .pendingTransaction)
  else
    let (pcc, pccReps) := applyAll (applyPcc v) s.pccRules n.pccRules
    let (sess, sessReps) := applyAll (applySess v) s.sessRules n.sessRules
    let triggers := n.policyCtrlReqTriggers.getD s.triggers
    let camping :=
      match n.policyCtrlReqTriggers with
      | some (t :: ts) => some (v.campingInfo (t :: ts))
      | _ => none
    let sessHandled := f.has "SessionRuleErrorHandling"
    let temporary := anyFailure v.pccFailure (·.temporary) n.pccRules ||
      (sessHandled && anyFailure v.sessFailure (·.temporary) n.sessRules)
    let qosFlow := anyFailure v.pccFailure (·.qosFlowEvent) n.pccRules
    let cause := failureCause f temporary qosFlow
    let provisioned := provisionCount n.pccRules +
      (if sessHandled then provisionCount n.sessRules else 0)
    let polDec :=
      if f.has "PolicyDecisionErrorHandling" then n.decisions.filter v.decisionFails else []
    ({ s with pccRules := pcc, sessRules := sess, triggers := triggers },
     updateAnswer f provisioned pccReps sessReps camping cause polDec)

/-- While a colliding procedure cannot be handled safely nothing changes. -/
theorem smfUpdateNotify_pending {v f s n} (h : s.collidingProcedure = true)
    (hs : v.safeDuringProcedure n = false) :
    smfUpdateNotify v f s n = (s, .pendingTransaction) := by
  simp [smfUpdateNotify, h, hs]

/-- When the reports cover only part of the provisioned rules, the answer is 200. -/
theorem updateAnswer_partial_status {f provisioned pcc sess camping cause polDec}
    (h0 : pcc ≠ []) (hlt : pcc.length + sess.length < provisioned) :
    (updateAnswer f provisioned pcc sess camping cause polDec).status = 200 := by
  have hp : 0 < pcc.length := List.length_pos_iff.2 h0
  have hs : (if f.has "SessionRuleErrorHandling" then sess else []).length ≤ sess.length := by
    split <;> simp
  unfold updateAnswer
  generalize (if f.has "SessionRuleErrorHandling" then sess else []) = s' at hs ⊢
  have h1 : (pcc.length + s'.length == 0) = false := beq_eq_false_iff_ne.2 (by omega)
  have h2 : (pcc.length + s'.length == provisioned) = false := beq_eq_false_iff_ne.2 (by omega)
  simp [h1, h2, UpdateResponse.status]

/-- Only one "PartialSuccessReport" instance carries the camping report when
several failure causes need several instances. -/
@[req "REQ-29512-4.2.3.2-025"]
def partialReports (causes : List FailureCause) (camping : Option String) :
    List (FailureCause × Option String) :=
  match causes with
  | [] => []
  | c :: cs => (c, camping) :: cs.map fun x => (x, none)

theorem partialReports_one_camping (causes : List FailureCause) (camping : Option String) :
    ((partialReports causes camping).countP fun p => p.2.isSome) ≤ 1 := by
  cases causes with
  | nil => simp [partialReports]
  | cons c cs =>
    have h : ((cs.map fun x => (x, (none : Option String))).countP fun p => p.2.isSome) = 0 := by
      induction cs <;> simp_all
    simp only [partialReports, List.countP_cons, h]
    split <;> omega

/-! ## Reports and the reaction of the PCF (4.2.3.16, 4.2.3.20) -/

/-- Each report identifies the failed rule and its failure code. -/
@[req "REQ-29512-4.2.3.16-001" "REQ-29512-4.2.3.16-002" "REQ-29512-4.2.3.20-001"
  "REQ-29512-4.2.3.20-002"]
def reportedRuleIds (reports : List RuleReport) : List String := reports.flatMap (·.ruleIds)

/-- "contVers" is reported when "RuleVersioning" is supported and the PCF gave "contVer". -/
@[req "REQ-29512-4.2.3.16-008"]
def reportContVers (f : Features) (contVer : Option Nat) (r : RuleReport) : RuleReport :=
  { r with contVers := if f.has "RuleVersioning" then contVer.toList else [] }

/-- What the PCF may do with a failed rule. -/
inductive PcfRuleAction where
  | retain | reinstall | modify | remove | other
  deriving DecidableEq, Repr

/-- The PCF chooses its action from the failure code and the content version:
any choice is allowed, given by its policy. -/
@[req "REQ-29512-4.2.3.16-007" "REQ-29512-4.2.3.16-009" "REQ-29512-4.2.3.20-008"]
def pcfReaction (policy : String → Option Nat → PcfRuleAction) (r : RuleReport) :
    PcfRuleAction :=
  policy r.failureCode r.contVers.head?

/-- The SMF keeps the removals that it could not yet carry out towards the UE
and conducts them when possible. -/
@[req "REQ-29512-4.2.3.16-006" "REQ-29512-4.2.3.20-007"]
def conductPendingRemovals (ueReachable : Bool) (pending : List String) :
    List String × List String :=
  if ueReachable then (pending, []) else ([], pending)

/-! ## Termination request (4.2.3.3) -/

/-- The "TerminationNotification" data structure. -/
structure TerminationNotification where
  resourceUri : String
  cause : String
  deriving DecidableEq, Repr

/-- URI and content of the termination request. -/
@[req "REQ-29512-4.2.3.3-003" "REQ-29512-4.2.3.3-004" "REQ-29512-4.2.3.3-005"
  "REQ-29512-4.2.3.3-006"]
def terminationRequest (notificationUri resourceUri cause : String) :
    String × TerminationNotification :=
  (notificationUri ++ "/terminate", { resourceUri := resourceUri, cause := cause })

/-- Circumstances in which the PCF may request termination: its own policy, or
a received report such as a reached data usage quota. -/
@[req "REQ-29512-4.2.3.3-001" "REQ-29512-4.2.3.3-002"]
def pcfRequestsTermination (policyDecides : Bool) (quotaReached terminateOnQuota : Bool) :
    Bool :=
  policyDecides || (quotaReached && terminateOnQuota)

/-- Answer of the SMF to a notification it can redirect or must refuse. -/
inductive NotifyAck where
  | noContent
  | redirect (location : String)
  | error (status : Nat)
  deriving DecidableEq, Repr

/-- Error and redirection handling common to both notifications. -/
@[req "REQ-29512-4.2.3.2-009" "REQ-29512-4.2.3.2-010" "REQ-29512-4.2.3.3-009"
  "REQ-29512-4.2.3.3-010"]
def notifyError (f : Features) (redirectTo : Option String) (failure : Option Nat) :
    Option NotifyAck :=
  match redirectTo, f.has "ES3XX" with
  | some uri, true => some (.redirect uri)
  | _, _ => failure.map .error

/-- The SMF accepts a termination request with 204, after which it invokes the
Delete operation of clause 4.2.5 and releases the PDU session. -/
@[req "REQ-29512-4.2.3.3-007" "REQ-29512-4.2.3.3-008"]
def smfTerminate (f : Features) (redirectTo : Option String) (failure : Option Nat) :
    NotifyAck × List String :=
  match notifyError f redirectTo failure with
  | some a => (a, [])
  | none => (.noContent, ["Npcf_SMPolicyControl_Delete", "release PDU session"])

end FiveGLean.TS29512
