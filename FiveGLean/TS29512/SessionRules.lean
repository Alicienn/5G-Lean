/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.ConditionedRules
import FiveGLean.TS29512.CreatePolicy

/-!
# TS 29.512 clauses 4.2.6.3 and 4.2.6.4: session rules and policy control
request triggers
-/

namespace FiveGLean.TS29512

/-! ## Operations on session rules (4.2.6.3.1) -/

/-- A session rule with its references and its condition. -/
structure SessionRuleData where
  sessRuleId : String
  authSessAmbr : Option Ambr := none
  authDefQos : Option DefaultQos := none
  refUmData : Option String := none
  refUmN3gData : Option String := none
  refCondData : Option String := none
  deriving DecidableEq, Repr

/-- An operation on session rules. -/
inductive SessRuleOperation where
  | provide (rule : SessionRuleData)
  | remove (id : String)
  deriving DecidableEq, Repr

/-- The "sessRules" map entry: a value installs or modifies, "NULL" removes. -/
@[req "REQ-29512-4.2.6.3.1-001" "REQ-29512-4.2.6.3.1-002" "REQ-29512-4.2.6.3.1-003"
  "REQ-29512-4.2.6.3.1-004"]
def sessRulesEntry : SessRuleOperation → String × Option SessionRuleData
  | .provide r => (r.sessRuleId, some r)
  | .remove id => (id, none)

/-- A new session rule authorizes what was received: the Session-AMBR and the
default QoS, with the condition and usage monitoring references; non-3GPP usage
monitoring needs "ATSSS". -/
@[req "REQ-29512-4.2.6.3.1-005" "REQ-29512-4.2.6.3.1-006" "REQ-29512-4.2.6.3.1-007"
  "REQ-29512-4.2.6.3.1-008"]
def newSessionRule (f : Features) (p : SessionPolicy) (id : String) (subsAmbr : Option Ambr)
    (subsDefQos : Option DefaultQos) (um umN3g cond : Option String) : SessionRuleData :=
  { sessRuleId := id
    authSessAmbr := subsAmbr.map (authorizeSessAmbr p none)
    authDefQos := subsDefQos.map (authorizeDefQos p f none)
    refUmData := um
    refUmN3gData := if f.has "ATSSS" then umN3g else none
    refCondData := cond }

@[req "REQ-29512-4.2.6.3.1-010" "REQ-29512-4.2.6.3.1-012"]
theorem newSessionRule_refs (f p id a q um n c) (h : f.has "ATSSS" = false) :
    (newSessionRule f p id a q um n c).refUmN3gData = none ∧
    (newSessionRule f p id a q um n c).refCondData = c := by
  simp [newSessionRule, h]

/-- The referred decisions of a session rule. -/
def SessionRuleData.refs (r : SessionRuleData) : List DataRef :=
  r.refUmData.toList.map (DataRef.mk .umDecs) ++ r.refUmN3gData.toList.map (DataRef.mk .umDecs) ++
    r.refCondData.toList.map (DataRef.mk .conds)

/-- Those not provided before are included in the decision. -/
@[req "REQ-29512-4.2.6.3.1-009" "REQ-29512-4.2.6.3.1-011" "REQ-29512-4.2.6.3.1-013"]
def sessDataToInclude (provided : List DataRef) (r : SessionRuleData) : List DataRef :=
  r.refs.filter fun d => !provided.contains d

/-- A modification gives the changed attributes; the others remain. -/
@[req "REQ-29512-4.2.6.3.1-014" "REQ-29512-4.2.6.3.1-015" "REQ-29512-4.2.6.3.1-016"
  "REQ-29512-4.2.6.3.1-017"]
def modifySessionRule (ambr : AttrChange Ambr) (um cond : AttrChange String)
    (r : SessionRuleData) : SessionRuleData :=
  { r with authSessAmbr := applyAttr r.authSessAmbr ambr,
           refUmData := applyAttr r.refUmData um,
           refCondData := applyAttr r.refCondData cond }

theorem modifySessionRule_keeps (r : SessionRuleData) :
    modifySessionRule none none none r = r := rfl

/-! ## Conditioned session rules (4.2.6.3.2) -/

/-- The conditions of a session rule: an activation time, or an access type with
an optional RAT type. -/
structure SessCondition where
  activationTime : Option Nat := none
  accessType : Option AccessType := none
  ratType : Option String := none
  deriving DecidableEq, Repr

/-- A provisioned session rule with its condition. -/
structure CondSessionRule where
  rule : SessionRuleData
  cond : SessCondition := {}
  deriving DecidableEq, Repr

def CondSessionRule.conditioned (r : CondSessionRule) : Bool :=
  r.cond.activationTime.isSome || r.cond.accessType.isSome || r.cond.ratType.isSome

/-- At most four conditioned session rules, all referring to the same usage
monitoring data as the unconditioned ones. -/
@[req "REQ-29512-4.2.6.3.2.1-001" "REQ-29512-4.2.6.3.2.1-002" "REQ-29512-4.2.6.3.2.1-003"]
def validSessRules (l : List CondSessionRule) : Bool :=
  decide ((l.filter (·.conditioned)).length ≤ 4) &&
    l.all fun r => l.all fun s => r.rule.refUmData == s.rule.refUmData &&
      r.rule.refUmN3gData == s.rule.refUmN3gData

/-- The condition of a time conditioned rule has an activation time and no
deactivation time; access conditions need "AccessTypeCondition". -/
@[req "REQ-29512-4.2.6.3.2.1-004" "REQ-29512-4.2.6.3.2.1-005"]
def sessCondition (f : Features) (activation : Option Nat) (access : Option AccessType)
    (rat : Option String) : SessCondition :=
  if f.has "AccessTypeCondition" then
    { activationTime := activation, accessType := access, ratType := rat }
  else { activationTime := activation }

/-- Rules with and without time condition differ only in the authorized
Session-AMBR and default QoS. -/
@[req "REQ-29512-4.2.6.3.2.1-006"]
def differOnlyInAuthorized (a b : SessionRuleData) : Bool :=
  a.refUmData == b.refUmData && a.refUmN3gData == b.refUmN3gData

/-- The SMF reports the rules it does not enforce whose usage monitoring data
differ from the enforced one, with "INCORRECT_UM". -/
@[req "REQ-29512-4.2.6.3.2.1-007"]
def incorrectUmReport (enforced : SessionRuleData) (others : List SessionRuleData) :
    List (String × String) :=
  (others.filter fun r => !differOnlyInAuthorized enforced r).map fun r =>
    (r.sessRuleId, "INCORRECT_UM")

/-- Whether every condition of the rule is met. -/
def SessCondition.met (c : SessCondition) (now : Nat) (access : AccessType) (rat : String) :
    Bool :=
  c.activationTime.all (· ≤ now) && c.accessType.all (· == access) &&
    c.ratType.all (· == rat)

/-- The SMF applies a conditioned rule on its own once all its conditions are
met. -/
@[req "REQ-29512-4.2.6.3.2.1-008" "REQ-29512-4.2.6.3.2.1-009"]
def applicableRules (now : Nat) (access : AccessType) (rat : String)
    (l : List CondSessionRule) : List CondSessionRule :=
  l.filter fun r => r.cond.met now access rat

/-- The most recent time conditioned instance not in the future, or the
unconditioned rule. -/
@[req "REQ-29512-4.2.6.3.2.1-010"]
def enforcedByTime (now : Nat) (base : SessionRuleData) (l : List CondSessionRule) :
    SessionRuleData :=
  let past := l.filterMap fun r => r.cond.activationTime.bind fun t =>
    if t ≤ now then some (t, r.rule) else none
  match past.foldl (fun best x =>
      match best with
      | none => some x
      | some b => if b.1 ≤ x.1 then some x else some b) none with
  | some x => x.2
  | none => base

/-- Setting, replacing, updating or removing the condition of an installed rule,
as for PCC rules. -/
@[req "REQ-29512-4.2.6.3.2.1-011" "REQ-29512-4.2.6.3.2.1-012" "REQ-29512-4.2.6.3.2.1-013"
  "REQ-29512-4.2.6.3.2.1-014"]
def changeSessCondition (provided : List String) (usedElsewhere : Bool) (r : SessionRuleData) :
    ConditionChange → SessionRuleData × MapChange ConditionData
  | .refer c =>
    ({ r with refCondData := some c.condId },
     if provided.contains c.condId then [] else [(c.condId, some c)])
  | .update c => (r, [(c.condId, some c)])
  | .drop =>
    ({ r with refCondData := none },
     if usedElsewhere then [] else r.refCondData.toList.map fun i => (i, none))

@[req "REQ-29512-4.2.6.3.2.1-015"]
def updateActivation (t : AttrChange Nat) (c : ConditionData) : ConditionData :=
  { c with activationTime := applyAttr c.activationTime t }

@[req "REQ-29512-4.2.6.3.2.1-016" "REQ-29512-4.2.6.3.2.1-017"]
theorem changeSessCondition_drop (p u r) :
    (changeSessCondition p u r .drop).1.refCondData = none ∧
    (u = true → (changeSessCondition p u r .drop).2 = []) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [changeSessCondition, h]

@[req "REQ-29512-4.2.6.3.2.1-018"]
def removeSessRule (r : SessionRuleData) : SessRuleOperation := .remove r.sessRuleId

@[req "REQ-29512-4.2.6.3.2.1-019"]
def sessTimeFromLocal (localTime offset : Nat) : Nat := localTime - offset

/-! ### Time conditioned Session-AMBR and default QoS -/

/-- Each instance carries the authorized Session-AMBR, capped by the VPLMN with
"VPLMN-QoS-Control". -/
@[req "REQ-29512-4.2.6.3.2.2-001" "REQ-29512-4.2.6.3.2.2-002"]
def capInstanceAmbr (f : Features) (vplmn : Option Ambr) (a : Ambr) : Ambr :=
  match vplmn with
  | some v => if f.has "VPLMN-QoS-Control" then a.cap v else a
  | none => a

/-- Enforcement of a changed AMBR towards access network, UE and UPF. -/
@[req "REQ-29512-4.2.6.3.2.2-003"]
def enforceTimedAmbr (a : Ambr) : List (EnforcementTarget × Ambr) :=
  [(.accessNetwork, a), (.ue, a), (.upf, a)]

/-- Each instance carries the authorized default QoS, within what the VPLMN
supports with "VPLMN-QoS-Control". -/
@[req "REQ-29512-4.2.6.3.2.3-001" "REQ-29512-4.2.6.3.2.3-002"]
def instanceDefQos (p : SessionPolicy) (f : Features) (vplmn : Option DefaultQos)
    (q : DefaultQos) : DefaultQos :=
  authorizeDefQos p f (if f.has "VPLMN-QoS-Control" then vplmn else none) q

@[req "REQ-29512-4.2.6.3.2.3-003"]
def enforceTimedDefQos (q : DefaultQos) : List (EnforcementTarget × DefaultQos) :=
  [(.accessNetwork, q), (.ue, q), (.upf, q)]

/-- Rules with "defQosFlowIndication" stay on the default flow; the others are
bound again. -/
@[req "REQ-29512-4.2.6.3.2.3-004" "REQ-29512-4.2.6.3.2.3-005"]
def rebindAfterDefQosChange (bound : List (String × Bool)) : List String × List String :=
  ((bound.filter (·.2)).map (·.1), (bound.filter fun r => !r.2).map (·.1))

/-! ### Access type conditioned Session-AMBR -/

/-- How strict a matching condition is; a RAT type condition counts more than an
access type one. -/
def SessCondition.strictness (c : SessCondition) : Nat :=
  (if c.accessType.isSome then 1 else 0) + (if c.ratType.isSome then 2 else 0)

/-- The matching access conditioned rules, the strictest first. -/
def matchingAccessRules (access : AccessType) (rat : String) (l : List CondSessionRule) :
    List CondSessionRule :=
  l.filter fun r =>
    (r.cond.accessType.isSome || r.cond.ratType.isSome) &&
      r.cond.accessType.all (· == access) && r.cond.ratType.all (· == rat)

def strictest : List CondSessionRule → Option CondSessionRule
  | [] => none
  | r :: rs =>
    match strictest rs with
    | some s => if r.cond.strictness < s.cond.strictness then some s else some r
    | none => some r

/-- The SMF enforces the strictest matching access conditioned rule, otherwise the
rule without access condition; on a MA PDU session conditioned rules are
ignored. -/
@[req "REQ-29512-4.2.6.3.2.4-001" "REQ-29512-4.2.6.3.2.4-005" "REQ-29512-4.2.6.3.2.4-006"
  "REQ-29512-4.2.6.3.2.4-007"]
def enforcedByAccess (maSession : Bool) (access : AccessType) (rat : String)
    (base : Option CondSessionRule) (l : List CondSessionRule) : Option CondSessionRule :=
  if maSession then base
  else (strictest (matchingAccessRules access rat l)).or base

/-- With one rule on the access type and one on the RAT type, the RAT type one
applies. -/
@[req "REQ-29512-4.2.6.3.2.4-008" "REQ-29512-4.2.6.3.2.4-010"]
theorem enforcedByAccess_ma (a r base l) : enforcedByAccess true a r base l = base := rfl

/-- With "ATSSS" the PCF gives no access conditioned rules for a MA session. -/
@[req "REQ-29512-4.2.6.3.2.4-009"]
def provisionedRules (f : Features) (maSession : Bool) (l : List CondSessionRule) :
    List CondSessionRule :=
  if f.has "ATSSS" && maSession then
    l.filter fun r => r.cond.accessType.isNone && r.cond.ratType.isNone
  else l

/-- Values capped with the VPLMN constraint and differing only in the
Session-AMBR. -/
@[req "REQ-29512-4.2.6.3.2.4-002" "REQ-29512-4.2.6.3.2.4-003" "REQ-29512-4.2.6.3.2.4-004"]
def validAccessRules (l : List CondSessionRule) : Bool :=
  l.all fun r => l.all fun s =>
    r.rule.authDefQos == s.rule.authDefQos && differOnlyInAuthorized r.rule s.rule

/-! ## Authorized default QoS (4.2.6.3.3) -/

/-- The "AuthorizedDefaultQos" data structure. -/
structure AuthorizedDefaultQos where
  fiveQi : Option Nat := none
  arp : Option Arp := none
  priorityLevel : Option Nat := none
  maxbrUl : Option Nat := none
  maxbrDl : Option Nat := none
  gbrUl : Option Nat := none
  gbrDl : Option Nat := none
  averWindow : Option Nat := none
  maxDataBurstVol : Option Nat := none
  deriving DecidableEq, Repr

/-- A new authorized default QoS has a 5QI and an ARP; GBR 5QIs also need maximum
and guaranteed bit rates. -/
@[req "REQ-29512-4.2.6.3.3-001" "REQ-29512-4.2.6.3.3-002" "REQ-29512-4.2.6.3.3-003"
  "REQ-29512-4.2.6.3.3-007"]
def validDefaultQos (gbr : Bool) (q : AuthorizedDefaultQos) : Bool :=
  q.fiveQi.isSome && q.arp.isSome &&
    (!gbr || ((q.maxbrUl.isSome || q.maxbrDl.isSome) && (q.gbrUl.isSome || q.gbrDl.isSome)))

/-- A priority level overriding the default, and signalled characteristics for a
non-standardized 5QI. -/
@[req "REQ-29512-4.2.6.3.3-004" "REQ-29512-4.2.6.3.3-005" "REQ-29512-4.2.6.3.3-006"]
def defaultQosWithChars (standardized : Bool) (override : Option Nat) (q : AuthorizedDefaultQos)
    (chars : String) : AuthorizedDefaultQos × Option (Nat × String) :=
  ({ q with priorityLevel := override },
   if standardized then none else q.fiveQi.map (·, chars))

/-- A modification gives the changed attributes; the others remain. -/
@[req "REQ-29512-4.2.6.3.3-008" "REQ-29512-4.2.6.3.3-009"]
def modifyDefaultQos (c q : AuthorizedDefaultQos) : AuthorizedDefaultQos :=
  { fiveQi := c.fiveQi.or q.fiveQi, arp := c.arp.or q.arp,
    priorityLevel := c.priorityLevel.or q.priorityLevel, maxbrUl := c.maxbrUl.or q.maxbrUl,
    maxbrDl := c.maxbrDl.or q.maxbrDl, gbrUl := c.gbrUl.or q.gbrUl,
    gbrDl := c.gbrDl.or q.gbrDl, averWindow := c.averWindow.or q.averWindow,
    maxDataBurstVol := c.maxDataBurstVol.or q.maxDataBurstVol }

theorem modifyDefaultQos_empty (q : AuthorizedDefaultQos) : modifyDefaultQos {} q = q := by
  cases q; simp [modifyDefaultQos]

/-! ## Access specific usage monitoring and exclusions (4.2.6.3.4, 4.2.6.3.5) -/

/-- With "ATSSS", a separate non-3GPP usage monitoring reference. -/
@[req "REQ-29512-4.2.6.3.4-001" "REQ-29512-4.2.6.3.4-002"]
def withNonThreeGppUm (f : Features) (um : String) (r : SessionRuleData) : SessionRuleData :=
  if f.has "ATSSS" then { r with refUmN3gData := some um } else r

/-- A usage monitoring instance of a session, with excluded rules. -/
structure SessionUm where
  umId : String
  exUsagePccRuleIds : List String := []
  deriving DecidableEq, Repr

/-- Monitoring of all the session traffic, or of all but some flows. -/
@[req "REQ-29512-4.2.6.3.5-001" "REQ-29512-4.2.6.3.5-002" "REQ-29512-4.2.6.3.5-003"]
def sessionMonitored (um : SessionUm) (rules : List String) : List String :=
  rules.filter fun r => !um.exUsagePccRuleIds.contains r

/-- A conditioned rule does not change the monitoring key of the session. -/
@[req "REQ-29512-4.2.6.3.5-004"]
def sameSessionKeys (l : List SessionRuleData) : Bool :=
  l.all fun r => l.all fun s => r.refUmData == s.refUmData && r.refUmN3gData == s.refUmN3gData

/-- Only one session rule is enforced at a time. -/
@[req "REQ-29512-4.2.6.3.1-018"]
def enforcedSessRule (now : Nat) (base : SessionRuleData) (l : List CondSessionRule) :
    List SessionRuleData :=
  [enforcedByTime now base l]

theorem enforcedSessRule_one (now b l) : (enforcedSessRule now b l).length = 1 := rfl

/-! ## Policy control request triggers (4.2.6.4) -/

/-- The triggers of the decision: a complete new list, or "NULL" to remove all. -/
@[req "REQ-29512-4.2.6.4-001" "REQ-29512-4.2.6.4-002" "REQ-29512-4.2.6.4-003"
  "REQ-29512-4.2.6.4-004"]
def applyTriggers (current : List String) : AttrChange (List String) → List String
  | none => current
  | some new => new.getD []

@[req "REQ-29512-4.2.6.4-005"]
theorem applyTriggers_null (c : List String) : applyTriggers c (some none) = [] := rfl

/-- After removal the SMF reports only the triggers that never need
provisioning. -/
@[req "REQ-29512-4.2.6.4-006"]
def mayReport (alwaysReported : String → Bool) (provisioned : List String) (t : String) : Bool :=
  alwaysReported t || provisioned.contains t

/-- On provisioning by UpdateNotify, the SMF answers with the current values in
"UeCampingRep" without "repPolicyCtrlReqTriggers". -/
@[req "REQ-29512-4.2.6.4-007"]
def campingAnswer (provisioned : List String) (current : String → Option String) :
    List (String × String) × Option (List String) :=
  (provisioned.filterMap fun t => (current t).map (t, ·), none)

end FiveGLean.TS29512
