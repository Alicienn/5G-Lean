/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Enforcement

/-!
# TS 29.212 clauses 4.3.2, 4.5.2.0 and 4.5.2.8: provisioning of rules

The PCEF state of one IP-CAN session and the effect of the `Charging-Rule-Install` and
`Charging-Rule-Remove` operations of a CC-Answer or RA-Request. Predefined rules and groups of
rules are a parameter: they are configured in the PCEF.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- Merge a new definition into an installed one: attributes present in the new definition
overwrite, the others remain valid. -/
@[req "REQ-29212-4.5.2.0-021" "REQ-29212-4.5.2.0-022" "REQ-29212-4.5.2.0-023"]
def Rule.merge (old new : Rule) : Rule :=
  { name := old.name
    serviceId := new.serviceId <|> old.serviceId
    filters := new.filters <|> old.filters
    appId := new.appId <|> old.appId
    precedence := new.precedence <|> old.precedence
    flowStatus := new.flowStatus <|> old.flowStatus
    qos := new.qos <|> old.qos
    psToCs := new.psToCs <|> old.psToCs
    ratingGroup := new.ratingGroup <|> old.ratingGroup
    charging := new.charging <|> old.charging
    meteringMethod := new.meteringMethod <|> old.meteringMethod
    reportingLevel := new.reportingLevel <|> old.reportingLevel
    monitoringKey := new.monitoringKey <|> old.monitoringKey
    sponsor := new.sponsor <|> old.sponsor
    asp := new.asp <|> old.asp
    redirect := new.redirect <|> old.redirect
    steeringUl := new.steeringUl <|> old.steeringUl
    steeringDl := new.steeringDl <|> old.steeringDl
    maxPlrUl := new.maxPlrUl <|> old.maxPlrUl
    maxPlrDl := new.maxPlrDl <|> old.maxPlrDl
    resourceSharing := new.resourceSharing || old.resourceSharing }

/-- An attribute absent from the update keeps its installed value. -/
theorem merge_keeps_precedence (old new : Rule) (h : new.precedence = none) :
    (old.merge new).precedence = old.precedence := by
  simp [Rule.merge, h]

/-- An attribute present in the update overwrites the installed value. -/
theorem merge_overwrites_precedence (old new : Rule) (n : Nat) (h : new.precedence = some n) :
    (old.merge new).precedence = some n := by
  simp [Rule.merge, h]

/-- One operation on the rules of a session. -/
@[req "REQ-29212-4.5.2.0-009" "REQ-29212-4.5.2.0-011" "REQ-29212-4.5.2.0-012" "REQ-29212-4.5.2.0-020"]
inductive RuleOp where
  /-- `Charging-Rule-Definition` in `Charging-Rule-Install`: install or modify a dynamic rule. -/
  | define (rule : Rule) (notify : Bool)
  /-- `Charging-Rule-Name` in `Charging-Rule-Install`: activate a predefined rule. -/
  | activate (name : String) (notify : Bool)
  /-- `Charging-Rule-Base-Name` in `Charging-Rule-Install`: activate a group. -/
  | activateBase (base : String) (notify : Bool)
  /-- `Charging-Rule-Name` in `Charging-Rule-Remove`. -/
  | remove (name : String) (notifyRelease : Bool)
  /-- `Charging-Rule-Base-Name` in `Charging-Rule-Remove`. -/
  | removeBase (base : String) (notifyRelease : Bool)
  deriving DecidableEq, Repr

/-- The predefined rules and groups of the PCEF. -/
structure Predefined where
  rule : String → Option Rule
  group : String → List String

/-- The rules of one IP-CAN session at the PCEF. -/
structure PcefState where
  rules : List ActiveRule := []
  /-- Rules whose successful resource allocation is to be notified. -/
  notifyAlloc : List String := []
  /-- Rules whose resource release outcome is to be notified. -/
  notifyRelease : List String := []

/-- The bearer binding of a new rule (clause 5.4 of TS 29.213), a parameter. -/
abbrev Binding := Rule → Nat

/-- Set or clear the allocation notification of a rule: only the current install counts. -/
@[req "REQ-29212-4.5.2.0-033"]
def setNotify (l : List String) (name : String) (notify : Bool) : List String :=
  if notify then name :: l.erase name else l.filter (· != name)

theorem setNotify_off (l : List String) (name : String) : name ∉ setNotify l name false := by
  simp [setNotify]

/-- Put a rule of the given kind into the session, updating an installed rule of the same name,
and bind it to a bearer. -/
@[req "REQ-29212-4.5.2.0-025"]
def putRule (bind : Binding) (kind : RuleKind) (r : Rule) (rules : List ActiveRule) :
    List ActiveRule :=
  match rules.find? (fun a => a.rule.name == r.name) with
  | some a =>
    let m := a.rule.merge r
    rules.filter (fun b => b.rule.name != r.name) ++ [{ kind := a.kind, rule := m, bearer := bind m }]
  | none => rules ++ [{ kind, rule := r, bearer := bind r }]

/-- Activate one predefined rule by name. An unknown name leaves the rules unchanged; it is
reported by the error handling of clause 4.5.12. -/
@[req "REQ-29212-4.5.2.0-010" "REQ-29212-4.5.2.0-018"]
def activateName (pre : Predefined) (bind : Binding) (name : String)
    (rules : List ActiveRule) : List ActiveRule :=
  match pre.rule name with
  | some r => putRule bind .predefined { r with name } rules
  | none => rules

/-- Deactivate or remove a rule by name; a predefined rule bound to several bearers disappears
from all of them. -/
@[req "REQ-29212-4.5.2.0-028"]
def removeName (name : String) (rules : List ActiveRule) : List ActiveRule :=
  rules.filter (fun a => a.rule.name != name)

theorem removeName_absent (name : String) (rules : List ActiveRule) :
    ∀ a ∈ removeName name rules, a.rule.name ≠ name := by
  intro a ha
  simp [removeName] at ha
  exact ha.2

/-- Apply one operation. -/
@[req "REQ-29212-4.5.2.0-015" "REQ-29212-4.5.2.0-019" "REQ-29212-4.5.2.0-029" "REQ-29212-4.5.2.0-032"]
def applyOp (pre : Predefined) (bind : Binding) (s : PcefState) : RuleOp → PcefState
  | .define r notify =>
    { s with rules := putRule bind .dynamic r s.rules, notifyAlloc := setNotify s.notifyAlloc r.name notify }
  | .activate n notify =>
    { s with rules := activateName pre bind n s.rules, notifyAlloc := setNotify s.notifyAlloc n notify }
  | .activateBase b notify =>
    { s with rules := (pre.group b).foldl (fun rs n => activateName pre bind n rs) s.rules
             notifyAlloc := (pre.group b).foldl (fun l n => setNotify l n notify) s.notifyAlloc }
  | .remove n rel =>
    { s with rules := removeName n s.rules, notifyRelease := setNotify s.notifyRelease n rel }
  | .removeBase b rel =>
    { s with rules := (pre.group b).foldl (fun rs n => removeName n rs) s.rules
             notifyRelease := (pre.group b).foldl (fun l n => setNotify l n rel) s.notifyRelease }

/-- A command may combine several operations, applied in order; zero operations are allowed. -/
@[req "REQ-29212-4.5.2.0-008" "REQ-29212-4.5.2.0-016"]
def applyOps (pre : Predefined) (bind : Binding) (s : PcefState) (ops : List RuleOp) : PcefState :=
  ops.foldl (applyOp pre bind) s

theorem applyOps_nil (pre : Predefined) (bind : Binding) (s : PcefState) :
    applyOps pre bind s [] = s := rfl

/-- After the release outcome of a rule has been asked for, the rule must be kept by the PCRF
until the PCEF reports it. -/
@[req "REQ-29212-4.5.2.0-038"]
def pcrfKeeps (awaitingRelease reported : List String) (rule : String) : Bool :=
  awaitingRelease.contains rule && !reported.contains rule

/-- The release outcome is notified only if the removal asked for it. -/
@[req "REQ-29212-4.5.2.0-036" "REQ-29212-4.5.2.0-037"]
def releaseOutcomeReported (s : PcefState) (rule : String) : Bool :=
  s.notifyRelease.contains rule

/-- How the PCRF provisions: the answer to a request (pull) or an unsolicited RA-Request. -/
@[req "REQ-29212-4.5.2.0-001" "REQ-29212-4.5.2.0-002" "REQ-29212-4.5.2.0-003" "REQ-29212-4.5.2.0-004"]
inductive Delivery where
  | ccAnswer | raRequest
  deriving DecidableEq, Repr

/-- The command used: a solicited provision goes in the CC-Answer, an unsolicited one in an
RA-Request. -/
@[req "REQ-29212-4.5.2.0-005" "REQ-29212-4.4.1-001"]
def delivery (solicited : Bool) : Delivery := if solicited then .ccAnswer else .raRequest

/-- An RA-Request does not trigger CC-Request / CC-Answer messages; it is answered by an
RA-Answer. -/
@[req "REQ-29212-4.5.2.0-006"]
def triggersCcr : Delivery → Bool
  | .ccAnswer => false
  | .raRequest => false

/-- At most one RA-Request is outstanding per session: a new one waits for the answer. -/
structure PushQueue where
  outstanding : Bool := false
  pending : List (List RuleOp) := []

/-- The PCRF wants to push: send now if nothing is outstanding, else queue. -/
@[req "REQ-29212-4.5.2.0-007"]
def PushQueue.push (q : PushQueue) (ops : List RuleOp) : PushQueue × Option (List RuleOp) :=
  if q.outstanding then ({ q with pending := q.pending ++ [ops] }, none)
  else ({ q with outstanding := true }, some ops)

/-- On an acknowledgement the next queued provisioning is sent. -/
def PushQueue.ack (q : PushQueue) : PushQueue × Option (List RuleOp) :=
  match q.pending with
  | [] => ({ q with outstanding := false }, none)
  | o :: rest => ({ outstanding := true, pending := rest }, some o)

theorem PushQueue.push_outstanding (q : PushQueue) (ops : List RuleOp) (h : q.outstanding = true) :
    (q.push ops).2 = none := by
  simp [PushQueue.push, h]

/-- A CC-Answer to a UE initiated resource modification only carries the rules related to that
modification. -/
@[req "REQ-29212-4.5.2.0-017"]
def onlyRelated (related : String → Bool) (ops : List RuleOp) : List RuleOp :=
  ops.filter (fun o => match o with
    | .define r _ => related r.name
    | .activate n _ => related n
    | .remove n _ => related n
    | .activateBase _ _ | .removeBase _ _ => false)

/-- When the PCRF performs the bearer binding it may move a rule to another bearer. -/
@[req "REQ-29212-4.5.2.0-013" "REQ-29212-4.5.2.0-014"]
def moveBearer (name : String) (bearer : Nat) (rules : List ActiveRule) : List ActiveRule :=
  rules.map (fun a => if a.rule.name == name then { a with bearer } else a)

/-- The PCEF applies one common QCI/ARP change of all the rules of a bearer to the bearer. -/
@[req "REQ-29212-4.5.2.0-026"]
def bearerQosUpdate (rules : List ActiveRule) (bearer : Nat) (current : Option Nat × Option Nat) :
    Option Nat × Option Nat :=
  match (rules.filter (·.bearer == bearer)).map (fun a => (a.rule.qos.bind (·.qci), a.rule.qos.bind (·.arp))) with
  | q :: rest => if rest.all (· == q) && (q.1.isSome || q.2.isSome) then (q.1 <|> current.1, q.2 <|> current.2) else current
  | [] => current

/-- If no uplink filter is provided to the UE on a bearer that needs traffic mapping
information, the PCEF derives it (by implementation specific logic) and provides it. -/
@[req "REQ-29212-4.5.2.0-024"]
def uplinkTft (needsTft : Bool) (fromRules : List Filter) (derived : List Filter) : List Filter :=
  if needsTft && fromRules.isEmpty then derived else fromRules

/-! ## Grace period and services not known to the PCRF -/

/-- Subscription permissions consulted when no authorized rule exists for a request. -/
structure UserPolicy where
  afServices : Bool
  unknownServices : Bool
  /-- The requested QoS and packet filters can be authorized. -/
  authorizable : Bool
  /-- A grace period to wait for AF service information is granted (subscription/policy). -/
  grace : Bool

/-- The decision on a request without a matching authorized rule. -/
inductive Authorization where
  /-- Authorize the requested QoS and filters; `preliminary` while waiting for the AF. -/
  | grant (preliminary : Bool)
  | reject
  deriving DecidableEq, Repr

/-- The PCRF checks which services the user may access. -/
@[req "REQ-29212-4.5.2.0-041" "REQ-29212-4.5.2.0-042" "REQ-29212-4.5.2.0-045" "REQ-29212-4.5.2.0-040"]
def authorizeUnknown (u : UserPolicy) : Authorization :=
  if u.afServices then
    if u.grace then .grant true
    else if u.unknownServices && u.authorizable then .grant false else .reject
  else if u.unknownServices && u.authorizable then .grant false
  else .reject

theorem authorizeUnknown_no_services (u : UserPolicy) (h1 : u.afServices = false)
    (h2 : u.unknownServices = false) : authorizeUnknown u = .reject := by
  simp [authorizeUnknown, h1, h2]

/-- The rule authorizing what the UE requested: its filters are derived from the packet
filters of the request, or wildcarded; a preliminary rule may carry a dedicated preliminary
charging key. -/
@[req "REQ-29212-4.5.2.0-043" "REQ-29212-4.5.2.0-044" "REQ-29212-4.5.2.0-049" "REQ-29212-4.5.2.0-050"]
def requestedRule (name : String) (requested : List Filter) (qos : Qos) (prelimKey : Option Nat) :
    Rule :=
  { name, qos := some qos, ratingGroup := prelimKey
    filters := some (if requested.isEmpty then [.wildcard] else requested) }

theorem requestedRule_wellFormed (n : String) (req : List Filter) (q : Qos) (k : Option Nat) :
    (requestedRule n req q k).wellFormed = true := by
  cases req <;> rfl

/-- The source of the authorization of requested QoS during a grace period. -/
inductive InfoState where
  | none_ | preliminary | complete
  deriving DecidableEq, Repr

/-- With only preliminary (or no) AF information, the PCRF installs preliminary rules. -/
@[req "REQ-29212-4.5.2.0-046" "REQ-29212-4.5.2.0-047" "REQ-29212-4.5.2.0-048"]
def usesPreliminaryRule : InfoState → Bool
  | .complete => false
  | .preliminary | .none_ => true

/-- The grace period timer: events and outcome. -/
inductive GraceEvent where
  | serviceInfo (rules : List Rule)
  | expiry

/-- State of a grace period: running or over, with the rules provided so far. -/
structure Grace where
  running : Bool
  rules : List Rule

/-- AF service information stops the timer and updates or replaces the preliminary rules; on
expiry without information the policy for unknown services applies: the preliminary rules may
be downgraded or revoked and charging keys adjusted. -/
@[req "REQ-29212-4.5.2.0-051" "REQ-29212-4.5.2.0-052" "REQ-29212-4.5.2.0-053"]
def graceStep (unknownPolicy : Rule → Option Rule) (g : Grace) : GraceEvent → Grace
  | .serviceInfo rs => if g.running then { running := false, rules := rs } else g
  | .expiry => if g.running then { running := false, rules := g.rules.filterMap unknownPolicy } else g

theorem graceStep_over (p : Rule → Option Rule) (g : Grace) (e : GraceEvent) (h : g.running = false) :
    graceStep p g e = g := by
  cases e <;> simp [graceStep, h]

/-- The charging key may follow the access network in use (IP flow mobility), and a transfer
policy retrieved for the AF reference identifier overrides it. -/
@[req "REQ-29212-4.5.2.0-054" "REQ-29212-4.5.2.0-055"]
def chargingKey (base : Option Nat) (accessKey transferKey : Option Nat) : Option Nat :=
  transferKey <|> accessKey <|> base

/-- With `RAN-Support-Info`, local policy and a flow of QCI 1, the maximum packet loss rates
are sent in the rule definition. -/
@[req "REQ-29212-4.5.2.0-056"]
def addPlr (ranSupport policy : Bool) (ul dl : Nat) (r : Rule) : Rule :=
  if ranSupport && policy && r.qos.any (·.qci == some 1) then
    { r with maxPlrUl := some ul, maxPlrDl := some dl }
  else r

/-! ## Traffic steering (clause 4.5.2.8) -/

/-- The traffic steering control of a rule, provisioned by a dynamic rule or by activating a
predefined rule, carries the packet marking in the policy identifiers. -/
@[req "REQ-29212-4.5.2.8-001" "REQ-29212-4.5.2.8-002" "REQ-29212-4.5.2.8-004"]
def steeringRule (r : Rule) (ul dl : Option String) : Rule :=
  { r with steeringUl := ul <|> r.steeringUl, steeringDl := dl <|> r.steeringDl }

/-- The marking sent over Gx matches the one configured in the TSSF for the application or
given in the service data flow information over St. -/
@[req "REQ-29212-4.5.2.8-005" "REQ-29212-4.5.2.8-006"]
def steeringAligned (r : Rule) (tssfValue : String → Option String) : Bool :=
  r.appId.all (fun a => (tssfValue a).all (fun v => r.steeringDl.all (· == v) && r.steeringUl.all (· == v)))

/-- When a PCEF with traffic steering and a TSSF are both deployed, the steering itself is that
of TS 23.203 clause 6.1.17, and the PCEF only marks. -/
@[req "REQ-29212-4.5.2.8-003"]
def pcefSteers (tssfDeployed : Bool) (r : Rule) : Bool :=
  !tssfDeployed && (r.steeringUl.isSome || r.steeringDl.isSome)

/-! ## Origin of rules, confirmations and failures -/

/-- Where a PCRF provided reference comes from: a rule predefined in the PCEF or generated in the
PCRF. Predefined rules may be grouped under a base name. -/
@[req "REQ-29212-4.3.1-004" "REQ-29212-4.3.1-005"]
def activateGroupOps (pre : Predefined) (base : String) (notify : Bool) : List RuleOp :=
  (pre.group base).map (.activate · notify)

/-- To have the resource allocation confirmed, the PCRF arms
`SUCCESSFUL_RESOURCE_ALLOCATION` (22), unless already armed, and marks the installs with
`Resource-Allocation-Notification` = `ENABLE_NOTIFICATION`. -/
@[req "REQ-29212-4.5.2.0-030" "REQ-29212-4.5.2.0-031" "REQ-29212-4.5.2.0-032"]
def requestAllocationConfirm (armed : List Nat) (rules : List Rule) : List Nat × List RuleOp :=
  (if armed.contains 22 then armed else armed ++ [22], rules.map (.define · true))

/-- With `Enh-RAN-NAS-Cause`, the PCRF may ask for the outcome of a resource release: it arms
`RESOURCE_RELEASE` (53) and marks the removals. Without the feature, no notification is
requested. -/
@[req "REQ-29212-4.5.2.0-034" "REQ-29212-4.5.2.0-035" "REQ-29212-4.5.2.0-036"]
def requestReleaseConfirm (enhCause : Bool) (armed : List Nat) (names : List String) :
    List Nat × List RuleOp :=
  (if enhCause && !armed.contains 53 then armed ++ [53] else armed,
   names.map (.remove · enhCause))

/-- Predefined rules on invocation or revocation of an MPS service follow TS 29.213 clause 5.3:
activated on invocation and removed on revocation. -/
@[req "REQ-29212-4.5.2.0-027"]
def mpsOps (invoked : Bool) (names : List String) : List RuleOp :=
  names.map (fun n => if invoked then .activate n false else .remove n false)

/-- After a provisioning failure the PCRF chooses what to do. -/
@[req "REQ-29212-4.5.2.0-039"]
inductive FailureReaction where
  | reinstall | modify (rule : Rule) | remove | other
  deriving DecidableEq, Repr

end FiveGLean.TS29212
