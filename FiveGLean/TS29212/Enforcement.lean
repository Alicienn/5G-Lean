/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Rules

/-!
# TS 29.212 clauses 4.3.1, 4.4.2 and 4.5.2.1 to 4.5.2.6: enforcement at the PCEF

Packet matching against the active PCC rules (by precedence, dynamic rules before predefined
rules of the same precedence), gating, authorized QoS, usage monitoring and redirection.
Precedence values are compared numerically: the lower value wins.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- A PCC rule that is active at the PCEF, with the bearer it is bound to. -/
structure ActiveRule where
  kind : RuleKind
  rule : Rule
  /-- The IP-CAN bearer chosen by bearer binding. -/
  bearer : Nat
  deriving DecidableEq, Repr

/-- The evaluation order: precedence first, then dynamic before predefined. -/
@[req "REQ-29212-4.5.2.1-006" "REQ-29212-4.5.2.2-006"]
def ActiveRule.key (preconf : String → Nat) (a : ActiveRule) : Nat :=
  2 * effectivePrecedence preconf a.rule + (if a.kind = .dynamic then 0 else 1)

/-- At equal precedence the dynamic rule comes first. -/
theorem dynamic_before_predefined (preconf : String → Nat) (d p : ActiveRule)
    (hd : d.kind = .dynamic) (hp : p.kind = .predefined)
    (h : effectivePrecedence preconf d.rule = effectivePrecedence preconf p.rule) :
    d.key preconf < p.key preconf := by
  simp [ActiveRule.key, hd, hp, h]

/-- The rules in evaluation order. -/
@[req "REQ-29212-4.3.1-001" "REQ-29212-4.5.2.1-003" "REQ-29212-4.5.2.2-003"]
def evaluationOrder (preconf : String → Nat) (rules : List ActiveRule) : List ActiveRule :=
  rules.mergeSort (fun a b => decide (a.key preconf ≤ b.key preconf))

/-- The first rule, in evaluation order, that selects the packet. The search stops there, so
only one rule is applied, with all of its enforcement, reporting and charging actions. -/
@[req "REQ-29212-4.3.1-002" "REQ-29212-4.3.1-003" "REQ-29212-4.5.2.1-004" "REQ-29212-4.5.2.2-004"]
def matchRule (preconf : String → Nat) (apps : AppFilters) (rules : List ActiveRule)
    (p : Packet) : Option ActiveRule :=
  (evaluationOrder preconf rules).find? (fun a => a.rule.selects apps p)

/-- The matched rule is one of the candidates and selects the packet. -/
@[req "REQ-29212-4.5.2.1-005" "REQ-29212-4.5.2.2-005"]
theorem matchRule_sound (preconf : String → Nat) (apps : AppFilters) (rules : List ActiveRule)
    (p : Packet) (a : ActiveRule) (h : matchRule preconf apps rules p = some a) :
    a ∈ rules ∧ a.rule.selects apps p = true := by
  unfold matchRule evaluationOrder at h
  have hm := List.mem_of_find?_eq_some h
  exact ⟨(List.mergeSort_perm _ _).mem_iff.mp hm, List.find?_some (p := fun x : ActiveRule => x.rule.selects apps p) h⟩

/-- What the PCEF does with a packet. -/
inductive Verdict where
  | discard
  /-- Forward on a bearer, under the given rule, possibly redirected. -/
  | forward (bearer : Nat) (rule : String) (redirect : Option (Option String))
  deriving DecidableEq, Repr

/-- The gate of a rule for a direction. A rule without `Flow-Status` leaves the gate open. -/
@[req "REQ-29212-4.5.2.3-001" "REQ-29212-4.5.2.3-002" "REQ-29212-4.5.2.3-003"]
def Rule.gateOpen (r : Rule) (d : Dir) : Bool :=
  r.flowStatus.all (·.open d)

/-- Apply the matched rule: a closed gate drops the packet, an open gate lets it pass. -/
@[req "REQ-29212-4.5.2.3-005" "REQ-29212-4.5.2.3-006" "REQ-29212-4.4.2-001"]
def applyRule (a : ActiveRule) (d : Dir) : Verdict :=
  if a.rule.gateOpen d then .forward a.bearer a.rule.name (redirectTarget a.rule d)
  else .discard

theorem applyRule_closed (a : ActiveRule) (d : Dir) (h : a.rule.gateOpen d = false) :
    applyRule a d = .discard := by
  simp [applyRule, h]

/-- Uplink: the packet received on a bearer is evaluated against the uplink templates of the
rules assigned to that bearer; unmatched packets are silently discarded. -/
@[req "REQ-29212-4.5.2.1-001" "REQ-29212-4.5.2.1-002" "REQ-29212-4.5.2.1-007"]
def uplink (preconf : String → Nat) (apps : AppFilters) (rules : List ActiveRule)
    (bearer : Nat) (p : Packet) : Verdict :=
  let onBearer := rules.filter (fun a => a.bearer == bearer)
  match matchRule preconf apps onBearer { p with dir := .ul } with
  | some a => applyRule a .ul
  | none => .discard

/-- Downlink: the packet is evaluated against the rules of all bearers of the session, and is
transported on the bearer of the selected rule; unmatched packets are silently discarded. A
packet coming from a TDF tunnel with its DSCP marking is evaluated in the same way. -/
@[req "REQ-29212-4.5.2.2-001" "REQ-29212-4.5.2.2-002" "REQ-29212-4.5.2.2-007" "REQ-29212-4.5.2.2-008"]
def downlink (preconf : String → Nat) (apps : AppFilters) (rules : List ActiveRule)
    (p : Packet) : Verdict :=
  match matchRule preconf apps rules { p with dir := .dl } with
  | some a => applyRule a .dl
  | none => .discard

/-- Without active rules every packet is discarded. -/
theorem downlink_nil (preconf : String → Nat) (apps : AppFilters) (p : Packet) :
    downlink preconf apps [] p = .discard := by
  simp [downlink, matchRule, evaluationOrder]

/-- A service data flow under charging control passes only with an active rule and, for online
charging, with authorized credit for the charging key; the PCEF may also let it pass while the
credit is being re-authorized. -/
@[req "REQ-29212-4.4.2-002" "REQ-29212-4.4.2-003"]
def chargingAllows (credit reauthorizing : Nat → Bool) (rule : Option Rule) : Bool :=
  match rule with
  | none => false
  | some r =>
    if r.charging.any (·.online) then
      r.ratingGroup.any (fun k => credit k || reauthorizing k)
    else true

/-- A packet dropped by rule enforcement is neither counted offline nor charged online. -/
@[req "REQ-29212-4.4.2-009"]
def chargedRule : Verdict → Option String
  | .discard => none
  | .forward _ r _ => some r

/-- The status of a service data flow is reported when it changes and the PCRF asked for it. -/
@[req "REQ-29212-4.4.2-004"]
def statusReport (requested : Bool) (old new : FlowStatus) : Option FlowStatus :=
  if requested && old != new then some new else none

/-- The tunnelling header of a flow tunnelled at the BBERF is reported at session
establishment (no previous header) and whenever it changes. -/
@[req "REQ-29212-4.4.2-005"]
def tunnelHeaderReport (previous current : Option String) : Option String :=
  if previous = current then none else current

/-- A detected application start or stop. -/
structure AppEvent where
  start : Bool
  instance? : Option String
  flows : List Filter
  deriving DecidableEq, Repr

/-- With Application Detection and Control requested, the PCEF detects the traffic of the rule
and reports start and stop, with the instance identifier and the flow descriptions when they
can be deduced. -/
@[req "REQ-29212-4.4.2-006" "REQ-29212-4.4.2-007" "REQ-29212-4.4.2-008"]
def appReport (adcRequested : Bool) (running nowRunning : Bool) (id : String)
    (flows : Option (List Filter)) : Option AppEvent :=
  if adcRequested && running != nowRunning then
    some { start := nowRunning, instance? := some id, flows := flows.getD [] }
  else none

/-- The group of rules which may share resources: GBR rules marked for sharing and bound to the
same bearer. -/
@[req "REQ-29212-4.4.2-010" "REQ-29212-4.5.2.4-004"]
def sharingGroup (rules : List ActiveRule) (bearer : Nat) : List ActiveRule :=
  rules.filter (fun a => a.bearer == bearer && a.rule.resourceSharing &&
    a.rule.qos.any (·.gbrDl.isSome))

/-- The authorized QoS of a dynamic rule comes in the `QoS-Information` AVP of its definition,
through the normal rule provisioning, and is what the PCEF enforces. -/
@[req "REQ-29212-4.5.2.4-001" "REQ-29212-4.5.2.4-002" "REQ-29212-4.5.2.4-003"]
def enforcedQos (a : ActiveRule) : Option Qos := a.rule.qos

/-- A traffic steering policy identifier of the rule is applied to the matching traffic. -/
@[req "REQ-29212-4.4.2-011" "REQ-29212-4.5.2.8-007"]
def steeringPolicy (r : Rule) : Dir → Option String
  | .ul => r.steeringUl
  | .dl => r.steeringDl

/-- The monitoring key in force: from the `Monitoring-Key` AVP for dynamic rules, from the rule
definition at the PCEF for predefined ones. -/
@[req "REQ-29212-4.5.2.5-002" "REQ-29212-4.5.2.5-003" "REQ-29212-4.5.2.5-004"]
def monitoringKeyOf (predefined : String → Option String) (a : ActiveRule) : Option String :=
  match a.kind with
  | .dynamic => a.rule.monitoringKey
  | .predefined => predefined a.rule.name

/-- Usage monitoring covers the flows of all rules (predefined or dynamic, with or without
deferred activation times) with a monitoring key, while they are active. -/
@[req "REQ-29212-4.5.2.5-001" "REQ-29212-4.5.2.5-005"]
def monitored (predefined : String → Option String) (now : Nat)
    (active : Rule → Nat → Bool) (rules : List ActiveRule) : List ActiveRule :=
  rules.filter (fun a => active a.rule now && (monitoringKeyOf predefined a).isSome)

/-- The outcome of installing the redirection of a dynamic rule. -/
inductive RedirectAction where
  | none_ | to (address : String) (addressType : Option Nat)
  /-- Neither the rule nor the PCEF has a target: PCC rule error handling (clause 4.5.12). -/
  | ruleError
  deriving DecidableEq, Repr

/-- The redirect target of a rule: the `Redirect-Server-Address` of the rule overrides the
address preconfigured in the PCEF, which is used when the rule carries none. -/
@[req "REQ-29212-4.5.2.6-006" "REQ-29212-4.5.2.6-008" "REQ-29212-4.5.2.6-010" "REQ-29212-4.5.2.6-011"]
def redirectAction (preconfigured : Option String) : Option Redirect → RedirectAction
  | none => .none_
  | some r =>
    if !r.enabled then .none_
    else match r.server <|> preconfigured with
      | some a => .to a r.addressType
      | none => .ruleError

/-- The redirect instruction is the `Redirect-Information` of the rule definition; it applies to
the uplink traffic of the detected application. -/
@[req "REQ-29212-4.5.2.6-001" "REQ-29212-4.5.2.6-002" "REQ-29212-4.5.2.6-003" "REQ-29212-4.5.2.6-007"]
def ruleRedirect (preconfigured : Option String) (r : Rule) (d : Dir) : RedirectAction :=
  if d = .ul then redirectAction preconfigured r.redirect else .none_

/-- Dual stack: one instruction per address family, when `ADC-Add-Redirection` is supported. -/
@[req "REQ-29212-4.5.2.6-004" "REQ-29212-4.5.2.6-005" "REQ-29212-4.5.2.6-009"]
def redirectInstructions (addRedirection : Bool) (l : List Redirect) : List Redirect :=
  l.take (if addRedirection then 2 else 1)

/-- Disabling the redirection of an installed rule: `Redirect-Support` = `REDIRECTION_DISABLED`. -/
@[req "REQ-29212-4.5.2.6-012"]
def disableRedirect : Redirect := { enabled := false }

theorem disableRedirect_none (pre : Option String) :
    redirectAction pre (some disableRedirect) = .none_ := by
  rfl

/-- The PCEF applies the downlink rule for traffic marked by the TDF through the DSCP value of
the `ToS-Traffic-Class` of a filter, in a dynamic or a predefined rule. -/
@[req "REQ-29212-4.5.2.7-001"]
def dscpRule (name : String) (dscp precedence : Nat) : Rule :=
  { name, precedence := some precedence, filters := some [{ direction := some .dl, tos := some dscp }] }

end FiveGLean.TS29212
