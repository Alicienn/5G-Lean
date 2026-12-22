/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Filters
import FiveGLean.TS29212.Enforcement
import FiveGLean.TS29212.Provisioning

/-!
# TS 29.212 clause 4a: QoS rules on Gxx

A QoS rule carries the filters, precedence and QoS of a PCC rule to the BBERF, which binds
bearers itself. This file holds the rule, its derivation, packet evaluation at the BBERF, and
the rule operations of the PCRF.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- A tunnelling header that selects the flows of a mobility tunnel. -/
structure Tunnel where
  careOfAddress : Nat
  deriving DecidableEq, Repr

/-- A QoS rule of the BBERF. The name references it between BBERF and PCRF. -/
@[req "REQ-29212-4.6-009"]
structure QosRule where
  name : String
  filters : List Filter
  precedence : Nat
  qos : Option Qos := none
  tunnel : Option Tunnel := none
  deriving DecidableEq, Repr

/-- The QoS rule of a PCC rule: same template, precedence and QoS, and, in case 2a, the
tunnelling header the flow is carried in. -/
@[req "REQ-29212-4.6-001" "REQ-29212-4.6-002" "REQ-29212-4.6-012" "REQ-29212-4.6-013"]
def qosRuleOf (preconf : String → Nat) (r : Rule) (tunnel : Option Tunnel) : QosRule :=
  { name := r.name
    filters := r.filters.getD []
    precedence := effectivePrecedence preconf r
    qos := r.qos
    tunnel := tunnel }

theorem qosRuleOf_template (p : String → Nat) (r : Rule) (t : Option Tunnel) (n : Nat)
    (h : r.precedence = some n) :
    (qosRuleOf p r t).filters = r.filters.getD [] ∧ (qosRuleOf p r t).precedence = n ∧
      (qosRuleOf p r t).qos = r.qos := by
  refine ⟨rfl, ?_, rfl⟩
  simp [qosRuleOf, effectivePrecedence, h]

/-- Without tunnelling (not case 2a) the rules carry no tunnelling header. -/
@[req "REQ-29212-4.6-003"]
def untunnelled (preconf : String → Nat) (r : Rule) : QosRule := qosRuleOf preconf r none

theorem untunnelled_no_header (p : String → Nat) (r : Rule) : (untunnelled p r).tunnel = none := rfl

/-- A rule selects a packet by its service data flow filters. -/
@[req "REQ-29212-4.6-010"]
def QosRule.selects (r : QosRule) (p : Packet) : Bool := r.filters.any (fun f => f.matches p)

/-- Rules in precedence order, lower value first. -/
def byPrecedence (rules : List QosRule) : List QosRule :=
  rules.mergeSort (fun a b => decide (a.precedence ≤ b.precedence))

/-- Evaluation at the BBERF of a packet received with tunnelling header `header`: first the
rules tied to that header, then the rules without header information, both by precedence. The
first matching filter ends the search. -/
@[req "REQ-29212-4.6-004" "REQ-29212-4.6-005" "REQ-29212-4.6-006" "REQ-29212-4.6-007"]
def matchQosRule (rules : List QosRule) (header : Option Tunnel) (p : Packet) : Option QosRule :=
  let tunnelled := byPrecedence (rules.filter (fun r => r.tunnel.isSome && r.tunnel == header))
  let plain := byPrecedence (rules.filter (fun r => r.tunnel.isNone))
  (tunnelled ++ plain).find? (fun r => r.selects p)

theorem mem_byPrecedence (rules : List QosRule) (r : QosRule) :
    r ∈ byPrecedence rules ↔ r ∈ rules := by
  simp [byPrecedence]

/-- The matched rule is installed, selects the packet, and its header, if any, is that of the
packet. -/
@[req "REQ-29212-4.6-025"]
theorem matchQosRule_sound (rules : List QosRule) (header : Option Tunnel) (p : Packet)
    (r : QosRule) (h : matchQosRule rules header p = some r) :
    r ∈ rules ∧ r.selects p = true ∧ (r.tunnel.isSome → r.tunnel = header) := by
  have hsel := List.find?_some h
  have hmem := List.mem_of_find?_eq_some h
  simp only [List.mem_append, mem_byPrecedence, List.mem_filter] at hmem
  rcases hmem with ⟨hm, hc⟩ | ⟨hm, hc⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hm, hsel, fun _ => hc.2⟩
  · refine ⟨hm, hsel, fun hs => ?_⟩
    cases hr : r.tunnel <;> simp [hr] at hc hs

/-- Predefined QoS rules of the BBERF grouped under a base name. -/
@[req "REQ-29212-4.6-008"]
structure QosRuleGroup where
  baseName : String
  members : List QosRule
  deriving Repr

/-- The operations the PCRF puts in `QoS-Rule-Install` and `QoS-Rule-Remove`. -/
inductive QosOp where
  | define (rule : QosRule)
  | activate (name : String)
  | activateGroup (baseName : String)
  | remove (name : String)
  | removeGroup (baseName : String)
  deriving Repr

/-- The rules installed or activated at the BBERF, by name. -/
abbrev QosTable := List QosRule

/-- A definition with the name of an installed rule updates it: attributes given overwrite,
others remain. -/
@[req "REQ-29212-4.6-073" "REQ-29212-4.6-074" "REQ-29212-4.6-075" "REQ-29212-4.6-076"]
def QosRule.merge (old new : QosRule) : QosRule :=
  { name := old.name
    filters := if new.filters.isEmpty then old.filters else new.filters
    precedence := new.precedence
    qos := new.qos <|> old.qos
    tunnel := new.tunnel <|> old.tunnel }

theorem QosRule.merge_keeps (o n : QosRule) (h : n.qos = none) :
    (o.merge n).qos = o.qos := by
  simp [QosRule.merge, h]

def installRule (table : QosTable) (r : QosRule) : QosTable :=
  match table.find? (fun x => x.name == r.name) with
  | some old => (table.filter (fun x => x.name != r.name)) ++ [old.merge r]
  | none => table ++ [r]

/-- One operation: predefined rules are activated by name or by group, rules of the PCRF are
installed from their definition, and removal is by name. -/
@[req "REQ-29212-4.6-068" "REQ-29212-4.6-069" "REQ-29212-4.6-070" "REQ-29212-4.6-071"]
def applyQosOp (predefined : List QosRuleGroup) (table : QosTable) : QosOp → QosTable
  | .define r => installRule table r
  | .activate n =>
    match (predefined.flatMap (·.members)).find? (fun x => x.name == n) with
    | some r => installRule table r
    | none => table
  | .activateGroup b =>
    ((predefined.filter (fun g => g.baseName == b)).flatMap (·.members)).foldl installRule table
  | .remove n => table.filter (fun x => x.name != n)
  | .removeGroup b =>
    let gone := ((predefined.filter (fun g => g.baseName == b)).flatMap (·.members)).map (·.name)
    table.filter (fun x => !gone.contains x.name)

/-- Several operations in one command are applied in turn; a command may carry none. -/
@[req "REQ-29212-4.6-066" "REQ-29212-4.6-067" "REQ-29212-4.6-072"]
def applyQosOps (predefined : List QosRuleGroup) (table : QosTable) (ops : List QosOp) : QosTable :=
  ops.foldl (applyQosOp predefined) table

theorem applyQosOps_nil (p : List QosRuleGroup) (t : QosTable) : applyQosOps p t [] = t := rfl

theorem remove_absent (p : List QosRuleGroup) (t : QosTable) (n : String) :
    ∀ r ∈ applyQosOp p t (.remove n), r.name ≠ n := by
  intro r hr
  simp [applyQosOp, List.mem_filter] at hr
  exact hr.2

/-- What the PCRF bases its QoS rule decisions on. -/
inductive QosDecisionSource where
  | applicationFunction | pcef | subscriptionRepository | bberf
  deriving DecidableEq, Repr

/-- Rx for the session, Gx for the bearer attributes and mobility routing rules, Sp for the
subscriber, Gxx for the BBERF. -/
@[req "REQ-29212-4.6-015" "REQ-29212-4.6-016" "REQ-29212-4.6-017" "REQ-29212-4.6-018"]
def QosDecisionSource.referencePoint : QosDecisionSource → String
  | .applicationFunction => "Rx"
  | .pcef => "Gx"
  | .subscriptionRepository => "Sp"
  | .bberf => "Gxx"

@[req "REQ-29212-4.6-019"]
theorem bberf_source_point : QosDecisionSource.bberf.referencePoint = "Gxx" := rfl

/-- The PCRF sends the QoS rules to the BBERF (of the right flow mobility access, when IP flow
mobility applies) for every service data flow under PCC control. -/
@[req "REQ-29212-4.6-011" "REQ-29212-4.6-014" "REQ-29212-4.6-020"]
def qosRulesFor (preconf : String → Nat) (pccRules : List Rule) (onThisAccess : String → Bool)
    (tunnel : Option Tunnel) : List QosRule :=
  (pccRules.filter (fun r => onThisAccess r.name)).map (fun r => qosRuleOf preconf r tunnel)

theorem qosRulesFor_names (p : String → Nat) (rs : List Rule) (t : Option Tunnel) :
    (qosRulesFor p rs (fun _ => true) t).map (·.name) = rs.map (·.name) := by
  simp [qosRulesFor, qosRuleOf, Function.comp_def, List.filter_eq_self.mpr]

/-- Bearer the BBF of the BBERF binds a flow to: the one of the QoS class of its rule. -/
@[req "REQ-29212-4.6-023"]
def bbfBinding (bearerOfQci : Nat → Option Nat) (r : QosRule) : Option Nat :=
  r.qos.bind (fun q => q.qci.bind bearerOfQci)

/-- Events the BBERF reports are those of the installed triggers; rule status changes are
reported on request. -/
@[req "REQ-29212-4.6-024" "REQ-29212-4.6-026"]
def reportedEvents (installed : List String) (occurred : List String) : List String :=
  occurred.filter (fun e => installed.contains e)

/-- When the AF subscribes to loss of the AF signalling bearer, the PCRF asks the BBERF for
loss of resources of those rules once. -/
@[req "REQ-29212-4.6-021"]
def subscribeSignallingLoss (afSubscribed : Bool) (already : List String) (signalling : List String) :
    List String :=
  if afSubscribed then already ++ signalling.filter (fun r => !already.contains r) else already

theorem subscribeSignallingLoss_idem (b : Bool) (a s : List String) :
    subscribeSignallingLoss b (subscribeSignallingLoss b a s) s =
      subscribeSignallingLoss b a s := by
  cases b
  · rfl
  · simp only [subscribeSignallingLoss, ite_true]
    have h : s.filter (fun r => !(a ++ s.filter (fun r => !a.contains r)).contains r) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      by_cases hxa : x ∈ a <;> simp [hxa, hx]
    rw [h, List.append_nil]

/-- A BBERF supporting resource sharing reserves for the rules sharing resources when the PCRF
asks for it. -/
@[req "REQ-29212-4.6-027"]
def bberfSharingApplies (requestedByPcrf supportsSharing : Bool) : Bool :=
  requestedByPcrf && supportsSharing

/-- The situations in which the BBERF asks for QoS rules. -/
inductive BberfRequestCause where
  | sessionEstablishment
  | resourceModification
  | eventTrigger
  deriving DecidableEq, Repr

@[req "REQ-29212-4.6-028"]
def bberfRequests (cause : BberfRequestCause) (triggerArmed : Bool) : Bool :=
  cause != .eventTrigger || triggerArmed

theorem bberfRequests_establishment (a : Bool) : bberfRequests .sessionEstablishment a = true := rfl

/-- The Gx sessions a Gateway Control session is linked to are determined from the reports of
both BBERF and PCEF. -/
@[req "REQ-29212-4.6-022"]
def linkedGxSessions (sameSubscriber : Nat → Bool) (gxSessions : List Nat) : List Nat :=
  gxSessions.filter sameSubscriber

end FiveGLean.TS29212
