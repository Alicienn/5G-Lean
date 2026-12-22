/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23503.Atsss
import FiveGLean.TS29512.ConditionedRules

/-!
# TS 23.503 clause 6.3: the PCC rule and its operations

The information of a PCC rule (table 6.3.1) as far as it constrains behaviour, the validity
conditions the table states, and the operations on rules with deferred activation and
deactivation, checked against `conditionedState` and `passes` of TS 29.512.
-/

namespace FiveGLean.TS23503.PccRule

open FiveGLean.Spec
open FiveGLean.TS29512

/-! ## Contents of a rule (6.3.1) -/

/-- The kind of a service data flow filter. -/
inductive FilterKind where
  | ip | ethernet
  deriving DecidableEq, Repr

/-- A service data flow template: filters, or an application identifier. -/
@[req "REQ-23503-6.3.1-020"]
inductive Template where
  | filters (kinds : List FilterKind) (matchAll : Bool)
  | application (appId : String)
  deriving DecidableEq, Repr

/-- All filters of a template are of one type, and an application identifier is for IP
sessions only. -/
@[req "REQ-23503-6.3.1-021" "REQ-23503-6.3.1-022"]
def Template.valid (sessionIsIp : Bool) : Template → Bool
  | .filters ks _ => ks.all (· == .ip) || ks.all (· == .ethernet)
  | .application _ => sessionIsIp

theorem template_one_kind (ip m : Bool) (ks : List FilterKind)
    (h : Template.valid ip (.filters ks m) = true) :
    ∀ a ∈ ks, ∀ b ∈ ks, a = b := by
  intro a ha b hb
  simp only [Template.valid, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> rw [h a ha, h b hb]

/-- How the charging is done, and what is charged. -/
structure Charging where
  chargingKey : Option Nat := none
  serviceId : Option Nat := none
  method : Option String := none
  measurement : Option String := none
  serviceIdLevel : Bool := false
  notCharged : Bool := false
  afRecord : Option (String × List Nat) := none
  deriving DecidableEq, Repr

/-- The parameters of QoS control of a rule. -/
structure Qos where
  mbr : Option (Nat × Nat) := none
  gbr : Option (Nat × Nat) := none
  averagingWindow : Option Nat := none
  sharingUl : Option Nat := none
  sharingDl : Option Nat := none
  bindDefault : Bool := false
  bindDefaultApplyParams : Bool := false
  reflective : Bool := false
  rqiPrecedenceHint : Bool := false
  maxDataBurst : Option Nat := none
  deriving DecidableEq, Repr

/-- The reporting frequency of QoS monitoring. -/
inductive Frequency where
  | periodic (period : Option Nat)
  | eventTriggered (period : Option Nat) (thresholds : List Nat) (minimumWait : Option Nat)
  deriving DecidableEq, Repr

/-- QoS monitoring of a rule. -/
structure Monitoring where
  parameter : String
  frequency : Frequency
  directNotification : Bool := false
  target : Option String := none
  deriving DecidableEq, Repr

/-- The application function influence on traffic routing: DNAIs with steering policy and
N6 routing information, or a subscription to user plane change events, with latency
requirements, edge relocation, EAS correlation and N6 delay. -/
@[req "REQ-23503-6.3.1-049" "REQ-23503-6.3.1-050" "REQ-23503-6.3.1-051" "REQ-23503-6.3.1-052"]
structure AfInfluence where
  dnais : List (Nat × Option String × Option String) := []
  trafficCorrelation : Bool := false
  upChangeSubscription : Option (String × String × Bool) := none
  latencyRequirement : Option Nat := none
  simultaneousConnectivity : Option (Bool × Option Nat) := none
  easCorrelation : Bool := false
  trafficCorrelationId : Option Nat := none
  commonEasAddress : Option String := none
  fqdns : List String := []
  nefInformation : Option String := none
  n6Delay : Bool := false
  deriving DecidableEq, Repr

/-- A PCC rule with the fields of table 6.3.1 that constrain behaviour. -/
@[req "REQ-23503-6.3.1-001"]
structure Rule where
  id : Nat
  precedence : Nat
  template : Template
  dynamic : Bool := true
  muted : Bool := false
  gateOpen : Bool := true
  charging : Charging := {}
  qos : Qos := {}
  monitoringKey : Option Nat := none
  excludeFromSession : Bool := false
  nonAccessChargingKey : Option Nat := none
  nonAccessMonitoringKey : Option Nat := none
  redirectUl : Option String := none
  redirectDl : Option String := none
  upPathNotification : Option Bool := none
  preserveUeIp : Bool := false
  transportMode : Option String := none
  steering : Option SteerFunctionality := none
  steeringIndUl : Option String := none
  steeringIndDl : Option String := none
  monitoring : Option Monitoring := none
  influence : Option AfInfluence := none
  deriving Repr

/-- A dynamically provided rule with the identifier of a predefined one replaces it, so the
identifier is unique within the session. -/
@[req "REQ-23503-6.3.1-015" "REQ-23503-6.3.1-016"]
def install (rules : List Rule) (r : Rule) : List Rule := r :: rules.filter (·.id != r.id)

theorem install_unique (rs : List Rule) (r : Rule) :
    ∀ x ∈ install rs r, x.id = r.id → x = r := by
  intro x hx h
  rcases List.mem_cons.1 hx with rfl | hx
  · rfl
  · have := (List.mem_filter.1 hx).2
    simp [h] at this

/-- The precedence orders the rules for detection at the UPF; downlink packets are matched
against all templates of the session, uplink packets against those of their QoS Flow. -/
@[req "REQ-23503-6.3.1-017" "REQ-23503-6.3.1-018" "REQ-23503-6.3.1-019"]
def candidates (uplink : Bool) (flowOf : Rule → Nat) (flow : Nat) (rules : List Rule) :
    List Rule :=
  if uplink then rules.filter (flowOf · == flow) else rules

theorem downlink_all (f : Rule → Nat) (n : Nat) (rs : List Rule) :
    candidates false f n rs = rs := rfl

/-- The mute parameter stops start and stop notifications; without it they are sent. At most
one rule per application identifier is active at any time. -/
@[req "REQ-23503-6.3.1-023" "REQ-23503-6.3.1-024" "REQ-23503-6.3.1-025"]
def oneActivePerApplication (active : List Rule) : Bool :=
  let apps := active.filterMap fun r => match r.template with
    | .application a => some a
    | _ => none
  apps.eraseDups.length == apps.length

/-- Charging keys and service identifiers are chosen by the operator and may be shared; a
flow that is not charged has no charging key or charging parameters; an omitted method takes
the default of the PDU Session information. -/
@[req "REQ-23503-6.3.1-026" "REQ-23503-6.3.1-027" "REQ-23503-6.3.1-028" "REQ-23503-6.3.1-029"]
def Charging.valid (c : Charging) : Bool :=
  !c.notCharged || (c.chargingKey.isNone && c.serviceId.isNone && c.method.isNone)

theorem notCharged_no_key (c : Charging) (h : c.valid = true) (hn : c.notCharged = true) :
    c.chargingKey = none := by
  unfold Charging.valid at h
  rw [hn] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  exact h.1.1

/-- The charging method of a rule, defaulting to that of the PDU Session information. -/
@[req "REQ-23503-6.3.1-030"]
def Charging.effectiveMethod (c : Charging) (default_ : Option String) : Option String :=
  c.method.or default_

/-- With service identifier level reporting, measurements of all rules with the same
charging key and service identifier are accumulated in one report. -/
@[req "REQ-23503-6.3.1-031" "REQ-23503-6.3.1-032"]
def accumulated (key service : Nat) (measurements : List (Charging × Nat)) : Nat :=
  ((measurements.filter fun m =>
    m.1.chargingKey == some key && m.1.serviceId == some service).map (·.2)).sum

/-- Usage reports generated later for a rule may include the AF record information: the AF
charging identifier and the flow identifiers. If that information must be charged
exclusively, the PCF gives a service identifier no other rule uses. -/
@[req "REQ-23503-6.3.1-002" "REQ-23503-6.3.1-003" "REQ-23503-6.3.1-033" "REQ-23503-6.3.1-034"]
def reportRecord (c : Charging) : Option (String × List Nat) := c.afRecord

/-- A service identifier not used by the given rules. -/
@[req "REQ-23503-6.3.1-035"]
def freshServiceId (used : List Nat) : Nat := used.foldl Nat.max 0 + 1

theorem freshServiceId_fresh (u : List Nat) : freshServiceId u ∉ u := by
  have key : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl Nat.max a ∧ ∀ x ∈ l, x ≤ l.foldl Nat.max a := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro a
      have h := ih (Nat.max a y)
      refine ⟨Nat.le_trans (Nat.le_max_left a y) h.1, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right a x) h.1
      · exact h.2 x hx
  intro h
  have := (key u 0).2 _ h
  unfold freshServiceId at this
  omega

/-- The gate passes or discards the packets of the flow; a closed gate is the "disabled"
flow status of stage 3, which lets nothing pass. -/
@[req "REQ-23503-6.3.1-004" "REQ-23503-6.3.1-036"]
def flowStatus (r : Rule) : FlowStatus := if r.gateOpen then .enabled else .disabled

theorem closed_gate_passes_nothing (r : Rule) (d : PccRuleData) (up : Bool)
    (h : r.gateOpen = false) : passes d (flowStatus r) up = false := by
  unfold flowStatus
  rw [h]
  exact passes_disabled d up

/-- MBR limits the rate of the flow, GBR sets the demand on resources, over the averaging
window; the sharing indications apply resource sharing by equal values in a direction. -/
@[req "REQ-23503-6.3.1-008" "REQ-23503-6.3.1-037" "REQ-23503-6.3.1-038" "REQ-23503-6.3.1-039"]
def resourceDemand (q : Qos) : Nat × Nat := q.gbr.getD (0, 0)

/-- Binding to the QoS Flow of the default QoS rule: the flow is bound to it, and with
"apply PCC rule parameters" the parameters of the rule replace the authorized default
5QI/ARP. -/
@[req "REQ-23503-6.3.1-005" "REQ-23503-6.3.1-006" "REQ-23503-6.3.1-007" "REQ-23503-6.3.1-040"]
def bindsDefault (q : Qos) : Bool := q.bindDefault || q.bindDefaultApplyParams

/-- Whether the parameters of the rule derive the default QoS Flow. -/
@[req "REQ-23503-6.3.1-041"]
def derivesDefaultParams (q : Qos) : Bool := q.bindDefaultApplyParams

/-- A reflective QoS indication controls the RQI marking and RQA; it is not used on a match
all rule, nor, when there is one, on rules bound to the default QoS rule. The precedence hint
for reflective QoS is for EPS interworking with N26. -/
@[req "REQ-23503-6.3.1-042" "REQ-23503-6.3.1-043" "REQ-23503-6.3.1-044" "REQ-23503-6.3.1-045"]
def reflectiveAllowed (matchAllPresent : Bool) (r : Rule) : Bool :=
  !r.qos.reflective ||
    (match r.template with
      | .filters _ m => !m
      | .application _ => true) && !(matchAllPresent && bindsDefault r.qos)

theorem no_reflective_match_all (p : Bool) (r : Rule) (ks : List FilterKind)
    (ht : r.template = .filters ks true) (h : reflectiveAllowed p r = true) :
    r.qos.reflective = false := by
  unfold reflectiveAllowed at h
  rw [ht] at h
  simpa using h

/-- Monitoring keys may be shared and are chosen by the operator; a flow can be excluded from
the session level usage monitoring. Non-3GPP access has its own charging and monitoring
keys. -/
@[req "REQ-23503-6.3.1-046" "REQ-23503-6.3.1-047" "REQ-23503-6.3.1-048"]
def countedInSession (r : Rule) : Bool := !r.excludeFromSession

/-- Charging key and monitoring key of the traffic by access. -/
@[req "REQ-23503-6.3.1-072" "REQ-23503-6.3.1-073"]
def keysFor (nonThreeGpp : Bool) (r : Rule) : Option Nat × Option Nat :=
  if nonThreeGpp then
    (r.nonAccessChargingKey.or r.charging.chargingKey,
     r.nonAccessMonitoringKey.or r.monitoringKey)
  else (r.charging.chargingKey, r.monitoringKey)

/-- The uplink and downlink redirect of a rule, and the other enforcement parameters: UP
path change notification, UE IP address preservation, correlation and transport mode. -/
@[req "REQ-23503-6.3.1-063" "REQ-23503-6.3.1-064"]
def redirect (uplink : Bool) (r : Rule) : Option String :=
  if uplink then r.redirectUl else r.redirectDl

/-- The traffic steering control of a rule. -/
@[req "REQ-23503-6.3.1-010" "REQ-23503-6.3.1-011" "REQ-23503-6.3.1-012" "REQ-23503-6.3.1-062"]
def steeringControl (r : Rule) : Bool × Bool :=
  (r.upPathNotification.isSome, r.preserveUeIp)

/-- The AF influence adds, per DNAI, the steering policy or N6 information, and the rest of
the information of TS 23.501 and TS 23.548. -/
@[req "REQ-23503-6.3.1-053" "REQ-23503-6.3.1-054" "REQ-23503-6.3.1-055" "REQ-23503-6.3.1-056"]
def influenceDnais (i : AfInfluence) : List Nat := i.dnais.map (·.1)

/-- The common EAS address, the FQDNs used for EAS discovery, the NEF of the UEs of a
correlation identifier and the consideration of N6 delay. -/
@[req "REQ-23503-6.3.1-057" "REQ-23503-6.3.1-058" "REQ-23503-6.3.1-059" "REQ-23503-6.3.1-060"]
def correlated (i : AfInfluence) : Bool :=
  i.easCorrelation && i.trafficCorrelationId.isSome

/-- The transport mode goes with the MPQUIC functionalities only; see clause 6.1.3.20 for
the indicators and thresholds of the steering modes. -/
@[req "REQ-23503-6.3.1-013" "REQ-23503-6.3.1-061" "REQ-23503-6.3.1-070" "REQ-23503-6.3.1-071"]
def transportModeValid (r : Rule) : Bool :=
  r.transportMode.isNone || r.steering.any Atsss.transportModeApplies

theorem transportMode_needs_mpquic (r : Rule) (m : String) (h : r.transportMode = some m)
    (hv : transportModeValid r = true) : ∃ s, r.steering = some s ∧ s ≠ .mptcp ∧ s ≠ .atsssLl := by
  unfold transportModeValid at hv
  rw [h] at hv
  cases hs : r.steering with
  | none => simp [hs] at hv
  | some s =>
    cases s <;> simp [hs, Atsss.transportModeApplies] at hv <;> exact ⟨_, rfl, by simp, by simp⟩

/-- A steering mode indicator lets the UE or UPF adapt. With load balancing in both
directions and UE assistance in the uplink, the downlink has the same indicator; thresholds
of RTT or loss rate may be given per direction. -/
@[req "REQ-23503-6.3.1-065" "REQ-23503-6.3.1-066" "REQ-23503-6.3.1-067" "REQ-23503-6.3.1-068"]
def indicatorsConsistent (lbBoth : Bool) (r : Rule) : Bool :=
  !(lbBoth && r.steeringIndUl == some "UE_ASSISTANCE") || r.steeringIndDl == r.steeringIndUl

theorem indicatorsConsistent_same (r : Rule) (h : indicatorsConsistent true r = true)
    (hu : r.steeringIndUl = some "UE_ASSISTANCE") : r.steeringIndDl = some "UE_ASSISTANCE" := by
  unfold indicatorsConsistent at h
  simpa [hu] using h

/-- Periodic monitoring needs its reporting period, event triggered monitoring the period,
thresholds and minimum waiting time; monitoring of the available bit rate needs a list of
thresholds. -/
@[req "REQ-23503-6.3.1-074" "REQ-23503-6.3.1-075" "REQ-23503-6.3.1-076" "REQ-23503-6.3.1-077"]
def Monitoring.valid (m : Monitoring) : Bool :=
  (match m.frequency with
    | .periodic p => p.isSome
    | .eventTriggered p ts w => p.isSome && !ts.isEmpty && w.isSome) &&
    (m.parameter != "availableBitrate" || match m.frequency with
      | .eventTriggered _ ts _ => !ts.isEmpty
      | .periodic _ => false)

theorem periodic_needs_period (p : String) (o : Option Nat) (d : Bool) (t : Option String)
    (h : ({ parameter := p, frequency := .periodic o, directNotification := d, target := t } :
      Monitoring).valid = true) : o.isSome = true := by
  simp only [Monitoring.valid, Bool.and_eq_true] at h
  exact h.1

/-- The reporting period also serves to report a measurement failure. -/
def reportingPeriod : Frequency → Option Nat
  | .periodic p => p
  | .eventTriggered p _ _ => p

/-- A direct event notification sends the reports of the UPF to the target of reporting. -/
@[req "REQ-23503-6.3.1-014" "REQ-23503-6.3.1-078"]
def reportDestination (m : Monitoring) (pcfPath : String) : String :=
  if m.directNotification then m.target.getD pcfPath else pcfPath

/-- The exclusion from session level monitoring and the alternative QoS sets of delay
critical flows, which may have a maximum data burst volume. -/
@[req "REQ-23503-6.3.1-009" "REQ-23503-6.3.1-079"]
structure AlternativeSet where
  delayCritical : Bool := false
  maxDataBurst : Option Nat := none
  deriving DecidableEq, Repr

/-- PDU Set parameters and protocol descriptions may differ by direction, the control
information may give the importance of PDUs not marked on N6, and the description may
indicate media over QUIC or a UDP option. -/
@[req "REQ-23503-6.3.1-080" "REQ-23503-6.3.1-081" "REQ-23503-6.3.1-082" "REQ-23503-6.3.1-083"]
structure PduSetControl where
  delayBudgetUl : Option Nat := none
  delayBudgetDl : Option Nat := none
  importanceForUnmarked : Option Nat := none
  protocolUl : Option String := none
  protocolDl : Option String := none
  mediaOverQuic : Bool := false
  udpOption : Bool := false
  deriving DecidableEq, Repr

/-- The steering modes that may use threshold values, as TS 23.501 defines them. -/
@[req "REQ-23503-6.3.1-069"]
def thresholdModes : List SteerModeValue := [.loadBalancing, .priorityBased, .redundant]

/-! ## Operations (6.3.2) -/

/-- A rule with its deferred activation and deactivation times. -/
structure Installed where
  rule : Rule
  activation : Option Nat := none
  deactivation : Option Nat := none
  deriving Repr

/-- The condition data of stage 3 for the deferred times of a rule. -/
def Installed.condition (i : Installed) : ConditionData :=
  { condId := toString i.rule.id, activationTime := i.activation,
    deactivationTime := i.deactivation }

/-- With only a deferred activation time the rule is inactive until then; with only a
deferred deactivation time it is active until then. Stage 3 decides the same way. -/
@[req "REQ-23503-6.3.2-011" "REQ-23503-6.3.2-012" "REQ-23503-6.3.2-013"]
theorem activation_only (now t : Nat) (r : Rule) :
    conditionedState now (Installed.condition ⟨r, some t, none⟩) =
      if t ≤ now then .active else .inactive := rfl

theorem deactivation_only (now t : Nat) (r : Rule) :
    conditionedState now (Installed.condition ⟨r, none, some t⟩) =
      if t ≤ now then .inactive else .active := rfl

/-- Without deferred times a rule is active. -/
theorem no_times_active (now : Nat) (r : Rule) :
    conditionedState now (Installed.condition ⟨r, none, none⟩) = .active := rfl

/-- An installed rule, active or not, can be removed; installing it again replaces it, and
the PCF may activate, modify and deactivate at any time, each rule in one QoS Flow. -/
@[req "REQ-23503-6.3.2-001" "REQ-23503-6.3.2-002" "REQ-23503-6.3.2-010" "REQ-23503-6.3.2-014"]
def remove (rules : List Installed) (id : Nat) : List Installed :=
  rules.filter (·.rule.id != id)

theorem remove_inactive (rs : List Installed) (id : Nat) :
    ∀ x ∈ remove rs id, x.rule.id ≠ id := by
  intro x hx
  simpa using (List.mem_filter.1 hx).2

/-- What an active rule does: detection and mapping of downlink packets, detection of uplink
packets, usage recording and invoking the policies of the rule. -/
@[req "REQ-23503-6.3.2-003" "REQ-23503-6.3.2-004" "REQ-23503-6.3.2-005" "REQ-23503-6.3.2-006"]
structure Effects where
  detectDownlink : Bool
  detectUplink : Bool
  recordUsage : Bool
  invokePolicies : Bool
  deriving DecidableEq, Repr

/-- The effects of a rule in the given state. -/
@[req "REQ-23503-6.3.2-007"]
def effects (active : Bool) (charged monitored : Bool) : Effects :=
  { detectDownlink := active, detectUplink := active,
    recordUsage := active && (charged || monitored), invokePolicies := active }

theorem inactive_no_effect (c m : Bool) : effects false c m = ⟨false, false, false, false⟩ :=
  rfl

/-- The start notification of an application may include filters and the instance
identifier. A predefined rule whose uplink cannot be fully signalled to the UE may also be
applied at further non-GBR QoS Flows of the session. -/
@[req "REQ-23503-6.3.2-008" "REQ-23503-6.3.2-009"]
def uplinkFlows (predefined reflected : Bool) (bound : Nat) (nonGbrFlows : List Nat) :
    List Nat :=
  if predefined && !reflected then bound :: nonGbrFlows else [bound]

theorem uplinkFlows_bound (p r : Bool) (b : Nat) (l : List Nat) : b ∈ uplinkFlows p r b l := by
  unfold uplinkFlows
  split <;> simp

/-- A change of deferred times, or of any attribute of a rule that has one, comes with all
attributes of the rule; changes of QoS or of filters are not deferred. -/
@[req "REQ-23503-6.3.2-015" "REQ-23503-6.3.2-016"]
def acceptModification (current : Installed) (complete : Bool) (changesQosOrFilters : Bool)
    (deferred : Bool) : Bool :=
  (!(current.activation.isSome || current.deactivation.isSome || deferred) || complete) &&
    !(deferred && changesQosOrFilters)

theorem no_deferred_qos (c : Installed) (k : Bool) :
    acceptModification c k true true = false := by
  simp [acceptModification]

end FiveGLean.TS23503.PccRule
