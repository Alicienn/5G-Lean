/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clauses 6.1.3.21, 6.1.3.22 and 6.1.3.24 to 6.1.3.27: QoS control and monitoring

QoS monitoring policies, AF sessions with required QoS, redundant sessions, user plane
remote provisioning, packet delay variation and the exposure of network information.
-/

namespace FiveGLean.TS23503.Monitoring

open FiveGLean.Spec

/-! ## QoS Monitoring control (6.1.3.21) -/

/-- The parameters an AF may request, and those the PCF derives. -/
@[req "REQ-23503-6.1.3.21-001" "REQ-23503-6.1.3.21-002" "REQ-23503-6.1.3.21-003"
  "REQ-23503-6.1.3.21-004"]
inductive Parameter where
  | ulDelay | dlDelay | rtDelay | congestion | dataRate | availableBitrate
  | packetDelayVariation | rtDelayTwoFlows
  deriving DecidableEq, Repr

/-- Whether the PCF derives the parameter from reports, so that they must come to it. -/
def Parameter.derivedByPcf : Parameter → Bool
  | .packetDelayVariation | .rtDelayTwoFlows => true
  | _ => false

/-- What the AF asks: the parameters, whether it wants direct event notification, and the
target of reporting. -/
structure Request where
  parameters : List Parameter
  directNotification : Bool := false
  roundTripLatencyRequirement : Bool := false
  target : Option String := none
  deriving DecidableEq, Repr

/-- A request for monitoring, or a round trip latency requirement, may trigger monitoring of
the flow. -/
@[req "REQ-23503-6.1.3.21-005" "REQ-23503-6.1.3.21-006"]
def triggersMonitoring (r : Request) : Bool :=
  !r.parameters.isEmpty || r.roundTripLatencyRequirement

/-- A policy of a PCC rule: one per parameter, with a target of reporting when the SMF sends
reports directly to it. -/
structure Policy where
  parameter : Parameter
  target : Option String := none
  subscribeTrigger : Bool := false
  deriving DecidableEq, Repr

/-- For an ongoing flow established without a monitoring policy, the PCF may decline. Else it
builds a policy for each parameter. If it wants the reports, because of derived
measurements or by choice, it subscribes to the monitoring trigger and forwards neither the
target of reporting nor the direct notification; if it does not, the SMF reports to the
target. -/
@[req "REQ-23503-6.1.3.21-007" "REQ-23503-6.1.3.21-008" "REQ-23503-6.1.3.21-009"
  "REQ-23503-6.1.3.21-010"]
def policies (declineOngoing ongoingWithout wantsReports : Bool) (r : Request) :
    List Policy :=
  if declineOngoing && ongoingWithout then []
  else
    r.parameters.map fun p =>
      let keep := wantsReports || p.derivedByPcf || !r.directNotification
      { parameter := p,
        target := if keep then none else r.target,
        subscribeTrigger := keep }

/-- A policy that needs reports at the PCF subscribes to them and has no target. -/
@[req "REQ-23503-6.1.3.21-011" "REQ-23503-6.1.3.21-012" "REQ-23503-6.1.3.21-013"]
theorem derived_reports_to_pcf (d o w : Bool) (r : Request) (p : Policy)
    (h : p ∈ policies d o w r) (hd : p.parameter.derivedByPcf = true) :
    p.target = none ∧ p.subscribeTrigger = true := by
  unfold policies at h
  split at h
  · cases h
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
    simp only at hd ⊢
    simp [hd]

theorem subscribed_without_target (d o w : Bool) (r : Request) (p : Policy)
    (h : p ∈ policies d o w r) : p.subscribeTrigger = true → p.target = none := by
  unfold policies at h
  split at h
  · cases h
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
    intro hs
    simp only at hs ⊢
    rw [hs]; rfl

/-! ## AF session with required QoS (6.1.3.22) -/

/-- A set of QoS parameters: a delay budget, an error rate, a bit rate and a burst size. -/
structure QosParameters where
  delayMs : Nat
  errorRatePerMillion : Nat
  bitRate : Nat
  maxBurst : Option Nat := none
  deriving DecidableEq, Repr

/-- The request: a QoS Reference or individual parameters, with the alternatives in order of
preference. -/
@[req "REQ-23503-6.1.3.22-001" "REQ-23503-6.1.3.22-002" "REQ-23503-6.1.3.22-013"
  "REQ-23503-6.1.3.22-014"]
structure QosRequest where
  reference : Option String := none
  individual : Option QosParameters := none
  alternatives : List (String ⊕ QosParameters) := []
  subscribeAllocation : Bool := false
  subscribeTargets : Bool := false
  silentAlternatives : Bool := false
  duration : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- A request names the QoS once, and alternatives come with a subscription to successful
allocation and to the QoS target notifications. -/
@[req "REQ-23503-6.1.3.22-015"]
def QosRequest.valid (r : QosRequest) : Bool :=
  (r.reference.isSome != r.individual.isSome) &&
    (r.alternatives.isEmpty || (r.subscribeAllocation && r.subscribeTargets))

theorem alternatives_need_subscription (r : QosRequest) (h : r.valid = true)
    (ha : r.alternatives ≠ []) : r.subscribeAllocation = true ∧ r.subscribeTargets = true := by
  simp only [QosRequest.valid, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | h
  · exact absurd (List.isEmpty_iff.1 h) ha
  · exact h

/-- A standardized, preconfigured or existing 5QI that matches the parameters is selected. -/
@[req "REQ-23503-6.1.3.22-005"]
def select5qi (table : List (Nat × QosParameters)) (p : QosParameters) : Option Nat :=
  (table.find? fun e => e.2.delayMs ≤ p.delayMs && e.2.errorRatePerMillion ≤
    p.errorRatePerMillion).map (·.1)

theorem select5qi_matches {t p q} (h : select5qi t p = some q) :
    ∃ e ∈ t, e.1 = q ∧ e.2.delayMs ≤ p.delayMs ∧
      e.2.errorRatePerMillion ≤ p.errorRatePerMillion := by
  unfold select5qi at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have hp := List.find?_some he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨e, List.mem_of_find?_eq_some he, rfl, hp.1, hp.2⟩

/-- The PCF rejects parameters it cannot support, and may offer supportable combinations; or
say that the QoS is not supported in the PLMN where the UE is registered, after which the AF
may try again elsewhere. -/
@[req "REQ-23503-6.1.3.22-008" "REQ-23503-6.1.3.22-009" "REQ-23503-6.1.3.22-010"]
inductive Answer where
  | accepted (rule : QosParameters) (alternatives : List QosParameters)
  | rejected (supportable : List QosParameters)
  | notSupportedInPlmn
  deriving DecidableEq, Repr

/-- The parameters of the named QoS, from the references known to the PCF. -/
def resolve (references : List (String × QosParameters)) : String ⊕ QosParameters →
    Option QosParameters
  | .inl name => references.lookup name
  | .inr p => some p

/-- Alternative QoS sets are derived in the AF's order; the PCF may reject requested sets,
and enables QoS notification control with the sets it kept. -/
@[req "REQ-23503-6.1.3.22-016" "REQ-23503-6.1.3.22-017" "REQ-23503-6.1.3.22-018"
  "REQ-23503-6.1.3.22-019"]
def alternativeSets (references : List (String × QosParameters))
    (supported : QosParameters → Bool) (alternatives : List (String ⊕ QosParameters)) :
    List QosParameters :=
  (alternatives.filterMap (resolve references)).filter supported

theorem alternativeSets_supported (rs f l) : ∀ p ∈ alternativeSets rs f l, f p = true :=
  fun _ h => (List.mem_filter.1 h).2

/-- The answer of the PCF. -/
def answerRequest (references : List (String × QosParameters)) (supported : QosParameters → Bool)
    (plmnSupports : Bool) (r : QosRequest) : Answer :=
  if !plmnSupports then .notSupportedInPlmn
  else
    match resolve references
        (match r.reference, r.individual with
          | some n, _ => .inl n
          | none, some p => .inr p
          | none, none => .inl "") with
    | some p =>
      if supported p then .accepted p (alternativeSets references supported r.alternatives)
      else .rejected ((r.alternatives.filterMap (resolve references)).filter supported)
    | none => .rejected []

theorem accepted_supported {rs f s r p a} (h : answerRequest rs f s r = .accepted p a) :
    f p = true ∧ ∀ q ∈ a, f q = true := by
  unfold answerRequest at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i hs
        simp only [Answer.accepted.injEq] at h
        obtain ⟨h1, h2⟩ := h
        subst h1 h2
        exact ⟨hs, alternativeSets_supported _ _ _⟩
      · cases h
    · cases h

/-- Changes of the reference, the individual parameters or the alternatives, while the
session is running, update the rule. -/
@[req "REQ-23503-6.1.3.22-003" "REQ-23503-6.1.3.22-004" "REQ-23503-6.1.3.22-006"]
def update (old new : QosRequest) : QosRequest :=
  { old with reference := new.reference.or old.reference,
             individual := new.individual.or old.individual,
             alternatives := if new.alternatives.isEmpty then old.alternatives
                             else new.alternatives }

/-- The rule follows the request: the PCF updates the sets it holds. -/
@[req "REQ-23503-6.1.3.22-007" "REQ-23503-6.1.3.22-021" "REQ-23503-6.1.3.22-022"]
theorem update_changes (old new : QosRequest) (n : String) (h : new.reference = some n) :
    (update old new).reference = some n := by
  simp [update, h]

/-- The AF may provide traffic characteristics and request measurements; the PCF informs it
of relevant events, and includes in a notification the reference of the alternative set, or
says that the lowest priority one cannot be fulfilled. -/
@[req "REQ-23503-6.1.3.22-011" "REQ-23503-6.1.3.22-012" "REQ-23503-6.1.3.22-020"]
structure Notice where
  alternativeSet : Option String := none
  lowestFails : Bool := false
  deriving DecidableEq, Repr

/-- The UE need not be told of changes of alternative profiles. -/
@[req "REQ-23503-6.1.3.22-023"]
def informUe (silent : Bool) (changed : Bool) : Bool := changed && !silent

/-- With a QoS duration and inactivity interval, resources are allocated at the start of
each duration and released at its end. -/
@[req "REQ-23503-6.1.3.22-024" "REQ-23503-6.1.3.22-025"]
def allocated (duration period : Nat) (now : Nat) : Bool := decide (now % period < duration)

/-- The PCF may ask to monitor the traffic parameter, such as the N6 jitter, and the AF may
ask for monitoring of the session. -/
@[req "REQ-23503-6.1.3.22-026" "REQ-23503-6.1.3.22-027"]
def monitorsJitter (periodicity : Option Nat) : Bool := periodicity.isSome

/-! ## Redundant sessions, remote provisioning (6.1.3.24, 6.1.3.25) -/

/-- Two redundant sessions with disjoint user plane paths may be requested when a service
needs redundancy. -/
@[req "REQ-23503-6.1.3.24-001" "REQ-23503-6.1.3.24-002"]
def requestRedundancy (services : List (String × Bool)) : Bool := services.any (·.2)

/-- For an onboarding DNN and S-NSSAI the PCF restricts the session to the provisioning and
DNS servers, taken from the onboarding configuration, whose provisioning addresses may be IP
addresses or FQDNs. -/
@[req "REQ-23503-6.1.3.25-001" "REQ-23503-6.1.3.25-002" "REQ-23503-6.1.3.25-003"]
def onboardingFilters (onboarding : Bool) (provisioning dns : List String) :
    Option (List String) :=
  if onboarding then some (provisioning ++ dns) else none

theorem onboarding_only_listed (p d : List String) :
    ∀ x ∈ (onboardingFilters true p d).getD [], x ∈ p ∨ x ∈ d := by
  intro x hx
  exact List.mem_append.1 hx

/-! ## Packet delay variation (6.1.3.26) -/

/-- Reporting by events: a report when a measurement matches or exceeds the threshold, none
during the minimum waiting time. -/
structure Reporter where
  threshold : Nat
  minimumWait : Nat
  lastReport : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether the PCF reports at time `now` for a measured value, and the new state. -/
@[req "REQ-23503-6.1.3.26-004" "REQ-23503-6.1.3.26-005" "REQ-23503-6.1.3.26-006"]
def Reporter.measure (r : Reporter) (now value : Nat) : Bool × Reporter :=
  if r.threshold ≤ value && r.lastReport.all (fun t => t + r.minimumWait ≤ now) then
    (true, { r with lastReport := some now })
  else (false, r)

/-- After a report nothing is reported before the minimum waiting time has passed. -/
theorem no_report_during_wait (r : Reporter) (t now v : Nat) (h : r.lastReport = some t)
    (hn : now < t + r.minimumWait) : (r.measure now v).1 = false := by
  unfold Reporter.measure
  have : ¬ t + r.minimumWait ≤ now := by omega
  simp [h, this]

theorem report_after_wait (r : Reporter) (t now v : Nat) (h : r.lastReport = some t)
    (hn : t + r.minimumWait ≤ now) (hv : r.threshold ≤ v) : (r.measure now v).1 = true := by
  simp [Reporter.measure, h, hn, hv]

#guard ({ threshold := 5, minimumWait := 10 : Reporter }.measure 3 7).1
#guard !({ threshold := 5, minimumWait := 10 : Reporter }.measure 3 4).1

/-- The delay variation request goes with the packet delay request: the PCF builds the
policy from both and subscribes to the reports. -/
@[req "REQ-23503-6.1.3.26-001" "REQ-23503-6.1.3.26-002" "REQ-23503-6.1.3.26-003"]
def variationPolicy (delayRequest variationRequest : Bool) : Option Policy :=
  if delayRequest && variationRequest then
    some { parameter := .packetDelayVariation, subscribeTrigger := true }
  else none

/-! ## Exposure and round trip latency (6.1.3.27) -/

/-- The information an AF may subscribe to for codec and traffic adaptation; the PCF builds
monitoring policies in the rule of the flow. -/
@[req "REQ-23503-6.1.3.27.1-001" "REQ-23503-6.1.3.27.1-002" "REQ-23503-6.1.3.27.1-003"]
def exposurePolicies (asked : List Parameter) : List Policy :=
  asked.map fun p => { parameter := p, subscribeTrigger := true }

/-- ECN marking for L4S, or monitoring of congestion, but not both on a flow. -/
inductive CongestionFeedback where
  | none_ | l4s | monitoring
  deriving DecidableEq, Repr

/-- The choice of the PCF: L4S when the AF indicates support or local configuration says so,
explicitly or implicitly; else monitoring if asked. It is also enabled when the SMF detects
L4S traffic, or reports the detected application. -/
@[req "REQ-23503-6.1.3.27.1-004" "REQ-23503-6.1.3.27.1-005" "REQ-23503-6.1.3.27.1-006"]
def feedback (afSaysL4s localL4s detected monitoringAsked : Bool) : CongestionFeedback :=
  if afSaysL4s || localL4s || detected then .l4s
  else if monitoringAsked then .monitoring else .none_

theorem feedback_exclusive (a l d m : Bool) :
    ¬ (feedback a l d m = .l4s ∧ feedback a l d m = .monitoring) := by
  intro ⟨h1, h2⟩
  rw [h1] at h2
  cases h2

/-- The averaging window, and a data rate limitation report for a non-GBR flow or the whole
session, may be asked. -/
@[req "REQ-23503-6.1.3.27.1-007" "REQ-23503-6.1.3.27.1-008" "REQ-23503-6.1.3.27.1-009"]
structure ExposureRequest where
  averagingWindowMs : Option Nat := none
  rateLimitFlow : Bool := false
  rateLimitSession : Bool := false
  deriving DecidableEq, Repr

/-- With a round trip latency requirement the two one-way delay budgets may differ, but
their sum does not exceed it. -/
@[req "REQ-23503-6.1.3.27.2-001" "REQ-23503-6.1.3.27.2-002" "REQ-23503-6.1.3.27.2-006"]
def rtSplitValid (rtLimit ulBudget dlBudget : Nat) : Bool := ulBudget + dlBudget ≤ rtLimit

/-- The PCF builds an UL and a DL monitoring policy for the two correlated flows and tracks
the delays independently. -/
@[req "REQ-23503-6.1.3.27.2-003" "REQ-23503-6.1.3.27.2-004"]
def rtPolicies : List Policy :=
  [{ parameter := .ulDelay, subscribeTrigger := true },
   { parameter := .dlDelay, subscribeTrigger := true }]

/-- From the monitoring results the PCF may shift budget from one direction to the other. -/
@[req "REQ-23503-6.1.3.27.2-005"]
def rebalance (rtLimit ulMeasured ulBudget dlBudget : Nat) : Nat × Nat :=
  let ul := min rtLimit (max ulMeasured ulBudget)
  (ul, min dlBudget (rtLimit - ul))

theorem rebalance_valid (l u a b : Nat) :
    rtSplitValid l (rebalance l u a b).1 (rebalance l u a b).2 = true := by
  unfold rtSplitValid rebalance
  apply decide_eq_true
  simp only
  omega

/-! ## Multi-modal services, PDU Sets and traffic parameters (6.1.3.27.3 to .10) -/

/-- A data flow of a multi-modal service: its flow description and QoS, and monitoring
requirements. -/
@[req "REQ-23503-6.1.3.27.3-001" "REQ-23503-6.1.3.27.3-002" "REQ-23503-6.1.3.27.3-003"
  "REQ-23503-6.1.3.27.3-004"]
structure ModalFlow where
  serviceId : Nat
  flowDescription : String
  qos : String ⊕ QosParameters
  monitoring : List Parameter := []
  deriving DecidableEq, Repr

/-- The AF may ask monitoring for each flow of a multi-modal service identifier. -/
@[req "REQ-23503-6.1.3.27.3-005"]
def monitoringFor (id : Nat) (flows : List ModalFlow) : List Parameter :=
  ((flows.filter (·.serviceId == id)).map (·.monitoring)).flatten

/-- PDU Set handling: protocol descriptions and on-path signalling, control information,
alternative sets with PDU Set parameters, and the requested delay budget, error rate and
integrated handling. -/
structure PduSetRequest where
  protocolDescription : Option String := none
  onPathSignalling : Option String := none
  delayBudgetMs : Option Nat := none
  errorRate : Option Nat := none
  integratedHandling : Option Bool := none
  importance : Option Nat := none
  deriving DecidableEq, Repr

/-- The delay budget and the error rate of a direction come together. -/
@[req "REQ-23503-6.1.3.27.4-005"]
def PduSetRequest.valid (r : PduSetRequest) : Bool :=
  r.delayBudgetMs.isSome == r.errorRate.isSome

/-- The PDU Set part of a PCC rule, from the request or local configuration. -/
@[req "REQ-23503-6.1.3.27.4-001" "REQ-23503-6.1.3.27.4-002" "REQ-23503-6.1.3.27.4-003"]
def pduSetRule (request : PduSetRequest) (localDescription : Option String) : PduSetRequest :=
  { request with protocolDescription := request.protocolDescription.or localDescription }

/-- The PCF may also derive alternative sets with PDU Set parameters, and an importance for
PDUs not marked on N6. -/
@[req "REQ-23503-6.1.3.27.4-004" "REQ-23503-6.1.3.27.4-006"]
def defaultImportance (request : Option Nat) (configured : Nat) : Nat :=
  request.getD configured

/-- From periodicity information the PCF may build a rule with traffic parameter
information and measurement. -/
@[req "REQ-23503-6.1.3.27.6-001"]
def trafficParameterRule (periodicityMs : Option Nat) : Option (Nat × Bool) :=
  periodicityMs.map (·, true)

/-- Without the UE's support for multiplexed media identification, the PCF rejects an uplink
request for multiplexed flows, or generates rules and tells the AF that differentiated QoS
is not supported. -/
@[req "REQ-23503-6.1.3.27.7-001"]
def multiplexedAnswer (ueSupports hasUplink reject : Bool) : Bool × Bool :=
  if ueSupports || !hasUplink then (true, false)
  else if reject then (false, true) else (true, true)

/-- The protocol description of downlink traffic using a UDP option goes into the rules by
local policy. -/
@[req "REQ-23503-6.1.3.27.8-001"]
def udpOptionDescription (localPolicy : Bool) (description : Option String) : Option String :=
  if localPolicy then description else none

/-- Expedited data transfer: two media flows with the same filter and different QoS; a rule
for each, reflective QoS for the expedited one and, by configuration, for the other; a rule
without reflective QoS takes a precedence value above the reserved range. -/
@[req "REQ-23503-6.1.3.27.9-001" "REQ-23503-6.1.3.27.9-002" "REQ-23503-6.1.3.27.9-003"]
structure ExpeditedRule where
  expedited : Bool
  reflective : Bool
  precedence : Nat
  deriving DecidableEq, Repr

/-- Build the rule of one flow. -/
def expeditedRule (ueSupportsReflective expedited configured : Bool)
    (reservedMax base : Nat) : Option ExpeditedRule :=
  if !ueSupportsReflective then none
  else
    let reflective := expedited || configured
    some ⟨expedited, reflective, if reflective then base else max base (reservedMax + 1)⟩

theorem expedited_is_reflective {c m b e} (h : expeditedRule true true c m b = some e) :
    e.reflective = true := by
  simp only [expeditedRule, Bool.not_true, Bool.false_eq_true, ite_false, Bool.true_or,
    Option.some.injEq] at h
  subst h; rfl

theorem non_reflective_above_reserved {x c m b e}
    (h : expeditedRule true x c m b = some e) (hr : e.reflective = false) :
    m < e.precedence := by
  simp only [expeditedRule, Bool.not_true, Bool.false_eq_true, ite_false, Option.some.injEq]
    at h
  subst h
  simp only at hr ⊢
  rw [hr]
  simp only [Bool.false_eq_true, ite_false]
  omega

/-- The indication of a RAN controlled uplink bitrate recommendation from the AF goes into
the PCC rule if the local policy allows it. -/
@[req "REQ-23503-6.1.3.27.10-001" "REQ-23503-6.1.3.27.10-002"]
def bitrateRecommendation (afIndication operatorAllows : Bool) : Bool :=
  afIndication && operatorAllows

end FiveGLean.TS23503.Monitoring
