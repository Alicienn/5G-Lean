/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.ConditionedRules

/-!
# TS 23.503 clause 6.2.2: the Session Management Function

The SMF enforces the PCC rules: the gate and credit conditions under which a service data
flow passes, the handling of rules and sessions, the QoS parameters of the QoS Flows,
application detection and traffic steering. The GFBR of clause 6.2.2.4 is checked against
`flowGbr` of TS 29.512.
-/

namespace FiveGLean.TS23503.Smf

open FiveGLean.Spec
open FiveGLean.TS29512

/-! ## Gates and credit (6.2.2.1) -/

/-- What the SMF knows about one service data flow. -/
structure FlowState where
  policyControl : Bool
  gateOpen : Bool := true
  chargingControl : Bool
  online : Bool := false
  credit : Bool := false
  reauthorizing : Bool := false
  ruleActive : Bool := true
  deriving DecidableEq, Repr

/-- A flow passes if and only if the conditions of policy control (open gate) and of
charging control (authorized credit for online charging) that apply to it hold; during a
credit re-authorization the SMF may let it pass. -/
@[req "REQ-23503-6.2.2.1-001" "REQ-23503-6.2.2.1-005" "REQ-23503-6.2.2.1-007"
  "REQ-23503-6.2.2.1-008"]
def passes (lenient : Bool) (f : FlowState) : Bool :=
  f.ruleActive && (!f.policyControl || f.gateOpen) &&
    (!(f.chargingControl && f.online) || f.credit || (lenient && f.reauthorizing))

theorem policy_only (l : Bool) (f : FlowState) (hp : f.policyControl = true)
    (hc : f.chargingControl = false) (ha : f.ruleActive = true) :
    passes l f = f.gateOpen := by
  simp [passes, hp, hc, ha]

theorem closed_gate_blocks (l : Bool) (f : FlowState) (hp : f.policyControl = true)
    (hg : f.gateOpen = false) : passes l f = false := by
  simp [passes, hp, hg]

/-- Leniency during re-authorization only ever lets more flows through. -/
@[req "REQ-23503-6.2.2.1-006"]
theorem strict_passes_lenient (f : FlowState) (h : passes false f = true) :
    passes true f = true := by
  unfold passes at h ⊢
  simp only [Bool.false_and, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  exact ⟨h.1, .inl h.2⟩

/-- The SMF converts a 5QI to its 5G QoS characteristics. -/
@[req "REQ-23503-6.2.2.1-002"]
def characteristics (standard : List (Nat × String)) (signalled : List (Nat × String))
    (fiveQi : Nat) : Option String :=
  (signalled.lookup fiveQi).or (standard.lookup fiveQi)

/-- It instructs the UPF to enforce the authorized QoS, such as by DSCP marking, and gives
the UE packet filters with the content of the SDF template filters. -/
@[req "REQ-23503-6.2.2.1-003" "REQ-23503-6.2.2.1-004"]
def ueFilters (provided : Bool) (template : List String) : List String :=
  if provided then template else []

theorem ueFilters_same (t : List String) : ueFilters true t = t := rfl

/-! ## Rules and sessions -/

/-- A PCC rule at the SMF. -/
structure Rule where
  id : Nat
  predefined : Bool := false
  content : String := ""
  deriving DecidableEq, Repr

/-- Several PCFs may serve an SMF, which selects the one of clause 6.3.7.1 of TS 23.501,
unless the charging characteristics tell it to set up no policy association. -/
@[req "REQ-23503-6.2.2.1-009" "REQ-23503-6.2.2.1-010" "REQ-23503-6.2.2.1-011"]
def selectPcf (noAssociationIndicator : Bool) (candidates : List Nat)
    (suitable : Nat → Bool) : Option Nat :=
  if noAssociationIndicator then none else candidates.find? suitable

theorem indicator_no_pcf (c : List Nat) (s : Nat → Bool) : selectPcf true c s = none := rfl

/-- Modify a rule at the request of the PCF: one atomic step equal to removing the old rule
and activating the new one; a predefined rule is not modified. -/
@[req "REQ-23503-6.2.2.1-012" "REQ-23503-6.2.2.1-013" "REQ-23503-6.2.2.1-014"]
def modify (rules : List Rule) (new : Rule) : List Rule :=
  if rules.any (fun r => r.id == new.id && r.predefined) then rules
  else new :: rules.filter (·.id != new.id)

theorem modify_predefined (rs : List Rule) (old new : Rule) (h : old ∈ rs)
    (hp : old.predefined = true) (hi : old.id = new.id) : modify rs new = rs := by
  unfold modify
  have : rs.any (fun r => r.id == new.id && r.predefined) = true :=
    List.any_eq_true.2 ⟨old, h, by simp [hi, hp]⟩
  simp [this]

/-- Predefined rules are supported: they are activated by their identifier. -/
@[req "REQ-23503-6.2.2.1-015" "REQ-23503-6.2.2.1-025"]
def activatePredefined (known : List Rule) (id : Nat) : Option Rule :=
  known.find? fun r => r.id == id && r.predefined

/-- The default charging method, if configured, is given to the PCF at the first
interaction. -/
@[req "REQ-23503-6.2.2.1-016" "REQ-23503-6.2.2.1-017" "REQ-23503-6.2.2.1-018"]
def initialReport (defaultCharging : Option String) (usage : List (Nat × Nat)) :
    Option String × List (Nat × Nat) :=
  (defaultCharging, usage)

/-- The state of the PDU Session for the SMF. -/
inductive SessionState where
  | established | rejected | terminating
  deriving DecidableEq, Repr

/-- At establishment the SMF starts the association; without any activated rule it rejects
the session. -/
@[req "REQ-23503-6.2.2.1-019" "REQ-23503-6.2.2.1-020"]
def onEstablishment (activated : List Rule) : SessionState :=
  if activated.isEmpty then .rejected else .established

/-- Later, without any active rule, or when the PCF ends the association, the SMF terminates
the session. -/
@[req "REQ-23503-6.2.2.1-021" "REQ-23503-6.2.2.1-022"]
def onUpdate (active : List Rule) (pcfTerminated : Bool) : SessionState :=
  if pcfTerminated || active.isEmpty then .terminating else .established

theorem no_rule_ends (b : Bool) : onUpdate [] b = .terminating := by
  cases b <;> rfl

/-- The QoS Flows without an active rule are terminated by a session modification. -/
@[req "REQ-23503-6.2.2.1-023"]
def flowsToDelete (flows : List (Nat × List Rule)) : List Nat :=
  (flows.filter (·.2.isEmpty)).map (·.1)

/-- A modification of the session first consults the triggers, then the re-authorization
triggers for the rules that are unaffected or modified. -/
@[req "REQ-23503-6.2.2.1-024"]
def onSessionModification (trigger reauthorization : Bool) : Bool × Bool :=
  (trigger, reauthorization)

/-- The outcome of a rule operation, which the SMF reports to the PCF. -/
structure RuleOutcome where
  rule : Nat
  success : Bool
  alternative : Option Nat := none
  cause : Option String := none
  maxWait : Option Nat := none
  deriving DecidableEq, Repr

/-- Activation is rejected when no QoS Flow can satisfy the binding, and every outcome is
reported; a successful one names the alternative set the fulfilled QoS matches. -/
@[req "REQ-23503-6.2.2.1-026" "REQ-23503-6.2.2.1-027" "REQ-23503-6.2.2.1-028"]
def activate (flowFeasible : Bool) (alternative : Option Nat) (r : Rule) : RuleOutcome :=
  if flowFeasible then { rule := r.id, success := true, alternative }
  else { rule := r.id, success := false, cause := some "resource allocation failure" }

theorem activate_reports (f : Bool) (a : Option Nat) (r : Rule) : (activate f a r).rule = r.id := by
  unfold activate
  split <;> rfl

/-- A rule activated by the PCF that disappears without its instruction is reported, with
the RAN or NAS release cause if available. -/
@[req "REQ-23503-6.2.2.1-029" "REQ-23503-6.2.2.1-030"]
def removalReport (activatedByPcf instructed : Bool) (r : Nat) (cause : Option String) :
    Option (Nat × Option String) :=
  if activatedByPcf && !instructed then some (r, cause) else none

/-- A UE in suspend state, or unreachable (for example in extended idle mode DRX), keeps
the rules from being enforced; the SMF says why, with a maximum waiting time. -/
@[req "REQ-23503-6.2.2.1-031" "REQ-23503-6.2.2.1-033"]
def notEnforced (suspended unreachable : Bool) (estimatedWait : Option Nat) (r : Nat) :
    Option RuleOutcome :=
  if suspended then some { rule := r, success := false, cause := some "UE in suspend state" }
  else if unreachable then
    some { rule := r, success := false, cause := some "UE unreachable", maxWait := estimatedWait }
  else none

/-- The PCF then subscribes to resumption, or waits for the maximum waiting time and may
subscribe to reachability. -/
@[req "REQ-23503-6.2.2.1-032" "REQ-23503-6.2.2.1-034"]
def retryAfter (o : RuleOutcome) (now : Nat) : Option Nat := o.maxWait.map (now + ·)

/-! ## Detection, measurement and QoS control (6.2.2.2 to 6.2.2.4) -/

/-- A service data flow template with its filters; a filter may require explicit signalling
of the traffic mapping information to the UE. -/
@[req "REQ-23503-6.2.2.2-002" "REQ-23503-6.2.2.2-003" "REQ-23503-6.2.2.2-004"]
structure Template where
  appId : Option String := none
  filters : List (String × Bool) := []
  deriving DecidableEq, Repr

/-- Application detection filters may be extended with the PFDs of the NEF. -/
@[req "REQ-23503-6.2.2.2-001"]
def extendDetection (local_ pfds : List String) : List String := local_ ++ pfds

/-- When the volume threshold is reached the consumed time is reported as well, and combined
measurement needs a new time threshold together with a new volume threshold. -/
@[req "REQ-23503-6.2.2.3-016"]
def combinedContinues (newVolume newTime : Option Nat) : Bool :=
  newVolume.isSome && newTime.isSome

/-- The parameters of a PCC rule that set those of a QoS Flow. -/
structure QosRule where
  fiveQi : Nat
  arp : Nat
  qnc : Option Bool := none
  priorityLevel : Option Nat := none
  averagingWindow : Option Nat := none
  maxBurst : Option Nat := none
  pduSetBudget : Option Nat := none
  maxLossRate : Option Nat := none
  alternatives : List Nat := []
  nonStandardCharacteristics : Option String := none
  sharing : SharingQos := {}
  deriving DecidableEq, Repr

/-- 5QI and ARP are those of the rule; other parameters are used when the rule has them, the
PDU Set ones from the PDU Set Control Information. -/
@[req "REQ-23503-6.2.2.4-001" "REQ-23503-6.2.2.4-002" "REQ-23503-6.2.2.4-003"
  "REQ-23503-6.2.2.4-006"]
structure QosFlowParams where
  fiveQi : Nat
  arp : Nat
  qnc : Option Bool := none
  priorityLevel : Option Nat := none
  averagingWindow : Option Nat := none
  maxBurst : Option Nat := none
  pduSetBudget : Option Nat := none
  maxLossRate : Option Nat := none
  alternatives : List Nat := []
  characteristics : Option String := none
  deriving DecidableEq, Repr

/-- The parameters of the flow of a rule: non-standardized 5QIs come with their signalled
characteristics, and alternative sets stay in the order of the rule. -/
@[req "REQ-23503-6.2.2.4-007" "REQ-23503-6.2.2.4-008"]
def paramsOf (r : QosRule) : QosFlowParams :=
  { fiveQi := r.fiveQi, arp := r.arp, qnc := r.qnc, priorityLevel := r.priorityLevel,
    averagingWindow := r.averagingWindow, maxBurst := r.maxBurst,
    pduSetBudget := r.pduSetBudget, maxLossRate := r.maxLossRate,
    alternatives := r.alternatives, characteristics := r.nonStandardCharacteristics }

theorem paramsOf_keeps_order (r : QosRule) : (paramsOf r).alternatives = r.alternatives := rfl

/-- The GFBR of a GBR QoS Flow is the sum of the GBRs of the bound rules, except that rules
of a sharing set count the highest of the set; this is `flowGbr` of TS 29.512. -/
@[req "REQ-23503-6.2.2.4-004" "REQ-23503-6.2.2.4-005"]
def gfbr (f : Features) (rules : List QosRule) : Nat × Nat :=
  flowGbr f (rules.map (·.sharing))

theorem sharedRate_no_keys (key : SharingQos → Option String) (rate : SharingQos → Nat)
    (l : List SharingQos) (h : ∀ r ∈ l, key r = none) :
    sharedRate key rate l = (l.map rate).sum := by
  have h1 : keysOf key l = [] := by
    have : l.filterMap key = [] := by
      rw [List.filterMap_eq_nil_iff]
      exact h
    simp [keysOf, this]
  have h2 : (l.filter fun r => (key r).isNone) = l := by
    rw [List.filter_eq_self]
    intro r hr
    simp [h r hr]
  simp [sharedRate, h1, h2]

/-- Without sharing keys the GFBR is the sum of the GBRs, as stage 2 says. -/
theorem gfbr_without_sharing (f : Features) (rules : List QosRule)
    (h : ∀ r ∈ rules, r.sharing.sharingKeyUl = none ∧ r.sharing.sharingKeyDl = none) :
    gfbr f rules = ((rules.map (·.sharing.gbrUl)).sum, (rules.map (·.sharing.gbrDl)).sum) := by
  unfold gfbr flowGbr
  split
  · rw [sharedRate_no_keys, sharedRate_no_keys]
    · simp [List.map_map, Function.comp_def]
    · intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
      exact (h r hr).2
    · intro s hs
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
      exact (h r hr).1
  · simp [List.map_map, Function.comp_def]

/-- The QoS Flow of the default QoS rule takes the parameters of the bound rule when that
rule asks to bind to it, else the authorized default 5QI/ARP, with the signalled
characteristics of a non-standardized 5QI. -/
@[req "REQ-23503-6.2.2.4-009" "REQ-23503-6.2.2.4-010" "REQ-23503-6.2.2.4-011"
  "REQ-23503-6.2.2.4-012"]
def defaultFlowParams (bound : Option QosRule) (bindIndication : Bool) (default5qi arp : Nat)
    (signalled : Option String) : QosFlowParams :=
  match bound, bindIndication with
  | some r, true => paramsOf r
  | _, _ => { fiveQi := default5qi, arp, characteristics := signalled }

theorem defaultFlow_without_indication (b : Option QosRule) (q a : Nat) (s : Option String) :
    (defaultFlowParams b false q a s).fiveQi = q ∧ (defaultFlowParams b false q a s).arp = a := by
  cases b <;> exact ⟨rfl, rfl⟩

/-! ## Application detection, steering, ATSSS and slice replacement (6.2.2.5 to 6.2.2.8) -/

/-- The UPF detects start and stop for activated rules with an application identifier, and
reports them if the PCF subscribed and the rule does not mute it. -/
@[req "REQ-23503-6.2.2.5-001" "REQ-23503-6.2.2.5-002"]
def upfReportsApp (hasAppId activated subscribed muted : Bool) : Bool × Bool :=
  (hasAppId && activated, hasAppId && activated && subscribed && !muted)

/-- The SMF forwards the application identifier, start or stop, and the instance
identifiers and filters when deduced. -/
@[req "REQ-23503-6.2.2.5-003"]
def forwardApp (appId : String) (start : Bool) (deduced : Option (Nat × List String)) :
    String × Bool × Option (Nat × List String) :=
  (appId, start, deduced)

/-- The steering configuration of the SMF and the steering information of a rule. -/
@[req "REQ-23503-6.2.2.6-001" "REQ-23503-6.2.2.6-002" "REQ-23503-6.2.2.6-004"]
structure Steering where
  policyIds : List String := []
  dnais : List (Nat × Option String × Option String) := []
  deriving DecidableEq, Repr

/-- The SMF gives the steering information to the UPF, which may insert or remove VLAN
tags according to the policy identifiers. -/
@[req "REQ-23503-6.2.2.6-003" "REQ-23503-6.2.2.6-005"]
def toUpf (configured : List String) (s : Steering) : Steering :=
  { s with policyIds := s.policyIds.filter configured.contains }

theorem toUpf_configured (c : List String) (s : Steering) : ∀ p ∈ (toUpf c s).policyIds, p ∈ c := by
  intro p hp
  simpa using (List.mem_filter.1 hp).2

/-- The SMF may support ATSSS in a MA PDU Session: a rule with the control information
leads to instructions for the UPF and ATSSS rules for the UE. -/
@[req "REQ-23503-6.2.2.7-001" "REQ-23503-6.2.2.7-002"]
def atsssActions (maSession : Bool) (ruleControl : Option String) :
    Option (String × String) :=
  if maSession then ruleControl.map fun c => ("UPF: " ++ c, "UE: " ++ c) else none

/-- The SMF may support network slice replacement. -/
@[req "REQ-23503-6.2.2.8-001"]
def replaceSlice (supported : Bool) (current alternative : Nat) : Nat :=
  if supported then alternative else current

end FiveGLean.TS23503.Smf
