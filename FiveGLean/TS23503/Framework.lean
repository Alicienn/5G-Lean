/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29512.Types

/-!
# TS 23.503 clauses 4 and 5: the policy and charging control framework

The high level requirements of the framework as executable decisions over a small model of a
PDU session: PCC rules with service data flow filters, one detection step used by both policy
control and charging, gates, charging models and rates, and the roaming architectures.
-/

namespace FiveGLean.TS23503

open FiveGLean.Spec
open FiveGLean.TS29512 (AccessType PduSessionType)

/-! ## Scope of the framework (4.1) -/

/-- Radio access technology families relevant for policy decisions. -/
inductive RatType where
  | nr | eutra | wlan | wireline | nrRedCap | nrSatellite
  deriving DecidableEq, Repr

/-- The access type a RAT belongs to. -/
def RatType.access : RatType → AccessType
  | .nr | .eutra | .nrRedCap | .nrSatellite => .access3gpp
  | .wlan | .wireline => .accessNon3gpp

/-- The roaming scenarios of TS 23.501. -/
inductive Roaming where
  | none | localBreakout | homeRouted
  deriving DecidableEq, Repr

/-- The PCF instances involved: the home PCF, and a visited PCF when roaming. -/
inductive PcfRole where
  | pcf | vPcf | hPcf
  deriving DecidableEq, Repr

/-- The PCFs involved in each roaming scenario. -/
def pcfsFor : Roaming → List PcfRole
  | .none => [.pcf]
  | .localBreakout => [.vPcf, .hPcf]
  | .homeRouted => [.vPcf, .hPcf]

/-- Whether a RAT is subject to policy and charging control: every 3GPP and non-3GPP access
is. -/
@[req "REQ-23503-4.1-001"]
def pccApplies (_r : RatType) : Bool := true

/-- Every access type, 3GPP or not, has a RAT under policy control. -/
theorem pccApplies_all_accesses (a : AccessType) : ∃ r, r.access = a ∧ pccApplies r = true := by
  cases a
  · exact ⟨.nr, rfl, rfl⟩
  · exact ⟨.wlan, rfl, rfl⟩

/-- Every roaming scenario has at least one PCF. -/
@[req "REQ-23503-4.1-002"]
theorem pcfsFor_ne_nil (r : Roaming) : pcfsFor r ≠ [] := by cases r <;> decide

/-- An enabling entry: a slice, a DNN, or both. A missing component matches anything. -/
structure EnableEntry where
  snssai : Option String := none
  dnn : Option String := none
  deriving DecidableEq, Repr

/-- Whether an entry names at least a slice or a DNN. -/
def EnableEntry.wellFormed (e : EnableEntry) : Bool := e.snssai.isSome || e.dnn.isSome

/-- Policy and charging control is enabled for a PDU session when an entry for its slice, its
DNN or both matches. -/
@[req "REQ-23503-4.1-003"]
def pccEnabled (entries : List EnableEntry) (snssai dnn : String) : Bool :=
  entries.any fun e =>
    e.wellFormed && e.snssai.all (· == snssai) && e.dnn.all (· == dnn)

theorem pccEnabled_nil (s d : String) : pccEnabled [] s d = false := rfl

#guard pccEnabled [{ dnn := some "internet" }] "1-0001" "internet"
#guard pccEnabled [{ snssai := some "1", dnn := some "ims" }] "1" "internet" == false
#guard pccEnabled [{ snssai := some "1" }] "1" "internet"

/-- The groups of requirements of the framework. -/
inductive RequirementArea where
  | nonSessionManagement | sessionManagement | networkSlice
  deriving DecidableEq, Repr

/-- The clause holding the requirements of an area. -/
@[req "REQ-23503-4.1-004"]
def RequirementArea.clause : RequirementArea → String
  | .nonSessionManagement => "4.2"
  | .sessionManagement => "4.3"
  | .networkSlice => "4.4"

/-! ## Non session management (4.2) -/

/-- The functions that the policy framework offers for access and mobility. -/
inductive AmFunction where
  | amPolicyInteraction | amPolicyProvision | eventEvaluation | afInfluence
  deriving DecidableEq, Repr

/-- The functions that the framework offers, all of them for access and mobility
enforcement. -/
@[req "REQ-23503-4.2.1-001"]
def amFunctions : List AmFunction :=
  [.amPolicyInteraction, .amPolicyProvision, .eventEvaluation, .afInfluence]

/-- The interface the PCF uses towards an AMF: a service based interface. -/
@[req "REQ-23503-4.2.1-002"]
def pcfAmfInterface : String := "Npcf_AMPolicyControl"

/-- The access and mobility policy items the PCF can provide to the AMF. -/
structure AmPolicyItems where
  serviceAreaRestriction : Option (List Nat) := none
  rfspIndex : Option Nat := none
  ueAmbr : Option Nat := none
  deriving DecidableEq, Repr

/-- An operator policy evaluated on an event: the items to provide, if it fires. -/
structure OperatorPolicy (Event : Type) where
  fires : Event → Bool
  items : AmPolicyItems

/-- The items the PCF provides to the AMF when an event occurs: the first firing policy. -/
@[req "REQ-23503-4.2.1-003" "REQ-23503-4.2.1-004"]
def evaluateAm {Event : Type} (policies : List (OperatorPolicy Event)) (e : Event) :
    Option AmPolicyItems :=
  (policies.find? fun p => p.fires e).map (·.items)

theorem evaluateAm_sound {Event : Type} (ps : List (OperatorPolicy Event)) (e : Event) (i)
    (h : evaluateAm ps e = some i) : ∃ p ∈ ps, p.fires e = true ∧ p.items = i := by
  unfold evaluateAm at h
  cases hf : ps.find? (fun p => p.fires e) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    exact ⟨p, List.mem_of_find?_eq_some hf, List.find?_some (p := fun q : OperatorPolicy Event => q.fires e) hf, h⟩

/-- A request of an AF to influence access and mobility policy; it is only an input to the
PCF decision. -/
structure AfAmInfluence where
  serviceArea : Option (List Nat) := none
  highThroughput : Bool := false
  deriving DecidableEq, Repr

/-- The PCF may take an AF request into account: an accepted request widens the allowed area
of the current items. -/
@[req "REQ-23503-4.2.1-005"]
def applyAfInfluence (accept : Bool) (af : AfAmInfluence) (cur : AmPolicyItems) :
    AmPolicyItems :=
  if accept then
    { cur with serviceAreaRestriction := af.serviceArea.or cur.serviceAreaRestriction }
  else cur

/-- A rejected AF request leaves the policy unchanged. -/
theorem applyAfInfluence_reject (af cur) : applyAfInfluence false af cur = cur := rfl

/-- UE policy information flows from the PCF to the UE, through the AMF. -/
@[req "REQ-23503-4.2.2-001"]
def uePolicyPath : List String := ["PCF", "AMF", "UE"]

/-- How the PCF collects network analytics. -/
inductive AnalyticsPath where
  | direct | viaDccf
  deriving DecidableEq, Repr

/-- The PCF collects analytics through the DCCF when one is deployed, directly otherwise. -/
@[req "REQ-23503-4.2.3-001"]
def analyticsPath (dccfDeployed useDccf : Bool) : AnalyticsPath :=
  if dccfDeployed && useDccf then .viaDccf else .direct

theorem analyticsPath_noDccf (u : Bool) : analyticsPath false u = .direct := rfl

/-- The collected analytics are an input to the policy decision: the decision is a function
of them. -/
@[req "REQ-23503-4.2.3-002"]
def decideWithAnalytics {A D : Type} (decide : D → Option A → D) (base : D) (a : Option A) : D :=
  decide base a

/-- Packet flow description management may be used when the UPF detects an application of
an application service provider. -/
@[req "REQ-23503-4.2.4-001"]
def mayManagePfds (upfDetectsAspApp : Bool) : Bool := upfDetectsAspApp

/-- The SMF selection management functionality the framework may provide. -/
@[req "REQ-23503-4.2.5-001"]
inductive SmfSelectionFunction where
  | replaceListedDnn | replaceUnsupportedDnn
  deriving DecidableEq, Repr

/-- The PCF may interact with the AMF for SMF selection and give it policies to contact the
PCF again for DNN replacement, of listed DNNs or of an unsupported one. -/
@[req "REQ-23503-4.2.5-002"]
structure SmfSelectionPolicy where
  replaceableDnns : List String := []
  replaceUnsupported : Bool := false
  deriving DecidableEq, Repr

/-- Whether the AMF has to contact the PCF to replace the requested DNN. -/
@[req "REQ-23503-4.2.5-003" "REQ-23503-4.2.5-004"]
def amfContactsPcfForDnn (p : SmfSelectionPolicy) (supported : List String) (dnn : String) :
    Bool :=
  p.replaceableDnns.contains dnn || (p.replaceUnsupported && !supported.contains dnn)

theorem no_replacement_without_policy (s : List String) (d : String) :
    amfContactsPcfForDnn {} s d = false := by
  simp [amfContactsPcfForDnn]

/-- Network slice replacement: the framework may let the PCF interact with the AMF and give
it slice replacement policies. -/
@[req "REQ-23503-4.2.7-001"]
def sliceReplacementFunctions : List String :=
  ["trigger in AMF", "alternative S-NSSAI from PCF", "policy duration"]

/-- A slice replacement policy the PCF provides to the AMF. -/
@[req "REQ-23503-4.2.7-002"]
structure SliceReplacementPolicy where
  replaced : String
  alternative : String
  durationSeconds : Option Nat := none
  deriving DecidableEq, Repr

/-! ## Session management: the PCC core (4.3.1) -/

/-- An abstract packet: the service data flow it belongs to is found by filters on these. -/
structure Packet where
  uplink : Bool
  remote : Nat
  port : Nat
  application : Option String := none
  deriving DecidableEq, Repr

/-- A service data flow filter; `any` matches every packet. -/
inductive Filter where
  | any
  | remotePort (remote port : Nat)
  | application (id : String)
  deriving DecidableEq, Repr

/-- Whether a filter matches a packet. -/
def Filter.hit (f : Filter) (p : Packet) : Bool :=
  match f with
  | .any => true
  | .remotePort r q => p.remote == r && p.port == q
  | .application a => p.application == some a

/-- A PCC rule reduced to what detection, gating and charging need. -/
structure Rule where
  id : Nat
  precedence : Nat
  filters : List Filter
  gateOpen : Bool := true
  chargingKey : Option Nat := none
  flow : Nat := 1
  predefined : Bool := false
  activateAt : Option Nat := none
  deactivateAt : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether a rule's detection template matches. -/
def Rule.hit (r : Rule) (p : Packet) : Bool := r.filters.any (·.hit p)

/-- Whether a rule is in service at time `t`: after its activation and before its
deactivation time. -/
@[req "REQ-23503-4.3.1-008"]
def Rule.activeAt (r : Rule) (t : Nat) : Bool :=
  r.activateAt.all (· ≤ t) && r.deactivateAt.all (t < ·)

/-- The rule with the lowest precedence value among the active ones that match. -/
def better (a : Option Rule) (r : Rule) : Option Rule :=
  match a with
  | none => some r
  | some b => if r.precedence < b.precedence then some r else some b

/-- Detection of the service data flow of a packet: a single step for both policy control and
charging. -/
@[req "REQ-23503-4.3.1-006"]
def detect (rules : List Rule) (t : Nat) (p : Packet) : Option Rule :=
  (rules.filter fun r => r.activeAt t && r.hit p).foldl better none

/-- What the user plane does with a packet. -/
inductive Verdict where
  | discard
  | forward (flow : Nat) (chargingKey : Option Nat)
  deriving DecidableEq, Repr

/-- Gating: a packet that matches no active rule, or whose rule has a closed gate, is
discarded; otherwise it is mapped to the rule's QoS flow and charged under its key. -/
@[req "REQ-23503-4.3.1-002" "REQ-23503-4.3.1-004" "REQ-23503-4.3.1-005"]
def gate (rules : List Rule) (t : Nat) (p : Packet) : Verdict :=
  match detect rules t p with
  | none => .discard
  | some r => if r.gateOpen then .forward r.flow r.chargingKey else .discard

theorem foldl_better_some (l : List Rule) (b : Rule) : ∃ c, l.foldl better (some b) = some c := by
  induction l generalizing b with
  | nil => exact ⟨b, rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, better]
    split
    · exact ih x
    · exact ih b

/-- A packet that matches no rule of the session is discarded. -/
theorem gate_unmatched (rules : List Rule) (t : Nat) (p : Packet)
    (h : ∀ r ∈ rules, r.hit p = false) : gate rules t p = .discard := by
  have : rules.filter (fun r => r.activeAt t && r.hit p) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r hr
    simp [h r hr]
  simp [gate, detect, this]

/-- An operator can use a wild carded filter to let unmatched packets through: with an open
rule matching everything, no packet is discarded. -/
@[req "REQ-23503-4.3.1-003"]
theorem gate_wildcard (w : Rule) (rules : List Rule) (t : Nat) (p : Packet)
    (hw : w.filters = [.any]) (ha : w.activeAt t = true) (hopen : ∀ r ∈ w :: rules, r.gateOpen) :
    gate (w :: rules) t p ≠ .discard := by
  have hm : w ∈ (w :: rules).filter (fun r => r.activeAt t && r.hit p) := by
    simp [ha, Rule.hit, hw, Filter.hit]
  have hne : ∃ c, detect (w :: rules) t p = some c := by
    unfold detect
    cases hf : (w :: rules).filter (fun r => r.activeAt t && r.hit p) with
    | nil => simp [hf] at hm
    | cons x xs => exact foldl_better_some xs x
  obtain ⟨c, hc⟩ := hne
  have hmem : ∀ (l : List Rule) (a : Option Rule), (∀ x, a = some x → x ∈ w :: rules) →
      (∀ x ∈ l, x ∈ w :: rules) → ∀ y, l.foldl better a = some y → y ∈ w :: rules := by
    intro l
    induction l with
    | nil => intro a ha' _ y hy; exact ha' y hy
    | cons x xs ih =>
      intro a ha' hl y hy
      refine ih (better a x) ?_ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) y hy
      intro z hz
      cases a with
      | none => simp only [better, Option.some.injEq] at hz; subst hz; exact hl _ (by simp)
      | some b =>
        simp only [better] at hz
        split at hz
        · simp only [Option.some.injEq] at hz; subst hz; exact hl _ (by simp)
        · simp only [Option.some.injEq] at hz; subst hz; exact ha' b rfl
  have hcm : c ∈ w :: rules :=
    hmem _ none (fun x hx => by cases hx) (fun x hx => (List.mem_filter.1 hx).1) c hc
  simp [gate, hc, hopen c hcm]

/-- A PCC rule is predefined in the SMF or provisioned dynamically by the PCF, at
establishment or later. -/
@[req "REQ-23503-4.3.1-007"]
inductive RuleSource where
  | predefined | dynamicAtEstablishment | dynamicDuringSession
  deriving DecidableEq, Repr

/-- Validity conditions of DNN related policy information: a time window. -/
structure DnnPolicy where
  validFrom : Nat
  validUntil : Nat
  sessionAmbr : Nat
  deriving DecidableEq, Repr

/-- The DNN related policy in force at time `t`, evaluated locally without PCC interaction. -/
@[req "REQ-23503-4.3.1-009"]
def dnnPolicyAt (ps : List DnnPolicy) (t : Nat) : Option DnnPolicy :=
  ps.find? fun p => decide (p.validFrom ≤ t ∧ t < p.validUntil)

theorem dnnPolicyAt_valid {ps t p} (h : dnnPolicyAt ps t = some p) :
    p.validFrom ≤ t ∧ t < p.validUntil := by
  simpa [dnnPolicyAt] using List.find?_some h

/-- What the operator configures for a DNN access. -/
inductive PccMode where
  | off | chargingOnly | policyOnly | both
  deriving DecidableEq, Repr

/-- The SMF applies PCC per DNN, to charging, policy or both. -/
@[req "REQ-23503-4.3.1-010" "REQ-23503-4.3.1-011"]
def modeFor (config : List (String × PccMode)) (dnn : String) : PccMode :=
  (config.lookup dnn).getD .off

/-- Whether policy control applies in a mode. -/
def PccMode.policy : PccMode → Bool
  | .policyOnly | .both => true
  | _ => false

/-- Whether charging control applies in a mode. -/
def PccMode.charging : PccMode → Bool
  | .chargingOnly | .both => true
  | _ => false

/-- The four combinations of policy and charging control are all configurable. -/
theorem modes_cover (a b : Bool) : ∃ m : PccMode, m.policy = a ∧ m.charging = b := by
  cases a <;> cases b
  · exact ⟨.off, rfl, rfl⟩
  · exact ⟨.chargingOnly, rfl, rfl⟩
  · exact ⟨.policyOnly, rfl, rfl⟩
  · exact ⟨.both, rfl, rfl⟩

/-- A request for guaranteed bit rate is granted only while the total stays within the
subscribed guaranteed bandwidth: conflicts that would exceed it are resolved by refusing the
new request. -/
@[req "REQ-23503-4.3.1-012"]
def admitGbr (subscribed : Nat) (granted : List Nat) (request : Nat) : List Nat :=
  if granted.sum + request ≤ subscribed then request :: granted else granted

/-- The subscribed guaranteed bandwidth is never exceeded. -/
theorem admitGbr_le (s : Nat) (g : List Nat) (r : Nat) (h : g.sum ≤ s) :
    (admitGbr s g r).sum ≤ s := by
  unfold admitGbr
  split <;> simp_all [Nat.add_comm]

/-- The framework can be used for IMS based emergency service. -/
@[req "REQ-23503-4.3.1-013"]
def emergencyDnnMode : PccMode := .both

/-- The quantities whose consumption can be monitored in real time, independently of
charging. -/
@[req "REQ-23503-4.3.1-014"]
inductive UsageKind where
  | volume | time
  deriving DecidableEq, Repr

/-- An application is recognised from the packet itself, without any service level
signalling. -/
@[req "REQ-23503-4.3.1-015"]
def applicationAware (rules : List Rule) (t : Nat) (p : Packet) : Option String :=
  (detect rules t p).bind fun r =>
    r.filters.findSome? fun f => match f with | .application a => some a | _ => none

/-- Inputs of a policy decision. -/
structure DecisionInput where
  subscriptionAllows : Bool
  access : AccessType
  rat : RatType
  spendingLimitReached : Bool := false
  n6SteeringPolicy : Option String := none
  deriving Repr

/-- The outcome of a simple policy decision. -/
structure Decision where
  permitted : Bool
  accessUsed : AccessType
  ratUsed : RatType
  steering : Option String
  deriving DecidableEq, Repr

/-- The framework decides from the subscription, the access type, the RAT type, the
subscriber's spending limits and the N6 traffic steering policy. -/
@[req "REQ-23503-4.3.1-001" "REQ-23503-4.3.1-016" "REQ-23503-4.3.1-017"]
def decidePolicy (i : DecisionInput) : Decision :=
  { permitted := i.subscriptionAllows && !i.spendingLimitReached
    accessUsed := i.access
    ratUsed := i.rat
    steering := i.n6SteeringPolicy }

theorem spending_limit_blocks (i : DecisionInput) (h : i.spendingLimitReached = true) :
    (decidePolicy i).permitted = false := by
  simp [decidePolicy, h]

/-! ## Charging (4.3.2) -/

/-- The information passed to the AF for charging correlation. -/
structure ChargingCorrelation where
  chargingIds : List Nat
  accessType : Option AccessType
  deriving DecidableEq, Repr

/-- The PCF passes to the AF the charging identifiers and access type identifiers that are
available. -/
@[req "REQ-23503-4.3.2.1-001"]
def correlationForAf (ids : List Nat) (access : Option AccessType) : Option ChargingCorrelation :=
  if ids.isEmpty && access.isNone then none else some ⟨ids, access⟩

theorem correlationForAf_passes_all {ids a c} (h : correlationForAf ids a = some c) :
    c.chargingIds = ids ∧ c.accessType = a := by
  unfold correlationForAf at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩

/-- The charging models of charging performed by the SMF. -/
@[req "REQ-23503-4.3.2.2-001"]
inductive ChargingModel where
  | volume | time | volumeAndTime | event | noCharging
  deriving DecidableEq, Repr

/-- What the UPF measures for one service data flow. -/
structure Measurement where
  octets : Nat
  seconds : Nat
  events : Nat
  deriving DecidableEq, Repr

/-- The quantities a charging model reports. -/
@[req "REQ-23503-4.3.2.2-002" "REQ-23503-4.3.2.2-003" "REQ-23503-4.3.2.2-004"]
def ChargingModel.measures (m : ChargingModel) (x : Measurement) : Measurement :=
  match m with
  | .volume => ⟨x.octets, 0, 0⟩
  | .time => ⟨0, x.seconds, 0⟩
  | .volumeAndTime => ⟨x.octets, x.seconds, 0⟩
  | .event => ⟨0, 0, x.events⟩
  | .noCharging => ⟨0, 0, 0⟩

/-- Event based charging reports events only, and no charging reports nothing. -/
@[req "REQ-23503-4.3.2.2-005" "REQ-23503-4.3.2.2-006"]
theorem measures_event_none (x : Measurement) :
    ChargingModel.event.measures x = ⟨0, 0, x.events⟩ ∧
      ChargingModel.noCharging.measures x = ⟨0, 0, 0⟩ :=
  ⟨rfl, rfl⟩

/-- The context a rate may depend on. -/
structure RateContext where
  roaming : Bool
  location : Nat
  hour : Nat
  access : AccessType
  usedOctets : Nat
  deriving DecidableEq, Repr

/-- One entry of a tariff: every present condition has to hold. -/
structure Tariff where
  roaming : Option Bool := none
  location : Option Nat := none
  hourFrom : Nat := 0
  hourTo : Nat := 24
  access : Option AccessType := none
  /-- The volume from which the entry applies. -/
  fromOctets : Nat := 0
  rate : Nat
  deriving Repr

/-- Whether a tariff entry applies. -/
def Tariff.applies (t : Tariff) (c : RateContext) : Bool :=
  t.roaming.all (· == c.roaming) && t.location.all (· == c.location) &&
    decide (t.hourFrom ≤ c.hour ∧ c.hour < t.hourTo) && t.access.all (· == c.access) &&
    decide (t.fromOctets ≤ c.usedOctets)

/-- The rate of a service: the first applicable entry, most specific first. -/
@[req "REQ-23503-4.3.2.3-001" "REQ-23503-4.3.2.3-002" "REQ-23503-4.3.2.3-003"
  "REQ-23503-4.3.2.3-004"]
def rateFor (ts : List Tariff) (c : RateContext) : Option Nat :=
  (ts.find? fun t => t.applies c).map (·.rate)

/-- A different rate applies when roaming, in another location, after a volume, at another
time of day. -/
theorem rate_varies :
    let ts : List Tariff :=
      [{ roaming := some true, rate := 9 }, { location := some 5, rate := 7 },
       { fromOctets := 1000, rate := 3 }, { hourFrom := 0, hourTo := 6, rate := 1 },
       { rate := 5 }]
    let c : RateContext := { roaming := false, location := 1, hour := 12, access := .access3gpp,
                             usedOctets := 0 }
    rateFor ts c = some 5 ∧ rateFor ts { c with roaming := true } = some 9 ∧
      rateFor ts { c with location := 5 } = some 7 ∧
      rateFor ts { c with usedOctets := 2000 } = some 3 := by
  decide

/-- Different rates depending on the access carrying the service data flow. -/
@[req "REQ-23503-4.3.2.3-006"]
theorem rate_varies_access :
    let ts : List Tariff := [{ access := some .accessNon3gpp, rate := 1 }, { rate := 4 }]
    let c : RateContext := { roaming := false, location := 1, hour := 12, access := .access3gpp,
                             usedOctets := 0 }
    rateFor ts c = some 4 ∧ rateFor ts { c with access := .accessNon3gpp } = some 1 := by
  decide

/-- A usage limit per PCC rule and UE: traffic beyond it is not accepted. -/
@[req "REQ-23503-4.3.2.3-005"]
def withinLimit (limit used packet : Nat) : Bool := used + packet ≤ limit

theorem withinLimit_bound {l u p} (h : withinLimit l u p = true) : u + p ≤ l := by
  simpa [withinLimit] using h

/-- Events of application detection that can trigger an online charging action. -/
@[req "REQ-23503-4.3.2.3-007"]
inductive AppEvent where
  | start | stop
  deriving DecidableEq, Repr

/-- The handling of charging for a PCC rule: the SMF contacts the CHF unless the rule says
that no accounting is needed, in which case no charging information is generated. -/
@[req "REQ-23503-4.3.2.3-008"]
def chargingInfo (chfNeeded : Bool) (key : Option Nat) (m : Measurement) :
    Option (Nat × Measurement) :=
  if chfNeeded then key.map (·, m) else none

theorem no_chf_no_record (k : Option Nat) (m : Measurement) : chargingInfo false k m = none := rfl

/-- Flows of different services, user to user or user to network, can be identified by their
own filters and charged under different keys. -/
@[req "REQ-23503-4.3.2.4-001" "REQ-23503-4.3.2.4-002"]
theorem services_charged_separately :
    let rules : List Rule :=
      [{ id := 1, precedence := 1, filters := [.remotePort 10 80], chargingKey := some 1 },
       { id := 2, precedence := 2, filters := [.application "voip"], chargingKey := some 2 }]
    gate rules 0 ⟨true, 10, 80, none⟩ = .forward 1 (some 1) ∧
      gate rules 0 ⟨true, 99, 5000, some "voip"⟩ = .forward 1 (some 2) := by
  decide

/-! ## Gating and QoS control (4.3.3.1, 4.3.3.2) -/

/-- Session events that the AF reports to the PCF. -/
inductive AfSessionEvent where
  | termination | modification (gateOpen : Bool)
  deriving DecidableEq, Repr

/-- The PCF turns a session event of the AF into a gating decision on the rule: the
termination of a session closes the gate. -/
@[req "REQ-23503-4.3.3.1-002" "REQ-23503-4.3.3.1-003"]
def onAfEvent (r : Rule) : AfSessionEvent → Rule
  | .termination => { r with gateOpen := false }
  | .modification g => { r with gateOpen := g }

/-- After a session termination the flows of the rule are discarded. -/
@[req "REQ-23503-4.3.3.1-001"]
theorem terminated_rule_discards (r : Rule) (t : Nat) (p : Packet) :
    gate [onAfEvent r .termination] t p = .discard := by
  unfold gate detect
  rw [List.filter_cons, List.filter_nil]
  by_cases h : ((onAfEvent r .termination).activeAt t && (onAfEvent r .termination).hit p) = true
  · rw [ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    rfl

/-- QoS control applies per service data flow to IP and Ethernet flows. -/
@[req "REQ-23503-4.3.3.2.1-001"]
def serviceDataFlowQos (t : PduSessionType) : Bool :=
  match t with
  | .ipv4 | .ipv6 | .ipv4v6 | .ethernet => true
  | .unstructured => false

/-- The authorized QoS of a flow is the requested one capped by what the subscription and the
operator policies allow. -/
@[req "REQ-23503-4.3.3.2.1-002"]
def authorizedRate (requested subscribed : Nat) (policy : Option Nat) : Nat :=
  min requested (min subscribed (policy.getD subscribed))

theorem authorizedRate_le_subscribed (r s p) : authorizedRate r s p ≤ s := by
  unfold authorizedRate
  omega

/-- Several rules of one session, without information from an application, may carry
different authorized QoS, each within the subscribed profile. -/
@[req "REQ-23503-4.3.3.2.1-003"]
def authorizeRules (subscribed : Nat) (requests : List Nat) : List Nat :=
  requests.map (authorizedRate · subscribed none)

theorem authorizeRules_within (s : Nat) (l : List Nat) : ∀ x ∈ authorizeRules s l, x ≤ s := by
  intro x hx
  simp only [authorizeRules, List.mem_map] at hx
  obtain ⟨a, _, rfl⟩ := hx
  exact authorizedRate_le_subscribed ..

/-! ### QoS flow level (4.3.3.2.2) -/

/-- Who initiates a QoS reservation. -/
@[req "REQ-23503-4.3.3.2.2-001"]
inductive Initiator where
  | ue | network
  deriving DecidableEq, Repr

/-- The QoS of a reservation request after control: it may be lowered or raised to the
authorized one. -/
@[req "REQ-23503-4.3.3.2.2-007"]
def enforceReservation (_requested authorized : Nat) : Nat := authorized

/-- The reservation can be downgraded or upgraded. -/
theorem reservation_up_and_down :
    enforceReservation 10 5 < 10 ∧ 3 < enforceReservation 3 5 := by decide

/-- A QoS flow has a guaranteed bit rate or not. -/
@[req "REQ-23503-4.3.3.2.2-009"]
inductive ResourceType where
  | nonGbr | gbr
  deriving DecidableEq, Repr

/-- The authorized QoS of a QoS flow is computed from the rules bound to it; an empty flow
has no authorized QoS. -/
@[req "REQ-23503-4.3.3.2.2-002" "REQ-23503-4.3.3.2.2-003"]
def flowAuthorizedGbr (rules : List (Nat × Nat)) (flow : Nat) : Option Nat :=
  match (rules.filter (·.1 == flow)).map (·.2) with
  | [] => none
  | l => some l.sum

/-- The PCF is told when a QoS flow is removed or when its guaranteed bit rate can no longer,
or can again, be guaranteed. -/
inductive FlowNotification where
  | removed (flow : Nat)
  | gfbrNotGuaranteed (flow : Nat)
  | gfbrGuaranteedAgain (flow : Nat)
  deriving DecidableEq, Repr

/-- The notification the SMF sends for a change of a QoS flow. -/
def flowNotification (flow : Nat) (removed guaranteed wasGuaranteed : Bool) :
    Option FlowNotification :=
  if removed then some (.removed flow)
  else match wasGuaranteed, guaranteed with
    | true, false => some (.gfbrNotGuaranteed flow)
    | false, true => some (.gfbrGuaranteedAgain flow)
    | _, _ => none

theorem flowNotification_stable (f : Nat) (g : Bool) : flowNotification f false g g = none := by
  cases g <;> rfl

/-- QoS control covers the packet traffic of the whole PDU session, including behind NAT,
where the PCF is given the address and port seen by the network. -/
@[req "REQ-23503-4.3.3.2.2-004" "REQ-23503-4.3.3.2.2-005" "REQ-23503-4.3.3.2.2-006"]
def natView (nat : Nat × Nat → Nat × Nat) (addressPort : Nat × Nat) : Nat × Nat := nat addressPort

/-- The network can initiate the establishment and modification of QoS flows as part of QoS
control. -/
@[req "REQ-23503-4.3.3.2.2-008"]
def qosFlowActions (existing : Bool) : String :=
  if existing then "PDU Session Modification: update flow"
  else "PDU Session Modification: create flow"

/-! ### PDU session level (4.3.3.2.3) -/

/-- Authorized Session-AMBR and default 5QI/ARP, possibly restricted to a session type and
RAT. -/
structure SessionValue where
  pduType : Option PduSessionType := none
  rat : Option RatType := none
  ambr : Nat
  defaultFiveQi : Nat
  defaultArp : Nat
  deriving DecidableEq, Repr

/-- The value that applies: the first conditional value matching the session, else an
unconditional one. -/
@[req "REQ-23503-4.3.3.2.3-001"]
def sessionValueFor (vs : List SessionValue) (t : PduSessionType) (r : RatType) :
    Option SessionValue :=
  (vs.find? fun v => v.pduType.all (· == t) && v.rat.all (· == r) &&
      (v.pduType.isSome || v.rat.isSome)).or
    (vs.find? fun v => v.pduType.isNone && v.rat.isNone)

/-- A change of the value at a given time: the PCF gives it in advance. -/
@[req "REQ-23503-4.3.3.2.3-002"]
def ambrAt (current : Nat) (change : Option (Nat × Nat)) (t : Nat) : Nat :=
  match change with
  | some (at_, next) => if at_ ≤ t then next else current
  | none => current

theorem ambrAt_before (c a n t : Nat) (h : t < a) : ambrAt c (some (a, n)) t = c := by
  simp only [ambrAt]
  exact ite_eq_right (Nat.not_le.2 h)

/-! ## Application detection and control (4.3.5) -/

/-- A report about an application detected by the SMF. -/
structure AppReport where
  start : Bool
  applicationId : String
  flowDescriptions : List String := []
  deriving DecidableEq, Repr

/-- An application detection rule the PCF activates. -/
structure AdcRule where
  applicationId : String
  report : Bool
  muted : Bool := false
  deriving DecidableEq, Repr

/-- The SMF reports start and stop of a detected application when the active rule asks for
reports and they are not muted; the report has the identifier and, when they can be deduced,
the flow descriptions. -/
@[req "REQ-23503-4.3.5-001" "REQ-23503-4.3.5-002" "REQ-23503-4.3.5-003"]
def reportApp (rules : List AdcRule) (app : String) (start : Bool) (deduced : List String) :
    Option AppReport :=
  if rules.any fun r => r.applicationId == app && r.report && !r.muted then
    some ⟨start, app, deduced⟩
  else none

theorem reportApp_muted (app : String) (s : Bool) (d : List String) :
    reportApp [⟨app, true, true⟩] app s d = none := by
  simp [reportApp]

/-- Upon a report the PCF may decide anew and send updated PCC rules to the SMF. -/
@[req "REQ-23503-4.3.5-004"]
def onAppReport (update : AppReport → Option (List Rule)) (current : List Rule)
    (r : AppReport) : List Rule :=
  (update r).getD current

/-- The PCF forwards the detection to an AF that subscribed to it, possibly through the
NEF. -/
@[req "REQ-23503-4.3.5-005"]
def forwardToAf (subscribers : List String) (r : AppReport) : List (String × AppReport) :=
  subscribers.map (·, r)

theorem forwardToAf_all (s : List String) (r : AppReport) :
    (forwardToAf s r).map (·.1) = s := by
  simp [forwardToAf, Function.comp_def]

/-! ## Architecture (5.2.1) -/

/-- The PCF for the PDU session and the PCF for the UE, which may be different instances. -/
@[req "REQ-23503-5.2.1-001"]
structure PcfAssignment where
  forUe : Nat
  forPduSession : Nat
  deriving DecidableEq, Repr

/-- Two different instances are a valid assignment. -/
theorem pcf_instances_may_differ : ∃ a : PcfAssignment, a.forUe ≠ a.forPduSession :=
  ⟨⟨1, 2⟩, by decide⟩

end FiveGLean.TS23503
