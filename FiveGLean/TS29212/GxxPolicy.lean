/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.GxxLinking
import FiveGLean.TS29212.Session
import FiveGLean.TS29212.Advanced
import FiveGLean.TS29212.Services

/-!
# TS 29.212 clause 4a.5.8 onwards: QoS control and special services on Gxx

Event triggers, bearer control mode, authorized QoS, resource sharing, emergency sessions,
revalidation, deferred activation, priority services and network location reporting.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- An event trigger command of the PCRF to the BBERF. -/
inductive TriggerCommand where
  | replace (triggers : List String)
  | noTriggers
  deriving DecidableEq, Repr

/-- The triggers installed at the BBERF after a command; `none` in a command leaves them. -/
@[req "REQ-29212-4.6-146" "REQ-29212-4.6-148" "REQ-29212-4.6-151" "REQ-29212-4.6-152"]
def installTriggers (current : List String) : Option TriggerCommand → List String
  | none => current
  | some (.replace t) => t
  | some .noTriggers => []

/-- `NO_EVENT_TRIGGERS` stands alone in its command. -/
@[req "REQ-29212-4.6-154" "REQ-29212-4.6-155"]
def validTriggerAvps (values : List String) : Bool :=
  !values.contains "NO_EVENT_TRIGGERS" || values.length == 1

/-- What the BBERF reports: an installed trigger or one that needs no provisioning. -/
@[req "REQ-29212-4.6-147" "REQ-29212-4.6-153" "REQ-29212-4.6-156"]
def bberfReports (always installed : List String) (event : String) : Bool :=
  always.contains event || installed.contains event

theorem bberfReports_after_none (always : List String) (current : List String) (e : String) :
    bberfReports always (installTriggers current (some .noTriggers)) e = always.contains e := by
  simp [bberfReports, installTriggers]

/-- The BBERF asks for a bearer control mode at establishment, supplying its support of
network-initiated procedures when it knows it. -/
@[req "REQ-29212-4.6-157" "REQ-29212-4.6-158" "REQ-29212-4.6-161"]
def bcmRequest (support : Option Bool) : List String := present "Network-Request-Support" support

/-- The mode selected: provided back to a BBERF that asked, per BBERF. -/
@[req "REQ-29212-4.6-160" "REQ-29212-4.6-162"]
def bcmAnswer (support : Option Bool) (selected : Bbcm) : Option Bbcm := support.map (fun _ => selected)

/-- In `UE_NW` the PCRF decides for each rule whether the UE or the network controls it; in
`UE_ONLY` the UE does. -/
@[req "REQ-29212-4.6-159"]
def ruleInitiation (mode : Bbcm) (networkDecides : String → Bool) (rule : String) : Bool :=
  match mode with
  | .ueOnly => false
  | .ueNw => networkDecides rule

/-- The default EPS bearer QoS: a non-GBR QCI and the ARP, at command level. -/
structure DefaultEpsQos where
  qci : Nat
  arp : Arp
  deriving DecidableEq, Repr

/-- QCIs of the GBR class (standardized values of TS 23.203). -/
def gbrQci : List Nat := [1, 2, 3, 4, 65, 66, 67, 71, 72, 73, 74, 75, 76, 82, 83, 84, 85]

@[req "REQ-29212-4.6-163" "REQ-29212-4.6-165" "REQ-29212-4.6-166"]
def DefaultEpsQos.valid (q : DefaultEpsQos) : Bool := !gbrQci.contains q.qci

/-- The BBERF enforces the authorized default QoS, which may differ from the subscribed one. -/
@[req "REQ-29212-4.6-164" "REQ-29212-4.6-167" "REQ-29212-4.6-168"]
def enforcedDefault (subscribed : DefaultEpsQos) (authorized : Option DefaultEpsQos) :
    DefaultEpsQos := authorized.getD subscribed

theorem enforcedDefault_none (s : DefaultEpsQos) : enforcedDefault s none = s := rfl

/-- The authorized QoS per APN, at command level: APN AMBR only, no per-flow bit rates. -/
structure ApnAmbrProvision where
  ambrUl : Option Nat := none
  ambrDl : Option Nat := none
  maxRequested : Option Nat := none
  guaranteed : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-29212-4.6-169" "REQ-29212-4.6-170" "REQ-29212-4.6-172" "REQ-29212-4.6-173"]
def ApnAmbrProvision.valid (a : ApnAmbrProvision) : Bool :=
  (a.ambrUl.isSome || a.ambrDl.isSome) && a.maxRequested.isNone && a.guaranteed.isNone

/-- Each IP-CAN session of the APN gets the provision. -/
@[req "REQ-29212-4.6-171"]
def provisionPerSession (sessions : List Nat) (value : ApnAmbrProvision) :
    List (Nat × ApnAmbrProvision) := sessions.map (fun s => (s, value))

theorem provisionPerSession_all (s : List Nat) (v : ApnAmbrProvision) :
    (provisionPerSession s v).map Prod.fst = s := by
  simp [provisionPerSession, Function.comp_def]

/-- The subscribed APN AMBR the BBERF reports goes to the PCEF for enforcement. -/
@[req "REQ-29212-4.6-174"]
def ambrToPcef (subscribed : Option ApnAmbrProvision) : Option ApnAmbrProvision := subscribed

/-- Per-flow authorized QoS: inside the rule definition, without bearer identifier. -/
structure FlowQosProvision where
  bearerIdentifier : Option Nat := none
  gbrUl : Nat := 0
  gbrDl : Nat := 0
  mbrUl : Nat := 0
  mbrDl : Nat := 0
  sharingKeyUl : Option Nat := none
  sharingKeyDl : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-29212-4.6-175" "REQ-29212-4.6-176"]
def FlowQosProvision.valid (q : FlowQosProvision) : Bool := q.bearerIdentifier.isNone

/-- Reservation at the BBERF: granted on installation, freed on removal. -/
@[req "REQ-29212-4.6-177" "REQ-29212-4.6-178" "REQ-29212-4.6-181"]
def reserve (table : List (String × FlowQosProvision)) (name : String)
    (q : Option FlowQosProvision) : List (String × FlowQosProvision) :=
  match q with
  | some v => (name, v) :: table.filter (fun x => x.1 != name)
  | none => table.filter (fun x => x.1 != name)

theorem reserve_free (t : List (String × FlowQosProvision)) (n : String) :
    ∀ x ∈ reserve t n none, x.1 ≠ n := by
  intro x hx
  simp [reserve, List.mem_filter] at hx
  exact hx.2

/-- Enforcing may need bearers to be established or modified; a failure is reported. -/
@[req "REQ-29212-4.6-179" "REQ-29212-4.6-180"]
def enforcementReport (success : Bool) (rule : String) : Option (String × String) :=
  if success then none else some ("QoS-Rule-Report", rule)

/-- The sharing keys are only set when rules may share the resources of a bearer. -/
@[req "REQ-29212-4.6-182" "REQ-29212-4.6-186"]
def sharingKeys (resShare candidate : Bool) (key : Nat) : Option Nat :=
  if resShare && candidate then some key else none

/-- Rules of one direction that share a key: those with the same key. -/
def sharers (key : FlowQosProvision → Option Nat) (rules : List FlowQosProvision) (k : Nat) :
    List FlowQosProvision := rules.filter (fun r => key r == some k)

/-- The common guaranteed bit rate of a sharing group: the highest of its rules; the same holds
for the maximum bit rate. -/
@[req "REQ-29212-4.6-183" "REQ-29212-4.6-185" "REQ-29212-4.6-187"]
def sharedRate (rate : FlowQosProvision → Nat) (group : List FlowQosProvision) : Nat :=
  (group.map rate).foldr max 0

/-- Uplink and downlink are computed separately, so may come from different rules. -/
@[req "REQ-29212-4.6-184"]
def sharedGbrPair (rules : List FlowQosProvision) (keyUl keyDl : Nat) : Nat × Nat :=
  (sharedRate (·.gbrUl) (sharers (·.sharingKeyUl) rules keyUl),
   sharedRate (·.gbrDl) (sharers (·.sharingKeyDl) rules keyDl))

theorem sharedRate_ge (rate : FlowQosProvision → Nat) (g : List FlowQosProvision)
    (r : FlowQosProvision) (h : r ∈ g) : rate r ≤ sharedRate rate g := by
  induction g with
  | nil => simp at h
  | cons a t ih =>
    simp only [sharedRate, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Changing a key leaves the remaining rules free to be adjusted. -/
@[req "REQ-29212-4.6-188"]
def afterKeyChange (rules : List FlowQosProvision) (changed : FlowQosProvision) :
    List FlowQosProvision := rules.filter (fun r => r != changed)

/-- The initial CCR of an emergency Gateway Control session. -/
@[req "REQ-29212-4.6-190" "REQ-29212-4.6-191" "REQ-29212-4.6-192"]
def emergencyRequest (c : GwContext) (emergencyApn : String) : GwRequest :=
  initialRequest { c with apn := some emergencyApn }

theorem emergencyRequest_apn (c : GwContext) (a : String) :
    "Called-Station-Id" ∈ (emergencyRequest c a).avps := by
  simp [emergencyRequest, initialRequest, present]

/-- A Gxx session is restricted to emergency services when its initial request names an
emergency APN. -/
@[req "REQ-29212-4.6-194"]
def isEmergency (emergencyApns : List String) (requestType : GwRequestType) (apn : Option String) :
    Bool :=
  requestType == .initialRequest && (apn.map (emergencyApns.contains ·)).getD false

/-- Rules of an emergency session only open the emergency services; the priority level and, on
3GPP-EPS, the pre-emption values are set from operator policy. -/
@[req "REQ-29212-4.6-195" "REQ-29212-4.6-197" "REQ-29212-4.6-198" "REQ-29212-4.6-201"]
def gxxEmergencyArp (operatorLevel : Nat) (eps : Bool) (operator : Arp) : Arp :=
  if eps then { operator with level := operatorLevel } else { level := operatorLevel }

theorem emergencyArp_level (l : Nat) (e : Bool) (a : Arp) : (gxxEmergencyArp l e a).level = l := by
  cases e <;> rfl

@[req "REQ-29212-4.6-202"]
theorem emergencyArp_eps (l : Nat) (a : Arp) :
    (gxxEmergencyArp l true a).capability = a.capability ∧
    (gxxEmergencyArp l true a).vulnerability = a.vulnerability := ⟨rfl, rfl⟩

/-- Default bearer and APN QoS of an emergency session come from operator policy, not the
subscription repository. -/
@[req "REQ-29212-4.6-196" "REQ-29212-4.6-199"]
def emergencyDefaults (operatorDefault : DefaultEpsQos) (operatorAmbr : ApnAmbrProvision) :
    DefaultEpsQos × ApnAmbrProvision := (operatorDefault, operatorAmbr)

/-- Provisioning failures are handled as for any session. -/
@[req "REQ-29212-4.6-200" "REQ-29212-4.6-206"]
def failureReaction (failed : Bool) : Option String :=
  if failed then some "4a.5.5" else none

/-- QoS rules for an emergency session are pushed to the BBERF as soon as the PCC rules exist,
with the QoS of each flow. -/
@[req "REQ-29212-4.6-203"]
def emergencyPush (preconf : String → Nat) (pccRules : List Rule) : GwDelivery × List QosRule :=
  (.push, pccRules.map (fun r => qosRuleOf preconf r none))

/-- A UE-initiated resource request for an emergency service is refused. -/
@[req "REQ-29212-4.6-204"]
def emergencyUeRequest (emergency : Bool) : Option Nat := if emergency then some 5144 else none

theorem emergencyUeRequest_refused : emergencyUeRequest true = some 5144 := rfl

/-- A new bearer is set up for the emergency service; removing QoS rules of an emergency
session is followed by a PCC rule request. -/
@[req "REQ-29212-4.6-205" "REQ-29212-4.6-208" "REQ-29212-4.6-209"]
def afterEmergencyRemoval (remaining : List QosRule) : Bool := remaining.isEmpty

/-- Revalidation: the trigger and, when set, the time. -/
structure BberfRevalidation where
  time : Option Nat
  armed : Bool
  deriving DecidableEq, Repr

/-- The PCRF arms the timeout with the event trigger, may give a new time later, and disabling
the trigger stops the timer. -/
@[req "REQ-29212-4.6-210" "REQ-29212-4.6-214" "REQ-29212-4.6-215" "REQ-29212-4.6-216"]
def provisionRevalidation (s : BberfRevalidation) (trigger : Option Bool) (time : Option Nat) :
    BberfRevalidation :=
  let armed := trigger.getD s.armed
  { time := if armed then time.orElse (fun _ => s.time) else none, armed := armed }

/-- The BBERF asks for QoS rules a preconfigured period before the time, and stops the timer
when it fires. -/
@[req "REQ-29212-4.6-211" "REQ-29212-4.6-212" "REQ-29212-4.6-213"]
def revalidationDue (s : BberfRevalidation) (lead now : Nat) : Bool × BberfRevalidation :=
  match s.time with
  | some t =>
    if s.armed && decide (t ≤ now + lead) then (true, { s with time := none }) else (false, s)
  | none => (false, s)

theorem revalidation_fires_once (s : BberfRevalidation) (l n : Nat)
    (h : (revalidationDue s l n).1 = true) :
    (revalidationDue (revalidationDue s l n).2 l n).1 = false := by
  unfold revalidationDue at h ⊢
  cases ht : s.time with
  | none => simp [ht] at h
  | some t =>
    by_cases hc : (s.armed && decide (t ≤ n + l)) = true
    · simp [hc]
    · simp [ht, hc] at h

/-- QoS rules get the same activation and deactivation times as their PCC rules. -/
@[req "REQ-29212-4.6-217" "REQ-29212-4.6-218" "REQ-29212-4.6-228"]
def qosSchedule (pcc : Schedule) : Schedule := pcc

/-- Whether a QoS rule is active, and the error of equal times. -/
@[req "REQ-29212-4.6-219" "REQ-29212-4.6-220" "REQ-29212-4.6-221" "REQ-29212-4.6-222"]
def qosRuleActive (s : Schedule) (now : Nat) : Bool := scheduledActive (qosSchedule s) now

@[req "REQ-29212-4.6-223" "REQ-29212-4.6-224"]
theorem qosRuleActive_order (a d now : Nat) :
    qosRuleActive { activation := some a, deactivation := some d } now =
      if a < d then decide (a ≤ now ∧ now < d) else decide (now < d ∨ a ≤ now) := rfl

@[req "REQ-29212-4.6-225" "REQ-29212-4.6-226"]
theorem qosRuleActive_past (a d now : Nat) (ha : a ≤ now) (hd : d ≤ now) (h : a ≠ d) :
    qosRuleActive { activation := some a, deactivation := some d } now = decide (d < a) := by
  rw [qosRuleActive_order]
  by_cases hlt : a < d
  · rw [ite_eq_left hlt]
    simp only [decide_eq_decide]
    omega
  · rw [ite_eq_right hlt]
    simp only [decide_eq_decide]
    omega

@[req "REQ-29212-4.6-227"]
def qosScheduleError (s : Schedule) : Option FailureCode := scheduleError s

/-- A deferred rule whose bearer needs traffic mapping towards the UE cannot be handled. -/
@[req "REQ-29212-4.6-229"]
def deferredFailure (deferred needsMapping : Bool) : Option Nat :=
  if deferred && needsMapping then some 15 else none

/-- Deferred times change the status of a rule only, never its QoS or filters. -/
@[req "REQ-29212-4.6-230"]
def afterSchedule (r : QosRule) (_active : Bool) : QosRule := r

theorem afterSchedule_content (r : QosRule) (a : Bool) :
    (afterSchedule r a).qos = r.qos ∧ (afterSchedule r a).filters = r.filters := ⟨rfl, rfl⟩

end FiveGLean.TS29212
