/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.Signalling
import FiveGLean.TS29212.Advanced

/-!
# TS 29.214: priority sharing, MPS and mission critical priority

Priority sharing and pre-emption (clause 4.4.8), MPS for data transport service (clauses 4.4.11
and 4.4.12), priority of the signalling flow for MPS for messaging (clause 4.4.13 and annex
A.21) and the priority handling of the P-CSCF (annexes A.9, A.13 and A.15). The allocation and
retention priority arithmetic is the one of TS 29.212.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec
open FiveGLean.TS29212 (Arp sharedArp)

/-! ## What the AF sends (clauses 4.4.1, 4.4.2 and 4.4.8) -/

/-- The priority sharing and pre-emption suggestions of a media component: only with the
matching features. -/
@[req "REQ-29214-4.4.1-021" "REQ-29214-4.4.1-022" "REQ-29214-4.4.2-026"
  "REQ-29214-4.4.2-027"]
def withPriority (features : FeatureSet) (sharing : PrioritySharing)
    (capability vulnerability : Option Bool) (c : MediaComponent) : MediaComponent :=
  { c with
    prioritySharing := if "PrioritySharing" ∈ features then some sharing else none
    preemptionCapability := if "MCPTT-Preemption" ∈ features then capability else none
    preemptionVulnerability := if "MCPTT-Preemption" ∈ features then vulnerability else none }

theorem withPriority_without_features (s : PrioritySharing) (a b : Option Bool)
    (c : MediaComponent) :
    (withPriority [] s a b c).prioritySharing = none ∧
      (withPriority [] s a b c).preemptionCapability = none := by
  simp [withPriority]

/-- Pre-emption control information at the command level. -/
@[req "REQ-29214-4.4.1-023" "REQ-29214-4.4.2-028" "REQ-29214-4.4.8-002"]
def withPreemptionControl (features : FeatureSet) (choice : PreemptionChoice)
    (r : AaRequest) : AaRequest :=
  { r with preemptionControl := if "MCPTT-Preemption" ∈ features then some choice else none }

/-- The AF asks to share priority and may ask to be told of allocation failures. -/
@[req "REQ-29214-4.4.8-001" "REQ-29214-4.4.8-003"]
def withSharingRequest (r : AaRequest) (notifyFailure : Bool) : AaRequest :=
  { r with
    components := r.components.map (fun c => { c with prioritySharing := some .enabled })
    specificActions := r.specificActions ++
      (if notifyFailure then [.failedResourcesAllocation] else []) }

/-- Later the AF can take a media flow out of the sharing again. -/
@[req "REQ-29214-4.4.8-005"]
def withoutSharing (number : Nat) (r : AaRequest) : AaRequest :=
  { r with components := r.components.map (fun c =>
      if c.number = number then { c with prioritySharing := some .disabled } else c) }

theorem withoutSharing_disables (n : Nat) (r : AaRequest) (c : MediaComponent)
    (h : c ∈ (withoutSharing n r).components) (hn : c.number = n) :
    c.prioritySharing = some .disabled := by
  simp only [withoutSharing, List.mem_map] at h
  obtain ⟨d, _, rfl⟩ := h
  by_cases hd : d.number = n
  · simp [hd]
  · simp [hd] at hn

/-! ## The shared priority at the PCRF (clause 4.4.8) -/

/-- A media flow of one AF session with its own priority and its sharing indicator. -/
structure SharingFlow where
  session : Nat
  component : Nat
  qci : Nat
  arp : Arp
  sharing : Bool := true
  deriving DecidableEq, Repr

/-- The flows of one QCI which share their priority. -/
def sharingGroup (flows : List SharingFlow) (qci : Nat) : List SharingFlow :=
  flows.filter (fun f => f.sharing && f.qci == qci)

/-- The ARP of a flow: the shared one of its group when it shares, else its own (normal
procedures). -/
@[req "REQ-29214-4.4.8-004" "REQ-29214-4.4.8-006"]
def effectiveArp (flows : List SharingFlow) (f : SharingFlow) : Arp :=
  if f.sharing then (sharedArp ((sharingGroup flows f.qci).map (·.arp))).getD f.arp else f.arp

theorem effectiveArp_excluded (l : List SharingFlow) (f : SharingFlow) (h : f.sharing = false) :
    effectiveArp l f = f.arp := by
  simp [effectiveArp, h]

/-- The flow leaves the sharing group. -/
def leaveSharing (s c : Nat) (flows : List SharingFlow) : List SharingFlow :=
  flows.map (fun f => if f.session = s ∧ f.component = c then { f with sharing := false } else f)

/-- A removed media flow, or all flows of a terminated session. -/
def removeSharing (s : Nat) (c : Option Nat) (flows : List SharingFlow) : List SharingFlow :=
  flows.filter (fun f => !(f.session == s && c.all (· == f.component)))

/-- After a flow leaves, the group is computed without it. -/
theorem left_not_in_group (s c q : Nat) (l : List SharingFlow) (f : SharingFlow)
    (h : f ∈ sharingGroup (leaveSharing s c l) q) : ¬ (f.session = s ∧ f.component = c) := by
  simp only [sharingGroup, List.mem_filter, leaveSharing, List.mem_map, Bool.and_eq_true] at h
  obtain ⟨⟨g, _, rfl⟩, hs, _⟩ := h
  by_cases hg : g.session = s ∧ g.component = c
  · rw [ite_eq_left hg] at hs
    cases hs
  · rw [ite_eq_right hg]
    exact hg

/-- Removing flows readjusts the priority of the remaining ones. -/
@[req "REQ-29214-4.4.8-007"]
theorem removed_not_in_group (s c q : Nat) (l : List SharingFlow) (f : SharingFlow)
    (h : f ∈ sharingGroup (removeSharing s (some c) l) q) :
    ¬ (f.session = s ∧ f.component = c) := by
  simp only [sharingGroup, removeSharing, List.mem_filter] at h
  rintro ⟨h1, h2⟩
  simp [h1, h2] at h

/-! ## MPS for data transport service (clause 4.4.11) -/

/-- The change of the default bearer which the PCRF performs. -/
inductive QosChange where
  | upgradeToMps | downgradeToNonMps
  deriving DecidableEq, Repr

/-- Invocation and revocation: the subscription is checked only for the value which asks for
authorization. -/
@[req "REQ-29214-4.4.11-003" "REQ-29214-4.4.11-004" "REQ-29214-4.4.11-005"
  "REQ-29214-4.4.11-006"]
def dtsDecision (allowed subscribed : Bool) (a : MpsAction) : Except RxError QosChange :=
  if !allowed || (a.checksSubscription && !subscribed) then .error .serviceNotAuthorized
  else
    match a with
    | .disableDts => .ok .downgradeToNonMps
    | .enableDts | .authorizeAndEnableDts => .ok .upgradeToMps
    | _ => .error .serviceNotAuthorized

theorem dts_enable_without_subscription (s : Bool) :
    dtsDecision true s .enableDts = .ok .upgradeToMps := by
  simp [dtsDecision, MpsAction.checksSubscription]

theorem dts_authorize_needs_subscription (a : Bool) :
    dtsDecision a false .authorizeAndEnableDts = .error .serviceNotAuthorized := by
  cases a <;> rfl

/-- The request of the AF, with the notifications of success and failure it wants. -/
@[req "REQ-29214-4.4.11-002" "REQ-29214-4.4.11-007" "REQ-29214-4.4.11-009"]
def dtsRequest (a : MpsAction) (success failure : Bool) : AaRequest :=
  { mpsAction := some a
    specificActions := (if success then [.successfulQosUpdate] else []) ++
      (if failure then [.failedQosUpdate] else []) }

/-- The procedures of the clause apply with the feature: without it no MPS action is sent. -/
@[req "REQ-29214-4.4.11-001"]
def dtsExchange (features : FeatureSet) (a : MpsAction) (success failure : Bool) :
    Option AaRequest :=
  if "MPSforDTS" ∈ features then some (dtsRequest a success failure) else none

theorem dtsExchange_without_feature (a : MpsAction) (s f : Bool) :
    dtsExchange [] a s f = none := by
  simp [dtsExchange]

/-- The Re-Auth-Request which reports the outcome, when the AF asked for it. -/
@[req "REQ-29214-4.4.11-008" "REQ-29214-4.4.11-010"]
def dtsOutcome (s : Subscriptions) (succeeded : Bool) : Option SpecificAction :=
  let a : SpecificAction := if succeeded then .successfulQosUpdate else .failedQosUpdate
  if s.wants a then some a else none

theorem dtsOutcome_reported (s : Subscriptions) (m : MpsAction) (b : Bool) :
    dtsOutcome (s.receive true (dtsRequest m true true).specificActions) b
      = some (if b then .successfulQosUpdate else .failedQosUpdate) := by
  unfold dtsOutcome
  have h : (s.receive true (dtsRequest m true true).specificActions).wants
      (if b then .successfulQosUpdate else .failedQosUpdate) = true := by
    apply wants_after_initial
    cases b <;> simp [dtsRequest]
  simp [h]

/-- The PCRF binds, answers and, when a notification was asked for, installs the event trigger
on the PCEF. -/
@[req "REQ-29214-4.4.11-011" "REQ-29214-4.4.11-012"]
def dtsPcrf (bound : Option Nat) (r : AaRequest) : Result × Bool :=
  match bound with
  | none => (.error .ipCanSessionNotAvailable, false)
  | some _ => (.success, !r.specificActions.isEmpty)

theorem dtsPcrf_no_trigger (b : Option Nat) (m : MpsAction) :
    (dtsPcrf b (dtsRequest m false false)).2 = false := by
  cases b <;> rfl

/-! ## The signalling flow of MPS for DTS (clause 4.4.12) -/

/-- The signalling flow provisioning with the MPS identifier, and with the authorization
action when that feature is supported. It may be followed by the procedure of 4.4.11. -/
@[req "REQ-29214-4.4.11-013" "REQ-29214-4.4.12-001" "REQ-29214-4.4.12-004"
  "REQ-29214-4.4.12-005"]
def dtsSignalling (features : FeatureSet) (identifier : String) (address : Option Nat)
    (ipv6 : Option (List UInt8)) (flows : List SignallingFlow) : AaRequest :=
  { signallingProvision address ipv6 flows with
    mpsIdentifier := some identifier
    mpsAction := if "AuthorizationForMpsSignalling" ∈ features
      then some .authorizeAndEnableSignalling else none }

@[req "REQ-29214-4.4.12-003" "REQ-29214-4.4.12-006"]
theorem dtsSignalling_flows (f : FeatureSet) (i : String) (a : Option Nat)
    (p : Option (List UInt8)) (flows : List SignallingFlow) :
    (dtsSignalling f i a p flows).components = (signallingProvision a p flows).components ∧
      (dtsSignalling f i a p flows).framedIp = a := ⟨rfl, rfl⟩

/-- The PCRF accepts or rejects; the subscription is checked for the authorization action when
the feature is supported. -/
@[req "REQ-29214-4.4.12-007" "REQ-29214-4.4.12-008" "REQ-29214-4.4.12-009"
  "REQ-29214-4.4.12-010"]
def dtsSignallingDecision (features : FeatureSet) (policyAccepts subscribed : Bool)
    (r : AaRequest) : Result :=
  if !policyAccepts then .error .serviceNotAuthorized
  else if "AuthorizationForMpsSignalling" ∈ features ∧
      r.mpsAction = some .authorizeAndEnableSignalling ∧ subscribed = false then
    .error .serviceNotAuthorized
  else .success

/-- An accepted request installs the rules of the signalling flows, a rejected one nothing. -/
@[req "REQ-29214-4.4.12-011"]
def dtsSignallingRules (res : Result) (rules : List (Nat × Nat)) (r : AaRequest) :
    List (Nat × Nat) :=
  if res.successful then updateRules rules r else rules

theorem dts_unsubscribed_installs_nothing (i : String) (a : Option Nat)
    (p : Option (List UInt8)) (flows : List SignallingFlow) (rules : List (Nat × Nat)) :
    let f : FeatureSet := ["AuthorizationForMpsSignalling"]
    let r := dtsSignalling f i a p flows
    dtsSignallingRules (dtsSignallingDecision f true false r) rules r = rules := by
  simp [dtsSignalling, dtsSignallingDecision, dtsSignallingRules, Result.successful]

/-- De-provisioning is that of the signalling flows. -/
@[req "REQ-29214-4.4.12-012" "REQ-29214-4.4.12-013" "REQ-29214-4.4.12-014"
  "REQ-29214-4.4.12-015"]
theorem dtsSignalling_deprovision (rules : List (Nat × Nat)) (r : AaRequest) (only : Bool)
    (x : Nat × Nat) (h : x ∈ activeFlows r) : x ∉ rulesAfter rules r (deprovision only r) :=
  deprovision_removes rules r only x h

/-! ## The signalling flow of MPS for messaging (clause 4.4.13 and annex A.21) -/

/-- The provisioning with the action which enables or disables the priority: the P-CSCF sends
it on the indication and on its clearing. -/
@[req "REQ-29214-4.4.13-002" "REQ-29214-4.4.13-006" "REQ-29214-4.4.13-007"
  "REQ-29214-A.21-001"]
def messagingSignalling (enable : Bool) (address : Option Nat) (ipv6 : Option (List UInt8))
    (flows : List SignallingFlow) : AaRequest :=
  { signallingProvision address ipv6 flows with
    mpsAction := some (if enable then .enableMessaging else .disableMessaging) }

/-- The procedures of the clause apply with the feature. -/
@[req "REQ-29214-4.4.13-001"]
def messagingExchange (features : FeatureSet) (enable : Bool) (address : Option Nat)
    (ipv6 : Option (List UInt8)) (flows : List SignallingFlow) : Option AaRequest :=
  if "MPSforMessaging" ∈ features then some (messagingSignalling enable address ipv6 flows)
  else none

theorem messagingExchange_without_feature (e : Bool) (a : Option Nat)
    (p : Option (List UInt8)) (l : List SignallingFlow) :
    messagingExchange [] e a p l = none := by
  simp [messagingExchange]

@[req "REQ-29214-A.21-005"]
theorem messaging_clearing (a : Option Nat) (p : Option (List UInt8))
    (flows : List SignallingFlow) :
    (messagingSignalling false a p flows).mpsAction = some .disableMessaging := rfl

/-- The P-CSCF provisions the flow information as in clause 4.4.13. -/
@[req "REQ-29214-4.4.13-004" "REQ-29214-4.4.13-005" "REQ-29214-A.21-002"]
theorem messagingSignalling_flows (e : Bool) (a : Option Nat) (p : Option (List UInt8))
    (flows : List SignallingFlow) :
    (messagingSignalling e a p flows).components = (signallingProvision a p flows).components ∧
      (messagingSignalling e a p flows).framedIp = a := ⟨rfl, rfl⟩

/-- The priority of the signalling flow after the action: enabling upgrades it when the policy
decides so, disabling keeps it while other services still need it. -/
@[req "REQ-29214-4.4.13-008" "REQ-29214-4.4.13-009" "REQ-29214-4.4.13-010"
  "REQ-29214-A.21-006"]
def signallingPriority (prioritized otherServices upgrade : Bool) : MpsAction → Bool
  | .enableMessaging => prioritized || upgrade
  | .disableMessaging => prioritized && otherServices
  | _ => prioritized

theorem priority_kept_for_others (u : Bool) :
    signallingPriority true true u .disableMessaging = true := rfl

theorem priority_dropped_without_others (p u : Bool) :
    signallingPriority p false u .disableMessaging = false := by
  cases p <;> rfl

/-- The PCRF derives the rules of the signalling flow if not done before and gives them the
priority values. -/
@[req "REQ-29214-4.4.13-011" "REQ-29214-A.21-003" "REQ-29214-A.21-004"]
def messagingRules (rules : List (Nat × Nat)) (r : AaRequest) : List (Nat × Nat) :=
  updateRules rules r

@[req "REQ-29214-4.4.13-012" "REQ-29214-4.4.13-013" "REQ-29214-4.4.13-014"
  "REQ-29214-4.4.13-015"]
theorem messaging_deprovision (rules : List (Nat × Nat)) (r : AaRequest) (only : Bool)
    (x : Nat × Nat) (h : x ∈ activeFlows r) : x ∉ rulesAfter rules r (deprovision only r) :=
  deprovision_removes rules r only x h

/-! ## Priority values of the P-CSCF (annexes A.9, A.13 and A.15) -/

/-- The value of `Reservation-Priority`: the rank of the priority value within its namespace,
`DEFAULT` for the lowest and `PRIORITY-FIFTEEN` for the highest; a configured default when the
value is unknown. -/
@[req "REQ-29214-A.13.2-003" "REQ-29214-A.15.2-003" "REQ-29214-A.9-003" "REQ-29214-A.9-004"]
def reservationPriorityOf (default : Nat) : Option (Fin 16) → Nat
  | some rank => rank.val
  | none => default

theorem priority_lowest_highest (d : Nat) :
    reservationPriorityOf d (some 0) = 0 ∧ reservationPriorityOf d (some 15) = 15 := ⟨rfl, rfl⟩

theorem priority_monotone (d : Nat) (a b : Fin 16) (h : a ≤ b) :
    reservationPriorityOf d (some a) ≤ reservationPriorityOf d (some b) := h

/-- The services with their own priority identifier. -/
inductive PriorityService where
  | mps | mcptt | mcvideo
  deriving DecidableEq, Repr

/-- The request of the P-CSCF for a prioritized session: the identifier of the service with
the namespace (or national MPS service name) and the reservation priority. -/
@[req "REQ-29214-A.9-001" "REQ-29214-A.9-002" "REQ-29214-A.13.1-001"
  "REQ-29214-A.15.1-001"]
def prioritizedRequest (service : PriorityService) (name : String) (priority : Nat)
    (r : AaRequest) : AaRequest :=
  let r := { r with reservationPriority := some priority }
  match service with
  | .mps => { r with mpsIdentifier := some name }
  | .mcptt => { r with mcpttIdentifier := some name }
  | .mcvideo => { r with mcVideoIdentifier := some name }

@[req "REQ-29214-A.13.2-001" "REQ-29214-A.13.2-002" "REQ-29214-A.15.2-001"
  "REQ-29214-A.15.2-002"]
theorem prioritizedRequest_identifier (n : String) (p : Nat) (r : AaRequest) :
    (prioritizedRequest .mcptt n p r).mcpttIdentifier = some n ∧
      (prioritizedRequest .mcvideo n p r).mcVideoIdentifier = some n ∧
      (prioritizedRequest .mcptt n p r).reservationPriority = some p := ⟨rfl, rfl, rfl⟩

/-- Every such request is prioritized for the PCRF. -/
theorem prioritizedRequest_prioritized (s : PriorityService) (n : String) (p : Nat)
    (r : AaRequest) : (prioritizedRequest s n p r).isPrioritized = true := by
  cases s <;> simp [prioritizedRequest, AaRequest.isPrioritized]

/-- A P-CSCF which supports the Diameter priority mechanism adds `DRMP` to an MPS request. -/
@[req "REQ-29214-A.9-005"]
def drmpAvps (supportsDrmp : Bool) (service : PriorityService) : List String :=
  if supportsDrmp && service == .mps then ["DRMP"] else []

/-- The PCRF derives the rules of an MPS session and takes the actions which prioritize it;
on termination both are undone. -/
@[req "REQ-29214-A.9-006" "REQ-29214-A.9-007" "REQ-29214-A.9-008" "REQ-29214-A.9-009"]
def mpsActions (terminating : Bool) : List String :=
  if terminating then ["delete the PCC/QoS rules", "revoke the prioritization"]
  else ["derive the PCC/QoS rules", "prioritize the IP-CAN session"]

theorem mpsActions_revoke : "revoke the prioritization" ∈ mpsActions true := by
  simp [mpsActions]

/-- Priority sharing for mission critical sessions needs the feature, and the server's
information. -/
@[req "REQ-29214-A.13.1-002" "REQ-29214-A.13.2-004"]
def mcpttSharing (features : FeatureSet) (serverAsks : Bool) (c : MediaComponent) :
    MediaComponent :=
  if serverAsks then withPriority features .enabled none none c else c

theorem mcpttSharing_needs_feature (c : MediaComponent) :
    (mcpttSharing [] true c).prioritySharing = none := by
  simp [mcpttSharing, withPriority]

end FiveGLean.TS29214
