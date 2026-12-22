/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clauses 6.1.3.10 to 6.1.3.19: policy support for particular services

IMS emergency sessions, Multimedia Priority Service, redirection, resource sharing between AF
sessions, priority sharing, 3GPP PS Data Off and Mission Critical Services.
-/

namespace FiveGLean.TS23503.Services

open FiveGLean.Spec

/-- Allocation and retention priority: the priority level (1 is the highest) with the
pre-emption flags. -/
structure Arp where
  level : Nat
  mayPreempt : Bool := false
  preemptable : Bool := false
  deriving DecidableEq, Repr

/-- The part of a PCC rule that these clauses change. -/
structure SvcRule where
  id : Nat
  fiveQi : Nat
  arp : Arp
  priorityLevel : Option Nat := none
  signalling : Bool := false
  emergency : Bool := false
  mps : Bool := false
  gbrUl : Nat := 0
  gbrDl : Nat := 0
  mbrUl : Nat := 0
  mbrDl : Nat := 0
  sharingKeyUl : Option Nat := none
  sharingKeyDl : Option Nat := none
  prioritySharing : Bool := false
  deriving DecidableEq, Repr

/-! ## IMS emergency sessions (6.1.3.10) -/

/-- The serving network of an emergency session is a PLMN or an SNPN. -/
@[req "REQ-23503-6.1.3.10-001"]
inductive ServingNetwork where
  | plmn (mcc mnc : Nat)
  | snpn (mcc mnc : Nat) (nid : String)
  deriving DecidableEq, Repr

/-- Emergency services are provided through an emergency DNN and need no subscription,
subject to operator policy and regulation. -/
@[req "REQ-23503-6.1.3.10-002"]
def emergencyAllowed (operatorRequiresSubscription subscribed : Bool) : Bool :=
  !operatorRequiresSubscription || subscribed

theorem emergencyAllowed_unrestricted (s : Bool) : emergencyAllowed false s = true := rfl

/-- The PCF decides from the DNN whether a session is an IMS emergency session; such a
session serves no other service and is not converted to or from another session. -/
@[req "REQ-23503-6.1.3.10-003" "REQ-23503-6.1.3.10-004"]
def isEmergencySession (emergencyDnns : List String) (dnn : String) : Bool :=
  emergencyDnns.contains dnn

/-- Whether a rule may be installed in a session: only emergency rules and IMS signalling in
an emergency session, and no emergency rule in any other. -/
def fitsSession (emergencySession : Bool) (r : SvcRule) : Bool :=
  if emergencySession then r.emergency || r.signalling else !r.emergency

theorem emergency_isolated (r : SvcRule) (h : fitsSession false r = true) :
    r.emergency = false := by
  simpa [fitsSession] using h

/-- A prioritized emergency rule takes an ARP reserved for intra-operator use of IMS
emergency services. -/
@[req "REQ-23503-6.1.3.10-005"]
def emergencyArp (prioritized : Bool) (reserved ordinary : Arp) : Arp :=
  if prioritized then reserved else ordinary

/-- The verdict of the PCF on IMS service information from the P-CSCF. -/
inductive ServiceVerdict where
  | accept | reject
  deriving DecidableEq, Repr

/-- The PCF can check that service information belongs to a UE address of an emergency DNN;
information without an emergency indication for such an address is rejected, which releases
the IMS session. -/
@[req "REQ-23503-6.1.3.10-006" "REQ-23503-6.1.3.10-007"]
def checkServiceInfo (emergencyDnnAddress hasIndication : Bool) : ServiceVerdict :=
  if emergencyDnnAddress && !hasIndication then .reject else .accept

theorem checkServiceInfo_reject (a i : Bool) :
    checkServiceInfo a i = .reject ↔ a = true ∧ i = false := by
  cases a <;> cases i <;> simp [checkServiceInfo]

/-- The identifiers the PCF gives the P-CSCF when it asks for them. -/
@[req "REQ-23503-6.1.3.10-008"]
def identifiersFor (requested : Bool) (pei : Option String) (ids : List String) :
    List String :=
  if requested then pei.toList ++ ids else []

/-- The inactivity timer of an emergency session, started when only the default and the IMS
signalling 5QIs remain. -/
@[req "REQ-23503-6.1.3.10-009"]
def onlyBasicQi (defaultQi imsQi : Nat) (rules : List SvcRule) : Bool :=
  rules.all fun r => r.fiveQi == defaultQi || r.fiveQi == imsQi

/-- State of the emergency session in the SMF. -/
structure EmergencySession where
  timer : Option Nat := none
  released : Bool := false
  deriving DecidableEq, Repr

/-- Rules changed: start the timer (for example to allow a PSAP callback) when only basic
QoS remains, and cancel it when a rule with another 5QI arrives. -/
@[req "REQ-23503-6.1.3.10-009" "REQ-23503-6.1.3.10-011"]
def onRules (duration defaultQi imsQi : Nat) (rules : List SvcRule) (s : EmergencySession) :
    EmergencySession :=
  if onlyBasicQi defaultQi imsQi rules then { s with timer := s.timer.or (some duration) }
  else { s with timer := none }

/-- Expiry of the timer terminates the session. -/
@[req "REQ-23503-6.1.3.10-010"]
def tick (elapsed : Nat) (s : EmergencySession) : EmergencySession :=
  match s.timer with
  | none => s
  | some t => if t ≤ elapsed then { timer := none, released := true }
    else { s with timer := some (t - elapsed) }

theorem onRules_cancels (d a b : Nat) (rules : List SvcRule) (s : EmergencySession)
    (h : onlyBasicQi a b rules = false) : (onRules d a b rules s).timer = none := by
  simp [onRules, h]

theorem tick_cancelled (e : Nat) (s : EmergencySession) (h : s.timer = none) :
    tick e s = s := by
  simp [tick, h]

/-! ## Multimedia Priority Service (6.1.3.11) -/

/-- The MPS related subscription and session state the PCF tracks. -/
structure MpsState where
  priorityPduActive : Bool := false
  imsSignallingPriority : Bool := false
  mpsSessions : Nat := 0
  deriving DecidableEq, Repr

/-- The PCF subscribes to changes of the MPS subscription data, and takes an MPS for
Messaging request over N5 as a dynamic invocation. -/
@[req "REQ-23503-6.1.3.11-001" "REQ-23503-6.1.3.11-002"]
inductive MpsInput where
  | subscriptionChanged (priority imsSignalling : Bool)
  | afSession (up : Bool)
  | messaging (on : Bool)
  | dataTransport (invoke : Bool)
  deriving DecidableEq, Repr

/-- The ARP values appropriate for MPS. -/
structure MpsProfile where
  level : Nat
  mayPreempt : Bool := true
  fiveQi : Option Nat := none
  priorityLevel : Option Nat := none
  deriving DecidableEq, Repr

/-- Upgrade a rule: modify the ARP and/or the 5QI and possibly override the default priority
level of the standardized 5QI. -/
@[req "REQ-23503-6.1.3.11-003" "REQ-23503-6.1.3.11-004" "REQ-23503-6.1.3.11-005"]
def upgrade (p : MpsProfile) (r : SvcRule) : SvcRule :=
  { r with arp := { r.arp with level := min r.arp.level p.level,
                               mayPreempt := r.arp.mayPreempt || p.mayPreempt },
           fiveQi := p.fiveQi.getD r.fiveQi,
           priorityLevel := p.priorityLevel.or r.priorityLevel,
           mps := true }

theorem upgrade_priority (p : MpsProfile) (r : SvcRule) :
    (upgrade p r).arp.level ≤ r.arp.level ∧ (upgrade p r).arp.level ≤ p.level := by
  simp only [upgrade]
  omega

/-- The highest priority (smallest level) and the pre-emption capability of the authorized
MPS rules. -/
def mpsBest (rules : List SvcRule) (d : Arp) : Arp :=
  (rules.filter (·.mps)).foldl (fun a r =>
    { a with level := min a.level r.arp.level, mayPreempt := a.mayPreempt || r.arp.mayPreempt }) d

/-- While MPS AF sessions are active, the signalling QoS flow and the default QoS rule have
a priority at least as high as that of any MPS rule, and pre-emption capability if any has
it. -/
@[req "REQ-23503-6.1.3.11-006" "REQ-23503-6.1.3.11-007"]
def liftDefault (rules : List SvcRule) (defaultArp : Arp) : Arp := mpsBest rules defaultArp

theorem mpsBest_fold (l : List SvcRule) (d : Arp) :
    let f := fun (a : Arp) (r : SvcRule) =>
      { a with level := min a.level r.arp.level, mayPreempt := a.mayPreempt || r.arp.mayPreempt }
    (l.foldl f d).level ≤ d.level ∧ (d.mayPreempt = true → (l.foldl f d).mayPreempt = true) ∧
      (∀ r ∈ l, (l.foldl f d).level ≤ r.arp.level ∧
        (r.arp.mayPreempt = true → (l.foldl f d).mayPreempt = true)) := by
  intro f
  induction l generalizing d with
  | nil => simp
  | cons x xs ih =>
    have h := ih (f d x)
    have hl : (f d x).level = min d.level x.arp.level := rfl
    have hp : (f d x).mayPreempt = (d.mayPreempt || x.arp.mayPreempt) := rfl
    refine ⟨?_, fun hd => ?_, fun r hr => ?_⟩
    · have := h.1; simp only [List.foldl_cons]; omega
    · exact h.2.1 (by simp [hp, hd])
    · rcases List.mem_cons.1 hr with rfl | hr
      · refine ⟨?_, fun hx => h.2.1 (by simp [hp, hx])⟩
        have := h.1; simp only [List.foldl_cons]; omega
      · exact h.2.2 r hr

theorem liftDefault_dominates (rules : List SvcRule) (d : Arp) (r : SvcRule) (hr : r ∈ rules)
    (hm : r.mps = true) :
    (liftDefault rules d).level ≤ r.arp.level ∧
      (r.arp.mayPreempt = true → (liftDefault rules d).mayPreempt = true) :=
  (mpsBest_fold (rules.filter (·.mps)) d).2.2 r (List.mem_filter.2 ⟨hr, hm⟩)

/-- With an IMS signalling priority indication or an authorized MPS session, the PCF
upgrades the ARP of all IMS signalling rules if needed; the ARP of the default QoS flow is
changed by modifying the authorized default 5QI/ARP. -/
@[req "REQ-23503-6.1.3.11-008" "REQ-23503-6.1.3.11-009"]
def upgradeSignalling (s : MpsState) (p : MpsProfile) (rules : List SvcRule) : List SvcRule :=
  if s.imsSignallingPriority || 0 < s.mpsSessions then
    rules.map fun r => if r.signalling then upgrade p r else r
  else rules

/-- When all MPS sessions are released and the IMS signalling priority is not set, the PCF
restores the signalling rules to values it decides. -/
@[req "REQ-23503-6.1.3.11-010"]
def restoreSignalling (s : MpsState) (decided : SvcRule → Arp) (rules : List SvcRule) :
    List SvcRule :=
  if s.mpsSessions = 0 && !s.imsSignallingPriority then
    rules.map fun r => if r.signalling then { r with arp := decided r, mps := false } else r
  else rules

/-- A non-MPS service gets rules by the normal procedure; invoking the priority PDU
connectivity service upgrades them, and revoking it restores the values the PCF decides.
Activation also upgrades the rules installed before it. -/
@[req "REQ-23503-6.1.3.11-011" "REQ-23503-6.1.3.11-013" "REQ-23503-6.1.3.11-014"]
def activate (p : MpsProfile) (rules : List SvcRule) : List SvcRule := rules.map (upgrade p)

/-- Deactivation and revocation give every rule the values of the PCF's decision. -/
@[req "REQ-23503-6.1.3.11-012" "REQ-23503-6.1.3.11-015"]
def deactivate (decided : SvcRule → Arp × Nat) (rules : List SvcRule) : List SvcRule :=
  rules.map fun r => { r with arp := (decided r).1, fiveQi := (decided r).2, mps := false }

theorem activate_covers (p : MpsProfile) (rules : List SvcRule) :
    ∀ r ∈ activate p rules, r.arp.level ≤ p.level ∧ r.mps = true := by
  intro r hr
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
  exact ⟨(upgrade_priority p x).2, rfl⟩

/-- MPS for Data Transport Service: either the AF or the PCF does the MPS subscription
check, according to where the request says it was already done; the PCF then modifies the
QoS as for the priority PDU service and tells the AF the outcome. -/
@[req "REQ-23503-6.1.3.11-016" "REQ-23503-6.1.3.11-017" "REQ-23503-6.1.3.11-018"
  "REQ-23503-6.1.3.11-019"]
def dataTransport (afAlreadyChecked subscribed : Bool) (invoke : Bool) (p : MpsProfile)
    (decided : SvcRule → Arp × Nat) (rules : List SvcRule) : Bool × List SvcRule :=
  if afAlreadyChecked || subscribed then
    (true, if invoke then activate p rules else deactivate decided rules)
  else (false, rules)

theorem dataTransport_checked (s i p d r) :
    dataTransport true s i p d r = (true, if i then activate p r else deactivate d r) := rfl

theorem dataTransport_unsubscribed (i p d r) :
    dataTransport false false i p d r = (false, r) := rfl

/-- If the session is deactivated other than by the AF, the PCF deletes the N5 context to
tell the AF. The AF may also ask for a service data flow for priority signalling with a
priority indicator. -/
@[req "REQ-23503-6.1.3.11-020" "REQ-23503-6.1.3.11-021"]
def onDeactivated (byAf : Bool) (contexts : List Nat) (ctx : Nat) : List Nat :=
  if byAf then contexts else contexts.erase ctx

/-- MPS for Messaging: unless the signalling flow already has MPS priority treatment, the
ARP, 5QI and possibly priority level of the signalling rules are raised. -/
@[req "REQ-23503-6.1.3.11-022" "REQ-23503-6.1.3.11-023" "REQ-23503-6.1.3.11-024"]
def messagingOn (alreadyPrioritized : Bool) (p : MpsProfile) (rules : List SvcRule) :
    List SvcRule :=
  if alreadyPrioritized then rules
  else rules.map fun r => if r.signalling then upgrade p r else r

/-- Clearing restores appropriate values, considering other services that still need
priority. -/
@[req "REQ-23503-6.1.3.11-025" "REQ-23503-6.1.3.11-026"]
def messagingOff (stillNeeded : Bool) (decided : SvcRule → Arp) (rules : List SvcRule) :
    List SvcRule :=
  if stillNeeded then rules
  else rules.map fun r => if r.signalling then { r with arp := decided r, mps := false } else r

theorem messagingOff_needed (d r) : messagingOff true d r = r := rfl

/-! ## Redirection (6.1.3.12) -/

/-- The redirection of a dynamic PCC rule: enabled or not, with a destination from the rule
or preconfigured in the SMF or UPF. -/
@[req "REQ-23503-6.1.3.12-001" "REQ-23503-6.1.3.12-002"]
structure Redirect where
  enabled : Bool
  destination : Option String := none
  deriving DecidableEq, Repr

/-- The destination used: that of the rule, else the preconfigured one. -/
@[req "REQ-23503-6.1.3.12-003"]
def destination (r : Redirect) (preconfigured : Option String) : Option String :=
  if r.enabled then r.destination.or preconfigured else none

theorem destination_disabled (d p) : destination ⟨false, d⟩ p = none := rfl

/-! ## Resource sharing between AF sessions (6.1.3.13) -/

/-- The direction of a sharing indication of the P-CSCF. -/
@[req "REQ-23503-6.1.3.13-001" "REQ-23503-6.1.3.13-002"]
inductive SharingDirection where
  | both | ulOnly | dlOnly
  deriving DecidableEq, Repr

/-- The sharing keys the PCF puts in a rule for identical indications of several AF
sessions. -/
@[req "REQ-23503-6.1.3.13-003"]
def withSharing (key : Nat) (d : SharingDirection) (r : SvcRule) : SvcRule :=
  match d with
  | .both => { r with sharingKeyUl := some key, sharingKeyDl := some key }
  | .ulOnly => { r with sharingKeyUl := some key }
  | .dlOnly => { r with sharingKeyDl := some key }

/-- A direction of a service data flow. -/
inductive Direction where
  | ul | dl
  deriving DecidableEq, Repr

/-- The sharing key, GBR and MBR of a rule in one direction. -/
def SvcRule.side (d : Direction) (r : SvcRule) : Option Nat × Nat × Nat :=
  match d with
  | .ul => (r.sharingKeyUl, r.gbrUl, r.mbrUl)
  | .dl => (r.sharingKeyDl, r.gbrDl, r.mbrDl)

/-- The highest value of the rules with a sharing key. -/
def highest (value : SvcRule → Nat) (d : Direction) (k : Nat) (rules : List SvcRule) : Nat :=
  ((rules.filter fun r => (r.side d).1 == some k).map value).foldl Nat.max 0

/-- The input of a shared set to the GFBR of the QoS flow for one direction: the highest GBR
of the set. -/
@[req "REQ-23503-6.1.3.13-004"]
def sharedGbr (d : Direction) (k : Nat) (rules : List SvcRule) : Nat :=
  highest (fun r => (r.side d).2.1) d k rules

/-- The input to the MFBR may likewise be the MBR of the most demanding rule. -/
@[req "REQ-23503-6.1.3.13-005"]
def sharedMbr (d : Direction) (k : Nat) (rules : List SvcRule) : Nat :=
  highest (fun r => (r.side d).2.2) d k rules

theorem foldl_max_le (l : List Nat) (a : Nat) :
    a ≤ l.foldl Nat.max a ∧ ∀ x ∈ l, x ≤ l.foldl Nat.max a := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    have h := ih (Nat.max a y)
    refine ⟨Nat.le_trans (Nat.le_max_left a y) h.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_trans (Nat.le_max_right a x) h.1
    · exact h.2 x hx

theorem sharedGbr_ge (d : Direction) (k : Nat) (rules : List SvcRule) (r : SvcRule)
    (hr : r ∈ rules) (hk : (r.side d).1 = some k) : (r.side d).2.1 ≤ sharedGbr d k rules := by
  refine (foldl_max_le _ 0).2 _ (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, ?_⟩, rfl⟩)
  simp [hk]

/-- The SMF recalculates the GFBR and MFBR whenever a set with a sharing indication changes:
the value is a function of the current rules. -/
@[req "REQ-23503-6.1.3.13-006"]
def recalculate (d : Direction) (k : Nat) (rules : List SvcRule) : Nat × Nat :=
  (sharedGbr d k rules, sharedMbr d k rules)

/-- A rule of a shared set in the downlink, for the check below. -/
def sharedSample (id gbr mbr : Nat) : SvcRule :=
  { id := id, fiveQi := 1, arp := { level := 5 }, sharingKeyDl := some 1, gbrDl := gbr,
    mbrDl := mbr }

#guard recalculate .dl 1 [sharedSample 1 40 50, sharedSample 2 64 64] == (64, 64)

/-! ## Priority sharing (6.1.3.15) -/

/-- What the AF may say about a media flow: use the priority shared with other sessions,
suggested pre-emption values, and pre-emption control information. -/
@[req "REQ-23503-6.1.3.15-001" "REQ-23503-6.1.3.15-002" "REQ-23503-6.1.3.15-008"]
structure SharingRequest where
  allowed : Bool
  suggestedPreemption : Option (Bool × Bool) := none
  control : Option (Bool × Bool) := none
  deriving DecidableEq, Repr

/-- The rules of a 5QI that carry the priority sharing indicator. -/
def sharingSet (qi : Nat) (rules : List SvcRule) : List SvcRule :=
  rules.filter fun r => r.prioritySharing && r.fiveQi == qi

/-- The modified ARP of the shared set: the highest priority, pre-emption capability if any
rule has it, pre-emptability only if all do. -/
@[req "REQ-23503-6.1.3.15-003" "REQ-23503-6.1.3.15-004" "REQ-23503-6.1.3.15-005"
  "REQ-23503-6.1.3.15-006"]
def sharedArp (set : List SvcRule) (worst : Nat) : Arp :=
  { level := (set.map (·.arp.level)).foldl Nat.min worst,
    mayPreempt := set.any (·.arp.mayPreempt),
    preemptable := set.all (·.arp.preemptable) }

/-- The PCF rewrites the ARP of the rules of the set and keeps the original values. -/
def shareApply (qi worst : Nat) (rules : List SvcRule) : List SvcRule × List (Nat × Arp) :=
  let set := sharingSet qi rules
  (rules.map fun r =>
      if r.prioritySharing && r.fiveQi == qi then { r with arp := sharedArp set worst } else r,
    set.map fun r => (r.id, r.arp))

theorem foldl_min_le (l : List Nat) (a : Nat) :
    l.foldl Nat.min a ≤ a ∧ ∀ x ∈ l, l.foldl Nat.min a ≤ x := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    have h := ih (Nat.min a y)
    refine ⟨Nat.le_trans h.1 (Nat.min_le_left a y), fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_trans h.1 (Nat.min_le_right a x)
    · exact h.2 x hx

theorem sharedArp_dominates (qi worst : Nat) (rules : List SvcRule) (r : SvcRule)
    (hr : r ∈ sharingSet qi rules) :
    (sharedArp (sharingSet qi rules) worst).level ≤ r.arp.level ∧
      (r.arp.mayPreempt = true → (sharedArp (sharingSet qi rules) worst).mayPreempt = true) ∧
      ((sharedArp (sharingSet qi rules) worst).preemptable = true →
        r.arp.preemptable = true) := by
  refine ⟨(foldl_min_le _ worst).2 _ (List.mem_map_of_mem hr), fun h => ?_, fun h => ?_⟩
  · exact List.any_eq_true.2 ⟨r, hr, h⟩
  · exact List.all_eq_true.1 h r hr

/-- When a provisioning or modification fails for lack of resources, the PCF may remove
active rules and retry; with pre-emption control information of the AF it shall. -/
@[req "REQ-23503-6.1.3.15-007" "REQ-23503-6.1.3.15-009"]
def onFailure (control : Option (Bool × Bool)) (operatorPreempts : Bool)
    (active : List SvcRule) (victim : SvcRule → Bool) : List SvcRule × Bool :=
  if control.isSome || operatorPreempts then (active.filter fun r => !victim r, true)
  else (active, false)

theorem onFailure_control (c : Bool × Bool) (o : Bool) (a v) :
    (onFailure (some c) o a v).2 = true := rfl

/-! ## 3GPP PS Data Off (6.1.3.16) -/

/-- The PS Data Off configuration of the PCF: the exempt services of 3GPP access, and the
trigger by which the SMF reports each change of status. -/
@[req "REQ-23503-6.1.3.16-001"]
structure DataOffConfig where
  exempt : List String
  triggerSubscribed : Bool := true
  deriving DecidableEq, Repr

/-- The access of the packet or session. -/
inductive AccessKind where
  | threeGpp | non3Gpp
  deriving DecidableEq, Repr

/-- Whether a packet of a service is forwarded: with PS Data Off active, over 3GPP access
only exempt services are; other packets are discarded. -/
@[req "REQ-23503-6.1.3.16-002" "REQ-23503-6.1.3.16-007"]
def forwards (cfg : DataOffConfig) (active : Bool) (access : AccessKind) (service : String) :
    Bool :=
  !(active && access == .threeGpp && !cfg.exempt.contains service)

theorem forwards_exempt (cfg : DataOffConfig) (a : Bool) (acc : AccessKind) (s : String)
    (h : s ∈ cfg.exempt) : forwards cfg a acc s = true := by
  simp [forwards, h]

theorem forwards_non3Gpp (cfg : DataOffConfig) (a : Bool) (s : String) :
    forwards cfg a .non3Gpp s = true := by
  cases a <;> rfl

/-- Service information from the AF: a non-exempt service is rejected if the session exists
only over 3GPP access; otherwise policy control continues as usual. -/
@[req "REQ-23503-6.1.3.16-003" "REQ-23503-6.1.3.16-004" "REQ-23503-6.1.3.16-005"]
def admitService (cfg : DataOffConfig) (active : Bool) (accesses : List AccessKind)
    (service : String) : ServiceVerdict :=
  if active && !cfg.exempt.contains service && accesses.all (· == .threeGpp) then .reject
  else .accept

theorem admitService_reject_blocked (cfg : DataOffConfig) (a : Bool) (accs : List AccessKind)
    (s : String) (h : admitService cfg a accs s = .reject) :
    forwards cfg a .threeGpp s = false := by
  unfold admitService at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have hs : s ∉ cfg.exempt := by simpa using hc.1.2
    simp [forwards, hc.1.1, hs]
  · cases h

/-- After deactivation the PCF decides by the normal rules, whether or not a service was
exempt. -/
@[req "REQ-23503-6.1.3.16-006"]
theorem deactivated_forwards (cfg : DataOffConfig) (acc : AccessKind) (s : String) :
    forwards cfg false acc s = true := rfl

/-! ## Mission Critical Services (6.1.3.19) -/

/-- The PCF subscribes to changes of the MCX subscription data of the priority PDU
connectivity service. -/
@[req "REQ-23503-6.1.3.19-001"]
def mcxSubscriptions (supportsMcx : Bool) : List String :=
  if supportsMcx then ["MCX priority subscription data"] else []

end FiveGLean.TS23503.Services
