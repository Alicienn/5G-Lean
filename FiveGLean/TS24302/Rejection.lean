/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Aaa

/-!
# TS 24.302 clauses 7.2.2.2 and 7.4.1.2: the tunnel establishment is not accepted

How the ePDG turns the result code of the AAA server (TS 29.273) into a private Notify
message, and what the UE then refrains from doing. The last theorems join the two: after a
rejection for a subscription reason the UE does not try the same PLMN again.
-/

namespace FiveGLean.TS24302.Rejection

open FiveGLean.Spec FiveGLean.TS24302 FiveGLean.TS24302.Aaa
open FiveGLean.TS23003 (PlmnId)

/-! ## The private Notify messages (8.1.2.2) -/

inductive Notify where
  | pdnConnectionRejection
  | maxConnectionReached
  | non3gppAccessNotAllowed
  | userUnknown
  | noApnSubscription
  | authorizationRejected
  | ratTypeNotAllowed
  | illegalMe
  | networkFailure
  | plmnNotAllowed
  | unauthenticatedEmergencyNotSupported
  | imeiNotAccepted
  deriving DecidableEq, Repr

/-! ## The ePDG (7.4.1.2) -/

/-- The Notify message for each result code. -/
@[req "REQ-24302-7.4.1.2-001" "REQ-24302-7.4.1.2-002" "REQ-24302-7.4.1.2-003"
  "REQ-24302-7.4.1.2-004"]
def notifyFor : Diameter → Notify
  | .noNon3gppSubscription => .non3gppAccessNotAllowed
  | .userUnknown => .userUnknown
  | .authorizationRejected => .authorizationRejected
  | .ratTypeNotAllowed => .ratTypeNotAllowed
  | .unableToComply => .networkFailure
  | .roamingNotAllowed => .plmnNotAllowed
  | .noApnSubscription => .noApnSubscription
  | .illegalEquipment => .illegalMe

/-- The UE can tell the causes apart. -/
@[req "REQ-24302-7.4.1.2-005" "REQ-24302-7.4.1.2-006" "REQ-24302-7.4.1.2-007"
  "REQ-24302-7.4.1.2-008"]
theorem notifyFor_injective (a b : Diameter) (h : notifyFor a = notifyFor b) : a = b := by
  cases a <;> cases b <;> simp_all [notifyFor]

/-- The ePDG's rejection: the Notify and, for NETWORK_FAILURE and NO_APN_SUBSCRIPTION only, an
optional BACKOFF_TIMER. -/
structure Response where
  notify : Notify
  backoff : Option TimerValue
  deriving DecidableEq, Repr

def mayCarryBackoff : Notify → Bool
  | .networkFailure | .noApnSubscription => true
  | _ => false

def reject (d : Diameter) (backoff : Option TimerValue) : Response :=
  ⟨notifyFor d, if mayCarryBackoff (notifyFor d) then backoff else none⟩

theorem reject_backoff_only (d : Diameter) (t : Option TimerValue)
    (h : (reject d t).backoff.isSome = true) :
    d = .unableToComply ∨ d = .noApnSubscription := by
  cases d <;> simp_all [reject, notifyFor, mayCarryBackoff]

/-- Under congestion a high priority UE is completed unless that would destabilise the
system; otherwise NETWORK_FAILURE with an optional BACKOFF_TIMER. -/
@[req "REQ-24302-7.4.1.2-009" "REQ-24302-7.4.1.2-010" "REQ-24302-7.4.1.2-011"]
def onCongestion (highPriority policyAllows instability : Bool) (backoff : Option TimerValue) :
    Option Response :=
  if highPriority && policyAllows && !instability then none
  else some ⟨.networkFailure, backoff⟩

theorem priority_completed (b : Option TimerValue) : onCongestion true true false b = none := rfl

/-- Under general overload, high priority UEs are not rejected. -/
@[req "REQ-24302-7.4.2.2-009"]
def mayRejectOverload (highPriority instability overloaded : Bool) : Bool :=
  Aaa.mayReject highPriority instability overloaded

/-! ### PDN connection limits -/

/-- The rejection of a PDN connection with NBM: for one address, for the whole APN or for every
connection. -/
structure PdnRejection where
  notify : Notify
  /-- The IP address information of a handover attach, carried in the Notification Data. -/
  address : Option String
  /-- The IDr payload is included with MAX_CONNECTION_REACHED. -/
  idr : Bool
  deriving DecidableEq, Repr

/-- PDN_CONNECTION_REJECTION with the address of a handover attach (omitted on initial
attach); MAX_CONNECTION_REACHED when no APN can have more connections. -/
@[req "REQ-24302-7.4.1.2-012" "REQ-24302-7.4.1.2-013" "REQ-24302-7.4.1.2-014"
  "REQ-24302-7.4.1.2-015"]
def rejectPdn (handoverAddress : Option String) (anyApnFull : Bool) : PdnRejection :=
  if anyApnFull then ⟨.maxConnectionReached, none, true⟩
  else ⟨.pdnConnectionRejection, handoverAddress, false⟩

theorem initial_attach_no_data : (rejectPdn none false).address = none := rfl

/-! ## The UE (7.2.2.2) -/

/-- The attempt that was rejected. -/
structure Failed where
  plmn : PlmnId
  epdg : String
  apn : String
  /-- The ePDG belongs to the HPLMN. -/
  home : Bool
  now : Nat
  deriving DecidableEq, Repr

/-- The restrictions of the UE, `backoff` being its implementation specific timer. -/
@[req "REQ-24302-7.2.2.2-001" "REQ-24302-7.2.2.2-004" "REQ-24302-7.2.2.2-008"]
def restrictions (f : Failed) (r : Response) (implementationBackoff : Option Nat) :
    List Restriction :=
  let at_ (s : Scope) (t : Option Nat) : Restriction := ⟨s, t⟩
  match r.notify with
  | .non3gppAccessNotAllowed | .userUnknown | .plmnNotAllowed | .authorizationRejected
  | .ratTypeNotAllowed | .illegalMe =>
    if f.home then [at_ (.plmn f.plmn) none] else []
  | .networkFailure => match r.backoff with
    | some (.seconds s) => [at_ (.epdg f.epdg) (some (f.now + s))]
    | some .deactivated => [at_ (.epdg f.epdg) none]
    | some .zero => []
    | none => [at_ (.epdg f.epdg) (some (f.now + implementationBackoff.getD 0))]
  | .noApnSubscription => match r.backoff with
    | some (.seconds s) => [at_ (.plmnApn f.plmn f.apn) (some (f.now + s))]
    | some .deactivated => [at_ (.plmnApn f.plmn f.apn) none]
    | some .zero => []
    | none => [at_ (.plmnApn f.plmn f.apn) (implementationBackoff.map (f.now + ·))]
  | _ => []

/-- A timer value of zero lets the UE retry immediately. -/
@[req "REQ-24302-7.2.2.2-006" "REQ-24302-7.2.2.2-011"]
theorem zero_backoff_free (f : Failed) (b : Option Nat) (n : Notify)
    (h : n = .networkFailure ∨ n = .noApnSubscription) :
    restrictions f ⟨n, some .zero⟩ b = [] := by
  rcases h with rfl | rfl <;> rfl

/-- Without BACKOFF_TIMER the UE starts its own timer after a network failure; a missing APN
subscription blocks the APN until switch off unless the UE has such a timer. -/
@[req "REQ-24302-7.2.2.2-005" "REQ-24302-7.2.2.2-007" "REQ-24302-7.2.2.2-010"
  "REQ-24302-7.2.2.2-012"]
theorem without_backoff (f : Failed) (b : Nat) :
    restrictions f ⟨.networkFailure, none⟩ (some b) =
        [⟨.epdg f.epdg, some (f.now + b)⟩] ∧
      restrictions f ⟨.noApnSubscription, none⟩ none = [⟨.plmnApn f.plmn f.apn, none⟩] :=
  ⟨rfl, rfl⟩

/-- The UE's implementation timer, once expired, frees the APN again. -/
@[req "REQ-24302-7.2.2.2-013"]
theorem implementation_timer_frees (f : Failed) (b now : Nat) (h : f.now + b ≤ now) :
    afterLift (restrictions f ⟨.noApnSubscription, none⟩ (some b)) (.time now) = [] := by
  simp [restrictions, afterLift, Restriction.liftedBy, h]

/-- What the UE may do at a VPLMN's ePDG: retry with an HPLMN ePDG, and it should for
PLMN_NOT_ALLOWED. -/
inductive Retry where
  | may | should | no
  deriving DecidableEq, Repr

@[req "REQ-24302-7.2.2.2-002" "REQ-24302-7.2.2.2-003"]
def retryAtHome (home : Bool) : Notify → Retry
  | .non3gppAccessNotAllowed | .userUnknown | .authorizationRejected | .ratTypeNotAllowed
  | .illegalMe => if home then .no else .may
  | .plmnNotAllowed => if home then .no else .should
  | _ => .no

theorem visited_keeps_access (f : Failed) (b : Option Nat) (n : Notify) (hf : f.home = false)
    (h : n = .non3gppAccessNotAllowed ∨ n = .userUnknown ∨ n = .plmnNotAllowed ∨
      n = .authorizationRejected ∨ n = .ratTypeNotAllowed ∨ n = .illegalMe) :
    restrictions f ⟨n, none⟩ b = [] ∧ retryAtHome f.home n ≠ .no := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [restrictions, retryAtHome, hf]

/-- The UE closes the IKEv2 state after authenticating the network. -/
structure Reaction where
  closeSa : Bool
  restrictions : List Restriction
  deriving DecidableEq, Repr

@[req "REQ-24302-7.2.2.2-009" "REQ-24302-7.2.2.2-014" "REQ-24302-7.2.2.2-016"]
def react (authenticatedEpdg : Bool) (f : Failed) (r : Response) (b : Option Nat) : Reaction :=
  if authenticatedEpdg then ⟨true, restrictions f r b⟩ else ⟨false, []⟩

/-- An unauthenticated peer cannot make the UE bar itself. -/
theorem unauthenticated_no_restriction (f : Failed) (r : Response) (b : Option Nat) :
    (react false f r b).restrictions = [] := rfl

/-! ### PDN connection rejections -/

/-- The connections the UE will not try to establish while on the current ePDG. -/
structure PdnBans where
  /-- APN and address already rejected. -/
  addresses : List (String × String)
  apns : List String
  any : Bool
  deriving DecidableEq, Repr

@[req "REQ-24302-7.2.2.2-014" "REQ-24302-7.2.2.2-015" "REQ-24302-7.2.2.2-017"
  "REQ-24302-7.2.2.2-018"]
def onPdnRejection (bans : PdnBans) (apn : String) (r : PdnRejection) : PdnBans :=
  if r.notify = .maxConnectionReached then { bans with any := true }
  else match r.address with
    | some a => { bans with addresses := (apn, a) :: bans.addresses }
    | none => { bans with apns := apn :: bans.apns }

def PdnBans.permits (b : PdnBans) (apn : String) (address : Option String) : Bool :=
  !b.any && !b.apns.contains apn &&
    address.all fun a => !b.addresses.contains (apn, a)

theorem rejected_address_not_retried (b : PdnBans) (apn a : String) :
    (onPdnRejection b apn (rejectPdn (some a) false)).permits apn (some a) = false := by
  simp [onPdnRejection, rejectPdn, PdnBans.permits]

theorem max_reached_blocks_all (b : PdnBans) (apn other : String) (a : Option String) :
    (onPdnRejection b apn (rejectPdn none true)).permits other a = false := by
  simp [onPdnRejection, rejectPdn, PdnBans.permits]

/-- After releasing existing connections of the APN or of the ePDG the UE can try again. -/
def releaseSome (b : PdnBans) (apn : String) (all : Bool) : PdnBans :=
  { b with apns := b.apns.erase apn, any := b.any && !all }

theorem release_frees_apn (b : PdnBans) (apn : String) (h : b.apns.Nodup) (ha : b.any = false) :
    (releaseSome b apn false).permits apn none = true := by
  have : apn ∉ b.apns.erase apn := by
    intro hm
    exact (List.Nodup.mem_erase_iff h).1 hm |>.1 rfl
  simp [releaseSome, PdnBans.permits, ha, this]

/-! ## End to end -/

/-- After a subscription rejection by the HPLMN ePDG, the UE does not authenticate with any
ePDG of that PLMN again until it is switched off or the USIM is removed. -/
theorem rejected_plmn_not_retried (d : Diameter) (f : Failed) (b : Option Nat) (hf : f.home = true)
    (hd : d = .noNon3gppSubscription ∨ d = .userUnknown ∨ d = .roamingNotAllowed ∨
      d = .authorizationRejected ∨ d = .ratTypeNotAllowed ∨ d = .illegalEquipment)
    (a : Attempt) (ha : a.plmn = f.plmn) (now : Nat) (t : Option TimerValue) :
    allowed (afterLift (react true f (reject d t) b).restrictions (.time now)) a = false := by
  have hr : (react true f (reject d t) b).restrictions = [⟨.plmn f.plmn, none⟩] := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [react, reject, notifyFor, restrictions, hf]
  rw [hr]
  exact blocked_time _ ⟨.plmn f.plmn, none⟩ (by simp) rfl now a (by simp [Scope.covers, ha])

/-- A USIM removal or switch off lifts everything. -/
theorem rejection_lifted (d : Diameter) (f : Failed) (b : Option Nat) (t : Option TimerValue) :
    afterLift (react true f (reject d t) b).restrictions .uiccRemoval = [] ∧
      afterLift (react true f (reject d t) b).restrictions .switchOff = [] :=
  ⟨afterLift_uicc _, afterLift_switchOff _⟩

end FiveGLean.TS24302.Rejection
