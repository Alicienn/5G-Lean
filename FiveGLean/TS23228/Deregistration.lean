/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Registration

/-!
# TS 23.228 clause 5.3: de-registration

UE initiated and network initiated (registration timeout, HSS administrative, service platform)
de-registration, with the S-CSCF name kept in the HSS for unregistered services.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-- The reason a registration is removed. -/
inductive DeregReason where
  | ueRequest
  | timeout
  | administrative (reason : Option String)
  | servicePlatform (reason : Option String)
  deriving DecidableEq, Repr

/-- The reason carried to the UE and nodes, when one is available. -/
def DeregReason.text : DeregReason → Option String
  | .administrative r => r
  | .servicePlatform r => r
  | .timeout => some "registration timeout"
  | .ueRequest => none

/-- The state of one registration across the nodes. -/
structure RegState where
  registered : Bool := true
  scscfInHss : Option String
  scscfRecord : Option ScscfRecord
  pcscfSubscribed : Bool := true
  /-- The user has services for the unregistered state. -/
  unregisteredServices : Bool := false
  userInformed : Option (Option String) := none
  platformsInformed : List String := []
  ongoingSessions : List String := []
  deriving Repr

/-- The S-CSCF keeps its name in the HSS only when there are unregistered state services, using
Cx-Put with the keep indication, which the HSS acknowledges. -/
@[req "REQ-23228-5.3.2.2.1-006" "REQ-23228-5.3.2.2.2-007" "REQ-23228-5.3.2.2.2-008"
  "REQ-23228-5.3.1-010"]
def keepScscfName (s : RegState) : Option String :=
  if s.unregisteredServices then s.scscfInHss else none

theorem name_dropped_without_services (s : RegState) (h : s.unregisteredServices = false) :
    keepScscfName s = none := by
  simp [keepScscfName, h]

/-- The HSS can clear a kept S-CSCF name at any time. -/
@[req "REQ-23228-5.3.1-009" "REQ-23228-5.3.2.1-003" "REQ-23228-5.3.2.1-004"]
def hssClearName (s : RegState) : RegState := { s with scscfInHss := none }

/-- The common de-registration: service platforms are informed according to the filter criteria,
with the reason; the S-CSCF releases the registration information, the P-CSCF cancels its
connectivity subscription and the UE is told when the network did it. -/
@[req "REQ-23228-5.3.1-008" "REQ-23228-5.3.2.1-002" "REQ-23228-5.3.2.2.1-002"
  "REQ-23228-5.3.2.2.1-003"]
def deregister (criteria : String → Bool) (r : DeregReason) (s : RegState) : RegState :=
  { registered := false
    scscfInHss := keepScscfName s
    scscfRecord := none
    pcscfSubscribed := false
    unregisteredServices := s.unregisteredServices
    userInformed := if r = .ueRequest then none else some r.text
    platformsInformed := (s.scscfRecord.elim [] (platformsToInform · criteria))
    ongoingSessions := s.ongoingSessions }

theorem dereg_clears (c : String → Bool) (r : DeregReason) (s : RegState) :
    (deregister c r s).registered = false ∧ (deregister c r s).scscfRecord = none :=
  ⟨rfl, rfl⟩

/-- The P-CSCF cancels an active subscription on every de-registration. -/
@[req "REQ-23228-5.3.1-015" "REQ-23228-5.3.2.1-001" "REQ-23228-5.3.2.2.1-004"
  "REQ-23228-5.3.2.2.2-004"]
theorem subscription_cancelled_on_dereg (c : String → Bool) (r : DeregReason) (s : RegState) :
    (deregister c r s).pcscfSubscribed = false := rfl

/-- A user deregistered by the network who does not re-register automatically is informed of it
and of the reason, if available. -/
@[req "REQ-23228-5.3.2.2.1-005" "REQ-23228-5.3.2.2.2-002" "REQ-23228-5.3.2.2.2-003"
  "REQ-23228-5.3.2.2.2-006"]
theorem user_informed_with_reason (c : String → Bool) (s : RegState) (t : String) :
    (deregister c (.servicePlatform (some t)) s).userInformed = some (some t) := rfl

/-- The P-CSCF performs the de-registration in any case, for example when the timer of its request
expires without an answer. -/
@[req "REQ-23228-5.3.2.2.2-005"]
def pcscfDeregister (answered timerExpired : Bool) : Bool := answered || timerExpired

theorem deregisters_after_timer (a : Bool) : pcscfDeregister a true = true := by
  cases a <;> rfl

/-- A service platform may determine that a registration must be cleared, and so may a home
administrative function, or another trusted party; the initiator has to be trusted. -/
@[req "REQ-23228-5.3.2.2.0-001" "REQ-23228-5.3.2.2.0-002" "REQ-23228-5.3.2.2.0-003"
  "REQ-23228-5.3.2.2.2-001"]
def mayInitiate (trusted : List String) (party : String) : Bool := trusted.contains party

/-- On a network initiated de-registration the ongoing sessions may be released with network
initiated session release. -/
@[req "REQ-23228-5.3.2.2.0-004"]
def releaseSessions (operatorReleases : Bool) (s : RegState) : RegState :=
  if operatorReleases then { s with ongoingSessions := [] } else s

/-- The HSS starts an administrative de-registration with Cx-Deregister, which may carry a
reason. -/
@[req "REQ-23228-5.3.2.2.1-001"]
structure CxDeregister where
  publicIds : List PublicId
  reason : Option String := none
  deriving DecidableEq, Repr

/-! ## 5.3.1: the UE initiated flow -/

/-- The UE leaves IMS with an application level de-registration, the P-CSCF finds the home entry
point from the home domain name and sends the flow with the identities and network identifier. -/
@[req "REQ-23228-5.3.1-001" "REQ-23228-5.3.1-002" "REQ-23228-5.3.1-003"
  "REQ-23228-5.3.1-004"]
def deregisterFlow := pcscfRegisterFlow

/-- The I-CSCF asks the HSS, which finds the identity registered, and forwards the de-register
flow to the S-CSCF found by name resolution. -/
@[req "REQ-23228-5.3.1-005" "REQ-23228-5.3.1-006" "REQ-23228-5.3.1-007"]
def deregisterTarget (h : HssRecord) (resolve : String → Option String) : Option String :=
  reregisterTarget h resolve

theorem unassigned_identity_has_no_target (h : HssRecord) (r : String → Option String)
    (hs : h.scscf = none) : deregisterTarget h r = none := by
  simp [deregisterTarget, reregisterTarget, hs]

/-- The 200 OK goes back S-CSCF, I-CSCF, P-CSCF, UE, and the S-CSCF then releases the
registration. -/
@[req "REQ-23228-5.3.1-011" "REQ-23228-5.3.1-012" "REQ-23228-5.3.1-013"
  "REQ-23228-5.3.1-014"]
def deregisterReplyPath : List String := ["S-CSCF", "I-CSCF", "P-CSCF", "UE"]

theorem reply_ends_at_ue : deregisterReplyPath.getLast? = some "UE" := rfl

/-! ## 5.3.2.0: the network initiated mechanism -/

/-- The network initiated de-registration works at SIP level, so it is independent of the access,
and can remove all registrations or those of one or some terminals of the user. -/
@[req "REQ-23228-5.3.2.0-001" "REQ-23228-5.3.2.0-003"]
def removeContacts (which : String → Bool) (contacts : List Contact) : List Contact :=
  contacts.filter fun c => !which c.address

theorem remove_all (cs : List Contact) : removeContacts (fun _ => true) cs = [] := by
  simp [removeContacts]

/-- The operator restricts access on contract expiry, removal of the subscription or fraud, and
when new service conditions are imposed on roamers. -/
@[req "REQ-23228-5.3.2.0-002" "REQ-23228-5.3.2.0-004"]
inductive RestrictionCause where
  | contractExpired | subscriptionRemoved | fraud | roamingAgreementChanged
  deriving DecidableEq, Repr

/-- When the capabilities the new profile needs are not on the assigned S-CSCF, the HSS changes
the S-CSCF by network initiated de-registration. -/
@[req "REQ-23228-5.3.2.0-005"]
def needsNewScscf (current : ScscfProfile) (required : List String) : Bool :=
  !required.all current.capabilities.contains

theorem new_scscf_when_capability_missing (s : ScscfProfile) (c : String)
    (h : c ∉ s.capabilities) : needsNewScscf s [c] = true := by
  simp [needsNewScscf, h]

end FiveGLean.TS23228
