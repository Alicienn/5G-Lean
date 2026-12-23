/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Isc

/-!
# TS 23.228 clauses 4.2.5 and 4.2.6: QoS of sessions and of signalling

The ordering constraints between session set-up, QoS negotiation, resource reservation,
authorization, alerting and media, and the restrictions of a dedicated signalling bearer.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-- The events of a session establishment that involve QoS. -/
inductive QosEvent where
  | offerDelivered | qosSignalling | authorized | reserved | alert | established | media
  deriving DecidableEq, Repr

/-- The options of an application at session establishment. -/
structure QosOptions where
  /-- The application needs QoS better than best effort. -/
  needsQos : Bool := true
  /-- Resources must be allocated before the destination user is alerted. -/
  reserveBeforeAlert : Bool := false
  /-- The bearer may not be used before the session is established. -/
  gateUntilEstablished : Bool := false
  /-- Resources already allocated are reused when they fit and the policy allows it. -/
  reuseAllowed : Bool := true
  deriving DecidableEq, Repr

/-- The canonical sequence of a session establishment with QoS: the request is delivered first,
access to resources is authorized before they are reserved, and reservation completes the
QoS negotiation. -/
@[req "REQ-23228-4.2.5-003" "REQ-23228-4.2.5-005" "REQ-23228-4.2.5-009" "REQ-23228-4.2.5-012"]
def establishmentSequence (o : QosOptions) : List QosEvent :=
  let reserve := if o.needsQos then [.qosSignalling, .authorized, .reserved] else []
  if o.reserveBeforeAlert then
    [.offerDelivered] ++ reserve ++ [.alert, .established, .media]
  else
    [.offerDelivered, .alert] ++ reserve ++ [.established, .media]

/-- `a` occurs, and occurs before every occurrence of `b`. -/
def before (a b : QosEvent) (l : List QosEvent) : Bool :=
  decide (l.idxOf a < l.idxOf b) && l.contains a

theorem signalling_after_offer (o : QosOptions) (h : o.needsQos = true) :
    before .offerDelivered .qosSignalling (establishmentSequence o) = true := by
  cases o with
  | mk q r g u => cases r <;> cases g <;> cases u <;> first | (subst h; rfl) | exact absurd h (by simp_all)

theorem authorized_before_reserved (o : QosOptions) (h : o.needsQos = true) :
    before .authorized .reserved (establishmentSequence o) = true := by
  cases o with
  | mk q r g u => cases r <;> cases g <;> cases u <;> first | (subst h; rfl) | exact absurd h (by simp_all)

/-- An application that needs it gets resources allocated before the destination is alerted. -/
@[req "REQ-23228-4.2.5-006"]
def reservedBeforeAlert (l : List QosEvent) : Bool := before .reserved .alert l

theorem request_reservation_before_alert (o : QosOptions) (h : o.needsQos = true)
    (hr : o.reserveBeforeAlert = true) :
    reservedBeforeAlert (establishmentSequence o) = true := by
  cases o with
  | mk q r g u =>
    subst h hr
    cases g <;> cases u <;> rfl

/-- The bearer carries media only after establishment when the application asks for that. -/
@[req "REQ-23228-4.2.5-007"]
def mediaAllowed (o : QosOptions) (established : Bool) : Bool :=
  !o.gateUntilEstablished || established

theorem gated_until_established (o : QosOptions) (h : o.gateUntilEstablished = true) :
    mediaAllowed o false = false := by
  simp [mediaAllowed, h]

/-- A terminating application lets the destination user take part in choosing the bearers. -/
@[req "REQ-23228-4.2.5-008"]
def chooseBearers (offered : List String) (userAccepts : String → Bool) : List String :=
  offered.filter userAccepts

theorem chosen_bearers_accepted (offered : List String) (u : String → Bool) :
    ∀ b ∈ chooseBearers offered u, u b = true ∧ b ∈ offered := by
  intro b hb
  have := List.mem_filter.1 hb
  exact ⟨this.2, this.1⟩

/-- Already allocated bearer resources serve a session when they suffice and the policy control
of the IP-CAN allows it. -/
@[req "REQ-23228-4.2.5-010" "REQ-23228-4.2.5-011"]
def reuseBearer (allocated needed : Nat) (policyAllows : Bool) : Bool :=
  policyAllows && decide (needed ≤ allocated)

theorem reuse_needs_policy (a n : Nat) : reuseBearer a n false = false := rfl

/-- QoS signalling and resource allocation do not depend on the session control protocol: the
reservation is a function of the media alone. -/
@[req "REQ-23228-4.2.5-001" "REQ-23228-4.2.5-002"]
def requiredBandwidth (media : List Nat) : Nat := media.sum

/-- Resources are authorized with QoS policies by the IP policy control element before they are
granted at IP bearer service level. -/
@[req "REQ-23228-4.2.5-004"]
def grant (policyPermits : Nat → Bool) (requested : Nat) : Option Nat :=
  if policyPermits requested then some requested else none

theorem grant_authorized (p : Nat → Bool) (r g : Nat) (h : grant p r = some g) : p g = true := by
  unfold grant at h
  split at h
  · rename_i hp
    exact Option.some.inj h ▸ hp
  · exact absurd h (by simp)

/-- Delay: parallel or overlapping negotiation and reservation in different segments is allowed,
so the set-up delay is that of the slowest segment, not their sum. -/
@[req "REQ-23228-4.2.5-013" "REQ-23228-4.2.5-014"]
def setupDelay (parallel : Bool) (segments : List Nat) : Nat :=
  if parallel then segments.foldl Nat.max 0 else segments.sum

theorem foldl_max_le_add_sum (l : List Nat) :
    ∀ a, l.foldl Nat.max a ≤ a + l.sum := by
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    have hx : Nat.max a x ≤ a + x := Nat.max_le.2 ⟨Nat.le_add_right a x, Nat.le_add_left x a⟩
    calc (x :: l).foldl Nat.max a = l.foldl Nat.max (Nat.max a x) := rfl
      _ ≤ Nat.max a x + l.sum := ih _
      _ ≤ (a + x) + l.sum := Nat.add_le_add_right hx _
      _ = a + (x :: l).sum := by simp [Nat.add_assoc]

theorem parallel_not_slower (segments : List Nat) :
    setupDelay true segments ≤ setupDelay false segments := by
  have h := foldl_max_le_add_sum segments 0
  simpa [setupDelay] using h

/-- QoS of an active session changes, up or down, on a request of the IM application or on
network load or link quality. -/
@[req "REQ-23228-4.2.5-015"]
inductive QosChange where
  | applicationRequest (bandwidth : Nat)
  | networkLoad (available : Nat)
  | linkQuality (available : Nat)
  deriving DecidableEq, Repr

def applyChange (current : Nat) : QosChange → Nat
  | .applicationRequest b => b
  | .networkLoad a => Nat.min current a
  | .linkQuality a => Nat.min current a

theorem load_never_upgrades (c a : Nat) : applyChange c (.networkLoad a) ≤ c :=
  Nat.min_le_left _ _

/-- An allocation may exceed what current media need, within what the policy permits, so that
switching media cannot fail admission control. -/
@[req "REQ-23228-4.2.5-016"]
def keepAllocation (policyPermits : Nat → Bool) (needed headroom : Nat) : Nat :=
  if policyPermits (needed + headroom) then needed + headroom else needed

theorem keeps_needs (p : Nat → Bool) (n h : Nat) : n ≤ keepAllocation p n h := by
  unfold keepAllocation
  split <;> omega

/-- The protections against theft of service and denial of service of IMS are at least those of
the corresponding packet data and circuit switched services, measured as exposures. -/
@[req "REQ-23228-4.2.5-017" "REQ-23228-4.2.5-018"]
def meetsSecurityBar (imsRisk packetDataRisk circuitRisk : Nat) : Bool :=
  decide (imsRisk ≤ packetDataRisk ∧ imsRisk ≤ circuitRisk)

/-! ## 4.2.6: the signalling bearer -/

/-- The bearer modes: the UE or the IP-CAN establishes a signalling bearer, dedicated or general
purpose; a dedicated one can be given better QoS. -/
@[req "REQ-23228-4.2.6-001" "REQ-23228-4.2.6-002"]
inductive SignallingBearer where
  | dedicated (establishedByUe : Bool)
  | generalPurpose (establishedByUe : Bool)
  deriving DecidableEq, Repr

/-- Where a message of the UE is addressed. -/
inductive SignallingPeer where
  | pcscf (name : String)
  | dhcp (inImsDomain : Bool)
  | dns (inImsDomain : Bool)
  | other
  deriving DecidableEq, Repr

/-- Destinations allowed on a dedicated signalling bearer: the assigned P-CSCF or one of the set
that may be assigned, and DHCP and DNS servers of the operator's IMS domain. The restriction is
applied only when the operator sets it up that way; capabilities are standardized. -/
@[req "REQ-23228-4.2.6-003" "REQ-23228-4.2.6-005" "REQ-23228-4.2.6-006"
  "REQ-23228-4.2.6-007"]
def bearerAllows (restricted : Bool) (candidates : List String) : SignallingBearer →
    SignallingPeer → Bool
  | .generalPurpose _, _ => true
  | .dedicated _, p =>
    !restricted || match p with
      | .pcscf n => candidates.contains n
      | .dhcp ok => ok
      | .dns ok => ok
      | .other => false

theorem dedicated_blocks_other (c : List String) (u : Bool) :
    bearerAllows true c (.dedicated u) .other = false := rfl

theorem general_bearer_unrestricted (r : Bool) (c : List String) (u : Bool) (p : SignallingPeer) :
    bearerAllows r c (.generalPurpose u) p = true := rfl

/-- The IP-CAN identifies IMS signalling traffic so that rules, restrictions and rating can be
applied to it. -/
@[req "REQ-23228-4.2.6-004" "REQ-23228-4.2.6-008" "REQ-23228-4.2.6-009"]
def isImsSignalling (p : SignallingPeer) : Bool :=
  match p with
  | .pcscf _ => true
  | _ => false

def ratingGroup (imsSignalling : Bool) (imsGroup other : Nat) : Nat :=
  if imsSignalling then imsGroup else other

theorem signalling_rated_separately (n : String) (a b : Nat) :
    ratingGroup (isImsSignalling (.pcscf n)) a b = a := rfl

end FiveGLean.TS23228
