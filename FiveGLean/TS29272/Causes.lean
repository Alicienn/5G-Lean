/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.Protocol
import FiveGLean.TS29272.LocationHss

/-!
# TS 29.272 annexes A to F: NAS causes, overload, priority and load

Annex A and B map Diameter results and locally detected conditions to the NAS causes sent to
the UE (the list gives the values the operator may choose from). Annexes C to F describe
overload control, message priority and load control, which rest on IETF RFC 7683, RFC 7944 and
RFC 8583.
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-! ## Annex A: MME, S6a -/

/-- Table A.1: the EMM causes the MME may send when the HSS rejects a request with the given
result. A result that is not listed and is a permanent base protocol error maps to #17. -/
@[req "REQ-29272-A-001" "REQ-29272-A-002"]
def mmeCauses (c : ResultCode) (d : Option ErrorDiagnostic) : List Nat :=
  match c with
  | .userUnknown => [8]
  | .unknownEpsSubscription => if d = some .noGprsDataSubscribed then [7] else [15]
  | .ratNotAllowed => [15, 13, 12]
  | .roamingNotAllowed =>
    match d with
    | some .odbHplmnApn | some .odbVplmnApn => [14]
    | some .odbAllApn => [15]
    | _ => [11]
  | .authorizationRejected | .unableToDeliver | .realmNotServed => [15, 17, 42]
  | .unableToComply | .invalidAvpValue | .avpUnsupported | .missingAvp | .resourcesExceeded
  | .avpOccursTooMany | .authenticationDataUnavailable => [17, 42]
  | _ => [17]

/-- The MME always has at least one cause to send. -/
theorem mmeCauses_ne_nil (c : ResultCode) (d : Option ErrorDiagnostic) : mmeCauses c d ≠ [] := by
  unfold mmeCauses; cases c <;> (try (cases d with | none => simp | some d => cases d <;> simp)) <;> simp

/-- USER_UNKNOWN and AVP_UNSUPPORTED share the number 5001, and ROAMING_NOT_ALLOWED and
INVALID_AVP_VALUE share 5004: the mapping has to distinguish Experimental-Result from
Result-Code. -/
theorem vendor_codes_collide :
    ResultCode.userUnknown.value = ResultCode.avpUnsupported.value ∧
    ResultCode.roamingNotAllowed.value = ResultCode.invalidAvpValue.value ∧
    ResultCode.userUnknown.avps ≠ ResultCode.avpUnsupported.avps ∧
    mmeCauses .userUnknown none ≠ mmeCauses .avpUnsupported none := by decide

/-- Conditions detected by the MME or SGSN itself (tables A.2 and B.2). -/
inductive DetectedCondition where
  | imsiUnknownAtVlr | roamingRestrictedUnsupportedFeature | csDomainUnavailable
  | operatorDeterminedBarring | regionallyRestricted | csgNotAllowed | smsOnlyViaPs
  | hssUnreachable | roamingForbiddenByConfiguration | hssOverload | disasterConditionTerminated
  deriving DecidableEq, Repr

/-- Table A.2: the EMM causes the MME may send. Conditions that only exist at the SGSN give the
empty list. -/
@[req "REQ-29272-A-003"]
def mmeConditionCauses : DetectedCondition → List Nat
  | .imsiUnknownAtVlr => [2]
  | .roamingRestrictedUnsupportedFeature => [14]
  | .csDomainUnavailable => [18]
  | .operatorDeterminedBarring => [15]
  | .regionallyRestricted => [12]
  | .csgNotAllowed => [25]
  | .smsOnlyViaPs => []
  | .hssUnreachable => [15, 14, 111]
  | .roamingForbiddenByConfiguration => [11]
  | .hssOverload => [22, 42]
  | .disasterConditionTerminated => [13]

/-! ## Annex B: SGSN, S6d -/

/-- Table B.1: the GMM causes the SGSN may send. Authentication data unavailable only maps to a
cause when no retry takes place. -/
@[req "REQ-29272-B-001" "REQ-29272-B-002"]
def sgsnCauses (c : ResultCode) (d : Option ErrorDiagnostic) : List Nat :=
  match c with
  | .userUnknown => [8]
  | .unknownEpsSubscription => [7]
  | .ratNotAllowed => [15, 13, 12]
  | .roamingNotAllowed =>
    match d with
    | some .odbHplmnApn | some .odbVplmnApn => [14]
    | some .odbAllApn => [15]
    | _ => [11]
  | .authorizationRejected | .unableToDeliver => [15]
  | _ => [17]

theorem sgsnCauses_ne_nil (c : ResultCode) (d : Option ErrorDiagnostic) : sgsnCauses c d ≠ [] := by
  unfold sgsnCauses; cases c <;> (try (cases d with | none => simp | some d => cases d <;> simp)) <;> simp

/-- Without an Error Diagnostic, an unknown EPS subscription is #15 at the MME and #7 at the
SGSN. -/
theorem unknownEps_differs :
    mmeCauses .unknownEpsSubscription none = [15] ∧
    sgsnCauses .unknownEpsSubscription none = [7] := by decide

/-- Table B.2: the GMM causes the SGSN may send. -/
@[req "REQ-29272-B-003"]
def sgsnConditionCauses : DetectedCondition → List Nat
  | .imsiUnknownAtVlr => [2]
  | .roamingRestrictedUnsupportedFeature => [14]
  | .csDomainUnavailable => []
  | .operatorDeterminedBarring => [15]
  | .regionallyRestricted => [12]
  | .csgNotAllowed => [25]
  | .smsOnlyViaPs => [28]
  | .hssUnreachable => [15, 14]
  | .roamingForbiddenByConfiguration => [11]
  | .hssOverload => [22]
  | .disasterConditionTerminated => []

/-- The backoff timer the node may give the UE with #22, from operator policy and the validity
of the active overload report. -/
@[req "REQ-29272-B-004" "REQ-29272-B-005"]
def backoffTimer (operatorPolicy : Bool) (reportValidity : Option Nat) (configured : Nat) :
    Option Nat :=
  if operatorPolicy then some (reportValidity.getD configured) else none

/-! ## Annexes C and D: throttling under overload -/

/-- Classes of requests towards the HSS in the order in which annex D sheds them: deferrable
procedures first, initial attach next, priority and emergency traffic last. -/
inductive RequestClass where
  | deferrable | initialAttach | ordinary | attachedMobility | priorityOrEmergency
  deriving DecidableEq, Repr

/-- Shedding rank: a lower rank is throttled first. -/
@[req "REQ-29272-C.2.3-001" "REQ-29272-C.2.3-002" "REQ-29272-D.1-001" "REQ-29272-D.1-002"]
def RequestClass.rank : RequestClass → Nat
  | .deferrable => 0 | .initialAttach => 1 | .ordinary => 2 | .attachedMobility => 3
  | .priorityOrEmergency => 4

/-- Purge after long inactivity and UE reachability notifications are deferrable, a location
update for a handover of an attached user outranks a new attach. -/
@[req "REQ-29272-D.1-003" "REQ-29272-D.1-004" "REQ-29272-D.1-005"]
def classifyRequest (priority deferrable mobility attach : Bool) : RequestClass :=
  if priority then .priorityOrEmergency
  else if deferrable then .deferrable
  else if mobility then .attachedMobility
  else if attach then .initialAttach
  else .ordinary

theorem priority_classified (d m a : Bool) :
    classifyRequest true d m a = .priorityOrEmergency := rfl

/-- Skipping an optional authentication (for example at a tracking area update) is one way to
reduce the load. -/
@[req "REQ-29272-D.1-006"]
def skipAuthentication (optional overloaded : Bool) : Bool := optional && overloaded

/-- The order in which a batch of requests is considered for throttling. -/
def shedOrder (rs : List RequestClass) : List RequestClass :=
  rs.mergeSort fun a b => a.rank ≤ b.rank

/-- The requests dropped to reduce the traffic by `n` requests. -/
@[req "REQ-29272-C.1-001"]
def throttled (n : Nat) (rs : List RequestClass) : List RequestClass := (shedOrder rs).take n

/-- The requests still sent. -/
def passed (n : Nat) (rs : List RequestClass) : List RequestClass := (shedOrder rs).drop n

/-- Throttling loses no request and invents none. -/
theorem throttled_passed_perm (n : Nat) (rs : List RequestClass) :
    (throttled n rs ++ passed n rs).Perm rs := by
  unfold throttled passed shedOrder
  rw [List.take_append_drop]
  exact List.mergeSort_perm _ _

/-- No request is throttled while a request of a lower class is still sent. -/
theorem throttled_le_passed (n : Nat) (rs : List RequestClass) :
    ∀ a ∈ throttled n rs, ∀ b ∈ passed n rs, a.rank ≤ b.rank := by
  intro a ha b hb
  have h : (shedOrder rs).Pairwise fun x y => (decide (x.rank ≤ y.rank)) = true := by
    unfold shedOrder
    apply List.pairwise_mergeSort
    · intro x y z h1 h2
      simp only [decide_eq_true_eq] at h1 h2 ⊢; omega
    · intro x y
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  rw [← List.take_append_drop n (shedOrder rs)] at h
  have := (List.pairwise_append.mp h).2.2 a ha b hb
  simpa using this

/-- Priority and emergency traffic is exempt from throttling up to the point where the
reduction cannot be achieved otherwise: if one such request is dropped, every request still
sent is priority traffic too. -/
theorem priority_exempt (n : Nat) (rs : List RequestClass)
    (h : RequestClass.priorityOrEmergency ∈ throttled n rs) :
    ∀ b ∈ passed n rs, b = .priorityOrEmergency := by
  intro b hb
  have := throttled_le_passed n rs _ h b hb
  cases b <;> simp [RequestClass.rank] at this ⊢

/-- Throttling may make the node reject attach, tracking area update or service requests, with
the causes of annexes A and B. -/
@[req "REQ-29272-C.2.3-003"]
def rejectWhenThrottled (rs : List RequestClass) (n : Nat) (request : RequestClass) : List Nat :=
  if request ∈ throttled n rs then mmeConditionCauses .hssOverload else []

/-- On S6a/S6d, RFC 7683 makes the MME or SGSN reacting nodes and the HSS the reporting
node; RFC 8583 makes them receivers and the HSS a reporter of load. -/
inductive ControlRole where | reacting | reporting
  deriving DecidableEq, Repr

/-- The role of each end. -/
@[req "REQ-29272-C.2.1-001" "REQ-29272-F.2.1-001"]
def controlRole (isHss : Bool) : ControlRole := if isHss then .reporting else .reacting

/-- Indications the HSS may use to estimate its overload or load: the traffic on S6a/S6d and
other interfaces, its own resources and its external ones. -/
@[req "REQ-29272-C.2.2-001" "REQ-29272-F.2.2-002"]
structure HssCondition where
  trafficPercent : Nat
  resourcePercent : Nat
  externalPercent : Nat
  deriving Repr

/-- One possible estimate: the busiest of the indications. -/
def HssCondition.busy (c : HssCondition) : Nat :=
  max c.trafficPercent (max c.resourcePercent c.externalPercent)

/-! ## Annex E: message priority (RFC 7944) -/

/-- DRMP priority, 0 being the highest; a message without the AVP has priority 10. -/
def effectivePriority (drmp : Option (Fin 16)) : Nat := (drmp.map (·.val)).getD 10

/-- The answer is handled at the priority in its DRMP AVP, else at that of the request. -/
@[req "REQ-29272-E.2.2-004" "REQ-29272-E.2.3-004"]
def answerPriority (request answer : Option (Fin 16)) : Nat :=
  effectivePriority (answer.or request)

theorem answerPriority_default (req : Option (Fin 16)) :
    answerPriority req none = effectivePriority req := by simp [answerPriority]

/-- A request that needs priority carries the DRMP AVP and is handled at that level. -/
@[req "REQ-29272-E.2.2-002" "REQ-29272-E.2.2-003" "REQ-29272-E.2.3-002" "REQ-29272-E.2.3-003"]
def requestDrmp (policy : Option (Fin 16)) : Option (Fin 16) := policy

/-- A receiver handles a request at the received level. -/
@[req "REQ-29272-E.2.2-001" "REQ-29272-E.2.2-005" "REQ-29272-E.2.3-001" "REQ-29272-E.2.3-005"]
def handlingPriority (received : Option (Fin 16)) : Nat := effectivePriority received

/-- A responder may change the level; it sends DRMP in the answer when the level differs from
the one received. -/
@[req "REQ-29272-E.2.2-006" "REQ-29272-E.2.2-007" "REQ-29272-E.2.3-006" "REQ-29272-E.2.3-007"]
def responseDrmp (received required : Fin 16) : Option (Fin 16) :=
  if required = received then none else some required

/-- Whatever the responder decides, the requester handles the answer at the required level. -/
theorem responseDrmp_priority (received required : Fin 16) :
    answerPriority (some received) (responseDrmp received required) = required.val := by
  unfold responseDrmp answerPriority effectivePriority
  split
  · next h => simp [h]
  · simp

/-- DSCP marking follows the priority when the node uses DRMP for marking, the transport uses
DSCP and per message marking is possible. -/
@[req "REQ-29272-E.2.2-008" "REQ-29272-E.2.2-009" "REQ-29272-E.2.2-010" "REQ-29272-E.2.2-011"]
def priorityMarking (useForDscp transportDscp perMessage : Bool) (priority : Nat)
    (marking : Nat → Nat) : Option Nat :=
  if useForDscp && transportDscp && perMessage then some (marking priority) else none

/-- The MME or SGSN marks in the same way, and relative priority may also steer routing,
resource allocation and overload abatement. -/
@[req "REQ-29272-E.2.3-008" "REQ-29272-E.1-001"]
def moreUrgent (a b : Option (Fin 16)) : Bool := effectivePriority a < effectivePriority b

/-- Requests for high priority traffic (MPS by establishment cause or subscription, emergency)
carry a high priority DRMP, whose value the operator chooses. -/
@[req "REQ-29272-E.2.3-009"]
def highPriorityDrmp (mps emergency : Bool) (operatorLevel : Fin 16) : Option (Fin 16) :=
  if mps || emergency then some operatorLevel else none

/-! ## Annex F: load control (RFC 8583) -/

/-- A candidate next hop with the Load-Value of its PEER report: 0 to 65535, a higher value
meaning less loaded. -/
structure NextHop where
  host : String
  load : Fin 65536
  deriving Repr

/-- The HSS may add a Load AVP of type HOST to its answers. -/
@[req "REQ-29272-F.2.2-001"]
def hostLoadReport (enabled : Bool) (value : Fin 65536) : Option (String × Fin 65536) :=
  if enabled then some ("HOST", value) else none

/-- Choose the least loaded candidate, the one with the highest Load-Value. RFC 8583 leaves the
algorithm open (it asks for behaviour like the SRV weights), so this is one choice. -/
@[req "REQ-29272-F.2.3-001"]
def selectNextHop (hops : List NextHop) : Option NextHop :=
  hops.foldl (fun best h =>
    match best with
    | none => some h
    | some b => if b.load < h.load then some h else some b) none

theorem selectNextHop_go (hops : List NextHop) (b : NextHop) :
    ∃ r, hops.foldl (fun best h =>
      match best with
      | none => some h
      | some b => if b.load < h.load then some h else some b) (some b) = some r ∧
      (r = b ∨ r ∈ hops) ∧ b.load.val ≤ r.load.val ∧ ∀ h ∈ hops, h.load.val ≤ r.load.val := by
  induction hops generalizing b with
  | nil => exact ⟨b, rfl, Or.inl rfl, Nat.le_refl _, by simp⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases hx : b.load < x.load
    · rw [ite_eq_left hx]
      obtain ⟨r, hr, hm, hle, hall⟩ := ih x
      have hb : b.load.val < x.load.val := hx
      refine ⟨r, hr, ?_, by omega, ?_⟩
      · rcases hm with rfl | hm
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ hm)
      · intro h hh
        rcases List.mem_cons.mp hh with rfl | hh
        · exact hle
        · exact hall h hh
    · rw [ite_eq_right hx]
      obtain ⟨r, hr, hm, hle, hall⟩ := ih b
      have hb : x.load.val ≤ b.load.val := Nat.le_of_not_lt hx
      refine ⟨r, hr, ?_, hle, ?_⟩
      · rcases hm with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hm)
      · intro h hh
        rcases List.mem_cons.mp hh with rfl | hh
        · omega
        · exact hall h hh

/-- The chosen next hop is a candidate and no candidate is less loaded. -/
theorem selectNextHop_spec (hops : List NextHop) (r : NextHop) (h : selectNextHop hops = some r) :
    r ∈ hops ∧ ∀ c ∈ hops, c.load.val ≤ r.load.val := by
  cases hops with
  | nil => simp [selectNextHop] at h
  | cons x xs =>
    obtain ⟨r', hr, hm, hle, hall⟩ := selectNextHop_go xs x
    have : r' = r := by
      unfold selectNextHop at h
      simp only [List.foldl_cons] at h
      rw [hr] at h
      exact Option.some.inj h
    subst this
    refine ⟨?_, ?_⟩
    · rcases hm with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hm
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hle
      · exact hall c hc

end FiveGLean.TS29272
