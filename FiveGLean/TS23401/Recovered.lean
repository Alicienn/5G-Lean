/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Addressing
import FiveGLean.TS23401.IdleRelease
import FiveGLean.TS23401.Mtc
import FiveGLean.TS23401.Satellite

/-!
# TS 23.401: list items of system behaviour

The items that clauses 4.3.17.4, 4.14.5, 5.3.1.1, 5.3.6A, 5.4.5, 5.5.1.2.1 and
5.19.2 spell out one by one: low access priority exceptions, the return of
disaster roamers, address allocation mechanisms, the pause of charging, and the
usage type of a dedicated core network.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Low access priority exceptions (clause 4.3.17.4) -/

/-- Whether the low priority indication is sent, taking into account the other
situations of TS 24.301 in which it is not. -/
def lapIndicatedUnlessNas (c : LapConfig) (emergency override otherSituation : Bool) : Bool :=
  !otherSituation && lapIndicated c emergency override

/-- In one of the other situations of TS 24.301 it is not indicated. -/
@[req "REQ-23401-4.3.17.4-017"]
theorem no_low_priority_in_nas_situation (c : LapConfig) (e o : Bool) :
    lapIndicatedUnlessNas c e o true = false := rfl

/-! ## End of a disaster condition (clause 4.14.5) -/

/-- How a PLMN providing disaster roaming may trigger the return of the inbound
roamers. -/
inductive ReturnTrigger where
  /-- When the UE attempts to go to EMM-CONNECTED mode. -/
  | onConnectedAttempt
  | detach
  | rejectAttachOrTau
  | rejectServiceRequest
  deriving DecidableEq, Repr

/-- The triggers the PLMN may use. -/
@[req "REQ-23401-4.14.5-003" "REQ-23401-4.14.5-004" "REQ-23401-4.14.5-005"
  "REQ-23401-4.14.5-006"]
def returnTriggers : List ReturnTrigger :=
  [.onConnectedAttempt, .detach, .rejectAttachOrTau, .rejectServiceRequest]

theorem mem_returnTriggers (t : ReturnTrigger) : t ∈ returnTriggers := by
  cases t <;> simp [returnTriggers]

/-- The roamers sent back in one interval, at most `capacity` of them, so that the
PLMN that had the disaster condition is not overloaded. -/
@[req "REQ-23401-4.14.5-007"]
def returnSlot {α : Type} (capacity slot : Nat) (ues : List α) : List α :=
  (ues.drop (slot * capacity)).take capacity

theorem returnSlot_bounded {α : Type} (capacity slot : Nat) (ues : List α) :
    (returnSlot capacity slot ues).length ≤ capacity := by
  simp [returnSlot]
  omega

/-! ## Address allocation mechanisms (clause 5.3.1.1) -/

/-- Items a and b: the mechanisms that network and UE shall support. -/
@[req "REQ-23401-5.3.1.1-040" "REQ-23401-5.3.1.1-041"]
theorem mandatory_mechanisms :
    "ipv4AtDefaultBearer" ∈ mechanisms.mandatory ∧
      "ipv6SlaacAfterDefaultBearer" ∈ mechanisms.mandatory := by
  simp [mechanisms]

/-- The optional mechanisms: DHCPv4, stateless DHCPv6 and DHCPv6 prefix
allocation. -/
@[req "REQ-23401-5.3.1.1-042" "REQ-23401-5.3.1.1-043" "REQ-23401-5.3.1.1-044"]
theorem optional_mechanisms :
    mechanisms.optional = ["DHCPv4", "DHCPv6Stateless", "DHCPv6PrefixDelegation"] := rfl

/-- The network may also allocate a static address from the subscription data of
the HSS. -/
@[req "REQ-23401-5.3.1.1-045"]
theorem static_from_hss (a user apn : Nat) (server : Nat → Nat → Option Nat) :
    staticAddress (some a) server user apn = some a := rfl

/-! ## Pause of charging (clause 5.3.6A) -/

/-- What may make the Serving GW start a pause: downlink data dropped above the
operator's threshold, or a recent abnormal radio release or notification reject
that the UE did not follow by returning to ECM-CONNECTED. -/
@[req "REQ-23401-5.3.6A-012" "REQ-23401-5.3.6A-013"]
def pauseCriterion (dropped threshold : Nat) (abnormalRelease ddnReject reconnected : Bool) :
    Bool :=
  decide (threshold ≤ dropped) || ((abnormalRelease || ddnReject) && !reconnected)

theorem pauseCriterion_reconnected (d t : Nat) (a r : Bool) (h : ¬ t ≤ d) :
    pauseCriterion d t a r true = false := by
  simp [pauseCriterion, h]

/-- The Modify Bearer messages of a pause. -/
inductive PauseMessage where
  | modifyBearerRequest (indication : PauseIndication)
  | modifyBearerResponse
  deriving DecidableEq, Repr

/-- The Serving GW sends the request with "PDN Charging Pause Start". -/
@[req "REQ-23401-5.3.6A-014"]
def pauseRequest : PauseMessage := .modifyBearerRequest .start

/-- The PDN GW confirms with a Modify Bearer Response and pauses. -/
@[req "REQ-23401-5.3.6A-015"]
def pgwConfirmPause (paused : Bool) : PauseMessage × Bool :=
  (.modifyBearerResponse, pgwOnModify paused .start)

theorem pgwConfirmPause_pauses (p : Bool) : (pgwConfirmPause p).2 = true := rfl

/-! ## UEs that only support Control Plane CIoT (clause 5.4.5) -/

/-- Such a UE need not support the UE requested bearer resource modification. -/
@[req "REQ-23401-5.4.5-019"]
def mustSupportBearerResourceModification (controlPlaneCiotOnly : Bool) : Bool :=
  !controlPlaneCiotOnly

/-! ## Radio capabilities during handover (clause 5.5.1.2.1) -/

/-- With RACS at both eNodeBs the source to target container need not carry the
UE radio capabilities. -/
@[req "REQ-23401-5.5.1.2.1-026"]
def containerNeedsRadioCapabilities (sourceRacs targetRacs : Bool) : Bool :=
  !(sourceRacs && targetRacs)

theorem racs_both_omits : containerNeedsRadioCapabilities true true = false := rfl

/-! ## The usage type of a dedicated core network (clause 5.19.2) -/

/-- The new MME asks the HSS for the UE usage type only when the old node did not
provide it and it cannot decide from its own configuration. -/
@[req "REQ-23401-5.19.2-017"]
def needsUsageTypeQuery (fromOldNode : Option Nat) (decidesLocally : Bool) : Bool :=
  fromOldNode.isNone && !decidesLocally

theorem usageType_from_old_node (t : Nat) (d : Bool) :
    needsUsageTypeQuery (some t) d = false := rfl

end FiveGLean.TS23401
