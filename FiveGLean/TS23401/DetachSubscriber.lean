/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.IdleRelease

/-!
# TS 23.401 clauses 5.3.8 to 5.3.14: detach, subscription updates, security, reachability

UE, MME, SGSN and HSS initiated detach, Insert Subscription and CSG data, purge of the
MM context, security functions, UE activity notification and radio capability match.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## UE initiated detach (clause 5.3.8.2) -/

/-- Which core node runs the detach. -/
inductive CoreNode where
  | mme | sgsn
  deriving DecidableEq, Repr

/-- A detach that is not switch off via a CSG cell without valid subscription triggers a
network initiated detach by the MME or SGSN. -/
@[req "REQ-23401-5.3.8.2.1-001" "REQ-23401-5.3.8.2.2-002"]
def csgDetachTrigger (node : CoreNode) (switchOff subscribed : Bool) : Option CoreNode :=
  if !switchOff && !subscribed then some node else none

/-- Detach Request location with PSCell ID under dual connectivity. -/
@[req "REQ-23401-5.3.8.2.1-002"]
def detachRequestLocation := uplinkNasLocation

/-- With Secondary RAT reporting, the MME waits for the S1 release step before going on. -/
@[req "REQ-23401-5.3.8.2.1-003" "REQ-23401-5.3.8.3-009"]
def detachStepOrder (secondaryRatReporting : Bool) : List Nat :=
  if secondaryRatReporting then [1, 11, 12, 2] else [1, 2, 11, 12]

/-- Under ISR the S-GW keeps the control plane TEID until the other node's Delete Session
Request; otherwise the next step follows the first Delete Session. -/
@[req "REQ-23401-5.3.8.2.1-004" "REQ-23401-5.3.8.2.2-003" "REQ-23401-5.3.8.2.1-005"
  "REQ-23401-5.3.8.2.2-004"]
def sgwReleaseTeid (isr secondDeleteReceived : Bool) : Bool := !isr || secondDeleteReceived

/-- A message releasing all bearers of a PDN connection. -/
@[req "REQ-23401-5.3.8.2.1-006" "REQ-23401-5.3.8.2.2-005" "REQ-23401-5.3.8.3-015"
  "REQ-23401-5.3.8.3A-006"]
def detachDeleteSession (pdnBearers : List Nat) : DeleteBearerRequest :=
  mkDeleteBearer pdnBearers pdnBearers

theorem detach_releases_all (l : List Nat) : (detachDeleteSession l).allBearersOfPdn = true := by
  simp [detachDeleteSession, mkDeleteBearer]

@[req "REQ-23401-5.3.8.4-012"]
def hssDetachDeleteSession := detachDeleteSession

/-- Missing or invalid P-TMSI signature: authenticate. -/
@[req "REQ-23401-5.3.8.2.2-001"]
def sgsnNeedsAuthentication (signature : Option Nat) (expected : Nat) : Bool :=
  signature != some expected

/-! ## MME and SGSN initiated detach (clauses 5.3.8.3 and 5.3.8.3A) -/

/-- Kind of network initiated detach. -/
inductive DetachType where
  | reattachRequired | reattachNotRequired
  deriving DecidableEq, Repr

/-- Implicit detach after long silence; explicit Detach Request when connected. -/
inductive DetachKind where
  | implicit | explicit (type : DetachType)
  deriving DecidableEq, Repr

/-- Choice between implicit and explicit detach. -/
@[req "REQ-23401-5.3.8.3-003" "REQ-23401-5.3.8.3A-001" "REQ-23401-5.3.8.3-004"
  "REQ-23401-5.3.8.3A-002"]
def networkDetach (silentTooLong connected : Bool) (t : DetachType) : Option DetachKind :=
  if silentTooLong then some .implicit else if connected then some (.explicit t) else none

/-- SIPTO GW relocation: detach with reattach required, the UE re-establishes its
connections to the same APNs. -/
@[req "REQ-23401-5.3.8.3-001" "REQ-23401-5.3.8.3-002"]
def siptoDetach (allSiptoAllowed : Bool) (apns : List Nat) : Option (DetachType × List Nat) :=
  if allSiptoAllowed then some (.reattachRequired, apns) else none

/-- With re-attach the UE attaches again at the end of the detach. -/
@[req "REQ-23401-5.3.8.3-005" "REQ-23401-5.3.8.3A-003"]
def ueAfterDetach (t : DetachType) : Bool := t == .reattachRequired

/-- Detach Request of the network. -/
structure NetworkDetachRequest where
  type : DetachType
  cause : Option String := none
  monitoringList : Option (List Nat) := none
  returnWaitRange : Option Nat := none
  deriving DecidableEq, Repr

/-- A CSG refusal is signalled with a cause by MME or SGSN, with further suitable causes in
other cases and optionally a S&F Monitoring List. -/
@[req "REQ-23401-5.3.8.3-006" "REQ-23401-5.3.8.3A-004" "REQ-23401-5.3.8.3-007"
  "REQ-23401-5.3.8.3-008"]
def mkNetworkDetach (csgRefused : Bool) (other : Option String) (t : DetachType)
    (monitoring : Option (List Nat)) : NetworkDetachRequest :=
  { type := t, monitoringList := monitoring
    cause := if csgRefused then some "CSG not allowed" else other }

/-- The UE removes the refused CSG. -/
@[req "REQ-23401-5.3.8.3-017" "REQ-23401-5.3.8.3A-007"]
def ueOnCsgDetach (csgRefused : Bool) (allowed : List (Nat × Nat)) (csg plmn : Nat) :
    List (Nat × Nat) := if csgRefused then ueRemoveCsg allowed csg plmn else allowed

/-- Disaster roaming ends: cause and Disaster Return wait range, with returns spread so that
the returning PLMN is not overloaded. -/
@[req "REQ-23401-5.3.8.3-010" "REQ-23401-5.3.8.4-007"]
def disasterDetach (conditionOver emergencyPdn : Bool) (wait : Nat) :
    Option NetworkDetachRequest :=
  if conditionOver && !emergencyPdn then
    some { type := .reattachNotRequired, cause := some "disaster ended"
           returnWaitRange := some wait }
  else none

/-- Spread the returns over the wait range. -/
@[req "REQ-23401-5.3.8.3-011" "REQ-23401-5.3.8.4-008"]
def disasterReturnDelay (range ue : Nat) : Nat := if range = 0 then 0 else ue % range

theorem disasterReturnDelay_lt (r u : Nat) (h : 0 < r) : disasterReturnDelay r u < r := by
  unfold disasterReturnDelay; split
  · omega
  · exact Nat.mod_lt _ h

/-- With emergency bearers, the MME or SGSN does not detach but releases the other
connections. -/
structure DetachDecision where
  detach : Bool
  disconnect : List Nat
  deriving DecidableEq, Repr

/-- Decide between detach and partial disconnection. `pdns` flags emergency ones. -/
@[req "REQ-23401-5.3.8.3-012" "REQ-23401-5.3.8.3-013" "REQ-23401-5.3.8.4-009"
  "REQ-23401-5.3.8.4-010"]
def detachDecision (pdns : List (Nat × Bool)) : DetachDecision :=
  if pdns.any (·.2) then ⟨false, (pdns.filter (!·.2)).map (·.1)⟩ else ⟨true, pdns.map (·.1)⟩

@[req "REQ-23401-5.3.8.4-001" "REQ-23401-5.3.8.4-002"]
theorem emergency_never_detached (pdns : List (Nat × Bool)) (h : pdns.any (·.2) = true) :
    (detachDecision pdns).detach = false := by
  simp [detachDecision, h]

/-- A local detach cause makes the peer node deactivate ISR and skip steps 5 to 9. -/
@[req "REQ-23401-5.3.8.3-014" "REQ-23401-5.3.8.3A-005"]
def onPeerLocalDetach (localDetach isr : Bool) : Bool × Bool :=
  (isr && !localDetach, localDetach)

/-- The PSCell ID goes with the uplink Detach Accept under dual connectivity. -/
@[req "REQ-23401-5.3.8.3-016" "REQ-23401-5.3.8.4-013"]
def detachAcceptLocation := uplinkNasLocation

/-! ## HSS initiated detach (clause 5.3.8.4) -/

/-- An RLOS UE is not detached on the HSS request. -/
@[req "REQ-23401-5.3.8.4-003"]
def hssDetachAllowed (rlos : Bool) : Bool := !rlos

/-- Nodes registered in the HSS for the UE. -/
def registeredNodes (mme sgsn : Bool) : List CoreNode :=
  (if mme then [.mme] else []) ++ (if sgsn then [.sgsn] else [])

/-- Messages of the HSS. -/
inductive HssMessage where
  | insertSubscriptionData (to_ : CoreNode)
  | cancelLocation (to_ : CoreNode) (withdrawn reattach : Bool)
  deriving DecidableEq, Repr

/-- Subscription changes use Insert Subscription Data to each registered node. -/
@[req "REQ-23401-5.3.8.4-004" "REQ-23401-5.3.9.1-001" "REQ-23401-5.3.9.1-002"]
def onSubscriptionChange (mme sgsn affectsMme : Bool) : List HssMessage :=
  if affectsMme then (registeredNodes mme sgsn).map .insertSubscriptionData else []

/-- Immediate deletion uses Cancel Location (Subscription Withdrawn) to each registered
node. -/
@[req "REQ-23401-5.3.8.4-005"]
def onWithdrawal (mme sgsn reattach : Bool) : List HssMessage :=
  (registeredNodes mme sgsn).map fun n => .cancelLocation n true reattach

theorem withdrawal_reaches_mme (s r : Bool) :
    HssMessage.cancelLocation .mme true r ∈ onWithdrawal true s r := by
  cases s <;> simp [onWithdrawal, registeredNodes]

/-- A re-attach flag in Cancel Location sets the Detach Type accordingly. -/
@[req "REQ-23401-5.3.8.4-006"]
def detachTypeOfCancel (reattach : Bool) : DetachType :=
  if reattach then .reattachRequired else .reattachNotRequired

/-- With Secondary RAT reporting the MME orders the steps 8a, 10a before 3a. -/
@[req "REQ-23401-5.3.8.4-011"]
def hssDetachOrder (reporting : Bool) : List String :=
  if reporting then ["8a", "10a", "3a"] else ["3a", "8a", "10a"]

/-! ## Insert Subscription Data (clause 5.3.9) -/

/-- UE state at the MME when subscription data change. -/
structure SubscriberContext where
  connected : Bool
  csgCell : Option Nat := none
  timeReferencePending : Option Bool := none
  suspended : Bool := false
  deriving DecidableEq, Repr

/-- The Ack carries the update result. -/
@[req "REQ-23401-5.3.9.2-001"]
def insertDataAck (updated : Bool) : String × Bool := ("InsertSubscriptionDataAck", updated)

/-- At a CSG or hybrid cell the MME checks the received CSG data. -/
@[req "REQ-23401-5.3.9.2-002"]
def checkCsgUpdate (c : SubscriberContext) (s : Subscription) (now : Nat) : Option Bool :=
  if c.connected then c.csgCell.map (csgValid s now) else none

/-- How a changed Service Gap Time reaches the UE. -/
inductive GapDelivery where
  | nextTauAccept | detachReattach | loadBalancingRelease
  deriving DecidableEq, Repr

/-- In the next TAU Accept, else (after longer than PSM or eDRX) by detach with reattach or
release for load balancing TAU. -/
@[req "REQ-23401-5.3.9.2-003"]
def deliverServiceGap (tauReceived : Bool) (waited psmEdrx : Nat) (preferDetach : Bool) :
    Option GapDelivery :=
  if tauReceived then some .nextTauAccept
  else if psmEdrx < waited then
    some (if preferDetach then .detachReattach else .loadBalancingRelease)
  else none

/-- A changed time reference indication goes to the eNodeB now if connected, after resume
if suspended. -/
@[req "REQ-23401-5.3.9.2-004" "REQ-23401-5.3.9.2-005"]
def forwardTimeReference (supported : Bool) (c : SubscriberContext) (resumed value : Bool) :
    Option Bool :=
  if supported && c.connected && !c.suspended then some value
  else if supported && c.suspended && resumed then some value
  else none

/-- After detach the MME may delete the MM context at once or keep it for a later attach. -/
@[req "REQ-23401-5.3.9.3-001" "REQ-23401-5.3.9.3-002"]
def contextAfterDetach {C : Type} (keep : Bool) (ctx : C) : Option C :=
  if keep then some ctx else none

/-! ## CSG data, security, reachability and radio capability match -/

/-- CSS data changes use Insert CSG Subscriber Data. -/
@[req "REQ-23401-5.3.13.1-001" "REQ-23401-5.3.13.1-002"]
def onCssChange (affectsMme : Bool) : Option String :=
  if affectsMme then some "InsertCsgSubscriberData" else none

/-- Result in the Ack; CSG data checked at CSG or hybrid cells. -/
@[req "REQ-23401-5.3.13.2-001" "REQ-23401-5.3.13.2-002"]
def onCsgData (c : SubscriberContext) (s : Subscription) (now : Nat) : Option Bool × Bool :=
  (checkCsgUpdate c s now, true)

/-- EPS AKA is the authentication procedure over E-UTRAN. -/
@[req "REQ-23401-5.3.10.2-001"]
def eutranAka : String := "EPS-AKA"

/-- Connections requiring EPS user plane integrity protection need an SMF+PGW-C. -/
@[req "REQ-23401-5.3.10.4.0-001"]
def selectForUpip (requireUpip : Bool) (candidates : List (Nat × Bool)) : Option Nat :=
  ((candidates.filter fun c => !requireUpip || c.2).head?).map (·.1)

theorem upip_selects_smf (l : List (Nat × Bool)) (p : Nat) (h : selectForUpip true l = some p) :
    (p, true) ∈ l := by
  unfold selectForUpip at h
  obtain ⟨⟨q, c⟩, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.mem_of_head? hc
  simp only [Bool.not_true, Bool.false_or, List.mem_filter] at hm
  obtain ⟨hm, rfl⟩ := hm
  exact hm

/-- NAS Security Mode Command may request the ME identity. -/
@[req "REQ-23401-5.3.10.4.2-001"]
def smcWithIdentity (retrieveIdentity : Bool) : List String :=
  "SecurityModeCommand" :: (if retrieveIdentity then ["MeIdentityRequest"] else [])

/-- One shot URRP-MME reachability report. -/
@[req "REQ-23401-5.3.11.3-001"]
def uplinkActivity (hasContext urrpOnce : Bool) (imsi : Nat) : Option Nat × Bool :=
  if hasContext && urrpOnce then (some imsi, false) else (none, urrpOnce)

theorem urrp_cleared (i : Nat) : (uplinkActivity true true i).2 = false := rfl

/-- UE Radio Capability Match Request, with the capability information already held. -/
@[req "REQ-23401-5.3.14-001" "REQ-23401-5.3.14-002"]
def capabilityMatchRequest (needsInfo : Bool) (radioCap : Option Nat) : Option (Option Nat) :=
  if needsInfo then some radioCap else none

#guard detachDecision [(1, true), (2, false)] = ⟨false, [2]⟩
#guard sgwReleaseTeid true false = false

end FiveGLean.TS23401
