/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Mobility.Restrictions

/-!
# TS 23.501: UE reachability, paging and RAN assistance (clauses 5.4.1 to
5.4.3 and 5.4.5 to 5.4.10)

The AMF reachability timers and Paging Proceed Flag, MICO mode, unavailability
periods, paging policy differentiation, DRX parameters, CN assisted RAN
parameters, location reporting and wake up signals.
-/

namespace FiveGLean.TS23501.Mobility

open FiveGLean.Spec
open FiveGLean.TS23501.Slicing (Tai Access)

/-! ## Clause 5.4.1: UE reachability in CM-IDLE -/

/-- The AMF's reachability state of a CM-IDLE UE. -/
structure Reachability where
  /-- Paging Proceed Flag. -/
  ppf : Bool := true
  mobileReachable : Option Nat := none
  implicitDeregistration : Option Nat := none
  cmConnected : Bool := false
  registered : Bool := true
  deriving DecidableEq, Repr

/-- Events of the reachability machine. -/
inductive ReachEvent where
  /-- RAN released the context as unreachable, with the elapsed time. -/
  | releasedUnreachable (elapsed : Nat)
  | enterIdle
  | mobileReachableExpiry
  | implicitDeregistrationExpiry
  | enterConnected
  deriving DecidableEq, Repr

/-- The Mobile Reachable timer value: the normal value, reduced by the time the
RAN already waited (the deduction is left to the AMF by the specification;
this model subtracts). -/
@[req "REQ-23501-5.4.1.1-004"]
def mobileReachableValue (normal : Nat) (elapsed : Option Nat) : Nat :=
  normal - elapsed.getD 0

/-- One step. Mobile Reachable expiry does not deregister the UE: it clears the
PPF and starts the (large) Implicit De-registration timer. Entering
CM-CONNECTED stops that timer and sets the PPF. -/
@[req "REQ-23501-5.4.1.1-005" "REQ-23501-5.4.1.1-006" "REQ-23501-5.4.1.1-007"]
def Reachability.step (normal large : Nat) (r : Reachability) : ReachEvent → Reachability
  | .releasedUnreachable e =>
    { r with cmConnected := false, mobileReachable := some (mobileReachableValue normal (some e)) }
  | .enterIdle => { r with cmConnected := false, mobileReachable := some normal }
  | .mobileReachableExpiry =>
    { r with ppf := false, mobileReachable := none, implicitDeregistration := some large }
  | .implicitDeregistrationExpiry =>
    { r with registered := false, implicitDeregistration := none }
  | .enterConnected =>
    { r with cmConnected := true, ppf := true, mobileReachable := none
             implicitDeregistration := none }

theorem expiry_keeps_registration (n l) (r : Reachability) :
    (r.step n l .mobileReachableExpiry).registered = r.registered := rfl

theorem connected_sets_ppf (n l) (r : Reachability) :
    (r.step n l .enterConnected).ppf = true ∧
      (r.step n l .enterConnected).implicitDeregistration = none := ⟨rfl, rfl⟩

/-- An unreachable UE (PPF not set), including during an indicated
unavailability period, is not paged and downlink requests are rejected. -/
@[req "REQ-23501-5.4.1.1-008" "REQ-23501-5.4.1.1-009"]
def acceptsDownlink (r : Reachability) (unavailableNow : Bool) : Bool :=
  r.registered && r.ppf && !unavailableNow

/-- Sessions released when the UE is deregistered for an access. -/
@[req "REQ-23501-5.4.1.1-010"]
def releaseOnDeregistration (sessions : List (Nat × Access)) (a : Access) : List Nat :=
  (sessions.filter (·.2 == a)).map (·.1)

/-- The UE performs a periodic registration when the timer expires, or on
return to coverage when it expired out of coverage. -/
@[req "REQ-23501-5.4.1.1-002" "REQ-23501-5.4.1.1-003"]
def periodicRegistrationDue (timerExpired inCoverage : Bool) : Bool := timerExpired && inCoverage

/-- In the categories of reachability where no data is transmitted, data may be
buffered. -/
@[req "REQ-23501-5.4.1.1-001"]
def handleData (transmissible : Bool) (buffered : List Nat) (packet : Nat) :
    List Nat × Option Nat :=
  if transmissible then (buffered, some packet) else (buffered ++ [packet], none)

/-! ## Clause 5.4.1.3: MICO mode -/

/-- What the AMF decides about MICO mode. -/
structure MicoContext where
  /-- The UE indicated a preference for MICO mode in this registration. -/
  preference : Bool
  emergencyRegistration : Bool := false
  /-- The whole PLMN is served by the AMF. -/
  wholePlmnServed : Bool := false
  localPolicyAllows : Bool := true
  deriving DecidableEq, Repr

/-- MICO mode is never activated without a UE preference. -/
@[req "REQ-23501-5.4.1.3-001" "REQ-23501-5.4.1.3-003"]
def micoActivated (c : MicoContext) : Bool := c.preference && c.localPolicyAllows

theorem mico_needs_preference (c : MicoContext) (h : micoActivated c = true) :
    c.preference = true := by
  simp [micoActivated] at h
  exact h.1

/-- A UE starting emergency service indicates no MICO preference. -/
@[req "REQ-23501-5.4.1.3-011"]
def uePreference (wants emergency : Bool) : Bool := wants && !emergency

/-- An "all PLMN" registration area may be given when the AMF serves it all. -/
@[req "REQ-23501-5.4.1.3-005"]
def allPlmnArea (c : MicoContext) : Bool := c.wholePlmnServed && c.localPolicyAllows

/-- The AMF may decide the MICO parameters with mobility and communication
analytics. -/
@[req "REQ-23501-5.4.1.3-002"]
def micoActiveTime (configured : Nat) (analytics : Option Nat) : Nat := analytics.getD configured

/-- Why a UE in MICO mode leaves CM-IDLE. -/
@[req "REQ-23501-5.4.1.3-007" "REQ-23501-5.4.1.3-008" "REQ-23501-5.4.1.3-009"
  "REQ-23501-5.4.1.3-010"]
inductive MicoTrigger where
  | configurationChange
  | periodicRegistrationExpiry
  | mobileOriginatedData
  | mobileOriginatedSignalling
  deriving DecidableEq, Repr

/-- In CM-IDLE a MICO UE may stop access stratum procedures until a trigger. -/
@[req "REQ-23501-5.4.1.3-006"]
def accessStratumActive (mico cmIdle : Bool) (pending : Option MicoTrigger) : Bool :=
  !(mico && cmIdle) || pending.isSome

/-- State of MICO mode at the UE. -/
structure MicoState where
  enabled : Bool := false
  /-- After emergency use, not enabled again before the next registration. -/
  awaitRegistration : Bool := false
  /-- UE specific delay after an emergency PDU session release (for callback). -/
  callbackWaitUntil : Nat := 0
  deriving DecidableEq, Repr

/-- A successful emergency PDU session establishment disables MICO mode. -/
@[req "REQ-23501-5.4.1.3-012"]
def MicoState.onEmergencySession (s : MicoState) : MicoState :=
  { s with enabled := false, awaitRegistration := true }

/-- MICO mode returns only once the AMF accepts it at a registration. -/
@[req "REQ-23501-5.4.1.3-013"]
def MicoState.onRegistration (s : MicoState) (amfAccepts : Bool) : MicoState :=
  { s with enabled := amfAccepts, awaitRegistration := false }

/-- After releasing the emergency session the UE waits before requesting MICO
again, to allow a PSAP call back. -/
@[req "REQ-23501-5.4.1.3-014"]
def MicoState.onEmergencyRelease (s : MicoState) (now wait : Nat) : MicoState :=
  { s with callbackWaitUntil := now + wait }

def MicoState.mayRequest (s : MicoState) (now : Nat) : Bool := decide (s.callbackWaitUntil ≤ now)

/-- A CM-CONNECTED UE's MICO mode may be turned off by ordering a Mobility
Registration Update through a UE Configuration Update. -/
@[req "REQ-23501-5.4.1.3-004"]
def micoDeactivationStep (cmConnected : Bool) : Option Slicing.ChangeProcedure :=
  if cmConnected then some .ueConfigurationUpdate else none

/-! ## Clause 5.4.1.4: unavailability period -/

/-- Cause of an unavailability. -/
inductive UnavailabilityCause where
  | discontinuousCoverage
  | other
  deriving DecidableEq, Repr

/-- Feature support indications of UE and AMF. -/
structure UnavailabilitySupport where
  ue : Bool
  amf : Bool
  deriving DecidableEq, Repr

/-- For discontinuous coverage the feature is used only when both support it. -/
@[req "REQ-23501-5.4.1.4-001"]
def mayUseUnavailability (s : UnavailabilitySupport) (c : UnavailabilityCause) : Bool :=
  match c with
  | .discontinuousCoverage => s.ue && s.amf
  | .other => true

/-- What a UE expecting to be unavailable (not for discontinuous coverage) does
with its contexts. -/
@[req "REQ-23501-5.4.1.4-002" "REQ-23501-5.4.1.4-003"]
def beforeUnavailability (canStoreContexts : Bool) : Bool × Bool :=
  (canStoreContexts, !canStoreContexts)

/-- A period, with its start and duration when known. -/
structure UnavailabilityPeriod where
  start : Option Nat := none
  duration : Option Nat := none
  deriving DecidableEq, Repr

/-- The AMF may determine or update the UE provided values from what it knows. -/
@[req "REQ-23501-5.4.1.4-004" "REQ-23501-5.4.1.4-005"]
def amfUnavailability (fromUe known : UnavailabilityPeriod) : UnavailabilityPeriod :=
  { start := known.start.or fromUe.start, duration := known.duration.or fromUe.duration }

/-- How the UE uses the AMF values is up to its implementation. -/
@[req "REQ-23501-5.4.1.4-006"]
def ueReaction {α : Type} (implementation : UnavailabilityPeriod → α)
    (p : UnavailabilityPeriod) : α :=
  implementation p

/-- A Periodic Registration Update value long enough not to expire during the
unavailability period. -/
@[req "REQ-23501-5.4.1.4-007" "REQ-23501-5.4.1.4-008"]
def periodicTimerFor (normal now : Nat) (p : UnavailabilityPeriod) : Nat :=
  match p.duration with
  | some d => max normal ((p.start.getD now - now) + d + 1)
  | none => normal

theorem periodicTimerFor_outlasts (n now s d : Nat) :
    (s - now) + d < periodicTimerFor n now ⟨some s, some d⟩ := by
  simp only [periodicTimerFor, Option.getD_some]
  omega

/-- At initial registration with the support indication the AMF determines the
period and may give it; the UE may register earlier for other reasons. -/
@[req "REQ-23501-5.4.1.4-009" "REQ-23501-5.4.1.4-010"]
def onInitialRegistration (ueSupports : Bool) (determined : Option UnavailabilityPeriod) :
    Option UnavailabilityPeriod :=
  if ueSupports then determined else none

/-! ## Clauses 5.4.2 and 5.4.3: RRC_INACTIVE and paging -/

/-- Expiry of the periodic RNA update guard timer releases the AN, and the RAN
may tell the AMF how long the UE has been silent. -/
@[req "REQ-23501-5.4.2-001" "REQ-23501-5.4.2-002"]
def onRnaGuardExpiry (now lastContact : Nat) (reportElapsed : Bool) : Option Nat :=
  if reportElapsed then some (now - lastContact) else none

/-- A paging strategy may use UE mobility analytics. -/
@[req "REQ-23501-5.4.3.1-001"]
def pagingArea (registrationArea : List Tai) (predicted : Option (List Tai)) : List Tai :=
  predicted.getD registrationArea

/-- A downlink packet reported for paging policy differentiation. -/
structure DownlinkDataReport where
  dscp : Nat
  qfi : Nat
  deriving DecidableEq, Repr

/-- The application marks packets with a DSCP value selecting the paging
policy; the UPF reports it with the QoS flow. -/
@[req "REQ-23501-5.4.3.2-001" "REQ-23501-5.4.3.2-002" "REQ-23501-5.4.3.2-004"]
def upfReport (dscp qfi : Nat) : DownlinkDataReport := ⟨dscp, qfi⟩

/-- The operator may restrict differentiation to some HPLMNs, DNNs and 5QIs. -/
@[req "REQ-23501-5.4.3.2-003"]
def ppdApplies (hplmns : List Nat) (dnns : List String) (fiveQis : List Nat) (h : Nat)
    (d : String) (q : Nat) : Bool :=
  hplmns.contains h && dnns.contains d && fiveQis.contains q

/-- In RRC_INACTIVE the NG-RAN may use a paging policy selected by 5QI, ARP and
Paging Policy Indicator. -/
@[req "REQ-23501-5.4.3.2-005"]
def ranPagingPolicy {α : Type} (policy : Nat → Nat → Option Nat → α) (fiveQi arp : Nat)
    (ppi : Option Nat) : α :=
  policy fiveQi arp ppi

/-- Later Paging messages may carry a higher Paging Priority. -/
@[req "REQ-23501-5.4.3.3-001"]
def laterPagingPriority (policy : Nat → Nat) (first : Nat) : Nat := policy first

/-! ## Clause 5.4.5: UE specific DRX parameters -/

/-- The RAT families with separate DRX parameters. -/
inductive DrxRat where
  | nrWbEutra
  | nbIot
  deriving DecidableEq, Repr

/-- The accepted parameter: the UE value unless operator policy changes it. The
UE sends its preference consistently at each initial and mobility
registration, per RAT, and the AMF answers per RAT. -/
@[req "REQ-23501-5.4.5-001" "REQ-23501-5.4.5-002" "REQ-23501-5.4.5-003"]
def acceptedDrx (requested : DrxRat → Option Nat) (policy : DrxRat → Nat → Option Nat) :
    DrxRat → Option Nat :=
  fun r => (requested r).map fun v => (policy r v).getD v

/-- The DRX cycle the UE applies: the cell's broadcast one, unless it has an
accepted value for the RAT (and, for NB-IoT, the cell supports UE specific
DRX), in which case the rule of the RAT specification (`choose`) picks either
of the two. -/
@[req "REQ-23501-5.4.5-004"]
def appliedDrx (choose : Nat → Nat → Nat) (broadcast : Nat) (accepted : Option Nat) (rat : DrxRat)
    (cellSupportsUeDrx : Bool) : Nat :=
  match accepted with
  | some v => if rat == .nbIot && !cellSupportsUeDrx then broadcast else choose broadcast v
  | none => broadcast

/-! ## Clause 5.4.6: core network assistance information -/

/-- Sources from which the AMF derives CN assisted RAN parameters. -/
structure AssistanceSources where
  statistics : Option Nat := none
  expectedBehaviour : Option Nat := none
  subscription : Option Nat := none
  smfDerived : Option Nat := none
  mobilityPattern : Option Nat := none
  deriving DecidableEq, Repr

/-- An "Expected UE activity behaviour" parameter set, at UE or PDU session
level. -/
structure ExpectedActivity where
  pduSession : Option Nat
  activity : Option Nat
  trajectory : Option Nat
  deriving DecidableEq, Repr

/-- UE level set, from statistics, Expected UE Behaviour, network configuration
parameters and SMF derived values. -/
@[req "REQ-23501-5.4.6.2-001" "REQ-23501-5.4.6.2-002" "REQ-23501-5.4.6.2-005"
  "REQ-23501-5.4.6.2-006"]
def ueLevelActivity (s : AssistanceSources) : ExpectedActivity :=
  { pduSession := none
    activity := s.expectedBehaviour.or (s.smfDerived.or (s.statistics.or s.subscription))
    trajectory := s.mobilityPattern.or (s.statistics.or s.expectedBehaviour) }

/-- The Mobility Pattern may inform the values and the expected moving
trajectory. -/
@[req "REQ-23501-5.4.6.2-003" "REQ-23501-5.4.6.2-009" "REQ-23501-5.4.6.2-010"
  "REQ-23501-5.4.6.2-011"]
def trajectorySource (s : AssistanceSources) : Option Nat :=
  s.mobilityPattern.or (s.statistics.or (s.expectedBehaviour.or s.subscription))

/-- PDU session level sets, one per session with SMF derived tuning; the RAN may
use them when the session's user plane is active. -/
@[req "REQ-23501-5.4.6.2-004" "REQ-23501-5.4.6.2-007" "REQ-23501-5.4.6.2-008"]
def sessionLevelActivity (smf : List (Nat × Option Nat)) : List ExpectedActivity :=
  smf.filterMap fun (id, a) => a.map fun v => ⟨some id, some v, none⟩

/-- CN assisted RAN paging information, per UE or per session, sent for example
with downlink N1 and N2 messages. -/
@[req "REQ-23501-5.4.6.3-001" "REQ-23501-5.4.6.3-002"]
structure RanPagingInfo where
  priority : Option Nat
  perSession : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-! ## Clause 5.4.7: NG-RAN location reporting -/

/-- What a location report request asks for. -/
@[req "REQ-23501-5.4.7-003"]
structure LocationReportRequest where
  presenceInAreaOfInterest : Bool
  mode : Nat
  reports : Nat
  deriving DecidableEq, Repr

/-- Location reporting is used for CM-CONNECTED UEs, also to find the
geographical TAI with NR satellite access. -/
@[req "REQ-23501-5.4.7-001" "REQ-23501-5.4.7-002"]
def locationReportingPossible (cmConnected : Bool) : Bool := cmConnected

/-- Which node holds the reporting configuration after a handover. -/
inductive HandoverKind where
  | n2
  | xn
  deriving DecidableEq, Repr

/-- After N2 handover the AMF requests again; with Xn handover the source RAN
passes the request on. -/
@[req "REQ-23501-5.4.7-004" "REQ-23501-5.4.7-005"]
def reportingAfterHandover (k : HandoverKind) (r : Option LocationReportRequest) :
    Option LocationReportRequest × Bool :=
  match k with
  | .n2 => (r, true)
  | .xn => (r, false)

/-! ## Clause 5.4.8: unlicensed spectrum -/

/-- A RAN decision on secondary RAT use of unlicensed spectrum, with the
indications to the AMF and in charging records. -/
@[req "REQ-23501-5.4.8-001" "REQ-23501-5.4.8-002" "REQ-23501-5.4.8-003"]
def unlicensedUse (allowed wanted : Bool) : Bool × Bool × Bool :=
  let used := allowed && wanted
  (used, used, used)

theorem unlicensed_forbidden (w) : (unlicensedUse false w).1 = false := rfl

/-! ## Clause 5.4.9: wake up signal -/

/-- WUS assistance held by the AMF for a UE. -/
structure WusContext where
  ueSupports : Bool
  pagingProbability : Option Nat := none
  emergencySession : Bool := false
  recommendedCells : List Nat := []
  deriving DecidableEq, Repr

/-- The AMF assigns WUS assistance information to a supporting UE, with or
without a paging probability, but none with an emergency PDU session. -/
@[req "REQ-23501-5.4.9.1-001" "REQ-23501-5.4.9.2-001" "REQ-23501-5.4.9.2-003"
  "REQ-23501-5.4.9.2-004"]
def wusAssignment (c : WusContext) (group : Option Nat → Nat) : Option Nat :=
  if c.ueSupports && !c.emergencySession then some (group c.pagingProbability) else none

@[req "REQ-23501-5.4.9.2-002" "REQ-23501-5.4.9.2-005"]
theorem wus_not_with_emergency (c : WusContext) (g) (h : c.emergencySession = true) :
    wusAssignment c g = none := by
  simp [wusAssignment, h]

/-- The ng-eNB gives the recommended cells to the AMF, which drops them when a
new NGAP association is established for the UE. -/
@[req "REQ-23501-5.4.9.1-002" "REQ-23501-5.4.9.1-003"]
def WusContext.onNgap (c : WusContext) (newAssociation : Bool) (reported : Option (List Nat)) :
    WusContext :=
  { c with recommendedCells :=
      if newAssociation then [] else reported.getD c.recommendedCells }

/-- A WUS capable ng-eNB paged with recommended cells broadcasts the WUS only in
the last used cell. -/
@[req "REQ-23501-5.4.9.1-004"]
def wusCells (pagedCells : List Nat) (lastUsed : Option Nat) (hasRecommendation : Bool) :
    List Nat :=
  match lastUsed, hasRecommendation with
  | some c, true => pagedCells.filter (· == c)
  | _, _ => pagedCells

/-! ## Clause 5.4.10: unreachable UE -/

/-- An N2 context release telling the UE is outside the PLMN serving area may
lead to deregistration. -/
@[req "REQ-23501-5.4.10-001"]
def mayDeregisterOnRelease (notInServingArea operatorChooses : Bool) : Bool :=
  notInServingArea && operatorChooses

end FiveGLean.TS23501.Mobility
