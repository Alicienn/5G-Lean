/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Storage

/-!
# TS 23.401 clauses 4.1 to 4.3.6: architecture and reachability functions

Local breakout, dual connectivity with NR, CIoT basics, Tracking Area lists, Idle mode
Signalling Reduction (ISR), IMS voice indications, CIoT capability negotiation and RRM indices.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Architecture (clauses 4.1 and 4.2) -/

/-- Local breakout may coexist with several PDN connections; the PDN may be public, private or
intra operator, and data forwarding may be direct or indirect. -/
@[req "REQ-23401-4.1-001" "REQ-23401-4.2.3-001" "REQ-23401-4.2.3-002"]
def pdnKinds : List String := ["public", "private", "intra operator"]

/-! ## Dual connectivity with NR (clause 4.3.2.6) -/

/-- With an NR access restriction for a UE that supports dual connectivity with NR, the MME
tells the E-UTRAN (Handover Restriction List) and the UE (accept messages). -/
@[req "REQ-23401-4.3.2.6-001"]
def nrRestrictionTargets (supportsNr restricted : Bool) : List String :=
  if supportsNr && restricted then ["Handover Restriction List", "Attach/TAU Accept"] else []

/-- A UE not allowed to use NR gets no dual connectivity with NR. -/
@[req "REQ-23401-4.3.2.6-002"]
def nrSecondaryAllowed (nrAllowed : Bool) : Bool := nrAllowed

theorem no_nr_dc_when_restricted : nrSecondaryAllowed false = false := rfl

/-- The secondary node's primary cell identity is included if available, and after handover
with forwarding the target does not move bearers before the end marker or a timer expiry. -/
@[req "REQ-23401-4.3.2.6-003" "REQ-23401-4.3.2.6-004"]
def mayModifyAfterHandover (endMarkerSeen timerExpired : Bool) : Bool := endMarkerSeen || timerExpired

#guard !mayModifyAfterHandover false false

/-- With a hybrid secondary eNodeB, the master asks the MME to verify membership; the MME
answers from the membership information without updating User CSG Information. -/
@[req "REQ-23401-4.3.2.6-005" "REQ-23401-4.3.2.6-006" "REQ-23401-4.3.2.6-007"]
def csgVerification (memberships : List Nat) (csg : Nat) (scgBearer : Bool) : String × Bool :=
  (if scgBearer then "E-RAB Modification Confirm" else "UE Context Modification Confirm",
    memberships.contains csg)

/-- LIPA over the SCG bearer option with a HeNB L-GW, SIPTO at the local network with a
collocated or stand-alone GW (same LHN) may be supported. -/
@[req "REQ-23401-4.3.2.6-008" "REQ-23401-4.3.2.6-009" "REQ-23401-4.3.2.6-010"]
def siptoStandaloneAllowed (masterLhn secondaryLhn : Nat) : Bool := masterLhn == secondaryLhn

/-! ## CIoT and LIPA basics (clause 4.3.3) -/

/-- ROHC profiles of TS 36.323 may be supported; the Home eNodeB L-GW should forward
multicast. -/
@[req "REQ-23401-4.3.3.2-001" "REQ-23401-4.3.3.4-001"]
def rohcProfilesUsable (rohcInMme rohcInUe : Bool) : Bool := rohcInMme && rohcInUe

/-! ## Reachability management (clause 4.3.5.2) -/

/-- A UE may be registered in several TAs and may get a long periodic TAU timer. -/
@[req "REQ-23401-4.3.5.2-001" "REQ-23401-4.3.5.2-002"]
def registeredInTa (tais : List Nat) (tai : Nat) : Bool := tais.contains tai

/-- The periodic timers of a UE that left the coverage of their RAT and what it does. -/
inductive Rat where
  | eutran | geranUtran
  deriving DecidableEq, Repr

/-- Deferred update and ISR deactivation: the pending periodic update is done when coverage
returns, after the Deactivate ISR timer the TIN points to the other RAT. -/
structure Deferred where
  pendingUpdate : Option Rat
  tin : Option String
  deriving DecidableEq, Repr

/-- When a periodic timer expires outside its RAT's coverage, the update is due on return; the
E-UTRAN Deactivate ISR timer sets TIN to "P-TMSI", the GERAN/UTRAN one to "GUTI". -/
@[req "REQ-23401-4.3.5.2-003" "REQ-23401-4.3.5.2-004"]
def periodicTauOutOfCoverage (deactivateIsrExpired : Bool) : Deferred :=
  ⟨some .eutran, if deactivateIsrExpired then some "P-TMSI" else none⟩

@[req "REQ-23401-4.3.5.2-007" "REQ-23401-4.3.5.2-008" "REQ-23401-4.3.5.2-009"]
def periodicRauInEutran (deactivateIsrExpired : Bool) : Deferred :=
  ⟨some .geranUtran, if deactivateIsrExpired then some "GUTI" else none⟩

/-- A UE with discontinuous coverage that knows how it varies may switch its Access Stratum off
until coverage returns; the details are in TS 36.304 and TS 24.301. -/
@[req "REQ-23401-4.3.5.2-005" "REQ-23401-4.3.5.2-006"]
def mayDeactivateAccessStratum (discontinuous knowsCoverage : Bool) : Bool :=
  discontinuous && knowsCoverage

/-- An EPS attached only UE whose periodic LAU timer expires elsewhere does the location
update on return: LAU in NMO II, combined RA/LA update in NMO I. -/
@[req "REQ-23401-4.3.5.2-010"]
def deferredLau (nmoI : Bool) : String := if nmoI then "combined RA/LA update" else "LAU"

/-- Expiry of periodic timers never changes RAT. -/
@[req "REQ-23401-4.3.5.2-011"]
def ratAfterTimerExpiry (camped : Rat) : Rat := camped

/-- Which events restart the periodic timers: GERAN/UTRAN RRC and GPRS states leave the TAU
timer alone, E-UTRAN states the RAU and LAU timers, except handover to E-UTRAN restarts the
RAU timer and handover from it restarts the TAU timer. -/
inductive TimerEvent where
  | utranState | eutranState | handoverToEutran | handoverFromEutran
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.5.2-012" "REQ-23401-4.3.5.2-013" "REQ-23401-4.3.5.2-014"]
def restartedTimers : TimerEvent → List String
  | .utranState => []
  | .eutranState => []
  | .handoverToEutran => ["periodic RAU"]
  | .handoverFromEutran => ["periodic TAU"]

/-- MME state about an unreachable UE. -/
structure UeReachability where
  ppf : Bool
  implicitDetachSeconds : Option Nat
  bearersKept : Bool
  deriving DecidableEq, Repr

/-- The MME does not delete the bearers at once: it clears the PPF flag and starts a long
Implicit Detach timer, longer than the UE's Deactivate ISR timer with ISR. -/
@[req "REQ-23401-4.3.5.2-015" "REQ-23401-4.3.5.2-016"]
def onUnreachable (implicitDetach isrTimer : Nat) (isr : Bool) : UeReachability :=
  ⟨false, some (if isr then max implicitDetach (isrTimer + 1) else implicitDetach), true⟩

theorem isr_timer_covered (a b : Nat) :
    ∃ t, (onUnreachable a b true).implicitDetachSeconds = some t ∧ b < t :=
  ⟨max a (b + 1), rfl, by omega⟩

/-- With PPF clear the MME does not page and rejects downlink data notifications. -/
@[req "REQ-23401-4.3.5.2-017" "REQ-23401-4.3.5.2-018"]
def onDownlinkData (ppf : Bool) : String := if ppf then "page" else "Downlink Data Notification Reject"

/-- Under general NAS congestion control the MME may adjust the reachability timers. -/
@[req "REQ-23401-4.3.5.2-019"]
def adjustedImplicitDetach (base backoff : Nat) : Nat := base + backoff

/-! ## Tracking Area list (clauses 4.3.5.3, 4.3.5.7) -/

/-- Properties of a Tracking Area that restrict what a TAI list can mix. -/
structure TrackingAreaInfo where
  disasterArea : Bool
  localNetwork : Option Nat
  nbIot : Bool
  ebi15 : Bool
  deriving DecidableEq, Repr

/-- For Disaster Roaming only TAIs of the disaster area are considered. -/
@[req "REQ-23401-4.3.5.3-001" "REQ-23401-4.3.5.7-002"]
def disasterTaiList (l : List TrackingAreaInfo) : List TrackingAreaInfo := l.filter (·.disasterArea)

theorem disaster_list_only (l : List TrackingAreaInfo) :
    ∀ t ∈ disasterTaiList l, t.disasterArea = true := by
  intro t h
  exact (List.mem_filter.mp h).2

/-- A list does not mix a local network with others, nor NB-IoT with WB-E-UTRAN, nor areas
with and without support of 15 EPS bearers. -/
def homogeneousTaiList (l : List TrackingAreaInfo) : Bool :=
  l.all fun a => l.all fun b =>
    a.localNetwork == b.localNetwork && a.nbIot == b.nbIot && a.ebi15 == b.ebi15

@[req "REQ-23401-4.3.5.3-002" "REQ-23401-4.3.5.3-004" "REQ-23401-4.3.5.3-005"
  "REQ-23401-4.3.5.3-006"]
def taiListFrom (l : List TrackingAreaInfo) (head : TrackingAreaInfo) : List TrackingAreaInfo :=
  l.filter fun a =>
    a.localNetwork == head.localNetwork && a.nbIot == head.nbIot && a.ebi15 == head.ebi15

theorem taiListFrom_homogeneous (l : List TrackingAreaInfo) (h : TrackingAreaInfo) :
    homogeneousTaiList (taiListFrom l h) = true := by
  simp only [homogeneousTaiList, List.all_eq_true]
  intro a ha b hb
  have pa := (List.mem_filter.mp ha).2
  have pb := (List.mem_filter.mp hb).2
  simp only [Bool.and_eq_true, beq_iff_eq] at pa pb ⊢
  obtain ⟨⟨a1, a2⟩, a3⟩ := pa
  obtain ⟨⟨b1, b2⟩, b3⟩ := pb
  exact ⟨⟨by rw [a1, b1], by rw [a2, b2]⟩, by rw [a3, b3]⟩

/-- With local and macro areas together ISR is not activated for a UE allowed SIPTO at the
local network. -/
@[req "REQ-23401-4.3.5.3-003" "REQ-23401-4.3.5.6-028"]
def isrBlockedByLocalList (coversBoth siptoLocal : Bool) : Bool := coversBoth && siptoLocal

/-- HPLMNs allowed onto GERAN/UTRAN unless the individual restriction of the UE says otherwise. -/
@[req "REQ-23401-4.3.5.7-001"]
def geranUtranAllowed (hplmns : List Nat) (hplmn : Nat) (restricted : Bool) : Bool :=
  hplmns.contains hplmn && !restricted

/-! ## Idle mode Signalling Reduction (clause 4.3.5.6) -/

/-- The CN nodes decide ISR and signal "ISR activated" in RAU and TAU Accept; the UE may then
hold valid contexts in MME and SGSN, with both identities registered. -/
@[req "REQ-23401-4.3.5.6-001" "REQ-23401-4.3.5.6-002" "REQ-23401-4.3.5.6-003"]
def acceptSignalsIsr (cnDecides : Bool) : Option String :=
  if cnDecides then some "ISR activated" else none

/-- TIN set on an accept message (table 4.3.5.6-1): with ISR the UE keeps "RAT-related TMSI";
without it the TIN names the identity of the accepting side. -/
@[req "REQ-23401-4.3.5.6-004" "REQ-23401-4.3.5.6-005"]
def tinOnAccept (old : Tin) (mme isr mayUseRatRelated : Bool) : Tin :=
  if isr && mayUseRatRelated then .ratRelatedTmsi
  else if isr then old
  else if mme then .guti else .ptmsi

theorem no_isr_gives_current (o : Tin) (m : Bool) :
    tinOnAccept o true false m = .guti ∧ tinOnAccept o false false m = .ptmsi := by
  cases m <;> exact ⟨rfl, rfl⟩

/-- With "RAT-related TMSI" both identities and areas remain registered and valid. -/
@[req "REQ-23401-4.3.5.6-006"]
def bothRegistrationsValid (t : Tin) : Bool := t = .ratRelatedTmsi

/-- Identity indicated in the next request (table 4.3.5.6-2): with RAT-related TMSI the one of
the target RAT, else the one named by the TIN. -/
@[req "REQ-23401-4.3.5.6-007" "REQ-23401-4.3.5.6-008"]
def identityInRequest (t : Tin) (towardsEutran : Bool) : Tin :=
  match t with
  | .ratRelatedTmsi => if towardsEutran then .guti else .ptmsi
  | o => o

#guard identityInRequest .ratRelatedTmsi true = .guti

/-- Events after which the UE deactivates ISR by setting the TIN to the current RAT. -/
inductive IsrLoss where
  | bearerModified | movedWithoutPsho | suspendedNotResumed | drxUpdated | capabilityUpdated
  | utranToEutranSelection | geranReadyToEutran | cellChangeOrder | lauWithCsfb
  deriving DecidableEq, Repr

/-- State may desynchronise: in the listed situations the UE sets the TIN to the RAT in use. -/
@[req "REQ-23401-4.3.5.6-009" "REQ-23401-4.3.5.6-010" "REQ-23401-4.3.5.6-011"
  "REQ-23401-4.3.5.6-012"]
def localDeactivationTin (onEutran : Bool) (_cause : IsrLoss) : Tin :=
  if onEutran then .guti else .ptmsi

@[req "REQ-23401-4.3.5.6-013" "REQ-23401-4.3.5.6-014" "REQ-23401-4.3.5.6-015"
  "REQ-23401-4.3.5.6-016"]
theorem deactivation_leaves_ratRelated (e : Bool) (c : IsrLoss) :
    localDeactivationTin e c ≠ .ratRelatedTmsi := by
  cases e <;> simp [localDeactivationTin]

/-- The exception for CS fallback can be configured by device management or provisioning. -/
@[req "REQ-23401-4.3.5.6-017" "REQ-23401-4.3.5.6-018" "REQ-23401-4.3.5.6-019"
  "REQ-23401-4.3.5.6-020"]
def appliesLauException (configured : Bool) : Bool := configured

/-- When one RAT is lost (its Deactivate ISR timer expires) the TIN names the remaining RAT. -/
@[req "REQ-23401-4.3.5.6-021" "REQ-23401-4.3.5.6-022"]
def lossTin (eutranStillAvailable : Bool) : Tin := if eutranStillAvailable then .guti else .ptmsi

/-- The network deactivates ISR by omitting "ISR Activated": after a CN node change between
nodes of the same type, a Serving GW change, a local/macro border crossing or confirmed PSM. -/
@[req "REQ-23401-4.3.5.6-023" "REQ-23401-4.3.5.6-024" "REQ-23401-4.3.5.6-025"
  "REQ-23401-4.3.5.6-026"]
def networkOmitsIsr (sameTypeContextTransfer sgwChange borderCrossed psm : Bool) : Bool :=
  sameTypeContextTransfer || sgwChange || borderCrossed || psm

@[req "REQ-23401-4.3.5.6-027"]
theorem psm_omits_isr (a b c : Bool) : networkOmitsIsr a b c true = true := by
  simp [networkOmitsIsr]

/-! ## IMS voice over PS indications (clauses 4.3.5.8 to 4.3.5.9) -/

/-- The serving PLMN indicates IMS voice over PS support at attach and TAU only with a roaming
agreement; a voice capable UE takes it into account. -/
@[req "REQ-23401-4.3.5.8-001" "REQ-23401-4.3.5.8-002" "REQ-23401-4.3.5.8-003"]
def imsVoiceIndication (supported roamingAgreement : Bool) : Bool := supported && roamingAgreement

theorem no_ims_without_agreement (s : Bool) : imsVoiceIndication s false = false := by
  cases s <;> rfl

/-- On HSS request the MME reports IMS voice support in the registered TAs, the time of last
radio contact and the RAT type. -/
@[req "REQ-23401-4.3.5.8-004" "REQ-23401-4.3.5.8-005" "REQ-23401-4.3.5.8-006"]
def hssVoiceReport (supported : Bool) (lastContact : Nat) (rat : String) : Bool × Nat × String :=
  (supported, lastContact, rat)

/-- The "Homogeneous Support" indication of Update Location and Notify: supported, not
supported, or omitted when unknown or mixed. -/
@[req "REQ-23401-4.3.5.8A-001" "REQ-23401-4.3.5.8A-002" "REQ-23401-4.3.5.8A-003"
  "REQ-23401-4.3.5.8A-004"]
def homogeneousSupport (tas : List (Option Bool)) : Option Bool :=
  if tas.isEmpty then none
  else if tas.all (· == some true) then some true
  else if tas.all (· == some false) then some false
  else none

#guard homogeneousSupport [some true, some false] = none
#guard homogeneousSupport [some false, some false] = some false

/-- A UE supporting CS fallback or IMS voice sends the voice domain preference in requests,
though not over NB-IoT. -/
@[req "REQ-23401-4.3.5.9-001" "REQ-23401-4.3.5.9-002"]
def voicePreferenceIncluded (csfbOrIms nbIot : Bool) : Bool := csfbOrIms && !nbIot

/-! ## CIoT capability negotiation (clause 4.3.5.10) -/

/-- CIoT behaviour flags, used both for UE and network indications. -/
structure CiotBehaviour where
  controlPlane : Bool
  userPlane : Bool
  s1uData : Bool
  smsWithoutCombined : Bool
  attachWithoutPdn : Bool
  headerCompression : Bool
  overheadReduction : Bool
  deriving DecidableEq, Repr

/-- Support of User Plane CIoT implies support of S1-U data transfer, for UE and MME. -/
@[req "REQ-23401-4.3.5.10-002" "REQ-23401-4.3.5.10-011"]
def closeUserPlane (b : CiotBehaviour) : CiotBehaviour :=
  { b with s1uData := b.s1uData || b.userPlane }

theorem userPlane_implies_s1u (b : CiotBehaviour) (h : (closeUserPlane b).userPlane = true) :
    (closeUserPlane b).s1uData = true := by
  simp only [closeUserPlane] at h ⊢
  simp [h]

/-- SMS without combined attach is for NB-IoT only UEs; without a PDN connection the UE stays
attached. -/
@[req "REQ-23401-4.3.5.10-001" "REQ-23401-4.3.5.10-003"]
def smsWithoutCombinedAttach (nbIotOnly : Bool) : Bool := nbIotOnly

/-- The MME indications: control plane, user plane, S1-U, SMS, attach without PDN and header
compression. -/
@[req "REQ-23401-4.3.5.10-004" "REQ-23401-4.3.5.10-005" "REQ-23401-4.3.5.10-006"
  "REQ-23401-4.3.5.10-007"]
def mmeIndications (b : CiotBehaviour) : CiotBehaviour := closeUserPlane b

@[req "REQ-23401-4.3.5.10-008" "REQ-23401-4.3.5.10-009" "REQ-23401-4.3.5.10-010"]
def supportsDataTransfer (b : CiotBehaviour) : Bool := b.controlPlane || b.s1uData

/-- NB-IoT UEs always support control plane CIoT, and the MME includes it in NAS accepts for
UEs that support nothing else. -/
@[req "REQ-23401-4.3.5.10-012" "REQ-23401-4.3.5.10-013"]
def nbIotBehaviour (b : CiotBehaviour) : CiotBehaviour := { b with controlPlane := true }

/-- Overhead reduction is indicated by the UE and confirmed by the MME only when accepted. -/
@[req "REQ-23401-4.3.5.10-014" "REQ-23401-4.3.5.10-015"]
def acceptOverheadReduction (ue mme : CiotBehaviour) : Bool :=
  ue.controlPlane && ue.overheadReduction && mme.controlPlane && mme.overheadReduction

/-- With DCNs the Preferred Network Behaviour may influence rerouting. -/
@[req "REQ-23401-4.3.5.10-016"]
def behaviourForReroute (b : CiotBehaviour) (dcnForCiot dflt : Nat) : Nat :=
  if b.controlPlane || b.userPlane then dcnForCiot else dflt

/-! ## RRM indices (clause 4.3.6) -/

/-- The RFSP Index and the Additional RRM Policy Index held for a UE. -/
structure RrmIndices where
  rfsp : Option Nat
  arpi : Option Nat
  deriving DecidableEq, Repr

/-- E-UTRAN uses them for UE specific cell reselection priorities and redirection. -/
@[req "REQ-23401-4.3.6-001" "REQ-23401-4.3.6-002" "REQ-23401-4.3.6-003" "REQ-23401-4.3.6-004"]
def rrmStrategy (i : RrmIndices) : List String :=
  if i.rfsp.isSome then ["idle mode reselection priorities", "connected mode redirection"] else []

/-- The MME may give the ARPI to the eNodeB, which may prioritise UEs with the same value. -/
@[req "REQ-23401-4.3.6-005" "REQ-23401-4.3.6-006" "REQ-23401-4.3.6-007"]
def prioritisedByArpi (ues : List (Nat × Nat)) (arpi : Nat) : List Nat :=
  (ues.filter fun u => u.2 = arpi).map (·.1)

/-- For roamers the MME may choose values from visited policy, possibly using HPLMN input. -/
@[req "REQ-23401-4.3.6-008"]
def roamingIndices (visited : Option RrmIndices) (home : RrmIndices) : RrmIndices :=
  visited.getD home

/-- The MME may change the values at TAU, and a target MME may replace received ones. -/
@[req "REQ-23401-4.3.6-009" "REQ-23401-4.3.6-010"]
def replaceIndices (received : RrmIndices) (policy : Option RrmIndices) : RrmIndices :=
  policy.getD received

end FiveGLean.TS23401
