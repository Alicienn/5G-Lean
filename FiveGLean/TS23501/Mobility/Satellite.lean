/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Mobility.Radio

/-!
# TS 23.501: NR satellite access and paging subgrouping (clauses 5.4.11 to
5.4.14)

Verification of the UE location, moving cells, Paging Early Indication and Low
Power Wake Up Signal subgroups, discontinuous coverage and UE to satellite to
UE communication.
-/

namespace FiveGLean.TS23501.Mobility

open FiveGLean.Spec
open FiveGLean.TS23501.Slicing (Tai)

/-! ## Clauses 5.4.11.4 and 5.4.11.5: verification of the UE location -/

/-- What the AMF knows about the location of a UE using NR satellite access. -/
inductive LocationKnowledge where
  | allowedArea
  | notAllowedArea
  | insufficient
  deriving DecidableEq, Repr

/-- The AMF's action on a NAS request. -/
inductive LocationAction where
  | proceed
  | reject (cause : String)
  /-- Proceed, locate the UE afterwards and deregister if needed. -/
  | proceedAndVerify
  | deregister (cause : String)
  deriving DecidableEq, Repr

/-- With network verification configured, a request from a UE where the PLMN may
not operate is rejected; a UE is never rejected without sufficiently accurate
location information, and its capability for network verified location decides
how to get it. -/
@[req "REQ-23501-5.4.11.4-001" "REQ-23501-5.4.11.4-004" "REQ-23501-5.4.11.4-006"
  "REQ-23501-5.4.11.4-009"]
def onNasRequest (k : LocationKnowledge) (preferReject : Bool) : LocationAction :=
  match k with
  | .allowedArea => .proceed
  | .notAllowedArea =>
    if preferReject then .reject "PLMN not allowed at this location" else .proceedAndVerify
  | .insufficient => .proceedAndVerify

theorem no_reject_without_location (p) : onNasRequest .insufficient p = .proceedAndVerify := rfl

/-- UE capability for network verified location over NTN NR, used by the AMF on
User Location Information, especially when that information is not accurate. -/
@[req "REQ-23501-5.4.11.4-002" "REQ-23501-5.4.11.4-003" "REQ-23501-5.4.11.4-007"]
def locationVerification (ueSupports accurate : Bool) : Bool := !accurate && ueSupports

/-- A registered UE found where the PLMN may not operate, from ULI or LMF
information, may be deregistered with a suitable cause. -/
@[req "REQ-23501-5.4.11.4-005" "REQ-23501-5.4.11.4-008" "REQ-23501-5.4.11.4-010"]
def onRegisteredUeLocated (k : LocationKnowledge) : Option LocationAction :=
  if k = .notAllowedArea then some (.deregister "PLMN not allowed at this location") else none

/-- A UE with location capability selects a PLMN allowed at its location; the
network may enforce the choice. -/
@[req "REQ-23501-5.4.11.5-001" "REQ-23501-5.4.11.5-002"]
def uePlmnCandidates (allowedHere : Nat → Bool) (available : List Nat) : List Nat :=
  available.filter allowedHere

/-! ## Clauses 5.4.11.6 to 5.4.11.8: moving cells -/

/-- The TACs broadcast by a cell for one PLMN. A moving cell may broadcast one or
several, changing them as it moves so that each TA stays Earth-stationary. -/
@[req "REQ-23501-5.4.11.6-001" "REQ-23501-5.4.11.7-001" "REQ-23501-5.4.11.7-002"
  "REQ-23501-5.4.11.7-003"]
structure BroadcastTacs where
  tacs : List Tai
  deriving DecidableEq, Repr

/-- A UE need not update its registration while one broadcast TAC is in its
Registration Area, and must when none is. -/
@[req "REQ-23501-5.4.11.6-002" "REQ-23501-5.4.11.6-003"]
def needsMobilityUpdate (ra : List Tai) (cell : BroadcastTacs) : Bool :=
  !cell.tacs.any ra.contains

theorem no_update_if_one_in_ra (ra c t) (h1 : t ∈ c.tacs) (h2 : t ∈ ra) :
    needsMobilityUpdate ra c = false := by
  simp only [needsMobilityUpdate, Bool.not_eq_false', List.any_eq_true]
  exact ⟨t, h1, by simpa using h2⟩

/-- The last visited TAI may be any broadcast one that is in the RA. -/
@[req "REQ-23501-5.4.11.6-004"]
def lastVisitedCandidates (ra : List Tai) (cell : BroadcastTacs) : List Tai :=
  cell.tacs.filter ra.contains

/-- Location given to other NFs: the TAI where the UE is, if known, and the
broadcast TAIs, without forbidden ones. -/
@[req "REQ-23501-5.4.11.7-004"]
def reportedLocation (located : Option Tai) (broadcast forbidden : List Tai) :
    Option Tai × List Tai :=
  (located.filter fun t => !forbidden.contains t, broadcast.filter fun t => !forbidden.contains t)

/-- When some but not all TAIs received from the NG-RAN are forbidden, the AMF
sends the forbidden ones to the UE. -/
@[req "REQ-23501-5.4.11.8-001"]
def forbiddenToSend (received forbidden : List Tai) : Option (List Tai) :=
  let f := received.filter forbidden.contains
  if f.isEmpty || f.length == received.length then none else some f

/-! ## Clause 5.4.12: Paging Early Indication with Paging Subgrouping -/

/-- The two subgrouping families with their maximum number of subgroup IDs. -/
inductive SubgroupKind where
  | peips
  | lpWus
  deriving DecidableEq, Repr

/-- At most eight PEIPS subgroup IDs and thirty one LP-WUS subgroup IDs. -/
@[req "REQ-23501-5.4.12.1-004" "REQ-23501-5.4.12.2-017"]
def SubgroupKind.maxIds : SubgroupKind → Nat
  | .peips => 8
  | .lpWus => 31

/-- Inputs of the AMF's subgroup determination. -/
structure SubgroupInputs where
  localConfig : Nat
  pagingProbability : Option Nat := none
  ranRecommendation : Option Nat := none
  history : Option Nat := none
  deriving DecidableEq, Repr

/-- The AMF assigns a subgroup within the configured number, from local
configuration, the UE paging probability, RAN information and history; a single
policy (the `hash` function) is shared by all AMFs of a gNB. -/
@[req "REQ-23501-5.4.12.1-003" "REQ-23501-5.4.12.2-002" "REQ-23501-5.4.12.2-016"
  "REQ-23501-5.4.12.2-019"]
def assignSubgroup (kind : SubgroupKind) (hash : SubgroupInputs → Nat) (i : SubgroupInputs) : Nat :=
  hash i % kind.maxIds

theorem assignSubgroup_lt (k h i) : assignSubgroup k h i < k.maxIds := by
  cases k <;> exact Nat.mod_lt _ (by decide)

/-- The UE and the RAN may use subgrouping; the UE may add its paging
probability, and a supporting UE indicates that LP-WUS may be disabled. -/
@[req "REQ-23501-5.4.12.1-001" "REQ-23501-5.4.12.2-001" "REQ-23501-5.4.12.2-007"
  "REQ-23501-5.4.12.2-009"]
structure UeSubgroupingSupport where
  peips : Bool := false
  lpWus : Bool := false
  lpWusDisabling : Bool := false
  pagingProbability : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-23501-5.4.12.2-018"]
def lpWusProbability (s : UeSubgroupingSupport) : Option Nat :=
  if s.lpWus then s.pagingProbability else none

/-- The AMF's paging strategy takes into account whether the gNB uses paging or
LP-WUS subgrouping, and it may enable or disable LP-WUS per UE, for example to
avoid overload. -/
@[req "REQ-23501-5.4.12.1-002" "REQ-23501-5.4.12.2-008" "REQ-23501-5.4.12.2-010"]
def lpWusDisabled (ueSupportsDisabling overload gnbUsesLpWus : Bool) : Bool :=
  ueSupportsDisabling && (overload || !gnbUsesLpWus)

/-- What the AMF puts in a Paging message or in the RRC Inactive Assistance
Information. -/
structure PagingAssistance where
  peipsSubgroup : Option Nat
  lpWusSubgroup : Option Nat
  lpWusDisabled : Bool
  deriving DecidableEq, Repr

/-- The assistance information is sent when determined; with LP-WUS disabled it
says so and carries no LP-WUS subgroup, for paging and for RRC_INACTIVE. -/
@[req "REQ-23501-5.4.12.2-003" "REQ-23501-5.4.12.2-004" "REQ-23501-5.4.12.2-014"
  "REQ-23501-5.4.12.2-015"]
def pagingAssistance (peips lpWus : Option Nat) (disabled : Bool) : PagingAssistance :=
  { peipsSubgroup := peips
    lpWusSubgroup := if disabled then none else lpWus
    lpWusDisabled := disabled }

@[req "REQ-23501-5.4.12.2-021" "REQ-23501-5.4.12.2-022"]
theorem pagingAssistance_enabled (p l : Option Nat) :
    (pagingAssistance p l false).lpWusSubgroup = l := rfl

/-- The AMF updates UE and NG-RAN by Registration, UE Configuration Update and N2
UE Context Modification. -/
@[req "REQ-23501-5.4.12.2-005" "REQ-23501-5.4.12.2-012" "REQ-23501-5.4.12.2-023"]
inductive AssistanceUpdate where
  | registration
  | ueConfigurationUpdate
  | n2ContextModification
  deriving DecidableEq, Repr

/-- UE behaviour: no PEIPS with an emergency PDU session; with "LP-WUS
Disabled" it ignores the per cell indication, otherwise LP-WUS is assumed
enabled. -/
@[req "REQ-23501-5.4.12.2-006" "REQ-23501-5.4.12.2-011" "REQ-23501-5.4.12.2-013"]
def ueSubgrouping (emergencySession lpWusDisabledIndication cellLpWus : Bool) : Bool × Bool :=
  (!emergencySession, !lpWusDisabledIndication && cellLpWus)

/-- The LP-WUS subgroup values are supported at least across the whole RA. -/
@[req "REQ-23501-5.4.12.2-020"]
def subgroupRangeHomogeneous (supportedMax : Tai → Nat) (ra : List Tai) (id : Nat) : Bool :=
  ra.all fun t => decide (id < supportedMax t)

/-! ## Clause 5.4.13: discontinuous network coverage -/

/-- Timers and coverage information of a UE with discontinuous coverage. -/
structure CoverageContext where
  periodicTimer : Nat
  mobileReachable : Nat
  implicitDeregistration : Nat
  deriving DecidableEq, Repr

/-- The AMF extends the implicit deregistration time so that the UE is not
deregistered while unavailable; configuration per TA or RAT may set values from
typical coverage periods. -/
@[req "REQ-23501-5.4.13.1-005" "REQ-23501-5.4.13.1-007"]
def CoverageContext.cover (c : CoverageContext) (unavailable : Nat) : CoverageContext :=
  { c with implicitDeregistration := max c.implicitDeregistration (unavailable + 1) }

theorem cover_outlasts (c : CoverageContext) (u : Nat) :
    u < c.mobileReachable + (c.cover u).implicitDeregistration := by
  simp only [CoverageContext.cover]; omega

/-- The UE may know when it will be out of coverage and report it in a Mobility
Registration Update, early enough to complete, even while a back-off timer
runs. -/
@[req "REQ-23501-5.4.13.1-001" "REQ-23501-5.4.13.1-002" "REQ-23501-5.4.13.1-003"
  "REQ-23501-5.4.13.1-008"]
def reportTime (start procedureDuration : Nat) (_backoffRunning : Bool) : Nat :=
  start - procedureDuration

theorem reportTime_completes (s d : Nat) (h : d ≤ s) (b : Bool) : reportTime s d b + d = s := by
  unfold reportTime; omega

/-- With power saving requested the AMF provides periodic timer, eDRX and MICO
configuration; high latency communication may hold downlink data, with the
unavailability times estimating the wait. -/
@[req "REQ-23501-5.4.13.1-004" "REQ-23501-5.4.13.1-006"]
def estimatedWait (start duration now : Option Nat) : Option Nat :=
  match start, duration, now with
  | some s, some d, some n => some (s + d - n)
  | _, _, _ => none

/-- UE and AMF may use satellite coverage availability information, which O&M
may provision to the AMF. -/
@[req "REQ-23501-5.4.13.2-001" "REQ-23501-5.4.13.3-001" "REQ-23501-5.4.13.3-002"]
structure CoverageAvailability where
  windows : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Paging with discontinuous coverage: first the last known area, then the
whole Registration Area; the last location is obtained at or before release,
for instance by location reporting. -/
@[req "REQ-23501-5.4.13.4-001" "REQ-23501-5.4.13.4-002" "REQ-23501-5.4.13.4-003"]
def pagingSequence (lastKnown : Option Tai) (ra : List Tai) : List (List Tai) :=
  match lastKnown with
  | some t => [[t], ra]
  | none => [ra]

/-- The NAS signalling gate after regaining coverage. -/
structure WaitState where
  maximumTimeOffset : Option Nat := none
  waitUntil : Option Nat := none
  deriving DecidableEq, Repr

/-- Both sides must support the feature. -/
@[req "REQ-23501-5.4.13.5-001" "REQ-23501-5.4.13.5-002"]
def mayUseWaitProcedure (s : UnavailabilitySupport) : Bool := s.ue && s.amf

/-- The AMF picks a Maximum Time Offset to spread signalling; the UE replaces
any previous value for the RAT type and PLMN. -/
@[req "REQ-23501-5.4.13.5-003" "REQ-23501-5.4.13.5-004"]
def WaitState.receive (w : WaitState) (offset : Option Nat) : WaitState :=
  { w with maximumTimeOffset := offset.or w.maximumTimeOffset }

/-- The UE announces the loss of coverage a random time (within the offset)
early, and waits a random time within the offset after coverage returns. -/
@[req "REQ-23501-5.4.13.5-005"]
def announceTime (loss random : Nat) (w : WaitState) : Nat :=
  loss - random % (w.maximumTimeOffset.getD 0 + 1)

/-- While the wait timer runs the UE initiates no NAS signalling, unless paged,
with a pending emergency service, or when entering a TAI outside the RA. -/
@[req "REQ-23501-5.4.13.5-006" "REQ-23501-5.4.13.5-007"]
def mayInitiateNas (w : WaitState) (now : Nat) (paged emergency outsideRa : Bool) : Bool :=
  paged || emergency || outsideRa || match w.waitUntil with
    | some t => decide (t ≤ now)
    | none => true

/-! ## Clause 5.4.14: UE-satellite-UE communication -/

/-- Where the UPFs of an IMS session are. -/
structure ImsPath where
  /-- PSA UPF keeping the UE IP address, on the ground. -/
  groundPsa : Nat
  /-- UL CL/BP and local PSA on board the satellite. -/
  onboard : Option Nat
  deriving DecidableEq, Repr

/-- The anchor is a ground UPF for the whole IMS session; the satellite UPF only
acts as UL CL/BP and local PSA for the IMS user plane, and moves with the
acknowledged switch to a target satellite. -/
@[req "REQ-23501-5.4.14.1-001" "REQ-23501-5.4.14.1-002" "REQ-23501-5.4.14.1-003"
  "REQ-23501-5.4.14.3-001"]
def ImsPath.switchSatellite (p : ImsPath) (target : Nat) (afAcknowledged : Bool) : ImsPath :=
  if afAcknowledged then { p with onboard := some target } else p

theorem switch_keeps_anchor (p t a) : (ImsPath.switchSatellite p t a).groundPsa = p.groundPsa := by
  unfold ImsPath.switchSatellite; split <;> rfl

end FiveGLean.TS23501.Mobility
