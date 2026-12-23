/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Ntn
import FiveGLean.TS36300.Sidelink

/-!
# TS 36.300 clauses 23.21 and 24: non-terrestrial networks and the 5GC connected ng-eNB

The NTN rules shared with NR (transmission preconditions, HARQ reuse, coarse location and the
choice of a core network node in the right country) come from the TS 38.300 brick.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec
open FiveGLean.TS38300 (NtnSync ntnMayTransmit HarqMode mayReschedule coarseLocation
  amfCountryAction)

/-! ## Timing and synchronisation (23.21.1, 23.21.2) -/

/-- BL, coverage enhanced and NB-IoT UEs apply the pre-compensation segment by segment of an
uplink transmission. -/
@[req "REQ-36300-23.21.1-001"]
def segmentTa (initial drift : Nat) (segments : Nat) : List Nat :=
  (List.range segments).map fun i => initial + i * drift

theorem one_value_per_segment (a d n : Nat) : (segmentTa a d n).length = n := by
  simp [segmentTa]

/-- One satellite should carry the same identifier in all SIBs as seen at one time. -/
@[req "REQ-36300-23.21.1-002"]
def ConsistentSatelliteIds (perSib : List (Nat × Nat)) : Prop :=
  ∀ a ∈ perSib, ∀ b ∈ perSib, a.1 = b.1 → a.2 = b.2

/-- The network gives an offset when downlink and uplink frames are not aligned at the eNB. -/
@[req "REQ-36300-23.21.2.1-001"]
def frameAlignmentOffset (dlFrame ulFrame : Int) : Option Int :=
  FiveGLean.TS38300.frameOffset dlFrame ulFrame

/-- A HARQ process may be used again before one round trip when feedback is disabled or mode B
is configured; PUR transmissions ignore the HARQ mode. -/
@[req "REQ-36300-23.21.2.1-002" "REQ-36300-23.21.2.1-003" "REQ-36300-23.21.2.1-004"
  "REQ-36300-23.21.2.1-005"]
def mayReuseHarq (isPur : Bool) (m : HarqMode) (elapsed rtt : Nat) : Bool :=
  if isPur then mayReschedule .feedback elapsed rtt else mayReschedule m elapsed rtt

theorem pur_waits_rtt (m : HarqMode) (e r : Nat) (h : e < r) : mayReuseHarq true m e r = false := by
  simp [mayReuseHarq, FiveGLean.TS38300.feedback_waits_rtt e r h]

/-! ## Valid position and ephemeris (23.21.2.2) -/

structure NtnUe where
  sync : NtnSync
  /-- The uplink transmissions extension is active. -/
  extension : Bool := false
  gnssAcquisitionOn : Bool := false
  connected : Bool := true
  deriving DecidableEq, Repr

/-- An extension lets the UE keep transmitting with an old position; ephemeris and common TA
are always needed. -/
def NtnUe.effective (u : NtnUe) : NtnSync :=
  { u.sync with gnssValid := u.sync.gnssValid || u.extension }

@[req "REQ-36300-23.21.2.2-001" "REQ-36300-23.21.2.2-002" "REQ-36300-23.21.2.2-003"
  "REQ-36300-23.21.2.2-004"]
def NtnUe.mayTransmit (u : NtnUe) : Bool := ntnMayTransmit u.effective

theorem no_ephemeris_no_transmission (u : NtnUe) (h : u.sync.ephemerisValid = false) :
    u.mayTransmit = false := by
  simp [NtnUe.mayTransmit, NtnUe.effective, ntnMayTransmit, h]

theorem old_position_blocks_without_extension (u : NtnUe) (hg : u.sync.gnssValid = false)
    (he : u.extension = false) : u.mayTransmit = false := by
  simp [NtnUe.mayTransmit, NtnUe.effective, ntnMayTransmit, hg, he]

/-- Connected UEs keep updating their compensation and read the broadcast parameters again once
the ephemeris and common TA are old. -/
@[req "REQ-36300-23.21.2.2-005" "REQ-36300-23.21.2.2-006"]
def NtnUe.reacquire (u : NtnUe) (broadcastRead : Bool) : NtnUe :=
  if broadcastRead then
    { u with sync := { u.sync with ephemerisValid := true, commonTaValid := true } }
  else u

/-- An outdated position without extension and without an acquisition sends the UE to idle; a
failed acquisition does the same. -/
@[req "REQ-36300-23.21.2.2-007" "REQ-36300-23.21.2.2-008"]
def NtnUe.onPosition (u : NtnUe) (acquisitionFailed : Bool) : NtnUe :=
  if !u.sync.gnssValid && !u.extension && (acquisitionFailed || !u.gnssAcquisitionOn) then
    { u with connected := false }
  else u

theorem extension_keeps_connected (u : NtnUe) (f : Bool) (h : u.extension = true) :
    u.onPosition f = u := by
  simp [NtnUe.onPosition, h]

/-- After a successful acquisition the UE reports how long the position remains valid, and may
be configured to report its timing advance. -/
@[req "REQ-36300-23.21.2.2-009" "REQ-36300-23.21.2.2-010"]
def validityReport (remaining : Nat) (taConfigured : Bool) (ta : Nat) : Nat × Option Nat :=
  (remaining, if taConfigured then some ta else none)

/-! ## Discontinuous coverage and mobility (23.21.3, 23.21.4) -/

/-- A payload on a non geostationary orbit moves its coverage, so a UE may find itself without
coverage; the eNB may then ask for the release of its context. -/
@[req "REQ-36300-23.21.3-001" "REQ-36300-23.21.3-002" "REQ-36300-23.21.3-003"]
def releaseForDiscontinuity (coveredAt : Nat → Bool) (now : Nat) : Bool := !coveredAt now

/-- The cell broadcasts several TACs per PLMN; the network may update UEs on removal and the UE
may check. -/
@[req "REQ-36300-23.21.4.1-001" "REQ-36300-23.21.4.1-002" "REQ-36300-23.21.4.1-003"]
def removedTacs (before after : List Nat) : List Nat := before.filter fun t => !after.contains t

/-- A quasi earth fixed cell may broadcast when it stops serving, so the UE can start
measuring neighbours before. -/
@[req "REQ-36300-23.21.4.1-004" "REQ-36300-23.21.4.1-005"]
def mayMeasureEarly (stopTime : Option Nat) (now lead : Nat) : Bool :=
  stopTime.any fun t => t ≤ now + lead

/-- Payload assistance helps redirect from terrestrial to NTN, and from IoT NTN to NR NTN. -/
structure NtnAssistance where
  ephemeris : Option Nat
  carrierFrequency : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-23.21.4.1-006" "REQ-36300-23.21.4.1-007" "REQ-36300-23.21.4.1-008"]
def candidateCarriers (assistance : List NtnAssistance) : List Nat :=
  assistance.filterMap (·.carrierFrequency)

inductive NtnTrigger where | a4 | timeBased | locationBased
  deriving DecidableEq, Repr

/-- The further conditional handover triggers of NTN. -/
@[req "REQ-36300-23.21.4.2-001" "REQ-36300-23.21.4.2-002" "REQ-36300-23.21.4.2-003"
  "REQ-36300-23.21.4.2-004"]
def ntnTriggers : List NtnTrigger := [.a4, .timeBased, .locationBased]

/-- Time and location conditions may be configured without a measurement one. -/
@[req "REQ-36300-23.21.4.2-005"]
def choValid (triggers : List NtnTrigger) : Bool := !triggers.isEmpty

/-- With a time based condition the source starts early forwarding in view of the time given to
the UE, and may send the parameters to the target. -/
@[req "REQ-36300-23.21.4.2-006" "REQ-36300-23.21.4.2-007"]
def earlyForwardingAt (indicated : Option Nat) (lead now : Nat) : Bool :=
  indicated.any fun t => t ≤ now + lead

/-- Networks may broadcast neighbour assistance; time based measurement start serves feeder
link switch over. -/
@[req "REQ-36300-23.21.4.3-001" "REQ-36300-23.21.4.3-002"]
def startsMeasuring (assistanceBroadcast : Bool) (switchTime : Option Nat) (now : Nat) : Bool :=
  assistanceBroadcast && switchTime.any fun t => t ≤ now

/-! ## Feeder link switch over and signalling (23.21.5 to 23.21.10) -/

/-- A switch over may move connections between eNBs; a hard switch connects one gateway at a
time, so there may be an interruption. -/
@[req "REQ-36300-23.21.5.2-001" "REQ-36300-23.21.5.2-002"]
def hardSwitch (current target : Nat) : List (Option Nat) :=
  FiveGLean.TS38300.hardSwitchover current target

theorem hard_switch_has_gap (a b : Nat) : none ∈ hardSwitch a b := by
  simp [hardSwitch, FiveGLean.TS38300.hardSwitchover]

/-- The mapping of location to TAI may be configured or left to implementation; an eNB that
knows the location may send the TAI to the MME. -/
@[req "REQ-36300-23.21.6-001" "REQ-36300-23.21.6-002"]
def taiToMme (mapping : List (Nat × Nat)) (location : Option Nat) : Option Nat :=
  location.bind fun l => mapping.lookup l

/-- A UE in another country than the MME serves is moved by S1 handover (BL and coverage
enhanced UEs) or has its context release requested. -/
@[req "REQ-36300-23.21.7-001" "REQ-36300-23.21.7-002"]
def mmeCountryAction (ueCountry mmeCountry : Nat) (coverageUe : Bool) : Option String :=
  amfCountryAction ueCountry mmeCountry coverageUe

theorem same_country_stays (c : Nat) (b : Bool) : mmeCountryAction c c b = none := by
  simp [mmeCountryAction, FiveGLean.TS38300.same_country_no_action]

/-- O&M gives the eNB the NTN parameters of the list of TS 38.300. -/
@[req "REQ-36300-23.21.8-001"]
def ntnParameters (serving : FiveGLean.TS38300.Ephemeris) (epoch : Nat) (gateways : List Nat) :
    FiveGLean.TS38300.NtnOam := FiveGLean.TS38300.ntnOam serving epoch gateways

/-- On request the UE reports coarse location; the eNB may ask the MME for the one an NB-IoT UE
gave, and the MME may answer. -/
@[req "REQ-36300-23.21.9-001" "REQ-36300-23.21.9-002" "REQ-36300-23.21.9-003"]
def coarseLocationFromMme (stored : Option (Int × Int)) (requested : Bool) : Option (Int × Int) :=
  if requested then stored else none

theorem coarse_location_needs_request (s : Option (Int × Int)) :
    coarseLocationFromMme s false = none := rfl

/-- A regenerative payload may remove the S1 interface when its eNB must leave an MME. -/
@[req "REQ-36300-23.21.10-001"]
def s1RemovalNeeded (p : FiveGLean.TS38300.Payload) (mmeReachable : Bool) : Bool :=
  FiveGLean.TS38300.ngRemovalNeeded p mmeReachable

/-! ## ng-eNB connected to the 5GC (24) -/

inductive EpcName where | enb | mme
  deriving DecidableEq, Repr

inductive FgcName where | ngEnb | amf
  deriving DecidableEq, Repr

/-- The NB-IoT protocol stacks read with ng-eNB and AMF in place of eNB and MME. -/
@[req "REQ-36300-24.2.1-001" "REQ-36300-24.2.2-001"]
def in5gc : EpcName → FgcName
  | .enb => .ngEnb
  | .mme => .amf

inductive CnType where | epc | fiveGc
  deriving DecidableEq, Repr

/-- Except for NB-IoT the AMF may tell the ng-eNB the target core network type. -/
@[req "REQ-36300-24.5-001"]
def targetCnType (nbIot : Bool) (indication : Option CnType) : Option CnType :=
  if nbIot then none else indication

theorem nb_iot_gets_no_type (t : Option CnType) : targetCnType true t = none := rfl

/-- Paging optimisation applies with the AMF and the ng-eNB. -/
@[req "REQ-36300-24.5-002"]
def ngPaging (p : PagingAttempt) : PagingAttempt := p.next

/-- A high priority access attempt is rejected only under extreme load. -/
@[req "REQ-36300-24.7-001"]
def admitAttempt (highPriority extremeLoad overload : Bool) : Bool :=
  if highPriority then !extremeLoad else !overload && !extremeLoad

theorem high_priority_admitted_under_normal_load (o : Bool) :
    admitAttempt true false o = true := rfl

end FiveGLean.TS36300
