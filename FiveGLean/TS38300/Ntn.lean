/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Relay

/-!
# TS 38.300 clauses 16.13 and 16.14: RedCap and non-terrestrial networks
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## RedCap (16.13) -/

/-- Dedicated random access configurations identify (e)RedCap UEs at MSG1 or MSGA. -/
@[req "REQ-38300-16.13.3-001" "REQ-38300-16.13.3-002"]
def raConfigFor (redCap eRedCap : Option Nat) (common : Nat) (isERedCap : Bool) : Nat :=
  if isERedCap then eRedCap.getD common else redCap.getD common

/-- A stationarity criterion may be configured; the UE reports when the relaxation status
changes. -/
@[req "REQ-38300-16.13.4-001"]
def stationaryReport (previous current : Bool) : Option Bool :=
  if previous != current then some current else none

/-- With a RedCap initial UL BWP and NUL selected, only that BWP is used for RACH (or CG-SDT). -/
@[req "REQ-38300-16.13.5-001"]
def redCapRachBwp (redCapBwp : Option Nat) (initialBwp : Nat) (nul : Bool) : Nat :=
  if nul then redCapBwp.getD initialBwp else initialBwp

theorem redcap_bwp_used (r i : Nat) : redCapRachBwp (some r) i true = r := rfl

/-- Several NCD-SSBs may be configured with at most one SSB per BWP; NCD-SSB serves RLM, BFD,
RRM and RA selection in a BWP without CD-SSB, and SDT in such an initial BWP. -/
@[req "REQ-38300-16.13.5-002" "REQ-38300-16.13.5-003" "REQ-38300-16.13.5-004"]
def measurementSsb (bwpHasCdSsb : Bool) (ncdSsb : Option Nat) (cdSsb : Nat) : Option Nat :=
  if bwpHasCdSsb then some cdSsb else ncdSsb

/-! ## NTN architecture and timing (16.14.1, 16.14.2) -/

/-- Kinds of NTN payload. -/
inductive Payload where
  | transparent
  | regenerative
  deriving DecidableEq, Repr

/-- Feeder links: a gateway may serve several payloads and a payload several gateways; a
regenerative payload may have inter-satellite links. -/
@[req "REQ-38300-16.14.1-001" "REQ-38300-16.14.1-002" "REQ-38300-16.14.1-003"]
def islAllowed (p : Payload) (links : List (Nat × Nat)) : Bool :=
  p == .regenerative || links.isEmpty

/-- When DL and UL frame timing are not aligned at the gNB, an offset is provided. -/
@[req "REQ-38300-16.14.2.1-001"]
def frameOffset (dlFrame ulFrame : Int) : Option Int :=
  if dlFrame = ulFrame then none else some (ulFrame - dlFrame)

/-- HARQ operation options in NTN. -/
inductive HarqMode where
  | feedback
  | disabledFeedback
  | modeB
  deriving DecidableEq, Repr

/-- When a HARQ process may be scheduled again: not before one HARQ RTT, unless feedback is
disabled or mode B is used. -/
@[req "REQ-38300-16.14.2.1-002" "REQ-38300-16.14.2.1-003" "REQ-38300-16.14.2.1-004"]
def mayReschedule (m : HarqMode) (elapsed rtt : Nat) : Bool :=
  match m with
  | .feedback => rtt ≤ elapsed
  | _ => true

theorem feedback_waits_rtt (e r : Nat) (h : e < r) : mayReschedule .feedback e r = false := by
  simp [mayReschedule]; omega

/-- UE knowledge needed to synchronise with an NTN cell. -/
structure NtnSync where
  gnssValid : Bool
  ephemerisValid : Bool
  commonTaValid : Bool
  deriving DecidableEq, Repr

/-- Without valid GNSS position, ephemeris and common TA the UE neither connects nor
transmits. -/
@[req "REQ-38300-16.14.2.2-001" "REQ-38300-16.14.2.2-004"]
def ntnMayTransmit (s : NtnSync) : Bool := s.gnssValid && s.ephemerisValid && s.commonTaValid

theorem no_transmit_without_gnss (e c : Bool) : ntnMayTransmit ⟨false, e, c⟩ = false := rfl

/-- The UE computes the round-trip time to the reference point from its position, the ephemeris
and common TA, and pre-compensates TA; it pre-compensates the service link Doppler shift. -/
@[req "REQ-38300-16.14.2.2-002"]
def preCompensatedTa (serviceRtt commonRtt : Nat) : Nat := serviceRtt + commonRtt

@[req "REQ-38300-16.14.2.2-003"]
def preCompensatedFrequency (carrier serviceDoppler : Int) : Int := carrier - serviceDoppler

/-- In connected mode TA and frequency compensation are continuously updated, and TA may be
reported. -/
@[req "REQ-38300-16.14.2.2-005" "REQ-38300-16.14.2.2-006"]
def updateTa (current new : Nat) (report : Bool) : Nat × Option Nat :=
  (new, if report && new != current then some new else none)

/-! ## NTN mobility (16.14.3) -/

/-- Several TACs per PLMN may be broadcast; a change in SI is under network control and need not be
synchronous with beam illumination. -/
@[req "REQ-38300-16.14.3.1-001" "REQ-38300-16.14.3.1-002"]
def tacsOfCell (perPlmn : List (Nat × List Nat)) (plmn : Nat) : List Nat :=
  (perPlmn.lookup plmn).getD []

/-- Information to help TN/NTN mobility: TN coverage in SIB25, NTN payload assistance for
redirection, redirection to TN, and assistance for IoT NTN selection. -/
@[req "REQ-38300-16.14.3.1-003" "REQ-38300-16.14.3.1-004" "REQ-38300-16.14.3.1-005"
  "REQ-38300-16.14.3.1-006"]
def redirectionTarget (fromNtn : Bool) (tnCovered : Bool) : String :=
  if fromNtn && tnCovered then "TN" else "NTN"

/-- Mobility between gNBs of payloads in different orbits may be supported. -/
@[req "REQ-38300-16.14.3.2.1-001"]
def orbitHandoverSupported (supported : Bool) (sourceOrbit targetOrbit : Nat) : Bool :=
  supported || sourceOrbit == targetOrbit

/-- NTN (and ATG) conditional handover triggers beyond the NR ones. -/
inductive ExtraChoTrigger where
  | a4
  | timeBased
  | locationBased
  deriving DecidableEq, Repr

@[req "REQ-38300-16.14.3.2.2-001" "REQ-38300-16.14.3.2.2-002" "REQ-38300-16.14.3.2.2-003"
  "REQ-38300-16.14.3.2.2-004"]
def ntnChoTriggers : List ExtraChoTrigger := [.a4, .timeBased, .locationBased]

/-- Time or location conditions may be independent of the RRM one; the source signals them to the
target and takes the time into account for early forwarding. -/
@[req "REQ-38300-16.14.3.2.2-005" "REQ-38300-16.14.3.2.2-006" "REQ-38300-16.14.3.2.2-007"]
def earlyForwardingStart (indicatedTime : Option Nat) (lead now : Nat) : Bool :=
  indicatedTime.any fun t => t ≤ now + lead

/-- Up to seven SMTCs for IDLE and INACTIVE UEs on Earth-fixed cells, serving cell included;
down-selection by closest reference locations, which the UE may report; time-based initiation
serves feeder link switching. -/
@[req "REQ-38300-16.14.3.3-001" "REQ-38300-16.14.3.3-002" "REQ-38300-16.14.3.3-003"]
def selectSmtcs (distances : List (Nat × Nat)) (n : Nat) : List Nat :=
  ((distances.mergeSort fun a b => a.2 ≤ b.2).take (min n 7)).map (·.1)

theorem at_most_seven_smtcs (d : List (Nat × Nat)) (n : Nat) : (selectSmtcs d n).length ≤ 7 := by
  simp [selectSmtcs]; omega

/-- Feeder link switch-over may move UEs between gNBs; a hard switch connects one gateway at a
time, so the link may be interrupted. -/
@[req "REQ-38300-16.14.4.2-001" "REQ-38300-16.14.4.2-002"]
def hardSwitchover (current target : Nat) : List (Option Nat) := [some current, none, some target]

/-! ## Location, AMF selection, O&M data (16.14.5 - 16.14.14) -/

/-- The mapping of location to TAI may be configured; the gNB may give the TAI in ULI; the AMF may
give the MBS broadcast service area as cell IDs, TAIs or intended areas. -/
@[req "REQ-38300-16.14.5-001" "REQ-38300-16.14.5-002" "REQ-38300-16.14.5-003"
  "REQ-38300-16.14.5-004"]
def taiOfLocation (mapping : List (Nat × Tai)) (location : Option Nat) : Option Tai :=
  location.bind fun l => List.lookup l mapping

/-- A connected UE in another country than the AMF serves should be moved: NG handover or a
context release request; the 5GC may verify the location. -/
@[req "REQ-38300-16.14.6-001" "REQ-38300-16.14.6-002"]
def amfCountryAction (ueCountry amfCountry : Nat) (handoverPossible : Bool) : Option String :=
  if ueCountry == amfCountry then none
  else some (if handoverPossible then "NG handover" else "UE Context Release Request")

theorem same_country_no_action (c : Nat) (h : Bool) : amfCountryAction c c h = none := by
  simp [amfCountryAction]

/-- Ephemeris formats of O&M data. -/
inductive Ephemeris where
  | stateVector (position velocity : Int × Int × Int)
  | orbital (semiMajorAxis eccentricity argPeriapsis raan inclination meanAnomaly : Int)
  deriving DecidableEq, Repr

/-- NTN data from O&M to the gNB: serving (and neighbour) ephemeris, provided regularly or on
demand, in position/velocity or orbital format, with epoch time (J2000.0) and gateway
locations. -/
structure NtnOam where
  serving : Ephemeris
  neighbours : List Ephemeris := []
  epoch : Nat
  gateways : List Nat
  tnAreas : List (Nat × Nat) := []
  deriving DecidableEq, Repr

@[req "REQ-38300-16.14.7-001" "REQ-38300-16.14.7-002" "REQ-38300-16.14.7-003"
  "REQ-38300-16.14.7-004"]
def ephemerisFormats : List String := ["position and velocity", "orbital elements"]

@[req "REQ-38300-16.14.7-005" "REQ-38300-16.14.7-006" "REQ-38300-16.14.7-007"
  "REQ-38300-16.14.7-008"]
def stateOfEphemeris : Ephemeris → Option ((Int × Int × Int) × (Int × Int × Int))
  | .stateVector p v => some (p, v)
  | .orbital .. => none

@[req "REQ-38300-16.14.7-009" "REQ-38300-16.14.7-010" "REQ-38300-16.14.7-011"
  "REQ-38300-16.14.7-012"]
def orbitalElements : Ephemeris → Option (List Int)
  | .orbital a e w o i m => some [a, e, w, o, i, m]
  | .stateVector .. => none

theorem orbital_has_six (e : Ephemeris) (l : List Int) (h : orbitalElements e = some l) :
    l.length = 6 := by
  cases e <;> simp [orbitalElements] at h
  subst h; rfl

@[req "REQ-38300-16.14.7-013" "REQ-38300-16.14.7-014" "REQ-38300-16.14.7-015"
  "REQ-38300-16.14.7-016"]
def ntnOam (serving : Ephemeris) (epoch : Nat) (gateways : List Nat) : NtnOam :=
  { serving, epoch, gateways }

/-- Coarse location: after AS security, on network request, the most significant bits of the GNSS
position (about 2 km). -/
@[req "REQ-38300-16.14.8-001"]
def coarseLocation (securityActive requested : Bool) (gnss : Option (Int × Int)) (step : Int) :
    Option (Int × Int) :=
  if securityActive && requested then
    gnss.map fun p => (p.1 - p.1 % step, p.2 - p.2 % step)
  else none

theorem no_location_before_security (r : Bool) (g : Option (Int × Int)) (s : Int) :
    coarseLocation false r g s = none := rfl

/-- The CN may verify the UE location; the assistance may include satellite ephemeris and common
TA with the epoch. -/
@[req "REQ-38300-16.14.10-001" "REQ-38300-16.14.10-002"]
def verificationAssistance (ephemeris : Ephemeris) (commonTa epoch : Nat) :
    Ephemeris × Nat × Nat := (ephemeris, commonTa, epoch)

/-- MBS broadcast in NTN: the intended service area may be in the USD; a UE inside it may start the
broadcast MRB and prioritise the frequency, and stop on leaving. -/
@[req "REQ-38300-16.14.12-001" "REQ-38300-16.14.12-002" "REQ-38300-16.14.12-003"]
def ntnBroadcastActive (serviceArea : List Nat) (position : Nat) : Bool :=
  serviceArea.contains position

/-- A regenerative payload that must leave an AMF may remove the NG interface. -/
@[req "REQ-38300-16.14.14-001"]
def ngRemovalNeeded (p : Payload) (amfReachableByEphemeris : Bool) : Bool :=
  p == .regenerative && !amfReachableByEphemeris

theorem transparent_never_removes (b : Bool) : ngRemovalNeeded .transparent b = false := rfl

end FiveGLean.TS38300
