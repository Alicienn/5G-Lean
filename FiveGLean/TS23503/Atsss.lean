/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Atsss

/-!
# TS 23.503 clause 6.1.3.20: access traffic steering, switching and splitting

The stage 2 rules for the MA PDU Session control information, stated over the stage 3 data
types of TS 29.512 clause 4.2.6.2.17 and checked against its functions.

Stage 2 lets a rule with the redundant steering mode carry only one of the two thresholds,
where stage 3 allows both (see AMB-2350301): `stage2Extras_sound` shows that everything
stage 2 allows is valid in stage 3, and `stage3_redundant_more_permissive` the difference.
-/

namespace FiveGLean.TS23503.Atsss

open FiveGLean.Spec
open FiveGLean.TS29512

/-! ## Application descriptors -/

/-- ATSSS is an optional feature of the UE and 5GC. The PCF takes the OS identifiers from
the policy data of the UDR, or else from the PEI, to build the application descriptors,
which may be several. -/
@[req "REQ-23503-6.1.3.20-001" "REQ-23503-6.1.3.20-002" "REQ-23503-6.1.3.20-003"
  "REQ-23503-6.1.3.20-004"]
def osIds (udr peiDerived : List String) : List String :=
  if udr.isEmpty then peiDerived else udr

/-- Stage 3 builds its descriptors from the same choice of OS identifiers. -/
theorem descriptor_uses_osIds (a : String) (udr pei : List String)
    (f : String → String → String) :
    appDescriptorFor (some a) udr pei f = (osIds udr pei).map (f · a) := rfl

/-! ## Thresholds and indicators of a steering mode -/

/-- The thresholds and indicator of stage 2: fixed split load balancing and priority based
steering may have an RTT and a packet loss threshold, redundant steering one of them or a
primary access; load balancing may have one of the two indicators. -/
@[req "REQ-23503-6.1.3.20-005" "REQ-23503-6.1.3.20-006" "REQ-23503-6.1.3.20-007"
  "REQ-23503-6.1.3.20-008"]
-- see AMB-2350301
def stage2Extras (m : SteeringMode) : Bool :=
  let thresholds := m.rttThres.isSome || m.plrThres.isSome
  let indicator := m.steerModeInd.all fun i =>
    m.steerModeValue == .loadBalancing && (i == "AUTO_LOAD_BALANCE" || i == "UE_ASSISTANCE")
  let allowed := match m.steerModeValue with
    | .loadBalancing => !thresholds || m.steerModeInd.isNone
    | .priorityBased => true
    | .redundant => !(m.rttThres.isSome && m.plrThres.isSome)
    | _ => !thresholds
  indicator && allowed

/-- The redundant mode has at most one of the two thresholds. -/
@[req "REQ-23503-6.1.3.20-009"]
theorem redundant_one_threshold (m : SteeringMode) (h : stage2Extras m = true)
    (hm : m.steerModeValue = .redundant) : m.rttThres = none ∨ m.plrThres = none := by
  unfold stage2Extras at h
  simp only [hm, Bool.and_eq_true] at h
  cases h1 : m.rttThres <;> cases h2 : m.plrThres <;> simp_all

/-- A steering mode carries at most one indicator, and only with load balancing. -/
@[req "REQ-23503-6.1.3.20-010" "REQ-23503-6.1.3.20-011" "REQ-23503-6.1.3.20-012"]
theorem indicator_load_balancing (m : SteeringMode) (h : stage2Extras m = true) (i : String)
    (hi : m.steerModeInd = some i) :
    m.steerModeValue = .loadBalancing ∧ (i = "AUTO_LOAD_BALANCE" ∨ i = "UE_ASSISTANCE") := by
  unfold stage2Extras at h
  rw [hi] at h
  simp only [Option.all_some, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h.1

/-- With the UE assistance indicator the UE decides the uplink distribution and may ask the
UPF to apply the same in the downlink. -/
@[req "REQ-23503-6.1.3.20-013" "REQ-23503-6.1.3.20-014"]
def downlinkShare (ueAssisted : Bool) (ueRequest : Option Nat) (configured : Nat) : Nat :=
  if ueAssisted then ueRequest.getD configured else configured

theorem downlinkShare_fixed (r : Option Nat) (c : Nat) : downlinkShare false r c = c := rfl

/-- Every stage 2 steering mode information is valid stage 3 information. -/
theorem stage2Extras_sound (m : SteeringMode) (h : stage2Extras m = true) :
    validSteeringExtras m = true := by
  unfold stage2Extras at h
  unfold validSteeringExtras
  cases hm : m.steerModeValue <;> cases h1 : m.rttThres <;> cases h2 : m.plrThres <;>
    cases hi : m.steerModeInd <;> simp_all

/-- Stage 3 accepts both thresholds with redundant steering, which stage 2 does not. -/
theorem stage3_redundant_more_permissive :
    ∃ m : SteeringMode, validSteeringExtras m = true ∧ stage2Extras m = false :=
  ⟨{ steerModeValue := .redundant, rttThres := some 10, plrThres := some 1 }, rfl, rfl⟩

/-- The PCF may also give URSP rules for a MA PDU Session; a transport mode goes only with
the MPQUIC functionalities. -/
@[req "REQ-23503-6.1.3.20-015" "REQ-23503-6.1.3.20-016"]
def transportModeApplies : SteerFunctionality → Bool
  | .mpquicUdp | .mpquicIp | .mpquicE => true
  | .mptcp | .atsssLl => false

/-- With "EnATSSS_v3" stage 3 allows a transport mode exactly where stage 2 does. -/
theorem transportMode_coherent (f : Features) (h : f.has "EnATSSS_v3" = true)
    (s : SteerFunctionality) : transportModeAllowed f s = transportModeApplies s := by
  cases s <;> simp [transportModeAllowed, transportModeApplies, h]

/-! ## The "match all" rule -/

/-- The downlink steering modes of ATSSS-LL for each capability group: never redundant, not
smallest delay in the group that has it for MPTCP or MPQUIC only, and only active-standby in
the group that is active-standby in both directions. -/
@[req "REQ-23503-6.1.3.20-017" "REQ-23503-6.1.3.20-018" "REQ-23503-6.1.3.20-019"
  "REQ-23503-6.1.3.20-020"]
def stage2Downlink : NonMultipathCase → SteerModeValue → Bool
  | _, .redundant => false
  | .extendedDlModes, m => m != .smallestDelay
  | .asModeUl, _ => true
  | .asModeDlUl, m => m == .activeStandby
  | .basic, _ => true

/-- The uplink modes: any but redundant for the group with any mode in both directions,
active-standby otherwise. The rule has the lowest precedence and a "match all" template. -/
@[req "REQ-23503-6.1.3.20-021" "REQ-23503-6.1.3.20-022" "REQ-23503-6.1.3.20-027"]
def stage2Uplink : NonMultipathCase → SteerModeValue → Bool
  | _, .redundant => false
  | .basic, _ => true
  | _, m => m == .activeStandby

theorem never_redundant (c : NonMultipathCase) :
    stage2Downlink c .redundant = false ∧ stage2Uplink c .redundant = false := by
  cases c <;> exact ⟨rfl, rfl⟩

/-- With "EnATSSS_v2" stage 3 allows the same downlink modes as stage 2. -/
theorem downlink_coherent (f : Features) (h : f.has "EnATSSS_v2" = true)
    (c : NonMultipathCase) (m : SteerModeValue) :
    downlinkModeAllowed f c m = stage2Downlink c m := by
  cases c <;> cases m <;> simp [downlinkModeAllowed, stage2Downlink, h]

/-- With "EnATSSS_v2" stage 3 allows the same uplink modes as stage 2. -/
theorem uplink_coherent (f : Features) (h : f.has "EnATSSS_v2" = true)
    (c : NonMultipathCase) (m : SteerModeValue) :
    uplinkModeAllowed f c m = stage2Uplink c m := by
  cases c <;> cases m <;> simp [uplinkModeAllowed, stage2Uplink, h]

/-- The other cases: the functionality of the "match all" rule, among those the session
supports; MPQUIC-IP, MPQUIC-E or ATSSS-LL, the latter with any mode it supports or only
active-standby. -/
@[req "REQ-23503-6.1.3.20-023" "REQ-23503-6.1.3.20-024" "REQ-23503-6.1.3.20-025"
  "REQ-23503-6.1.3.20-026"]
def matchAllFunctionality (supported : List SteerFunctionality) (f : SteerFunctionality) :
    Bool :=
  (f == .mpquicIp || f == .mpquicE || f == .atsssLl) && supported.contains f

theorem matchAll_supported (s : List SteerFunctionality) (f : SteerFunctionality)
    (h : matchAllFunctionality s f = true) : f ∈ s := by
  simp only [matchAllFunctionality, Bool.and_eq_true, List.contains_iff_mem] at h
  exact h.2

end FiveGLean.TS23503.Atsss
