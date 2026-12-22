/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.MultiUsim

/-!
# TS 23.501: Disaster Roaming, RedCap, WLAN offload, satellite backhaul
(clauses 5.40 to 5.43)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clause 5.40: Disaster Roaming -/

/-- The conditions under which a UE may attempt Disaster Roaming. -/
structure DisasterContext where
  noAllowablePlmn : Bool
  connectedOverNon3Gpp : Bool
  serviceViaEpdg : Bool
  ueSupports : Bool
  enabledByHplmn : Bool
  accepted : Bool
  deriving DecidableEq, Repr

@[req "REQ-23501-5.40.1-001" "REQ-23501-5.40.1-002" "REQ-23501-5.40.1-003"
  "REQ-23501-5.40.1-004"]
def mayAttempt (c : DisasterContext) : Bool :=
  c.noAllowablePlmn && !c.connectedOverNon3Gpp && !c.serviceViaEpdg && c.ueSupports &&
    c.enabledByHplmn && c.accepted

@[req "REQ-23501-5.40.1-005" "REQ-23501-5.40.1-006" "REQ-23501-5.40.1-007"
  "REQ-23501-5.40.2-001"]
theorem attempt_needs_hplmn (c) (h : mayAttempt c = true) :
    c.enabledByHplmn = true ∧ c.ueSupports = true ∧ c.accepted = true := by
  simp only [mayAttempt, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.1.1.2, h.2⟩

/-- A registered disaster roamer deregisters when disabled. -/
@[req "REQ-23501-5.40.2-002"]
def mustDeregister (registeredForDisaster enabled : Bool) : Bool :=
  registeredForDisaster && !enabled

/-- The lists of PLMNs used in Disaster Condition: the HPLMN list, and the
VPLMN's when the HPLMN marks it applicable. -/
structure PlmnLists where
  home : List Nat := []
  visited : List Nat := []
  visitedApplicable : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23501-5.40.2-003" "REQ-23501-5.40.2-004" "REQ-23501-5.40.2-005"
  "REQ-23501-5.40.2-006"]
def PlmnLists.usable (l : PlmnLists) : List Nat :=
  if l.visitedApplicable then l.home ++ l.visited else l.home

theorem visited_needs_hplmn (l : PlmnLists) (h : l.visitedApplicable = false) : l.usable = l.home := by
  simp [PlmnLists.usable, h]

/-- The HPLMN updates the configuration once the UE indicated MINT support. -/
@[req "REQ-23501-5.40.2-007" "REQ-23501-5.40.7.2-003"]
def mayUpdateConfiguration (mintSupport : Bool) : Bool := mintSupport

/-- The AMF tells AUSF, UDM and SMF; the serving PLMN has roaming interfaces to
the HPLMN. -/
@[req "REQ-23501-5.40.4-001" "REQ-23501-5.40.4-002" "REQ-23501-5.40.4-003"]
def disasterIndication (disasterRoaming : Bool) : Option String :=
  if disasterRoaming then some "Disaster Roaming service" else none

/-- After the condition ends the UE selects a PLMN, possibly the former one, or
the UDM triggers return by deregistration. -/
@[req "REQ-23501-5.40.5-001" "REQ-23501-5.40.5-002"]
def onConditionEnd (triggeredByUdm : Bool) : String :=
  if triggeredByUdm then "deregister" else "plmn-selection"

/-- Waiting ranges spread arrivals and returns; the registration waits a value in
the range. -/
@[req "REQ-23501-5.40.6-001" "REQ-23501-5.40.6-002" "REQ-23501-5.40.6-003"]
structure WaitRanges where
  plmns : List Nat
  roaming : Nat × Nat
  return_ : Nat × Nat
  deriving DecidableEq, Repr

def waitTime (r : Nat × Nat) (draw : Nat) : Nat := r.1 + draw % (r.2 - r.1 + 1)

theorem waitTime_in_range (r : Nat × Nat) (d : Nat) (h : r.1 ≤ r.2) :
    r.1 ≤ waitTime r d ∧ waitTime r d ≤ r.2 := by
  have := Nat.mod_lt d (Nat.succ_pos (r.2 - r.1))
  unfold waitTime
  constructor
  · exact Nat.le_add_right _ _
  · have : d % (r.2 - r.1 + 1) ≤ r.2 - r.1 := Nat.le_of_lt_succ this
    omega

/-- Disaster Roaming in EPS needs its own HPLMN indication. -/
@[req "REQ-23501-5.40.7.2-001" "REQ-23501-5.40.7.2-002"]
def mayAttemptEps (enabledInEps : Bool) (c : DisasterContext) : Bool := enabledInEps && mayAttempt c

/-- The EPS information provided includes the PLMN list and the wait ranges. -/
@[req "REQ-23501-5.40.7.3-001" "REQ-23501-5.40.7.3-002" "REQ-23501-5.40.7.3-003"]
def epsInformation (r : WaitRanges) : WaitRanges := r

/-! ## Clause 5.41: RedCap -/

inductive RedCap where
  | redCap
  | eRedCap
  deriving DecidableEq, Repr

/-- The UE indicates the capability at RRC setup, NG-RAN passes it to the AMF,
which stores it as the RAT type towards SMSF, SMF, CHF and a target AMF; it
follows a change of radio capability. -/
@[req "REQ-23501-5.41-001" "REQ-23501-5.41-002" "REQ-23501-5.41-003" "REQ-23501-5.41-004"]
def ratType : Option RedCap → String
  | some .redCap => "NR RedCap"
  | some .eRedCap => "NR eRedCap"
  | none => "NR"

@[req "REQ-23501-5.41-005" "REQ-23501-5.41-006" "REQ-23501-5.41-007"]
def indicationAfterCapabilityChange (_old new : Option RedCap) : Option RedCap := new

/-! ## Clause 5.42: non-seamless WLAN offload -/

/-- A UE on WLAN routes some flows without the 5GC, also while connected to the
5GC by another access, N3IWF, ePDG or a trusted gateway. -/
@[req "REQ-23501-5.42-001" "REQ-23501-5.42-009" "REQ-23501-5.42-010" "REQ-23501-5.42-011"]
def offload (flow : Nat) (offloaded : List Nat) : String :=
  if offloaded.contains flow then "wlan-direct" else "via-5gc"

/-- A WLAN may connect to several PLMNs or SNPNs over SWa'; a roaming UE picks
one with a decorated NAI towards its HPLMN or Credentials Holder. -/
@[req "REQ-23501-5.42-002" "REQ-23501-5.42-003" "REQ-23501-5.42-004"]
def decoratedNai (home selected user : Nat) : Nat × Nat × Nat := (selected, home, user)

@[req "REQ-23501-5.42-005" "REQ-23501-5.42-006" "REQ-23501-5.42-007" "REQ-23501-5.42-008"]
def needsDecoration (connected : List Nat) (holder selected : Nat) : Bool :=
  connected.contains selected && selected != holder

/-! ## Clause 5.43: satellite backhaul -/

/-- UPFs may run on satellites for edge computing or local switching. -/
@[req "REQ-23501-5.43.1-001" "REQ-23501-5.43.1-002" "REQ-23501-5.43.1-003"]
structure SatelliteBackhaul where
  geo : Bool
  dynamic : Bool
  satelliteId : Option Nat
  onboardUpf : Bool
  deriving DecidableEq, Repr

/-- The PCF may adapt URSP rules to GEO backhaul; the AMF reports the category and
the GEO satellite ID, and its changes, to the SMF. -/
@[req "REQ-23501-5.43.2-001" "REQ-23501-5.43.2-002" "REQ-23501-5.43.2-003"
  "REQ-23501-5.43.4-001"]
def reportSatellite (old new : Option Nat) : Option Nat := if old == new then none else new

/-- UE to UE traffic switches on board, or between satellite UPFs over N19 or
N6, with group level N4 rules. -/
@[req "REQ-23501-5.43.3.1-001" "REQ-23501-5.43.3.1-002" "REQ-23501-5.43.3.1-003"
  "REQ-23501-5.43.3.2-001"]
def localPath (sameSatellite connectable : Bool) : Option String :=
  if sameSatellite then some "local-switch" else if connectable then some "N19-or-N6" else none

/-- The SMF activates local switching from an AF request or destination addresses
reported by the ground PSA UPF, inserting UL CL or BP and local PSA on the
satellite, with 5G VN rules for group members. -/
@[req "REQ-23501-5.43.3.2-002" "REQ-23501-5.43.3.3-001" "REQ-23501-5.43.3.3-002"
  "REQ-23501-5.43.3.3-003"]
def activateLocalSwitch (afRequest reportedAddresses allowedDnai : Bool) : Bool :=
  (afRequest || reportedAddresses) && allowedDnai

@[req "REQ-23501-5.43.3.3-004" "REQ-23501-5.43.3.3-005" "REQ-23501-5.43.3.3-006"
  "REQ-23501-5.43.3.3-007"]
def ulClRoute (targets : List Nat) (destination : Nat) : String :=
  if targets.contains destination then "local-psa" else "session-psa"

theorem ulClRoute_target (t d) (h : d ∈ t) : ulClRoute t d = "local-psa" := by
  simp [ulClRoute, h]

@[req "REQ-23501-5.43.3.3-008" "REQ-23501-5.43.3.3-009"]
def vnForwardingOnLocalPsa (sameGroup : Bool) : Bool := sameGroup

/-- With dynamic backhaul delay is monitored, on PCF policy or AF request. -/
@[req "REQ-23501-5.43.5-001" "REQ-23501-5.43.5-002" "REQ-23501-5.43.5-003"]
def monitorDelay (dynamic pcfPolicy afRequest : Bool) : Bool := dynamic && (pcfPolicy || afRequest)

end FiveGLean.TS23501.Operations
