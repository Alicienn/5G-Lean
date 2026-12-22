/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Selection

/-!
# TS 23.401 clauses 4.3.12 and 4.3.14: emergency, restricted operator services and location

IMS emergency bearer services, eCall Only Mode, Restricted Local Operator Services and the
last known location.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Emergency attach (clauses 4.3.12.1 to 4.3.12.3) -/

/-- Local regulation and operator policy decide whether limited service state UEs get
emergency attach; they attach and then request a PDN connection, being authenticated or not. -/
@[req "REQ-23401-4.3.12.1-001" "REQ-23401-4.3.12.1-002" "REQ-23401-4.3.12.1-003"]
def emergencyAttachAllowed (limitedService regulationAllows : Bool) : Bool :=
  !limitedService || regulationAllows

/-- Emergency configuration data of the MME: the emergency APN, maybe a static PDN GW. -/
structure EmergencyConfig where
  apn : String
  staticPgw : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.12.1-004" "REQ-23401-4.3.12.4-002"]
def emergencyPgw (c : EmergencyConfig) (derived : Nat) : Nat := c.staticPgw.getD derived

/-- A satellite IoT UE knowing its country selects a PLMN serving it, and the network may
verify the location. -/
@[req "REQ-23401-4.3.12.1-005" "REQ-23401-4.3.12.1-006"]
def plmnForCountry (plmns : List (Nat × Nat)) (country : Nat) : Option Nat :=
  (plmns.find? fun p => p.2 == country).map (·.1)

/-- A UE attached for normal service without emergency bearers, camped in limited service
state, attaches for emergency; a camped UE may also do so, for instance while a back-off timer
runs. -/
@[req "REQ-23401-4.3.12.1-007" "REQ-23401-4.3.12.1-010"]
def needsEmergencyAttach (attached hasEmergencyBearer limited backoff : Bool) : Bool :=
  (attached && !hasEmergencyBearer && limited) || backoff

/-- The AS broadcast says whether eCall over IMS is supported; the MME may set the Emergency
Service Support indicator per HPLMN. -/
@[req "REQ-23401-4.3.12.1-008" "REQ-23401-4.3.12.1-009"]
def emergencyIndicators (ecallSupported : Bool) (hplmns : List Nat) (hplmn : Nat) : Bool × Bool :=
  (ecallSupported, hplmns.contains hplmn)

/-- The RRC establishment or resume cause is emergency; NB-IoT has no emergency bearer service
and never advertises it. -/
@[req "REQ-23401-4.3.12.1-011" "REQ-23401-4.3.12.1-012"]
def emergencySupport (nbIot configured : Bool) : Bool := configured && !nbIot

theorem no_emergency_on_nbiot (c : Bool) : emergencySupport true c = false := by
  cases c <;> rfl

/-- All MMEs of a PLMN with IMS emergency have the same capability. -/
@[req "REQ-23401-4.3.12.1-013"]
def uniformEmergencySupport (mmes : List Bool) : Bool := mmes.all fun m => mmes.head? == some m

/-- A UE not in limited service state uses a NAS indicator to decide whether emergency numbers
received via WLAN may be used. -/
@[req "REQ-23401-4.3.12.1-014"]
def mayUseWlanNumbers (limited nasIndicator : Bool) : Bool := !limited && nasIndicator

/-- With regulation requiring it, mobility restrictions do not apply to emergency UEs. -/
@[req "REQ-23401-4.3.12.3-001"]
def restrictionsApply (emergency regulationRequires : Bool) : Bool :=
  !(emergency && regulationRequires)

/-- No handover to GERAN PS for emergency. -/
@[req "REQ-23401-4.3.12.3-002"]
def geranPsAllowed (emergency : Bool) : Bool := !emergency

/-- An emergency attached UE may detach and attach again for normal service; on periodic TAU
expiry it enters EMM-DEREGISTERED, as may the MME afterwards. -/
@[req "REQ-23401-4.3.12.3-003" "REQ-23401-4.3.12.3-004" "REQ-23401-4.3.12.3-005"]
def onPeriodicTauExpiry (emergencyAttached : Bool) : String :=
  if emergencyAttached then "EMM-DEREGISTERED" else "periodic TAU"

/-! ## Gateway and subscription (clauses 4.3.12.4 to 4.3.12.6) -/

/-- The emergency PDN GW is in the visited PLMN, so the address is too; with gateway core
network sharing there is separate configuration per PLMN. -/
@[req "REQ-23401-4.3.12.4-001" "REQ-23401-4.3.12.4-003" "REQ-23401-4.3.12.4-004"]
def emergencyConfigFor (configs : List (Nat × EmergencyConfig)) (plmn : Nat) :
    Option EmergencyConfig := configs.lookup plmn

/-- The MME may lack subscription data and may apply other support than the subscription;
emergency sessions then use dynamic PCC. -/
@[req "REQ-23401-4.3.12.5-001" "REQ-23401-4.3.12.5-002" "REQ-23401-4.3.12.6-001"]
def emergencyContextSource (subscription : Option String) : String :=
  subscription.getD "emergency configuration"

/-- The MME does not release an emergency UE for rebalancing: it waits for TAU or inactivity,
unless critical conditions such as a restart. -/
@[req "REQ-23401-4.3.12.7-001" "REQ-23401-4.3.12.7-002" "REQ-23401-4.3.12.7-003"]
def mayReleaseForRebalance (emergencyActive idleOrTau critical : Bool) : Bool :=
  critical || !emergencyActive || idleOrTau

/-- The emergency PDN GW supports both IPv4 and IPv6. -/
@[req "REQ-23401-4.3.12.8-001"]
def emergencyPdnTypes : List PdnType := [.ipv4, .ipv6]

/-! ## Emergency bearers (clause 4.3.12.9) -/

/-- A bearer of an emergency or normal PDN connection. -/
structure EmergencyBearer where
  emergency : Bool
  arpReserved : Bool
  deriving DecidableEq, Repr

/-- Emergency bearers carry only IMS emergency traffic, never change to non emergency ones, and
the PDN GW blocks other addresses; dynamic PCC is used. -/
@[req "REQ-23401-4.3.12.9-001" "REQ-23401-4.3.12.9-002" "REQ-23401-4.3.12.9-003"
  "REQ-23401-4.3.12.9-004"]
def emergencyTrafficAllowed (b : EmergencyBearer) (peer : Nat) (imsAddresses : List Nat) : Bool :=
  !b.emergency || imsAddresses.contains peer

/-- One emergency PDN connection at most: the UE does not ask and the MME rejects a second. -/
@[req "REQ-23401-4.3.12.9-005" "REQ-23401-4.3.12.9-006"]
def mayOpenEmergency (existing : Bool) : Bool := !existing

/-- No UE requested bearer resource modification on the emergency connection. -/
@[req "REQ-23401-4.3.12.9-007" "REQ-23401-4.3.12.9-008"]
def bearerModificationAccepted (emergencyConnection : Bool) : Bool := !emergencyConnection

/-- The reserved emergency ARP goes only to emergency bearers. -/
@[req "REQ-23401-4.3.12.9-009"]
def arpValid (b : EmergencyBearer) : Bool := !b.arpReserved || b.emergency

/-! ## eCall Only Mode and Restricted Local Operator Services (clause 4.3.12.11) -/

/-- An eCall only UE stays deregistered and silent, except for eCall or configured test
numbers; while its timer runs it behaves normally and answers paging, then detaches. -/
inductive EcallState where
  | deregisteredIdle | inSession | timerRunning
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.12.11-001" "REQ-23401-4.3.12.11-002" "REQ-23401-4.3.12.11-003"
  "REQ-23401-4.3.12.11-004"]
def ecallNext (s : EcallState) (originate sessionEnded timerExpired : Bool) : EcallState :=
  match s with
  | .deregisteredIdle => if originate then .inSession else .deregisteredIdle
  | .inSession => if sessionEnded then .timerRunning else .inSession
  | .timerRunning =>
    if timerExpired then .deregisteredIdle else if originate then .inSession else .timerRunning

#guard ecallNext .timerRunning false false true = .deregisteredIdle

/-- Such a UE may indicate IRAT and SRVCC handover capabilities but not IMS voice on other
RATs; RLOS may be offered to limited service UEs. -/
@[req "REQ-23401-4.3.12.11-005" "REQ-23401-4.3.12.11-006" "REQ-23401-4.3.12.11-007"]
def ecallCapabilities (irat srvcc : Bool) : List String :=
  (if irat then ["IRAT handover"] else []) ++ (if srvcc then ["SRVCC"] else [])

/-- A UE attaching for RLOS sends a NAS RLOS indication; the MME has a PLMN unique RLOS APN and
maybe a static PDN GW; without advertisement the UE blocks RLOS. -/
structure RlosConfig where
  apn : String
  staticPgw : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-4.3.12.11-008" "REQ-23401-4.3.12.11-009" "REQ-23401-4.3.12.11-010"]
def rlosOriginationAllowed (advertised : Bool) : Bool := advertised

/-- Mobility restrictions do not apply to RLOS, but GERAN and UTRAN are restricted and listed
in the Handover Restriction List; dynamic PCC may be used and the PDN GW supports both IP
versions. -/
@[req "REQ-23401-4.3.12.11-011" "REQ-23401-4.3.12.11-012" "REQ-23401-4.3.12.11-013"
  "REQ-23401-4.3.12.11-014"]
def rlosHandoverRestrictions (rlos : Bool) : List String :=
  if rlos then ["GERAN", "UTRAN"] else []

/-- A RLOS UE starting an emergency service first detaches locally. -/
@[req "REQ-23401-4.3.12.11-015"]
def rlosEmergencySteps : List String := ["local detach", "emergency attach"]

/-! ## Last known location (clause 4.3.14) -/

/-- A location with the time it was observed. -/
structure LastLocation where
  cell : Nat
  time : Nat
  deriving DecidableEq, Repr

/-- At detach and bearer deactivation the MME gives the last location and time to the Serving
GW, which tells the PDN GW, which tells the PCRF if asked. -/
@[req "REQ-23401-4.3.14-001" "REQ-23401-4.3.14-002" "REQ-23401-4.3.14-003"]
def lastLocationPath (location : LastLocation) (pcrfRequested : Bool) :
    List (String × LastLocation) :=
  [("S-GW", location), ("PDN GW", location)] ++
    (if pcrfRequested then [("PCRF", location)] else [])

end FiveGLean.TS23401
