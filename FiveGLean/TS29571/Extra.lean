/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29571.Identifiers
import FiveGLean.TS29571.Qos
import FiveGLean.TS29571.Subscription2
import FiveGLean.TS29571.Misc

/-!
# TS 29.571: structured types without a requirement sentence in clause 5

Types of clauses 5.3, 5.4, 5.5 and 5.10 whose presence conditions are stated in
table notes. Some of them are repeated in annex A.2, which gives their
requirement identifiers. Empty lists stand for absent attributes.
-/

namespace FiveGLean.TS29571

open FiveGLean.Spec

/-- Table 5.3.4.2-1: `NetworkId`; at least one of MCC and MNC. -/
structure NetworkId where
  mcc : Option Mcc := none
  mnc : Option Mnc := none
  deriving DecidableEq, Repr

def NetworkId.valid (n : NetworkId) : Bool :=
  (n.mcc.isSome || n.mnc.isSome) && n.mcc.all isValidMcc && n.mnc.all isValidMnc

/-- Table 5.4.4.1-1: `SubscribedDefaultQos`. -/
structure SubscribedDefaultQos where
  fiveQi : FiveQi
  arp : Arp
  priorityLevel : Option FiveQiPriorityLevel := none
  deriving DecidableEq, Repr

/-- The default 5QI and ARP are mandatory; the priority level is an optional override. -/
@[req "REQ-29571-A.2-112"]
def SubscribedDefaultQos.valid (q : SubscribedDefaultQos) : Bool :=
  isValidFiveQi q.fiveQi && q.arp.valid && q.priorityLevel.all isValidFiveQiPriorityLevel

/-- Table 5.4.4.16-1: `RouteInformation`. -/
structure RouteInformation where
  ipv4Addr : Option Ipv4Addr := none
  ipv6Addr : Option Ipv6Addr := none
  portNumber : Uinteger
  deriving DecidableEq, Repr

/-- At least one of the two addresses. -/
@[req "REQ-29571-A.2-134"]
def RouteInformation.valid (r : RouteInformation) : Bool :=
  (r.ipv4Addr.isSome || r.ipv6Addr.isSome) && r.ipv4Addr.all isValidIpv4Addr &&
  r.ipv6Addr.all isValidIpv6Addr && isValidUinteger r.portNumber

/-- Table 5.4.4.15-1: `RouteToLocation`. -/
structure RouteToLocation where
  dnai : Dnai
  routeInfo : Option RouteInformation := none
  routeProfId : Option String := none
  deriving DecidableEq, Repr

/-- At least one of the routing information and the routing profile. -/
@[req "REQ-29571-A.2-133"]
def RouteToLocation.valid (r : RouteToLocation) : Bool :=
  (r.routeInfo.isSome || r.routeProfId.isSome) && r.routeInfo.all RouteInformation.valid

/-! ## Wireline areas (Tables 5.4.4.38-1, 5.4.4.39-1, 5.4.4.92-1) -/

/-- Table 5.4.4.92-1: `CombGciAndHfcNIds`. -/
structure CombGciAndHfcNIds where
  globalCableId : Option Gci := none
  hfcNId : Option HfcNId := none
  deriving DecidableEq, Repr

/-- Table 5.4.4.38-1: `WirelineArea`. -/
structure WirelineArea where
  globalLineIds : List Gli := []
  hfcNIds : List HfcNId := []
  areaCodeB : Option AreaCode := none
  areaCodeC : Option AreaCode := none
  combGciAndHfcNIds : List CombGciAndHfcNIds := []
  deriving DecidableEq, Repr

/-- Exactly one of the five alternatives. -/
@[req "REQ-29571-A.2-173"]
def WirelineArea.valid (a : WirelineArea) : Bool :=
  (!a.globalLineIds.isEmpty).toNat + (!a.hfcNIds.isEmpty).toNat + a.areaCodeB.isSome.toNat +
    a.areaCodeC.isSome.toNat + (!a.combGciAndHfcNIds.isEmpty).toNat == 1

/-- Table 5.4.4.39-1: `WirelineServiceAreaRestriction`; `some []` means nowhere. -/
structure WirelineServiceAreaRestriction where
  restrictionType : Option RestrictionType := none
  areas : Option (List WirelineArea) := none
  deriving DecidableEq, Repr

/-- Type and areas are both present or both absent. -/
@[req "REQ-29571-A.2-174"]
def WirelineServiceAreaRestriction.valid (r : WirelineServiceAreaRestriction) : Bool :=
  r.restrictionType.isSome == r.areas.isSome && r.areas.all (·.all WirelineArea.valid)

/-! ## Communication schedule, downlink data and counters -/

/-- Table 5.4.4.41-1: `ScheduledCommunicationTime`; absent days mean every day. -/
structure ScheduledCommunicationTime where
  daysOfWeek : List DayOfWeek := []
  timeOfDayStart : Option TimeOfDay := none
  timeOfDayEnd : Option TimeOfDay := none
  deriving DecidableEq, Repr

def ScheduledCommunicationTime.onDay (t : ScheduledCommunicationTime) (d : DayOfWeek) : Bool :=
  t.daysOfWeek.isEmpty || t.daysOfWeek.contains d

/-- Table 5.4.4.58-1: `DddTrafficDescriptor`. -/
structure DddTrafficDescriptor where
  ipv4Addr : Option Ipv4Addr := none
  ipv6Addr : Option Ipv6Addr := none
  portNumber : Option Uinteger := none
  macAddr : Option MacAddr48 := none
  deriving DecidableEq, Repr

/-- An IP address or a MAC address. -/
def DddTrafficDescriptor.valid (d : DddTrafficDescriptor) : Bool :=
  (d.ipv4Addr.isSome || d.ipv6Addr.isSome || d.macAddr.isSome) &&
  d.macAddr.all isValidMacAddr48

/-- Table 5.4.4.59-1: `MoExpDataCounter`. -/
structure MoExpDataCounter where
  counter : Uinteger
  timeStamp : Option DateTime := none
  deriving DecidableEq, Repr

/-- Table 5.4.4.73-1: `SACEventStatus`. -/
structure SACEventStatus where
  reachedNumUes : Option Part2.SACInfo := none
  reachedNumPduSess : Option Part2.SACInfo := none

/-- Table 5.4.4.76-1: `ServerAddressingInfo`. -/
structure ServerAddressingInfo where
  ipv4Addresses : List Ipv4Addr := []
  ipv6Addresses : List Ipv6Addr := []
  fqdnList : List Fqdn := []
  deriving DecidableEq, Repr

/-- At least one addressing parameter. -/
def ServerAddressingInfo.valid (s : ServerAddressingInfo) : Bool :=
  (!s.ipv4Addresses.isEmpty || !s.ipv6Addresses.isEmpty || !s.fqdnList.isEmpty) &&
  s.ipv4Addresses.all isValidIpv4Addr && s.ipv6Addresses.all isValidIpv6Addr &&
  s.fqdnList.all isValidFqdn

/-- Table 5.4.4.81-1: `RoamingRestrictions`. -/
structure RoamingRestrictions where
  accessAllowed : Option Bool := none
  deriving DecidableEq, Repr

/-- Table 5.4.4.93-1: `SnssaiDnnItem`; an absent list means all. -/
structure SnssaiDnnItem where
  snssaiList : List Part2.ExtSnssai := []
  dnnList : List Dnn := []

def SnssaiDnnItem.valid (i : SnssaiDnnItem) : Bool :=
  !i.snssaiList.isEmpty || !i.dnnList.isEmpty

def SnssaiDnnItem.coversDnn (i : SnssaiDnnItem) (d : Dnn) : Bool :=
  i.dnnList.isEmpty || i.dnnList.any (dnnEquiv d)

/-! ## 2G and 3G locations (Tables 5.4.4.52-1 to 5.4.4.57-1) -/

def isValidHex4 (s : String) : Bool := isHexString 4 s.toList

/-- Table 5.4.4.54-1: `CellGlobalId`. -/
structure CellGlobalId where
  plmnId : PlmnId
  lac : String
  cellId : String
  deriving DecidableEq, Repr

/-- Table 5.4.4.55-1: `ServiceAreaId`. -/
structure ServiceAreaId where
  plmnId : PlmnId
  lac : String
  sac : String
  deriving DecidableEq, Repr

/-- Table 5.4.4.56-1: `LocationAreaId`. -/
structure LocationAreaId where
  plmnId : PlmnId
  lac : String
  deriving DecidableEq, Repr

/-- Table 5.4.4.57-1: `RoutingAreaId`. -/
structure RoutingAreaId where
  plmnId : PlmnId
  lac : String
  rac : String
  deriving DecidableEq, Repr

/-- Table 5.4.4.52-1: `UtraLocation`. -/
structure UtraLocation where
  cgi : Option CellGlobalId := none
  sai : Option ServiceAreaId := none
  lai : Option LocationAreaId := none
  rai : Option RoutingAreaId := none
  ageOfLocationInformation : Option Nat := none
  ueLocationTimestamp : Option DateTime := none
  geographicalInformation : Option String := none
  geodeticInformation : Option String := none
  deriving DecidableEq, Repr

/-- Exactly one of CGI, SAI and LAI. -/
@[req "REQ-29571-A.2-183"]
def UtraLocation.valid (l : UtraLocation) : Bool :=
  l.cgi.isSome.toNat + l.sai.isSome.toNat + l.lai.isSome.toNat == 1

/-- Table 5.4.4.53-1: `GeraLocation`. -/
structure GeraLocation extends UtraLocation where
  locationNumber : Option String := none
  vlrNumber : Option String := none
  mscNumber : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-29571-A.2-184"]
def GeraLocation.valid (l : GeraLocation) : Bool := l.toUtraLocation.valid

/-- An age of 0 means the location is current, any other value the last known one. -/
def UtraLocation.isCurrent (l : UtraLocation) : Bool := l.ageOfLocationInformation == some 0

/-! ## User location (Tables 5.4.4.7-1 and 5.4.4.99-1) -/

/-- Table 5.4.4.99-1: `PlmnLocation`. -/
structure PlmnLocation where
  plmnId : PlmnIdNid
  deriving DecidableEq, Repr

/-- Table 5.4.4.7-1: `UserLocation`. -/
structure UserLocation where
  eutraLocation : Option EutraLocation := none
  nrLocation : Option NrLocation := none
  n3gaLocation : Option N3gaLocation := none
  utraLocation : Option UtraLocation := none
  geraLocation : Option GeraLocation := none
  plmnLocation : Option PlmnLocation := none

/-- At least one location; several may be present. -/
@[req "REQ-29571-A.2-120" "REQ-29571-A.2-121"]
def UserLocation.valid (l : UserLocation) : Bool :=
  (l.eutraLocation.isSome || l.nrLocation.isSome || l.n3gaLocation.isSome ||
    l.utraLocation.isSome || l.geraLocation.isSome || l.plmnLocation.isSome) &&
  l.utraLocation.all UtraLocation.valid && l.geraLocation.all GeraLocation.valid

/-! ## Removable variants -/

/-- Table 5.5.4.18-1: `MriTransferInfoRm`. -/
structure MriTransferInfoRm where
  transferMethod : Option (Option MriTransferMethod) := none
  deriving DecidableEq, Repr

/-- Table 5.10.4.2A-1: `ClockQualityRm`. -/
structure ClockQualityRm where
  traceabilityToGnss : Option Bool := none
  traceabilityToUtc : Option Bool := none
  frequencyStability : Option (Option Uint16) := none
  clockAccuracyIndex : Option (Option String) := none
  clockAccuracyValue : Option (Option Int) := none
  deriving DecidableEq, Repr

def ClockQuality.modify (c : ClockQuality) (m : ClockQualityRm) : ClockQuality :=
  { traceabilityToGnss := m.traceabilityToGnss.or c.traceabilityToGnss
    traceabilityToUtc := m.traceabilityToUtc.or c.traceabilityToUtc
    frequencyStability := m.frequencyStability.getD c.frequencyStability
    clockAccuracyIndex := m.clockAccuracyIndex.getD c.clockAccuracyIndex
    clockAccuracyValue := m.clockAccuracyValue.getD c.clockAccuracyValue }

/-- Table 5.10.4.1A-1: `ClockQualityAcceptanceCriterionRm`. -/
structure ClockQualityAcceptanceCriterionRm where
  synchronizationState : Option (Option (List SynchronizationState)) := none
  clockQuality : Option (Option ClockQualityRm) := none
  parentTimeSource : Option (Option (List TimeSource)) := none
  deriving DecidableEq, Repr

end FiveGLean.TS29571
