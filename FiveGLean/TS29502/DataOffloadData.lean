/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataRules

/-!
# TS 29.502 clauses 6.1.6.2.71 to 6.1.6.2.83: HR-SBO, local offloading and L4S data types
-/

namespace FiveGLean.TS29502.Data

open FiveGLean.Spec

namespace AnchorSmfFeatures

inductive A where
  | psetrSupportInd
  deriving DecidableEq, Repr

inductive F where
  | psetrSupported
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.71-001" "REQ-29502-6.1.6.2.71-002"]
def psetrSupportInd : Rule A F String := shall .psetrSupportInd (.is .psetrSupported) ["true"]
  (.is .psetrSupported)

@[req "REQ-29502-6.1.6.2.71-003"]
def psetrSupported (ind : Option Bool) : Bool := ind == some true

def rules : List (Rule A F String) :=
  [psetrSupportInd, holds .psetrSupportInd ["false"] (.not (.is .psetrSupported))]

#guard valid rules (ctx []) (msg [])

end AnchorSmfFeatures

namespace HrsboInfoFromVplmn

inductive A where
  | hrsboAuthReqInd | vEasdfAddr | localDnsAddr | easRediscoveryInd | easInfoToRefresh
  | storedOffloadIds | easIpReplSupportInd | vEasdfSecurityInfo | localDnsSecurityInfo
  deriving DecidableEq, Repr

inductive F where
  | hrSession | authorizationRequested | vEasdfAddrDue | localDnsAfterUlClInsertion
  | ueSupportsRediscovery | vsmfInsertionOrInterPlmnChange | sourceInfoReceived
  | offloadIdsStored | ipReplacementSupported | vEasdfSecurityAvailable
  | localDnsSecurityAvailable
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.72-001" "REQ-29502-6.1.6.2.72-002"]
def hrsboAuthReqInd : R :=
  shall .hrsboAuthReqInd (.and (.is .hrSession) (.is .authorizationRequested)) ["true"]
@[req "REQ-29502-6.1.6.2.72-003" "REQ-29502-6.1.6.2.72-004"]
def vEasdfAddr : R := shall .vEasdfAddr (.is .vEasdfAddrDue)
@[req "REQ-29502-6.1.6.2.72-005" "REQ-29502-6.1.6.2.72-006"]
def localDnsAddr : R := permitted .localDnsAddr (.is .localDnsAfterUlClInsertion)
@[req "REQ-29502-6.1.6.2.72-007" "REQ-29502-6.1.6.2.72-008"]
def easRediscoveryInd : R :=
  shall .easRediscoveryInd (.and (.is .hrSession) (.and (.is .ueSupportsRediscovery)
    (.is .vsmfInsertionOrInterPlmnChange))) ["true"]
@[req "REQ-29502-6.1.6.2.72-009" "REQ-29502-6.1.6.2.72-010"]
def easInfoToRefresh : R :=
  shall .easInfoToRefresh (.and (.has .easRediscoveryInd) (.is .sourceInfoReceived))
@[req "REQ-29502-6.1.6.2.72-011" "REQ-29502-6.1.6.2.72-012"]
def storedOffloadIds : R := shall .storedOffloadIds (.is .offloadIdsStored)
@[req "REQ-29502-6.1.6.2.72-013"]
def easIpReplSupportInd : R :=
  permitted .easIpReplSupportInd (.is .ipReplacementSupported) ["true", "false"]
@[req "REQ-29502-6.1.6.2.72-014"]
def vEasdfSecurityInfo : R := permitted .vEasdfSecurityInfo (.is .vEasdfSecurityAvailable)
@[req "REQ-29502-6.1.6.2.72-015"]
def localDnsSecurityInfo : R :=
  permitted .localDnsSecurityInfo (.is .localDnsSecurityAvailable)

def rules : List R :=
  [hrsboAuthReqInd, vEasdfAddr, localDnsAddr, easRediscoveryInd, easInfoToRefresh,
    storedOffloadIds, easIpReplSupportInd, vEasdfSecurityInfo, localDnsSecurityInfo]

end HrsboInfoFromVplmn

namespace HrsboInfoFromHplmn

inductive A where
  | hrsboAuthResult | hDnsAddr | hPlmnAddr | vplmnOffloadingInfoList | vplmnDlAmbr | offloadIds
  | internalGroupIds | targetDnai | trafficInfluInfo
  deriving DecidableEq, Repr

inductive F where
  | hrSession | authorizationRequested | hDnsAddrAvailable | easfProcedure
  | offloadInfoNewOrChanged | offloadAmbrAuthorized | offloadIdsApplicable | ueInInternalGroup
  | targetDnaiFromAf | afInfluence
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.73-001" "REQ-29502-6.1.6.2.73-002"]
def hrsboAuthResult : R :=
  shall .hrsboAuthResult (.and (.is .hrSession) (.is .authorizationRequested))
    ["true", "false"]
@[req "REQ-29502-6.1.6.2.73-003" "REQ-29502-6.1.6.2.73-004"]
def hDnsAddr : R := shall .hDnsAddr (.is .hDnsAddrAvailable)
@[req "REQ-29502-6.1.6.2.73-005" "REQ-29502-6.1.6.2.73-006"]
def hPlmnAddr : R := permitted .hPlmnAddr (.is .easfProcedure)
@[req "REQ-29502-6.1.6.2.73-007"]
def vplmnOffloadingInfoList : R :=
  permitted .vplmnOffloadingInfoList (.is .offloadInfoNewOrChanged)
@[req "REQ-29502-6.1.6.2.73-008"]
def vplmnDlAmbr : R := permitted .vplmnDlAmbr (.is .offloadAmbrAuthorized)
@[req "REQ-29502-6.1.6.2.73-009"]
def offloadIds : R := permitted .offloadIds (.is .offloadIdsApplicable)
@[req "REQ-29502-6.1.6.2.73-010"]
def internalGroupIds : R := permitted .internalGroupIds (.is .ueInInternalGroup)
@[req "REQ-29502-6.1.6.2.73-011" "REQ-29502-6.1.6.2.73-012"]
def targetDnai : R := shall .targetDnai (.and (.is .hrSession) (.is .targetDnaiFromAf))
@[req "REQ-29502-6.1.6.2.73-013" "REQ-29502-6.1.6.2.73-014"]
def trafficInfluInfo : R := permitted .trafficInfluInfo (.is .afInfluence)

def rules : List R :=
  [hrsboAuthResult, hDnsAddr, hPlmnAddr, vplmnOffloadingInfoList, vplmnDlAmbr, offloadIds,
    internalGroupIds, targetDnai, trafficInfluInfo]

end HrsboInfoFromHplmn

namespace EasInfoToRefresh

inductive A where
  | ipv4AddressRanges | ipv6AddressRanges | fqdnList
  deriving DecidableEq, Repr

inductive F where
  | ipv4Available | ipv6Available | fqdnAvailable
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.74-001"]
def ipv4AddressRanges : Rule A F String := shall .ipv4AddressRanges (.is .ipv4Available)
@[req "REQ-29502-6.1.6.2.74-002"]
def ipv6AddressRanges : Rule A F String := shall .ipv6AddressRanges (.is .ipv6Available)
@[req "REQ-29502-6.1.6.2.74-003"]
def fqdnList : Rule A F String := shall .fqdnList (.is .fqdnAvailable)

def rules : List (Rule A F String) := [ipv4AddressRanges, ipv6AddressRanges, fqdnList]

end EasInfoToRefresh

namespace EcnMarking

inductive A where
  | ecnMarkingRanReq | ecnMarkingUpfReq | congestionInfoReq | qfi | activationStatus
  deriving DecidableEq, Repr

inductive F where
  | l4sInRan | l4sInUpf | exposureRequested
  deriving DecidableEq, Repr

/-- The requested ECN marking directions, or stop. -/
def markingValues : List String := ["UL", "DL", "BOTH", "STOP"]

@[req "REQ-29502-6.1.6.2.75-001" "REQ-29502-6.1.6.2.75-002"]
def ecnMarkingRanReq : Rule A F String :=
  shall .ecnMarkingRanReq (.is .l4sInRan) markingValues
@[req "REQ-29502-6.1.6.2.75-003" "REQ-29502-6.1.6.2.75-004"]
def ecnMarkingUpfReq : Rule A F String :=
  shall .ecnMarkingUpfReq (.is .l4sInUpf) markingValues
@[req "REQ-29502-6.1.6.2.75-005" "REQ-29502-6.1.6.2.75-006"]
def congestionInfoReq : Rule A F String := shall .congestionInfoReq (.is .exposureRequested)

@[req "REQ-29502-6.1.6.2.76-001"]
def qfi : Rule A F String := shall .qfi .always
@[req "REQ-29502-6.1.6.2.76-002"]
def activationStatus : Rule A F String :=
  shall .activationStatus .always ["ACTIVE", "NOT_ACTIVE"]

def requestRules : List (Rule A F String) :=
  [ecnMarkingRanReq, ecnMarkingUpfReq, congestionInfoReq]

def statusRules : List (Rule A F String) := [qfi, activationStatus]

end EcnMarking

namespace TscAssistance

inductive A where
  | periodicity | n6JitterInformation | lowerJitterInfo | higherJitterInfo
  deriving DecidableEq, Repr

inductive F where
  | periodKnown | jitterKnown
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.77-001"]
def periodicity : Rule A F String := permitted .periodicity (.is .periodKnown)
@[req "REQ-29502-6.1.6.2.77-002"]
def n6JitterInformation : Rule A F String :=
  permitted .n6JitterInformation (.is .jitterKnown)

/-- A jitter value: a signed 32 bit integer, in milliseconds. -/
@[req "REQ-29502-6.1.6.2.78-002" "REQ-29502-6.1.6.2.78-004"]
def jitterInRange (v : Int) : Bool := decide (-(2 ^ 31) ≤ v) && decide (v < 2 ^ 31)

@[req "REQ-29502-6.1.6.2.78-001"]
def lowerJitterInfo : Rule A F String := permitted .lowerJitterInfo (.is .jitterKnown)
@[req "REQ-29502-6.1.6.2.78-003"]
def higherJitterInfo : Rule A F String := permitted .higherJitterInfo (.is .jitterKnown)

#guard jitterInRange (-5)
#guard !jitterInRange (2 ^ 31)

end TscAssistance

namespace TrafficInfluence

inductive A where
  | traffContDecs | precedence
  deriving DecidableEq, Repr

inductive F where
  | refTcDataPresent | hasFlowInfos | hasAppId
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.79-002"]
def traffContDecs : Rule A F String := shall .traffContDecs (.is .refTcDataPresent)

/-- Each entry of `traffContDecs` is keyed by the `tcId` of its `TrafficControlData`, which
includes `tcId`. -/
@[req "REQ-29502-6.1.6.2.79-001" "REQ-29502-6.1.6.2.79-003"]
def keyedByTcId (entries : List (String × String)) : Bool :=
  entries.all fun e => e.1 == e.2

@[req "REQ-29502-6.1.6.2.80-001"]
def precedence : Rule A F String := shall .precedence (.is .hasFlowInfos)
@[req "REQ-29502-6.1.6.2.80-001"]
def precedenceApp : Rule A F String := permitted .precedence (.is .hasAppId)

def rules : List (Rule A F String) := [traffContDecs, precedence]

#guard keyedByTcId [("tc1", "tc1")]
#guard !keyedByTcId [("tc1", "tc2")]

end TrafficInfluence

namespace LocalOffloadingFromIsmf

inductive A where
  | localOffloadingMgtAllowedInd | easdfAddr | easdfSecurityInfo | easRediscoveryInd
  | easInfoToRefresh | storedOffloadIds
  deriving DecidableEq, Repr

inductive F where
  | allowedAtInsertionOrChange | indicationChanges | updateRequest | easdfAddrDue
  | easdfSecurityAvailable | ueSupportsRediscovery | rediscoveryNeeded | offloadIdsStored
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.81-001" "REQ-29502-6.1.6.2.81-002" "REQ-29502-6.1.6.2.81-003"]
def localOffloadingMgtAllowedInd : R :=
  shall .localOffloadingMgtAllowedInd
    (.or (.is .allowedAtInsertionOrChange) (.is .indicationChanges)) ["true", "false"]

/-- In a Create or I-SMF insertion or change, an allowed I-SMF sends true. -/
@[req "REQ-29502-6.1.6.2.81-001"]
def allowedValue : R :=
  holds .localOffloadingMgtAllowedInd ["true"] (.is .allowedAtInsertionOrChange)

/-- Whether I-SMF based local offloading management applies after an Update Request with an I-SMF
change (`ismfChange`) or without. -/
@[req "REQ-29502-6.1.6.2.81-005"]
def appliesAfterUpdate (before ismfChange : Bool) (ind : Option Bool) : Bool :=
  match ind with
  | some v => v
  | none => before && !ismfChange

/-- With the value true, the SMF does not handle EASDF for the locally offloaded traffic. -/
@[req "REQ-29502-6.1.6.2.81-004"]
def smfHandlesEasdf (ind : Option Bool) : Bool := ind != some true

@[req "REQ-29502-6.1.6.2.81-006"]
def easdfAddr : R := permitted .easdfAddr (.is .easdfAddrDue)
@[req "REQ-29502-6.1.6.2.81-007"]
def easdfSecurityInfo : R := permitted .easdfSecurityInfo (.is .easdfSecurityAvailable)
@[req "REQ-29502-6.1.6.2.81-008" "REQ-29502-6.1.6.2.81-009"]
def easRediscoveryInd : R :=
  shall .easRediscoveryInd (.and (.is .updateRequest)
    (.and (.is .ueSupportsRediscovery) (.is .rediscoveryNeeded))) ["true"]
@[req "REQ-29502-6.1.6.2.81-010" "REQ-29502-6.1.6.2.81-011"]
def easInfoToRefresh : R :=
  permitted .easInfoToRefresh (.and (.is .updateRequest) (.has .easRediscoveryInd))
@[req "REQ-29502-6.1.6.2.81-012" "REQ-29502-6.1.6.2.81-013"]
def storedOffloadIds : R := shall .storedOffloadIds (.is .offloadIdsStored)

def rules : List R :=
  [localOffloadingMgtAllowedInd, allowedValue, easdfAddr, easdfSecurityInfo, easRediscoveryInd,
    easInfoToRefresh, storedOffloadIds]

#guard !appliesAfterUpdate true true none
#guard appliesAfterUpdate true false none

theorem smf_stops_when_false (b c : Bool) : appliesAfterUpdate b c (some false) = false := rfl

end LocalOffloadingFromIsmf

namespace LocalOffloadingToIsmf

inductive A where
  | localOffloadingMgtAllowedInd | dnsAddr | psaUpfAddr | localOffloadingInfoList | offloadIds
  | trafficInfluInfo
  deriving DecidableEq, Repr

inductive F where
  | requestIndTrue | dnsAvailable | psaUpfAddrAvailable | offloadInfoNewOrChanged
  | offloadIdsApplicable | afInfluence
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.82-001" "REQ-29502-6.1.6.2.82-002"]
def localOffloadingMgtAllowedInd : R :=
  shall .localOffloadingMgtAllowedInd (.is .requestIndTrue) ["true", "false"]
@[req "REQ-29502-6.1.6.2.82-003"]
def dnsAddr : R := permitted .dnsAddr (.is .dnsAvailable)
@[req "REQ-29502-6.1.6.2.82-004"]
def psaUpfAddr : R := permitted .psaUpfAddr (.is .psaUpfAddrAvailable)
@[req "REQ-29502-6.1.6.2.82-005"]
def localOffloadingInfoList : R :=
  permitted .localOffloadingInfoList (.is .offloadInfoNewOrChanged)
@[req "REQ-29502-6.1.6.2.82-006"]
def offloadIds : R := permitted .offloadIds (.is .offloadIdsApplicable)
@[req "REQ-29502-6.1.6.2.82-007"]
def trafficInfluInfo : R := permitted .trafficInfluInfo (.is .afInfluence)

def rules : List R :=
  [localOffloadingMgtAllowedInd, dnsAddr, psaUpfAddr, localOffloadingInfoList, offloadIds,
    trafficInfluInfo]

end LocalOffloadingToIsmf

namespace AvailableBitrate

inductive A where
  | availBitrateReq | availBitrateUlThrs | availBitrateDlThrs
  deriving DecidableEq, Repr

inductive F where
  | ulRequested | dlRequested
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.6.2.83-001"]
def availBitrateReq : Rule A F String :=
  shall .availBitrateReq .always ["UL", "DL", "BOTH", "STOP"]
@[req "REQ-29502-6.1.6.2.83-002" "REQ-29502-6.1.6.2.83-003"]
def availBitrateUlThrs : Rule A F String := shall .availBitrateUlThrs (.is .ulRequested)
@[req "REQ-29502-6.1.6.2.83-004" "REQ-29502-6.1.6.2.83-005"]
def availBitrateDlThrs : Rule A F String := shall .availBitrateDlThrs (.is .dlRequested)

/-- The facts `ulRequested` and `dlRequested` read off the value of `availBitrateReq`. -/
@[req "REQ-29502-6.1.6.2.83-002" "REQ-29502-6.1.6.2.83-004"]
def requestedFacts (req : String) : List F :=
  (if req == "UL" || req == "BOTH" then [F.ulRequested] else []) ++
    (if req == "DL" || req == "BOTH" then [F.dlRequested] else [])

def rules : List (Rule A F String) := [availBitrateReq, availBitrateUlThrs, availBitrateDlThrs]

#guard requestedFacts "BOTH" == [.ulRequested, .dlRequested]
#guard requestedFacts "STOP" == []

end AvailableBitrate

end FiveGLean.TS29502.Data
