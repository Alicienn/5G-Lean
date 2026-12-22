/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: NRF service information (clause 5.2.7)

The optional information an NF may register in its profile, the information a
discovery request may carry and the information a discovery answer may hold, as
catalogues per NF type, with the discovery filter they drive.
-/

namespace FiveGLean.TS23502.NrfServices

open FiveGLean.Spec

/-! ## Registration (5.2.7.2.2) -/

/-- Any NF may add a Home Network Identifier realm; the AMF its backup GUAMIs. -/
@[req "REQ-23502-5.2.7.2.2-001" "REQ-23502-5.2.7.2.2-002"]
def commonRegistration : List String :=
  ["homeNetworkRealm", "backupGuami"]

/-- CHF profile: ranges and group, with primary and secondary instances. -/
@[req "REQ-23502-5.2.7.2.2-003" "REQ-23502-5.2.7.2.2-004"]
def chfRegistration : List String :=
  ["supiRanges", "gpsiRanges", "chfGroupId", "plmnRanges", "primarySecondaryPair"]

/-- Trusted AF profile. -/
@[req "REQ-23502-5.2.7.2.2-005" "REQ-23502-5.2.7.2.2-006" "REQ-23502-5.2.7.2.2-007"]
def afRegistration : List String :=
  ["snssaiDnn", "applicationIds", "eventIds", "internalGroupIds", "ueIpToUeIdMapping"]

/-- VFL capability of a server or client. -/
@[req "REQ-23502-5.2.7.2.2-008"]
def vflRegistration : List String :=
  ["vflCapability"]

/-- PCF capabilities. -/
@[req "REQ-23502-5.2.7.2.2-009" "REQ-23502-5.2.7.2.2-010" "REQ-23502-5.2.7.2.2-011"
  "REQ-23502-5.2.7.2.2-012"]
def pcfRegistration : List String :=
  ["proSe", "v2x", "a2x", "rangingSl"]

/-- PCF support of URSP delivery in EPS. -/
@[req "REQ-23502-5.2.7.2.2-013"]
def pcfUrspRegistration : List String :=
  ["urspInEps"]

/-- NWDAF profile. -/
@[req "REQ-23502-5.2.7.2.2-014" "REQ-23502-5.2.7.2.2-015" "REQ-23502-5.2.7.2.2-016"
  "REQ-23502-5.2.7.2.2-017"]
def nwdafRegistration : List String :=
  ["analyticsIds", "servingArea", "analyticsDelay", "aggregationCapability",
   "metadataCapability"]

/-- NWDAF with model training, and data sources. -/
@[req "REQ-23502-5.2.7.2.2-018" "REQ-23502-5.2.7.2.2-019" "REQ-23502-5.2.7.2.2-020"]
def nwdafModelRegistration : List String :=
  ["roamingExchange", "mlModelFilter", "mlInteroperability", "dataSourceNfSet",
   "dataSourceNfType"]

/-- ADRF capabilities. -/
@[req "REQ-23502-5.2.7.2.2-021" "REQ-23502-5.2.7.2.2-022" "REQ-23502-5.2.7.2.2-023"]
def adrfRegistration : List String :=
  ["analyticsStorage", "mlModelStorage"]

/-- NEF profile. -/
@[req "REQ-23502-5.2.7.2.2-024" "REQ-23502-5.2.7.2.2-025" "REQ-23502-5.2.7.2.2-026"
  "REQ-23502-5.2.7.2.2-027"]
def nefRegistration : List String :=
  ["eventIds", "snssaiDnn", "applicationIds", "externalIdRanges", "externalGroupRanges",
   "domainNames", "ueIpToGpsiMapping", "localTaiList", "localDnaiList", "untrustedAfVfl"]

/-- SCP profile. -/
@[req "REQ-23502-5.2.7.2.2-028" "REQ-23502-5.2.7.2.2-029" "REQ-23502-5.2.7.2.2-030"
  "REQ-23502-5.2.7.2.2-031"]
def scpRegistration : List String :=
  ["scpDomains", "remotePlmns", "addressDomains"]

/-- NF sets served by an SCP. -/
@[req "REQ-23502-5.2.7.2.2-032"]
def scpSetRegistration : List String :=
  ["nfSets"]

/-- MB-SMF profile. -/
@[req "REQ-23502-5.2.7.2.2-033"]
def mbSmfRegistration : List String :=
  ["serviceArea", "mbsSessionIds", "areaSessionIds"]

/-- DCCF profile and its discovery. -/
@[req "REQ-23502-5.2.7.2.2-034" "REQ-23502-5.2.7.2.2-035"]
def dccfRegistration : List String :=
  ["servingArea", "dataSourceNfType", "dataSourceNfSet", "relocationSupport"]

/-- EASDF profile. -/
@[req "REQ-23502-5.2.7.2.2-036"]
def easdfRegistration : List String :=
  ["snssai", "dnn", "n6Address", "dnsSecurity", "location", "dnai"]

/-- NEF support of UAS and multi-member AF sessions. -/
@[req "REQ-23502-5.2.7.2.2-037"]
def nefUasRegistration : List String :=
  ["uasNf", "multiMemberQos", "memberUeSelection"]

/-- UPF profile with NAT ranges and N6 delay measurement. -/
@[req "REQ-23502-5.2.7.2.2-038" "REQ-23502-5.2.7.2.2-039" "REQ-23502-5.2.7.2.2-040"]
def upfRegistration : List String :=
  ["natRanges", "ipDomain", "dnn", "snssai", "n6DelayProtocol"]

/-- DCSF, MF, IMS AS and LOM capable SMF. -/
@[req "REQ-23502-5.2.7.2.2-041" "REQ-23502-5.2.7.2.2-042" "REQ-23502-5.2.7.2.2-043"
  "REQ-23502-5.2.7.2.2-044"]
def imsRegistration : List String :=
  ["imsDomains", "identityRanges", "dcMediaCapabilities", "mfLocation", "imsDcEvents",
   "localOffload"]

/-- SMF offloading areas, AIOTF and ADM. -/
@[req "REQ-23502-5.2.7.2.2-045" "REQ-23502-5.2.7.2.2-046" "REQ-23502-5.2.7.2.2-047"]
def smfAiotRegistration : List String :=
  ["lomServiceAreas", "aiotInformation", "admInformation"]

/-- An update sends the whole profile or only the changed elements. -/
@[req "REQ-23502-5.2.7.2.3-001" "REQ-23502-5.2.7.2.3-002"]
def profileUpdate : List String :=
  ["fullProfile", "changedElements"]

/-! ## Status subscriptions (5.2.7.2.5) -/

/-- Realm of a Home Network Identifier. -/
@[req "REQ-23502-5.2.7.2.5-001"]
def statusRealm : List String :=
  ["homeNetworkRealm"]

/-- AMF subscription filters. -/
@[req "REQ-23502-5.2.7.2.5-002"]
def statusAmf : List String :=
  ["guami", "amfSet", "amfRegion", "tai"]

/-- SMF and NWDAF subscription filters. -/
@[req "REQ-23502-5.2.7.2.5-003" "REQ-23502-5.2.7.2.5-004" "REQ-23502-5.2.7.2.5-005"
  "REQ-23502-5.2.7.2.5-006"]
def statusSmfNwdaf : List String :=
  ["tai", "analyticsIds"]

/-- NWDAF data source and capability filters. -/
@[req "REQ-23502-5.2.7.2.5-007" "REQ-23502-5.2.7.2.5-008" "REQ-23502-5.2.7.2.5-009"
  "REQ-23502-5.2.7.2.5-010"]
def statusNwdafData : List String :=
  ["nfSet", "nfType", "aggregationCapability", "metadataCapability", "mlAccuracy",
   "analyticsAccuracy"]

/-- NWDAF model filters. -/
@[req "REQ-23502-5.2.7.2.5-011" "REQ-23502-5.2.7.2.5-012" "REQ-23502-5.2.7.2.5-013"
  "REQ-23502-5.2.7.2.5-014"]
def statusNwdafModel : List String :=
  ["roamingExchange", "mlModelFilter", "aiPositioning", "flCapability", "timePeriod"]

/-- VFL, ADRF and NEF filters. -/
@[req "REQ-23502-5.2.7.2.5-015" "REQ-23502-5.2.7.2.5-016" "REQ-23502-5.2.7.2.5-017"
  "REQ-23502-5.2.7.2.5-018"]
def statusVflAdrf : List String :=
  ["vflCapability", "analyticsStorage", "mlModelStorage"]

/-- NEF and DCCF filters. -/
@[req "REQ-23502-5.2.7.2.5-019" "REQ-23502-5.2.7.2.5-020" "REQ-23502-5.2.7.2.5-021"
  "REQ-23502-5.2.7.2.5-022"]
def statusNefDccf : List String :=
  ["eventIds", "afVflType", "tai"]

/-- DCCF data sources and trusted AF. -/
@[req "REQ-23502-5.2.7.2.5-023" "REQ-23502-5.2.7.2.5-024" "REQ-23502-5.2.7.2.5-025"
  "REQ-23502-5.2.7.2.5-026"]
def statusDccfAf : List String :=
  ["nfType", "nfSet", "relocationSupport", "vflCapability"]

/-! ## Discovery requests (5.2.7.3.2) -/

/-- UDM and AUSF routing parameters. -/
@[req "REQ-23502-5.2.7.3.2-001" "REQ-23502-5.2.7.3.2-002" "REQ-23502-5.2.7.3.2-003"]
def queryUdmAusf : List String :=
  ["routingIndicator", "homeNetworkKeyId", "homeNetworkIdentifier", "homeNetworkRealm"]

/-- NSSAAF and AMF parameters. -/
@[req "REQ-23502-5.2.7.3.2-004" "REQ-23502-5.2.7.3.2-005" "REQ-23502-5.2.7.3.2-006"]
def queryNssaafAmf : List String :=
  ["homeNetworkRealm", "amfRegion", "amfSet", "guami", "targetTai"]

/-- Group identifiers and UDM identities. -/
@[req "REQ-23502-5.2.7.3.2-007" "REQ-23502-5.2.7.3.2-008"]
def queryGroupIds : List String :=
  ["udrGroupId", "udmGroupId", "ausfGroupId", "pcfGroupId", "bsfGroupId", "supi", "gpsi",
   "internalGroupId", "externalGroupId"]

/-- UPF parameters. -/
@[req "REQ-23502-5.2.7.3.2-009"]
def queryUpf : List String :=
  ["smfAreaId", "ueAddress", "atsssSteering", "moqRelay", "upfEventExposure", "eventIds",
   "configurableCapabilities", "natExposure", "ipMacFilterDetection"]

/-- CHF, PCF and SMF capability parameters. -/
@[req "REQ-23502-5.2.7.3.2-010" "REQ-23502-5.2.7.3.2-011" "REQ-23502-5.2.7.3.2-012"
  "REQ-23502-5.2.7.3.2-013"]
def queryChf : List String :=
  ["supi", "gpsi", "chfGroupId", "maPduSession", "dnnReplacement", "sliceReplacement"]

/-- PCF service capabilities. -/
@[req "REQ-23502-5.2.7.3.2-014" "REQ-23502-5.2.7.3.2-015" "REQ-23502-5.2.7.3.2-016"
  "REQ-23502-5.2.7.3.2-017"]
def queryPcf : List String :=
  ["proSe", "v2x", "a2x", "urspInEps"]

/-- Ranging and NWDAF parameters. -/
@[req "REQ-23502-5.2.7.3.2-018" "REQ-23502-5.2.7.3.2-019" "REQ-23502-5.2.7.3.2-020"
  "REQ-23502-5.2.7.3.2-021"]
def queryPcfNwdaf : List String :=
  ["rangingSl", "analyticsIds", "tai"]

/-- NWDAF capabilities. -/
@[req "REQ-23502-5.2.7.3.2-022" "REQ-23502-5.2.7.3.2-023" "REQ-23502-5.2.7.3.2-024"
  "REQ-23502-5.2.7.3.2-025"]
def queryNwdafCaps : List String :=
  ["aggregationCapability", "metadataCapability", "realTimeCommunication", "nfSet", "nfType",
   "roamingExchange", "mlModelFilter"]

/-- NWDAF model training. -/
@[req "REQ-23502-5.2.7.3.2-026" "REQ-23502-5.2.7.3.2-027" "REQ-23502-5.2.7.3.2-028"
  "REQ-23502-5.2.7.3.2-029"]
def queryNwdafModel : List String :=
  ["aiPositioning", "dataSourceNfSet", "dataSourceNfType", "vflCapability"]

/-- ADRF and HSS parameters. -/
@[req "REQ-23502-5.2.7.3.2-030" "REQ-23502-5.2.7.3.2-031" "REQ-23502-5.2.7.3.2-032"]
def queryAdrfHss : List String :=
  ["analyticsStorage", "mlModelStorage", "impi", "impu", "hssGroupId"]

/-- SMF location parameters. -/
@[req "REQ-23502-5.2.7.3.2-033" "REQ-23502-5.2.7.3.2-034" "REQ-23502-5.2.7.3.2-035"
  "REQ-23502-5.2.7.3.2-036"]
def querySmf : List String :=
  ["ueTai", "servingScope", "lomServiceArea", "taiList"]

/-- P-CSCF and NEF parameters. -/
@[req "REQ-23502-5.2.7.3.2-037" "REQ-23502-5.2.7.3.2-038" "REQ-23502-5.2.7.3.2-039"
  "REQ-23502-5.2.7.3.2-040"]
def queryPcscfNef : List String :=
  ["ueLocation", "ueAddress", "accessType", "eventIds", "afId", "vflType", "timePeriod",
   "externalIdOrDomain"]

/-- Local NEF, CIoT SMF and NSACF. -/
@[req "REQ-23502-5.2.7.3.2-041" "REQ-23502-5.2.7.3.2-042" "REQ-23502-5.2.7.3.2-043"
  "REQ-23502-5.2.7.3.2-044"]
def queryLocalNef : List String :=
  ["localTaiList", "localDnaiList", "cpCiot", "upCiot", "nsacSnssai", "nsacServiceArea",
   "nsacCapability"]

/-- SCP parameters. -/
@[req "REQ-23502-5.2.7.3.2-045" "REQ-23502-5.2.7.3.2-046" "REQ-23502-5.2.7.3.2-047"
  "REQ-23502-5.2.7.3.2-048"]
def queryScp : List String :=
  ["scpDomains", "remotePlmns", "addressDomains"]

/-- SCP NF sets and MB-SMF. -/
@[req "REQ-23502-5.2.7.3.2-049" "REQ-23502-5.2.7.3.2-050" "REQ-23502-5.2.7.3.2-051"
  "REQ-23502-5.2.7.3.2-052"]
def queryScpMbSmf : List String :=
  ["nfSets", "tai", "mbsSessionId", "areaSessionId", "supi", "ddnmfAddress"]

/-- DCCF and EASDF. -/
@[req "REQ-23502-5.2.7.3.2-053" "REQ-23502-5.2.7.3.2-054" "REQ-23502-5.2.7.3.2-055"
  "REQ-23502-5.2.7.3.2-056"]
def queryDccfEasdf : List String :=
  ["tai", "nfType", "nfSet", "relocationSupport", "snssai", "dnn", "n6Address", "dnsSecurity",
   "location", "dnai"]

/-- AMF onboarding, SMF remote provisioning, NEF and NSSAAF. -/
@[req "REQ-23502-5.2.7.3.2-057" "REQ-23502-5.2.7.3.2-058" "REQ-23502-5.2.7.3.2-059"
  "REQ-23502-5.2.7.3.2-060"]
def queryOnboarding : List String :=
  ["snpnOnboarding", "upRemoteProvisioning", "uasNf", "multiMemberQos", "memberUeSelection",
   "supi", "internalGroupId"]

/-- IMS functions and trusted AF. -/
@[req "REQ-23502-5.2.7.3.2-061" "REQ-23502-5.2.7.3.2-062" "REQ-23502-5.2.7.3.2-063"
  "REQ-23502-5.2.7.3.2-064"]
def queryIms : List String :=
  ["callingImpu", "calledUri", "dcMediaCapabilities", "mfLocation", "imsDcEvents",
   "vflCapability"]

/-- Other PLMN indirect communication, AIOTF and ADM. -/
@[req "REQ-23502-5.2.7.3.2-065" "REQ-23502-5.2.7.3.2-066" "REQ-23502-5.2.7.3.2-067"]
def queryRoaming : List String :=
  ["delegatedDiscoveryAtTarget", "withoutDelegatedDiscoveryAtTarget", "aiotInformation",
   "admInformation"]

/-! ## Discovery answers -/

/-- The profile of each instance holds its type, identifier, address and services. -/
@[req "REQ-23502-5.2.7.3.2-068" "REQ-23502-5.2.7.3.2-069" "REQ-23502-5.2.7.3.2-070"]
def answerProfile : List String :=
  ["nfType", "instanceId", "addresses", "services", "serviceInstanceId", "backupGuami"]

/-- NWDAF answer. -/
@[req "REQ-23502-5.2.7.3.2-071" "REQ-23502-5.2.7.3.2-072" "REQ-23502-5.2.7.3.2-073"
  "REQ-23502-5.2.7.3.2-074"]
def answerNwdaf : List String :=
  ["analyticsIds", "aiPositioning", "nfSet", "nfType", "servingArea"]

/-- NWDAF capabilities in an answer. -/
@[req "REQ-23502-5.2.7.3.2-075" "REQ-23502-5.2.7.3.2-076" "REQ-23502-5.2.7.3.2-077"
  "REQ-23502-5.2.7.3.2-078"]
def answerNwdafCaps : List String :=
  ["aggregationCapability", "metadataCapability", "analyticsDelay", "mlModelFilter",
   "flCapability"]

/-- VFL, application and AF information. -/
@[req "REQ-23502-5.2.7.3.2-079" "REQ-23502-5.2.7.3.2-080" "REQ-23502-5.2.7.3.2-081"
  "REQ-23502-5.2.7.3.2-082"]
def answerVflAf : List String :=
  ["vflCapability", "applicationIds", "eventIds", "internalGroupIds", "smfServiceArea",
   "lomServiceArea"]

/-- SMF offload, NEF, DDNMF and MB-SMF answers. -/
@[req "REQ-23502-5.2.7.3.2-083" "REQ-23502-5.2.7.3.2-084" "REQ-23502-5.2.7.3.2-085"
  "REQ-23502-5.2.7.3.2-086"]
def answerSmfNef : List String :=
  ["localOffload", "eventIds", "vflType", "snssaiDnn", "ddnmfAddress", "mbsSessionIds",
   "mbsServiceAreas"]

/-- A discovery filter: every requested capability is advertised by the
profile. -/
def satisfies (profile query : List String) : Bool := query.all (profile.contains ·)

/-- Dropping a parameter never excludes a candidate. -/
theorem satisfies_of_sublist (p q q' : List String) (h : q' ⊆ q)
    (hq : satisfies p q = true) : satisfies p q' = true := by
  simp only [satisfies, List.all_eq_true] at *
  exact fun x hx => hq x (h hx)

/-- An empty query matches every profile. -/
theorem satisfies_nil (p : List String) : satisfies p [] = true := rfl

/-- Without the URSP capability the PCF query is not satisfied. -/
theorem pcf_capability_query : satisfies pcfRegistration queryPcf = false := by decide

/-- With the URSP capability registered too, the PCF matches the PCF query. -/
theorem pcf_full_capability_query :
    satisfies (pcfRegistration ++ pcfUrspRegistration) queryPcf = true := by decide

end FiveGLean.TS23502.NrfServices
