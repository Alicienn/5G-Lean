/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: NRF services (clause 5.2.7)

What an NF may register in its profile, what a status subscription and a
discovery request may carry and what a discovery answer holds, for each NF type
and under the conditions of the text.

A definition takes as `has` the items the sender holds or chooses to send, and
returns those it sends: an item is sent only when the text allows it for that NF
type.
-/

namespace FiveGLean.TS23502.NrfServices

open FiveGLean.Spec

/-- NF types. -/
inductive NfType where
  | udm | udr | ausf | pcf | bsf | chf | amf | smf | upf | nwdaf | adrf | nef | scp | mbSmf | dccf
  | easdf | tsctsf | trustedAf | af | nssaaf | pcscf | hss | dcsf | mf | imsAs | mrf | mrfp
  | aiotf | adm | ddnmf | nsacf | lmf
  deriving DecidableEq, Repr

/-- The items of `list` that the sender holds, if the NF concerned is `target`. -/
def itemsFor {α : Type} (nf target : NfType) (list : List α) (has : α → Bool) : List α :=
  if nf == target then list.filter has else []

/-! ## Registration (5.2.7.2.2) -/

/-- The Home Network Identifiers that an NF gives: the PLMN ID, the NID for an SNPN and,
optionally, a realm in addition. -/
structure HomeNetworkIds where
  plmnId : String
  nid : Option String
  realm : Option String
  deriving DecidableEq, Repr

/-- Some NFs may include, in addition to the PLMN ID (and NID), a Home Network Identifier in
the form of a realm, for instance that of a Credentials Holder or of a DCS. -/
@[req "REQ-23502-5.2.7.2.2-001"]
def homeNetworkIdsInProfile (plmnId : String) (nid : Option String) (realm : String)
    (addsRealm : Bool) : HomeNetworkIds :=
  ⟨plmnId, nid, if addsRealm then some realm else none⟩

/-- An AMF may include the GUAMIs for which it can serve as backup for failure or
maintenance. -/
@[req "REQ-23502-5.2.7.2.2-002"]
def amfBackupGuamis (nf : NfType) (canBackUp : List Nat) (includes : Bool) : List Nat :=
  if nf == .amf && includes then canBackUp else []

/-- Items of a CHF profile. -/
inductive ChfItem where
  | supiRanges | gpsiRanges | chfGroupId | plmnRanges
  deriving DecidableEq, Repr

/-- A CHF may register SUPI ranges, GPSI ranges, a CHF group ID and PLMN ranges. -/
@[req "REQ-23502-5.2.7.2.2-003"]
def chfProfileItems (nf : NfType) (has : ChfItem → Bool) : List ChfItem :=
  itemsFor nf .chf [.supiRanges, .gpsiRanges, .chfGroupId, .plmnRanges] has

/-- A CHF that provides neither an NF Set ID nor an NF Service Set ID provides its pair of
primary and secondary instances; another CHF may. -/
@[req "REQ-23502-5.2.7.2.2-004"]
def chfInstancePair (nf : NfType) (providesNfSetId providesNfServiceSetId chooses : Bool)
    (pair : Nat × Nat) : Option (Nat × Nat) :=
  if nf == .chf && ((!providesNfSetId && !providesNfServiceSetId) || chooses) then some pair
  else none

/-- Items of a trusted AF profile. -/
inductive TrustedAfItem where
  | snssaiDnnCombinations | applicationIds | eventIds | internalGroupIds
  | ueIpToSupiMappingSupport | vflCapabilityPerAnalyticsId
  deriving DecidableEq, Repr

/-- A trusted AF may register its S-NSSAI and DNN combinations, application IDs, event IDs,
internal group IDs, whether it maps UE IP addresses to SUPIs and, when it acts as a VFL server or
client, its VFL capability per analytics ID. -/
@[req "REQ-23502-5.2.7.2.2-005" "REQ-23502-5.2.7.2.2-006" "REQ-23502-5.2.7.2.2-007"
  "REQ-23502-5.2.7.2.2-008"]
def trustedAfProfileItems (nf : NfType) (actsInVfl : Bool) (has : TrustedAfItem → Bool) :
    List TrustedAfItem :=
  itemsFor nf .trustedAf
    [.snssaiDnnCombinations, .applicationIds, .eventIds, .internalGroupIds,
      .ueIpToSupiMappingSupport] has ++
  itemsFor nf .trustedAf [.vflCapabilityPerAnalyticsId] (fun item => actsInVfl && has item)

/-- Capabilities a PCF may register. -/
inductive PcfCapability where
  | proSe | v2x | a2x | rangingSlPositioning
  deriving DecidableEq, Repr

/-- A PCF may register the 5G ProSe, V2X, A2X and Ranging/SL Positioning capabilities. -/
@[req "REQ-23502-5.2.7.2.2-009" "REQ-23502-5.2.7.2.2-010" "REQ-23502-5.2.7.2.2-011"
  "REQ-23502-5.2.7.2.2-012"]
def pcfProfileCapabilities (nf : NfType) (has : PcfCapability → Bool) : List PcfCapability :=
  itemsFor nf .pcf [.proSe, .v2x, .a2x, .rangingSlPositioning] has

/-- A PCF may register that it supports URSP delivery in EPS. -/
@[req "REQ-23502-5.2.7.2.2-013"]
def pcfUrspInEpsIndication (nf : NfType) (supports indicates : Bool) : Option String :=
  if nf == .pcf && supports && indicates then some "URSP delivery in EPS supported" else none

/-- Items of an NWDAF profile. -/
inductive NwdafItem where
  | analyticsIds | servingAreaAndAnalyticsDelay | aggregationCapability
  | metadataProvisioningCapability | roamingExchangeCapability
  deriving DecidableEq, Repr

/-- An NWDAF may register its analytics IDs, its serving area and supported analytics delay per
analytics ID, and the aggregation, metadata provisioning and roaming exchange capabilities it
provides. -/
@[req "REQ-23502-5.2.7.2.2-015" "REQ-23502-5.2.7.2.2-016" "REQ-23502-5.2.7.2.2-017"
  "REQ-23502-5.2.7.2.2-018"]
def nwdafProfileItems (nf : NfType) (has : NwdafItem → Bool) : List NwdafItem :=
  itemsFor nf .nwdaf
    [.analyticsIds, .servingAreaAndAnalyticsDelay, .aggregationCapability,
      .metadataProvisioningCapability, .roamingExchangeCapability] has

/-- The ML model information of an NWDAF containing MTLF. -/
inductive MtlfItem where
  | mlModelSnssais | mlModelAreasOfInterest | mlModelInteroperabilityIndicator
  deriving DecidableEq, Repr

/-- An NWDAF containing MTLF may register, per analytics ID, the S-NSSAIs and areas of interest
of its trained ML models and the ML model interoperability indicator. -/
@[req "REQ-23502-5.2.7.2.2-019"]
def mtlfProfileItems (nf : NfType) (containsMtlf : Bool) (has : MtlfItem → Bool) :
    List MtlfItem :=
  itemsFor nf .nwdaf
    [.mlModelSnssais, .mlModelAreasOfInterest, .mlModelInteroperabilityIndicator]
    (fun item => containsMtlf && has item)

/-- With a data management service, the NF Set IDs and NF types of the data sources of an NWDAF,
which it may register. -/
@[req "REQ-23502-5.2.7.2.2-020"]
def nwdafDataSources (nf : NfType) (dataManagementAvailable includes : Bool)
    (sources : List (Nat × NfType)) : List (Nat × NfType) :=
  if nf == .nwdaf && dataManagementAvailable && includes then sources else []

/-- Storage capabilities of an ADRF. -/
inductive AdrfCapability where
  | dataAndAnalyticsStorage | mlModelStorage
  deriving DecidableEq, Repr

/-- An ADRF may register the storage and retrieval capabilities it has, for data and analytics and
for ML models. -/
@[req "REQ-23502-5.2.7.2.2-022" "REQ-23502-5.2.7.2.2-023"]
def adrfProfileCapabilities (nf : NfType) (available : AdrfCapability → Bool) :
    List AdrfCapability :=
  itemsFor nf .adrf [.dataAndAnalyticsStorage, .mlModelStorage] available

/-- Items of a NEF profile. -/
inductive NefItem where
  | afEventIds | untrustedAfSnssaiDnn | afApplicationIds | externalIdRanges
  | externalGroupIdRanges | domainNames | ueIpToGpsiMappingSupport
  | supportedTaiList | supportedDnaiList | untrustedAfVflCapability
  deriving DecidableEq, Repr

/-- A NEF may register the event IDs, the S-NSSAI and DNN of the untrusted AF it serves,
application IDs, external identifier ranges, external group ID ranges and domain names. -/
@[req "REQ-23502-5.2.7.2.2-024"]
def nefProfileItems (nf : NfType) (has : NefItem → Bool) : List NefItem :=
  itemsFor nf .nef
    [.afEventIds, .untrustedAfSnssaiDnn, .afApplicationIds, .externalIdRanges,
      .externalGroupIdRanges, .domainNames] has

/-- A NEF may register whether the untrusted AF maps UE IP addresses to GPSIs. -/
@[req "REQ-23502-5.2.7.2.2-025"]
def nefMappingIndication (nf : NfType) (untrustedAfMaps includes : Bool) : Option Bool :=
  if nf == .nef && includes then some untrustedAfMaps else none

/-- A local NEF may additionally register its supported TAIs or DNAIs. -/
@[req "REQ-23502-5.2.7.2.2-026"]
def localNefProfileItems (nf : NfType) (isLocal : Bool) (has : NefItem → Bool) : List NefItem :=
  itemsFor nf .nef [.supportedTaiList, .supportedDnaiList] (fun item => isLocal && has item)

/-- For an untrusted AF it reaches that can act as VFL client or server, the NEF may register the
AF's VFL capability per analytics ID. -/
@[req "REQ-23502-5.2.7.2.2-027"]
def nefUntrustedAfVfl (nf : NfType) (afActsInVfl includes : Bool) (perAnalyticsId : List Nat) :
    List Nat :=
  if nf == .nef && afActsInVfl && includes then perAnalyticsId else []

/-- What an SCP can reach. -/
inductive ScpItem where
  | scpDomains | remotePlmns | endpointAddressesOrDomains | nfSetsServed
  deriving DecidableEq, Repr

/-- An SCP may register its SCP domains, the remote PLMNs it reaches, the addresses accessible
through it and the NF sets it serves. -/
@[req "REQ-23502-5.2.7.2.2-029" "REQ-23502-5.2.7.2.2-030" "REQ-23502-5.2.7.2.2-031"
  "REQ-23502-5.2.7.2.2-032"]
def scpProfileItems (nf : NfType) (has : ScpItem → Bool) : List ScpItem :=
  itemsFor nf .scp [.scpDomains, .remotePlmns, .endpointAddressesOrDomains, .nfSetsServed] has

/-- Items of an MB-SMF profile. -/
inductive MbSmfItem where
  | serviceArea | mbsSessionIds | areaSessionIds | mbsServiceAreas
  deriving DecidableEq, Repr

/-- An MB-SMF may register its service area, MBS session IDs, area session IDs and MBS service
areas. -/
@[req "REQ-23502-5.2.7.2.2-033"]
def mbSmfProfileItems (nf : NfType) (has : MbSmfItem → Bool) : List MbSmfItem :=
  itemsFor nf .mbSmf [.serviceArea, .mbsSessionIds, .areaSessionIds, .mbsServiceAreas] has

/-- Items of a DCCF profile. -/
inductive DccfItem where
  | servingArea | dataSourceNfTypes | dataSourceNfSetIds | relocationSupport
  deriving DecidableEq, Repr

/-- A DCCF may register its serving area, the NF types and NF Set IDs of the data sources and the
support for relocation of data subscriptions. -/
@[req "REQ-23502-5.2.7.2.2-034"]
def dccfProfileItems (nf : NfType) (has : DccfItem → Bool) : List DccfItem :=
  itemsFor nf .dccf [.servingArea, .dataSourceNfTypes, .dataSourceNfSetIds, .relocationSupport] has

/-- Items of an EASDF profile. -/
inductive EasdfItem where
  | snssai | dnn | n6AddressOfPsaUpf | dnsSecurityProtocols | location | dnai
  deriving DecidableEq, Repr

/-- An EASDF may register S-NSSAI, DNN, the N6 IP address of the PSA UPF, its DNS security
protocols, its location and a DNAI. -/
@[req "REQ-23502-5.2.7.2.2-036"]
def easdfProfileItems (nf : NfType) (has : EasdfItem → Bool) : List EasdfItem :=
  itemsFor nf .easdf [.snssai, .dnn, .n6AddressOfPsaUpf, .dnsSecurityProtocols, .location, .dnai]
    has

/-- UAS and multi-member support of a NEF. -/
inductive NefSupport where
  | uasNf | multiMemberAfSessionWithQos | memberUeSelectionAssistance
  deriving DecidableEq, Repr

/-- A NEF may register its UAS NF, multi-member AF session with QoS and member UE selection
support. -/
@[req "REQ-23502-5.2.7.2.2-037"]
def nefSupportedFunctions (nf : NfType) (has : NefSupport → Bool) : List NefSupport :=
  itemsFor nf .nef [.uasNf, .multiMemberAfSessionWithQos, .memberUeSelectionAssistance] has

/-- A range of addresses the NAT of a UPF uses towards the DN, possibly per IP domain, DNN and
S-NSSAI. -/
structure NatRange where
  first : Nat
  last : Nat
  ipDomain : Option String
  dnn : Option String
  snssai : Option Nat
  deriving DecidableEq, Repr

/-- A UPF that can expose NAT information may register the NAT address ranges, each possibly for
an IP domain, DNN and S-NSSAI. -/
@[req "REQ-23502-5.2.7.2.2-038" "REQ-23502-5.2.7.2.2-039"]
def upfNatRanges (nf : NfType) (canExposeNat includes : Bool) (ranges : List NatRange) :
    List NatRange :=
  if nf == .upf && canExposeNat && includes then ranges else []

/-- A UPF may register the protocol with which the N6 delay to the measurement endpoint in the DN
is measured. -/
@[req "REQ-23502-5.2.7.2.2-040"]
def upfN6DelayProtocol (nf : NfType) (protocol : String) (includes : Bool) : Option String :=
  if nf == .upf && includes then some protocol else none

/-- Items of a DCSF profile. -/
inductive DcsfItem where
  | imsDomainNames | callingIdentityImpuRange | calledIdentityImpuRange | impiRange
  deriving DecidableEq, Repr

/-- A DCSF may register the IMS domain names, the IMPU ranges of calling or called identities and
the IMPI range it serves. -/
@[req "REQ-23502-5.2.7.2.2-041"]
def dcsfProfileItems (nf : NfType) (has : DcsfItem → Bool) : List DcsfItem :=
  itemsFor nf .dcsf
    [.imsDomainNames, .callingIdentityImpuRange, .calledIdentityImpuRange, .impiRange] has

/-- Items of an MF profile. -/
inductive MfItem where
  | dataChannelMediaCapabilities | mfLocation
  deriving DecidableEq, Repr

/-- An MF may register its data channel media capabilities and its location. -/
@[req "REQ-23502-5.2.7.2.2-042"]
def mfProfileItems (nf : NfType) (has : MfItem → Bool) : List MfItem :=
  itemsFor nf .mf [.dataChannelMediaCapabilities, .mfLocation] has

/-- An IMS AS may register the IMS Data Channel events it supports. -/
@[req "REQ-23502-5.2.7.2.2-043"]
def imsAsDcEvents (nf : NfType) (events : List Nat) (includes : Bool) : List Nat :=
  if nf == .imsAs && includes then events else []

/-- An SMF may register that it supports Local Offloading Management. -/
@[req "REQ-23502-5.2.7.2.2-044"]
def smfLomIndication (nf : NfType) (supportsLom indicates : Bool) : Option String :=
  if nf == .smf && supportsLom && indicates then some "Local Offloading Management" else none

/-- An SMF that supports Local Offloading Management may register its LOM service areas. -/
@[req "REQ-23502-5.2.7.2.2-045"]
def smfLomServiceAreas (nf : NfType) (supportsLom includes : Bool) (areas : List Nat) :
    List Nat :=
  if nf == .smf && supportsLom && includes then areas else []

/-- An AIOTF may register its information of TS 23.369 clause 4.5.6. -/
@[req "REQ-23502-5.2.7.2.2-046"]
def aiotfProfileInformation (nf : NfType) (information : Nat) (includes : Bool) : Option Nat :=
  if nf == .aiotf && includes then some information else none

/-- An ADM may register its information of TS 23.369 clause 4.5.6. -/
@[req "REQ-23502-5.2.7.2.2-047"]
def admProfileInformation (nf : NfType) (information : Nat) (includes : Bool) : Option Nat :=
  if nf == .adm && includes then some information else none

/-! ## Profile update (5.2.7.2.3) -/

/-- What an NFUpdate provides from the new profile `(element, value)`: all of it when replacing
the profile, the elements to be updated when updating parts of it. -/
@[req "REQ-23502-5.2.7.2.3-001" "REQ-23502-5.2.7.2.3-002"]
def profileUpdateContent (replaceFullProfile : Bool) (newProfile : List (String × Nat))
    (toUpdate : String → Bool) : List (String × Nat) :=
  if replaceFullProfile then newProfile else newProfile.filter fun element => toUpdate element.1

/-! ## Status subscriptions (5.2.7.2.5) -/

/-- The same identifiers in a status subscription: the realm is an optional addition. -/
@[req "REQ-23502-5.2.7.2.5-001"]
def homeNetworkIdsInSubscription (plmnId : String) (nid : Option String) (realm : String)
    (addsRealm : Bool) : HomeNetworkIds :=
  ⟨plmnId, nid, if addsRealm then some realm else none⟩

/-- AMF filters of a subscription. -/
inductive AmfFilter where
  | guamis | amfSet | amfRegion | tais
  deriving DecidableEq, Repr

/-- For AMFs, the consumer may include GUAMIs, an AMF Set, an AMF Region or TAIs. -/
@[req "REQ-23502-5.2.7.2.5-002"]
def amfSubscriptionFilters (target : NfType) (has : AmfFilter → Bool) : List AmfFilter :=
  itemsFor target .amf [.guamis, .amfSet, .amfRegion, .tais] has

/-- For SMFs, the consumer may include TAIs. -/
@[req "REQ-23502-5.2.7.2.5-003"]
def smfSubscriptionTais (target : NfType) (tais : List Nat) (includes : Bool) : List Nat :=
  if target == .smf && includes then tais else []

/-- NWDAF filters of a subscription. -/
inductive NwdafFilter where
  | analyticsIds | tais | dataSourceNfSetsAndTypes | aggregationOrMetadataCapability
  | mlModelAccuracyChecking | analyticsAccuracyChecking | roamingExchangeCapability
  deriving DecidableEq, Repr

/-- For NWDAFs, the consumer may include analytics IDs, TAIs, the NF Set IDs and types of data
sources and the aggregation or metadata provisioning capability. -/
@[req "REQ-23502-5.2.7.2.5-005" "REQ-23502-5.2.7.2.5-006" "REQ-23502-5.2.7.2.5-007"
  "REQ-23502-5.2.7.2.5-008"]
def nwdafSubscriptionFilters (target : NfType) (has : NwdafFilter → Bool) : List NwdafFilter :=
  itemsFor target .nwdaf
    [.analyticsIds, .tais, .dataSourceNfSetsAndTypes, .aggregationOrMetadataCapability] has

/-- For NWDAFs, the consumer may also include the ML model accuracy checking, analytics accuracy
checking and roaming exchange capabilities. -/
@[req "REQ-23502-5.2.7.2.5-009" "REQ-23502-5.2.7.2.5-010" "REQ-23502-5.2.7.2.5-011"]
def nwdafAccuracyFilters (target : NfType) (has : NwdafFilter → Bool) : List NwdafFilter :=
  itemsFor target .nwdaf
    [.mlModelAccuracyChecking, .analyticsAccuracyChecking, .roamingExchangeCapability] has

/-- For an NWDAF containing MTLF, the consumer may include the ML model filter information. -/
@[req "REQ-23502-5.2.7.2.5-012"]
def mtlfSubscriptionFilters (target : NfType) (containsMtlf : Bool) (has : MtlfItem → Bool) :
    List MtlfItem :=
  itemsFor target .nwdaf
    [.mlModelSnssais, .mlModelAreasOfInterest, .mlModelInteroperabilityIndicator]
    (fun item => containsMtlf && has item)

/-- For an NWDAF containing MTLF that trains models for LMF based AI/ML positioning, an LMF may
include the LMF-based AI/ML positioning indication. -/
@[req "REQ-23502-5.2.7.2.5-013"]
def positioningSubscriptionIndication (consumer target : NfType)
    (trainsForPositioning includes : Bool) : Option String :=
  if consumer == .lmf && target == .nwdaf && trainsForPositioning && includes then
    some "LMF-based AI/ML positioning"
  else none

/-- Horizontal Federated Learning filters. -/
inductive HflFilter where
  | flCapabilityType | timePeriodOfInterest
  deriving DecidableEq, Repr

/-- For an NWDAF containing MTLF with HFL capability, the consumer may include the FL capability
type and a time period of interest. -/
@[req "REQ-23502-5.2.7.2.5-014"]
def hflSubscriptionFilters (target : NfType) (hasHfl : Bool) (has : HflFilter → Bool) :
    List HflFilter :=
  itemsFor target .nwdaf [.flCapabilityType, .timePeriodOfInterest]
    (fun filter => hasHfl && has filter)

/-- For an NWDAF containing MTLF with VFL capability, the consumer may include VFL capability
information per analytics ID. -/
@[req "REQ-23502-5.2.7.2.5-015"]
def vflSubscriptionInformation (target : NfType) (hasVfl includes : Bool)
    (perAnalyticsId : List Nat) : List Nat :=
  if target == .nwdaf && hasVfl && includes then perAnalyticsId else []

/-- For ADRFs, the consumer may include the storage and retrieval capabilities. -/
@[req "REQ-23502-5.2.7.2.5-017" "REQ-23502-5.2.7.2.5-018"]
def adrfSubscriptionFilters (target : NfType) (has : AdrfCapability → Bool) :
    List AdrfCapability :=
  itemsFor target .adrf [.dataAndAnalyticsStorage, .mlModelStorage] has

/-- For NEFs, the consumer may include event IDs provided by an AF. -/
@[req "REQ-23502-5.2.7.2.5-019"]
def nefSubscriptionEventIds (target : NfType) (events : List Nat) (includes : Bool) : List Nat :=
  if target == .nef && includes then events else []

/-- VFL roles. -/
inductive VflRole where
  | client | server
  deriving DecidableEq, Repr

/-- For NEFs, the request may also include the AF's VFL capability type that is required. -/
@[req "REQ-23502-5.2.7.2.5-020"]
def nefSubscriptionVflType (target : NfType) (required : List VflRole) (includes : Bool) :
    List VflRole :=
  if target == .nef && includes then required else []

/-- What a consumer may give when it subscribes to DCCFs. -/
inductive DccfFilter where
  | tais | dataSourceNfTypes | dataSourceNfSetIds | relocationSupport
  deriving DecidableEq, Repr

/-- For DCCFs, the consumer may include TAIs, the NF types and NF Set IDs of data sources and the
support for relocation of data subscriptions. -/
@[req "REQ-23502-5.2.7.2.5-022" "REQ-23502-5.2.7.2.5-023" "REQ-23502-5.2.7.2.5-024"
  "REQ-23502-5.2.7.2.5-025"]
def dccfSubscriptionFilters (target : NfType) (has : DccfFilter → Bool) : List DccfFilter :=
  itemsFor target .dccf [.tais, .dataSourceNfTypes, .dataSourceNfSetIds, .relocationSupport] has

/-- For a trusted AF acting as VFL client or server, the consumer may include VFL capability
information per analytics ID. -/
@[req "REQ-23502-5.2.7.2.5-026"]
def trustedAfSubscriptionVfl (target : NfType) (afActsInVfl includes : Bool)
    (perAnalyticsId : List Nat) : List Nat :=
  if target == .trustedAf && afActsInVfl && includes then perAnalyticsId else []

/-! ## Discovery requests (5.2.7.3.2) -/

/-- The routing information of a UE that a request for a UDM or AUSF may include: the Routing
Indicator, alone or with the Home Network Public Key identifier. -/
@[req "REQ-23502-5.2.7.3.2-001"]
def routingParameters (target : NfType) (routingIndicator : Nat) (publicKeyId : Option Nat)
    (includes : Bool) : Option (Nat × Option Nat) :=
  if (target == .udm || target == .ausf) && includes then
    some (routingIndicator, publicKeyId)
  else none

/-- The UE's Home Network Identifier that a request for a UDM or AUSF may include: the PLMN ID,
with the NID in the case of SNPN. -/
@[req "REQ-23502-5.2.7.3.2-002"]
def homeNetworkIdentifier (target : NfType) (plmnId : Nat) (nid : Option Nat) (includes : Bool) :
    Option (Nat × Option Nat) :=
  if (target == .udm || target == .ausf) && includes then some (plmnId, nid) else none

/-- In a discovery of a UDM or AUSF, some NFs may include a realm in addition to the PLMN ID
(and NID) of the UE. -/
@[req "REQ-23502-5.2.7.3.2-003"]
def homeNetworkIdsInRequest (target : NfType) (plmnId : String) (nid : Option String)
    (realm : String) (addsRealm : Bool) : Option HomeNetworkIds :=
  if target == .udm || target == .ausf then
    some ⟨plmnId, nid, if addsRealm then some realm else none⟩
  else none

/-- A request for an NSSAAF may include the Home Network Identifier as a realm. -/
@[req "REQ-23502-5.2.7.3.2-004"]
def nssaafRealm (target : NfType) (realm : String) (includes : Bool) : Option String :=
  if target == .nssaaf && includes then some realm else none

/-- AMF parameters of a discovery request. -/
inductive AmfQuery where
  | amfRegion | amfSet | guami | targetTais
  deriving DecidableEq, Repr

/-- A consumer other than an MB-SMF may ask for an AMF by region, set, GUAMI and target TAIs. -/
@[req "REQ-23502-5.2.7.3.2-006"]
def amfQueryParameters (target consumer : NfType) (has : AmfQuery → Bool) : List AmfQuery :=
  itemsFor target .amf [.amfRegion, .amfSet, .guami, .targetTais]
    (fun parameter => consumer != .mbSmf && has parameter)

/-- A request for a UDR, UDM, AUSF, PCF or BSF may include the group ID of that NF type that the
consumer is configured with: (NF type, group ID). -/
@[req "REQ-23502-5.2.7.3.2-007"]
def groupIdParameter (target : NfType) (configured : NfType → Option Nat) (includes : Bool) :
    Option (NfType × Nat) :=
  if (target == .udr || target == .udm || target == .ausf || target == .pcf || target == .bsf)
      && includes then
    (configured target).map fun group => (target, group)
  else none

/-- Subscriber parameters of a request for a UDM. -/
inductive UdmQuery where
  | supi | gpsi | internalGroupId | externalGroupId
  deriving DecidableEq, Repr

/-- A request for a UDM may include SUPI, GPSI, Internal Group ID and External Group ID. -/
@[req "REQ-23502-5.2.7.3.2-008"]
def udmQueryParameters (target : NfType) (has : UdmQuery → Bool) : List UdmQuery :=
  itemsFor target .udm [.supi, .gpsi, .internalGroupId, .externalGroupId] has

/-- Parameters of a request for a UPF. -/
inductive UpfQuery where
  | smfAreaIdentity | ueAddress | atsssSteering | moqRelay | upfEventExposure | eventIds
  | configurableCapabilities | natExposure | ipOrMacFilterDetection
  deriving DecidableEq, Repr

/-- A request for a UPF may include the SMF Area Identity, the UE address and the functionalities
the UPF has to support. -/
@[req "REQ-23502-5.2.7.3.2-009"]
def upfQueryParameters (target : NfType) (has : UpfQuery → Bool) : List UpfQuery :=
  itemsFor target .upf
    [.smfAreaIdentity, .ueAddress, .atsssSteering, .moqRelay, .upfEventExposure, .eventIds,
      .configurableCapabilities, .natExposure, .ipOrMacFilterDetection] has

/-- Parameters of a request for a CHF. -/
inductive ChfQuery where
  | supi | gpsi | chfGroupId
  deriving DecidableEq, Repr

/-- A request for a CHF may include SUPI, GPSI or, optionally, a CHF group ID. -/
@[req "REQ-23502-5.2.7.3.2-010"]
def chfQueryParameters (target : NfType) (has : ChfQuery → Bool) : List ChfQuery :=
  itemsFor target .chf [.supi, .gpsi, .chfGroupId] has

/-- Whether a capability is required of the instance, or only preferred. -/
inductive Demand where
  | requested | preferred
  deriving DecidableEq, Repr

/-- A request for a PCF or SMF may ask for an instance that supports MA PDU sessions. -/
@[req "REQ-23502-5.2.7.3.2-011"]
def maPduSessionDemand (target : NfType) (asks : Bool) : Option Demand :=
  if (target == .pcf || target == .smf) && asks then some .requested else none

/-- A request for a PCF may state that DNN replacement support is preferred. -/
@[req "REQ-23502-5.2.7.3.2-012"]
def dnnReplacementDemand (target : NfType) (asks : Bool) : Option Demand :=
  if target == .pcf && asks then some .preferred else none

/-- A request for a PCF or SMF may state that slice replacement support is preferred. -/
@[req "REQ-23502-5.2.7.3.2-013"]
def sliceReplacementDemand (target : NfType) (asks : Bool) : Option Demand :=
  if (target == .pcf || target == .smf) && asks then some .preferred else none

/-- A request for a PCF may include the 5G ProSe, V2X, A2X and Ranging/SL Positioning
capabilities. -/
@[req "REQ-23502-5.2.7.3.2-014" "REQ-23502-5.2.7.3.2-015" "REQ-23502-5.2.7.3.2-016"
  "REQ-23502-5.2.7.3.2-018"]
def pcfQueryCapabilities (target : NfType) (has : PcfCapability → Bool) : List PcfCapability :=
  itemsFor target .pcf [.proSe, .v2x, .a2x, .rangingSlPositioning] has

/-- A request for a PCF may include the URSP delivery in EPS capability. -/
@[req "REQ-23502-5.2.7.3.2-017"]
def urspInEpsQuery (target : NfType) (asks : Bool) : Option String :=
  if target == .pcf && asks then some "URSP delivery in EPS supported" else none

/-- Parameters of a request for an NWDAF. -/
inductive NwdafQuery where
  | analyticsIds | tais | aggregationOrMetadataCapability
  | realTimeIndicationAndDataSources
  deriving DecidableEq, Repr

/-- A request for an NWDAF may include analytics IDs, TAIs, the aggregation or metadata
provisioning capability, and a real-time communication indication per analytics ID with the NF Set
IDs and types of the data sources. -/
@[req "REQ-23502-5.2.7.3.2-020" "REQ-23502-5.2.7.3.2-021" "REQ-23502-5.2.7.3.2-022"
  "REQ-23502-5.2.7.3.2-023"]
def nwdafQueryParameters (target : NfType) (has : NwdafQuery → Bool) : List NwdafQuery :=
  itemsFor target .nwdaf
    [.analyticsIds, .tais, .aggregationOrMetadataCapability, .realTimeIndicationAndDataSources] has

/-- The roaming exchange capability is asked of an NWDAF when data or analytics exchange between
PLMNs is needed, if the consumer includes it. -/
@[req "REQ-23502-5.2.7.3.2-024"]
def roamingExchangeQuery (target : NfType) (exchangeNeeded includes : Bool) : Option String :=
  if target == .nwdaf && exchangeNeeded && includes then some "roaming exchange capability"
  else none

/-- Parameters about trained ML models in a request for an NWDAF containing MTLF. -/
inductive TrainedModelQuery where
  | snssais | areasOfInterest | consumerInformation
  deriving DecidableEq, Repr

/-- For an NWDAF containing MTLF, the request may include the S-NSSAIs and areas of interest of
the trained ML model required and information on the consumer. -/
@[req "REQ-23502-5.2.7.3.2-025"]
def trainedModelQuery (target : NfType) (containsMtlf : Bool) (has : TrainedModelQuery → Bool) :
    List TrainedModelQuery :=
  itemsFor target .nwdaf [.snssais, .areasOfInterest, .consumerInformation]
    (fun parameter => containsMtlf && has parameter)

/-- For an NWDAF containing MTLF, the request may include the LMF-based AI/ML positioning
indication. -/
@[req "REQ-23502-5.2.7.3.2-026"]
def positioningQueryIndication (target : NfType) (containsMtlf includes : Bool) : Option String :=
  if target == .nwdaf && containsMtlf && includes then some "LMF-based AI/ML positioning"
  else none

/-- For an NWDAF containing MTLF with HFL client capability, the request may include the NF Set
IDs and NF types where data for local training can be collected. -/
@[req "REQ-23502-5.2.7.3.2-027"]
def hflDataSourceQuery (target : NfType) (containsMtlf hasHflClient includes : Bool)
    (sources : List (Nat × NfType)) : List (Nat × NfType) :=
  if target == .nwdaf && containsMtlf && hasHflClient && includes then sources else []

/-- The VFL capability type required of an NWDAF. -/
@[req "REQ-23502-5.2.7.3.2-028"]
def nwdafRequiredVflType (target : NfType) (required : List VflRole) (includes : Bool) :
    List VflRole :=
  if target == .nwdaf && includes then required else []

/-- A request for an ADRF may include the storage and retrieval capabilities. -/
@[req "REQ-23502-5.2.7.3.2-030" "REQ-23502-5.2.7.3.2-031"]
def adrfQueryCapabilities (target : NfType) (has : AdrfCapability → Bool) :
    List AdrfCapability :=
  itemsFor target .adrf [.dataAndAnalyticsStorage, .mlModelStorage] has

/-- Parameters of a request for an HSS. -/
inductive HssQuery where
  | impi | impu | hssGroupId
  deriving DecidableEq, Repr

/-- A request for an HSS may include IMPI, IMPU and HSS Group ID. -/
@[req "REQ-23502-5.2.7.3.2-032"]
def hssQueryParameters (target : NfType) (has : HssQuery → Bool) : List HssQuery :=
  itemsFor target .hss [.impi, .impu, .hssGroupId] has

/-- Location parameters of a request for an SMF. -/
inductive SmfLocationQuery where
  | ueTai
  | locationOrServingScope
  | lomServiceArea
  | taiList
  deriving DecidableEq, Repr

/-- A request for an SMF may include the UE location (TAI), the location or serving scope of the
SMF, a Local Offloading Management service area (for SMFs that support it) or a TAI list. -/
@[req "REQ-23502-5.2.7.3.2-034" "REQ-23502-5.2.7.3.2-035" "REQ-23502-5.2.7.3.2-036"]
def smfLocationParameters (target : NfType) (lomWanted : Bool) (has : SmfLocationQuery → Bool) :
    List SmfLocationQuery :=
  itemsFor target .smf [.ueTai, .locationOrServingScope, .taiList] has ++
  itemsFor target .smf [.lomServiceArea] (fun parameter => lomWanted && has parameter)

/-- Parameters of a request for a P-CSCF. -/
inductive PcscfQuery where
  | ueLocation | ueAddressOrPrefix | accessType
  deriving DecidableEq, Repr

/-- A request for a P-CSCF may include the UE location, the UE IP address or prefix and the Access
Type. -/
@[req "REQ-23502-5.2.7.3.2-037"]
def pcscfQueryParameters (target : NfType) (has : PcscfQuery → Bool) : List PcscfQuery :=
  itemsFor target .pcscf [.ueLocation, .ueAddressOrPrefix, .accessType] has

/-- Parameters of a request for a NEF. -/
inductive NefQuery where
  | afEventIds | afIdentification | afVflCapabilityType | timePeriodOfInterest
  | vflInteroperability | featureIds | serviceArea
  | externalId | externalGroupId | domainName | supportedTaiList | supportedDnaiList
  deriving DecidableEq, Repr

/-- A request for a NEF may include AF event IDs and an AF identification. -/
@[req "REQ-23502-5.2.7.3.2-038"]
def nefQueryEvents (target : NfType) (has : NefQuery → Bool) : List NefQuery :=
  itemsFor target .nef [.afEventIds, .afIdentification] has

/-- A request for a NEF may also include the AF VFL capability type, a time period of interest,
VFL interoperability indicators, feature IDs and a service area. -/
@[req "REQ-23502-5.2.7.3.2-039"]
def nefQueryVfl (target : NfType) (has : NefQuery → Bool) : List NefQuery :=
  itemsFor target .nef
    [.afVflCapabilityType, .timePeriodOfInterest, .vflInteroperability, .featureIds, .serviceArea]
    has

/-- An AF consumer may include an External Identifier, External Group Identifier or domain
name. -/
@[req "REQ-23502-5.2.7.3.2-040"]
def afConsumerQuery (target consumer : NfType) (has : NefQuery → Bool) : List NefQuery :=
  itemsFor target .nef [.externalId, .externalGroupId, .domainName]
    (fun parameter => consumer == .af && has parameter)

/-- A request for a local NEF may additionally include supported TAIs or DNAIs. -/
@[req "REQ-23502-5.2.7.3.2-041"]
def localNefQuery (target : NfType) (targetIsLocal : Bool) (has : NefQuery → Bool) :
    List NefQuery :=
  itemsFor target .nef [.supportedTaiList, .supportedDnaiList]
    (fun parameter => targetIsLocal && has parameter)

/-- CIoT 5GS optimisation indications. -/
inductive CiotIndication where
  | controlPlane | userPlane
  deriving DecidableEq, Repr

/-- A request for an SMF may include the Control Plane or User Plane CIoT 5GS Optimisation
Indication. -/
@[req "REQ-23502-5.2.7.3.2-042"]
def smfCiotIndication (target : NfType) (indication : CiotIndication) (includes : Bool) :
    Option CiotIndication :=
  if target == .smf && includes then some indication else none

/-- Parameters of a request for an NSACF. -/
inductive NsacfQuery where
  | snssais | nsacServiceAreaIdentifier | serviceCapability
  deriving DecidableEq, Repr

/-- A request for an NSACF may include S-NSSAIs, the NSAC Service Area Identifier and the NSACF
service capability. -/
@[req "REQ-23502-5.2.7.3.2-043"]
def nsacfQueryParameters (target : NfType) (has : NsacfQuery → Bool) : List NsacfQuery :=
  itemsFor target .nsacf [.snssais, .nsacServiceAreaIdentifier, .serviceCapability] has

/-- A request for an SCP may include SCP domains, a remote PLMN, endpoint addresses and NF sets
served. -/
@[req "REQ-23502-5.2.7.3.2-046" "REQ-23502-5.2.7.3.2-047" "REQ-23502-5.2.7.3.2-048"
  "REQ-23502-5.2.7.3.2-049"]
def scpQueryParameters (target : NfType) (has : ScpItem → Bool) : List ScpItem :=
  itemsFor target .scp [.scpDomains, .remotePlmns, .endpointAddressesOrDomains, .nfSetsServed] has

/-- Parameters of a request for an MB-SMF. -/
inductive MbSmfQuery where
  | ueTai | mbsSessionId | areaSessionId
  deriving DecidableEq, Repr

/-- A request for an MB-SMF may include the UE location (TAI), an MBS Session ID and an Area
Session ID. -/
@[req "REQ-23502-5.2.7.3.2-050"]
def mbSmfQueryParameters (target : NfType) (has : MbSmfQuery → Bool) : List MbSmfQuery :=
  itemsFor target .mbSmf [.ueTai, .mbsSessionId, .areaSessionId] has

/-- Parameters of a request for a 5G DDNMF. -/
inductive DdnmfQuery where
  | supi | ipAddressOrFqdn
  deriving DecidableEq, Repr

/-- A request for a 5G DDNMF may include a SUPI and the IP address or FQDN of the DDNMF. -/
@[req "REQ-23502-5.2.7.3.2-052"]
def ddnmfQueryParameters (target : NfType) (has : DdnmfQuery → Bool) : List DdnmfQuery :=
  itemsFor target .ddnmf [.supi, .ipAddressOrFqdn] has

/-- A request for a DCCF may include TAIs, the NF types and NF Set IDs of data sources and the
support for relocation of data subscriptions. -/
@[req "REQ-23502-5.2.7.3.2-053"]
def dccfQueryParameters (target : NfType) (has : DccfFilter → Bool) : List DccfFilter :=
  itemsFor target .dccf [.tais, .dataSourceNfTypes, .dataSourceNfSetIds, .relocationSupport] has

/-- A request for an EASDF may include S-NSSAI, DNN, the N6 IP address of the PSA UPF, DNS
security protocols, location and DNAI. -/
@[req "REQ-23502-5.2.7.3.2-055"]
def easdfQueryParameters (target : NfType) (has : EasdfItem → Bool) : List EasdfItem :=
  itemsFor target .easdf [.snssai, .dnn, .n6AddressOfPsaUpf, .dnsSecurityProtocols, .location,
    .dnai] has

/-- A request for an AMF may say whether the instance has to support SNPN Onboarding. -/
@[req "REQ-23502-5.2.7.3.2-057"]
def snpnOnboardingQuery (target : NfType) (supportWanted includes : Bool) : Option Bool :=
  if target == .amf && includes then some supportWanted else none

/-- A request for an SMF may say whether the instance has to support User Plane Remote
Provisioning. -/
@[req "REQ-23502-5.2.7.3.2-058"]
def remoteProvisioningQuery (target : NfType) (supportWanted includes : Bool) : Option Bool :=
  if target == .smf && includes then some supportWanted else none

/-- A request for a NEF may include UAS NF, multi-member AF session with QoS and member UE
selection support. -/
@[req "REQ-23502-5.2.7.3.2-059"]
def nefSupportQuery (target : NfType) (has : NefSupport → Bool) : List NefSupport :=
  itemsFor target .nef [.uasNf, .multiMemberAfSessionWithQos, .memberUeSelectionAssistance] has

/-- Parameters of a request for an NSSAAF. -/
inductive NssaafQuery where
  | supi | internalGroupId
  deriving DecidableEq, Repr

/-- A request for an NSSAAF may include a SUPI or an Internal Group ID. -/
@[req "REQ-23502-5.2.7.3.2-060"]
def nssaafQueryParameters (target : NfType) (has : NssaafQuery → Bool) : List NssaafQuery :=
  itemsFor target .nssaaf [.supi, .internalGroupId] has

/-- Parameters of a request for a DCSF. -/
inductive DcsfQuery where
  | callingPartyImpu | calledPartySipOrTelUri
  deriving DecidableEq, Repr

/-- A request for a DCSF may include the IMPU of the calling party and the SIP or Tel URI of the
called party. -/
@[req "REQ-23502-5.2.7.3.2-061"]
def dcsfQueryParameters (target : NfType) (has : DcsfQuery → Bool) : List DcsfQuery :=
  itemsFor target .dcsf [.callingPartyImpu, .calledPartySipOrTelUri] has

/-- A request for an MF may include the required data channel media capabilities and the MF
location. -/
@[req "REQ-23502-5.2.7.3.2-062"]
def mfQueryParameters (target : NfType) (has : MfItem → Bool) : List MfItem :=
  itemsFor target .mf [.dataChannelMediaCapabilities, .mfLocation] has

/-- A request for an IMS AS may include the supported IMS Data Channel events. -/
@[req "REQ-23502-5.2.7.3.2-063"]
def imsAsQueryDcEvents (target : NfType) (events : List Nat) (includes : Bool) : List Nat :=
  if target == .imsAs && includes then events else []

/-- A request for a trusted AF acting as VFL client or server may include VFL capability
information per analytics ID. -/
@[req "REQ-23502-5.2.7.3.2-064"]
def trustedAfQueryVfl (target : NfType) (afActsInVfl includes : Bool) (perAnalyticsId : List Nat) :
    List Nat :=
  if target == .trustedAf && afActsInVfl && includes then perAnalyticsId else []

/-- Indirect communication features a consumer may ask of the target domain. -/
inductive IndirectFeature where
  | withDelegatedDiscovery | withoutDelegatedDiscovery
  deriving DecidableEq, Repr

/-- For a target in another PLMN or domain, the request may indicate support of indirect
communication with NF selection at the target domain, with or without delegated discovery, or
both. -/
@[req "REQ-23502-5.2.7.3.2-065"]
def indirectCommunicationIndications (inOtherPlmnOrDomain : Bool)
    (indicates : IndirectFeature → Bool) : List IndirectFeature :=
  if inOtherPlmnOrDomain then
    [.withDelegatedDiscovery, .withoutDelegatedDiscovery].filter indicates
  else []

/-- A request for an AIOTF may include the information of TS 23.369 clause 5.3.1. -/
@[req "REQ-23502-5.2.7.3.2-066"]
def aiotfQueryInformation (target : NfType) (information : Nat) (includes : Bool) : Option Nat :=
  if target == .aiotf && includes then some information else none

/-- A request for an ADM may include the information of TS 23.369 clause 5.3.2. -/
@[req "REQ-23502-5.2.7.3.2-067"]
def admQueryInformation (target : NfType) (information : Nat) (includes : Bool) : Option Nat :=
  if target == .adm && includes then some information else none

/-! ## Discovery answers -/

/-- A service instance of a registered NF. -/
structure ServiceInstance where
  serviceName : String
  serviceInstanceId : Nat
  endpointAddresses : Option (List Nat ⊕ String)
  deriving DecidableEq, Repr

/-- An NF instance profile in a discovery answer. `address` is an FQDN or IP addresses. -/
structure InstanceProfile where
  nfType : NfType
  nfInstanceId : Nat
  address : String ⊕ List Nat
  services : List ServiceInstance
  deriving DecidableEq, Repr

/-- The profiles of a discovery answer: one per matching NF instance, each with its NF type,
instance ID, FQDN or IP addresses and, where it has them, its service instances. -/
@[req "REQ-23502-5.2.7.3.2-068"]
def answerProfiles (registered : List InstanceProfile) (matching : Nat → Bool) :
    List InstanceProfile :=
  registered.filter fun profile => matching profile.nfInstanceId

/-- The Endpoint Addresses of a service instance: a list of IP addresses, or an FQDN. -/
@[req "REQ-23502-5.2.7.3.2-069"]
def endpointAddresses (asFqdn : Bool) (ipAddresses : List Nat) (fqdn : String) :
    List Nat ⊕ String :=
  if asFqdn then .inr fqdn else .inl ipAddresses

/-- An answer about an AMF may include the GUAMIs it can back up for failure or maintenance. -/
@[req "REQ-23502-5.2.7.3.2-070"]
def answerBackupGuamis (target : NfType) (canBackUp : List Nat) (includes : Bool) : List Nat :=
  if target == .amf && includes then canBackUp else []

/-- NWDAF items of an answer. -/
inductive NwdafAnswer where
  | analyticsIds | positioningIndication | dataSourcesAndServingArea
  | aggregationOrMetadataCapability
  deriving DecidableEq, Repr

/-- An answer about an NWDAF may include analytics IDs, the LMF-based positioning indication, the
data sources and serving area and the aggregation or metadata capability it provides. -/
@[req "REQ-23502-5.2.7.3.2-072" "REQ-23502-5.2.7.3.2-073" "REQ-23502-5.2.7.3.2-074"
  "REQ-23502-5.2.7.3.2-075"]
def nwdafAnswerItems (target : NfType) (has : NwdafAnswer → Bool) : List NwdafAnswer :=
  itemsFor target .nwdaf
    [.analyticsIds, .positioningIndication, .dataSourcesAndServingArea,
      .aggregationOrMetadataCapability] has

/-- The supported analytics delays in an answer, for the analytics IDs for which the request
carried a Real-Time Communication Indication. -/
@[req "REQ-23502-5.2.7.3.2-076"]
def answerAnalyticsDelays (target : NfType) (delays : List (Nat × Nat))
    (realTimeAsked : Nat → Bool) : List (Nat × Nat) :=
  if target == .nwdaf then delays.filter fun (analyticsId, _) => realTimeAsked analyticsId
  else []

/-- An answer about an NWDAF may include the ML model filter information. -/
@[req "REQ-23502-5.2.7.3.2-077"]
def answerMlModelFilter (target : NfType) (has : MtlfItem → Bool) : List MtlfItem :=
  itemsFor target .nwdaf
    [.mlModelSnssais, .mlModelAreasOfInterest, .mlModelInteroperabilityIndicator] has

/-- An answer about an NWDAF with FL capability may include, per analytics ID, the FL capability
type and the time interval supporting FL: (analytics ID, (roles, interval)). -/
@[req "REQ-23502-5.2.7.3.2-078"]
def answerFlCapability (target : NfType) (hasFl includes : Bool)
    (perAnalyticsId : List (Nat × List VflRole × Option (Nat × Nat))) :
    List (Nat × List VflRole × Option (Nat × Nat)) :=
  if target == .nwdaf && hasFl && includes then perAnalyticsId else []

/-- VFL capability of an NWDAF for one analytics ID. -/
structure VflCapability where
  analyticsId : Nat
  roles : List VflRole
  timeInterval : Option (Nat × Nat)
  interoperabilityIndicator : Option Nat
  featureIds : Option (List Nat)
  deriving DecidableEq, Repr

/-- The VFL capability information of an answer: as registered, the interoperability indicator and
feature IDs only for a VFL client. -/
@[req "REQ-23502-5.2.7.3.2-079"]
def answerVflCapability (target : NfType) (hasVfl includes : Bool)
    (registered : List VflCapability) : List VflCapability :=
  if target == .nwdaf && hasVfl && includes then
    registered.map fun c =>
      if c.roles.contains .client then c
      else { c with interoperabilityIndicator := none, featureIds := none }
  else []

/-- An answer about a trusted AF may include application IDs, event IDs and internal group IDs. -/
@[req "REQ-23502-5.2.7.3.2-080"]
def trustedAfAnswerItems (target : NfType) (has : TrustedAfItem → Bool) : List TrustedAfItem :=
  itemsFor target .trustedAf [.applicationIds, .eventIds, .internalGroupIds] has

/-- An answer about a trusted AF acting as VFL server or client may include its VFL capability per
analytics ID. -/
@[req "REQ-23502-5.2.7.3.2-081"]
def trustedAfAnswerVfl (target : NfType) (afActsInVfl includes : Bool)
    (perAnalyticsId : List Nat) : List Nat :=
  if target == .trustedAf && afActsInVfl && includes then perAnalyticsId else []

/-- Areas of an SMF in an answer. -/
inductive SmfArea where
  | smfServiceArea | lomServiceArea
  deriving DecidableEq, Repr

/-- An answer about an SMF may include its service area and, if it supports Local Offloading
Management, the LOM service area. -/
@[req "REQ-23502-5.2.7.3.2-082"]
def smfAnswerAreas (target : NfType) (supportsLom : Bool) (has : SmfArea → Bool) : List SmfArea :=
  itemsFor target .smf [.smfServiceArea] has ++
  itemsFor target .smf [.lomServiceArea] (fun area => supportsLom && has area)

/-- An answer about an SMF may include that it supports Local Offloading Management. -/
@[req "REQ-23502-5.2.7.3.2-083"]
def smfAnswerLomCapability (target : NfType) (supportsLom includes : Bool) : Option String :=
  if target == .smf && supportsLom && includes then some "Local Offloading Management" else none

/-- NEF items of an answer. -/
inductive NefAnswer where
  | afEventIds | afVflCapabilityType | timePeriodOfInterest | vflInteroperability | featureIds
  | serviceArea | untrustedAfSnssaiDnn
  deriving DecidableEq, Repr

/-- An answer about a NEF may include AF event IDs, the AF VFL capability information and the
S-NSSAI and DNN combinations of the untrusted AF. -/
@[req "REQ-23502-5.2.7.3.2-084"]
def nefAnswerItems (target : NfType) (has : NefAnswer → Bool) : List NefAnswer :=
  itemsFor target .nef
    [.afEventIds, .afVflCapabilityType, .timePeriodOfInterest, .vflInteroperability, .featureIds,
      .serviceArea, .untrustedAfSnssaiDnn] has

/-- An answer about a 5G DDNMF may include its IP address or FQDN. -/
@[req "REQ-23502-5.2.7.3.2-085"]
def ddnmfAnswerAddress (target : NfType) (address : String ⊕ List Nat) (includes : Bool) :
    Option (String ⊕ List Nat) :=
  if target == .ddnmf && includes then some address else none

/-- An answer about an MB-SMF may include MBS session IDs, area session IDs and MBS service
areas. -/
@[req "REQ-23502-5.2.7.3.2-086"]
def mbSmfAnswerItems (target : NfType) (has : MbSmfItem → Bool) : List MbSmfItem :=
  itemsFor target .mbSmf [.mbsSessionIds, .areaSessionIds, .mbsServiceAreas] has

end FiveGLean.TS23502.NrfServices
