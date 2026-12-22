/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.DataInfos

/-!
# TS 29.510 clause 6.1.6.2: the remaining NF type specific data types

NWDAF, LMF, GMLC, NEF, AF, P-CSCF, HSS, UDSF, SCP, SEPP, MFAF, EASDF, DCCF, NSACF, MB-SMF, ...
-/

namespace FiveGLean.TS29510.Data.Info

open FiveGLean.Spec FiveGLean.TS29502.Data FiveGLean.TS29510.Data

/-- An IE that shall be present when `fact` holds. -/
def mandatoryIf (name fact : String) : R := shall name (.is fact)

/-- An IE that may be present, with a description of its content. -/
def optionalIe (name content : String) : R := permitted name .always [content]

/-- Absence of a list says nothing about support; a present list is what is supported. -/
def maybeSupported (list : Option (List String)) (item : String) : Bool :=
  (list.map (·.contains item)).getD true

/-! ## `NwdafInfo` and capabilities -/

@[req "REQ-29510-6.1.6.2.45-001" "REQ-29510-6.1.6.2.45-002"]
def nwdafTaiAccepts {T : Type} [BEq T] := @taiListAccepts T _

/-- `taiWeightList` needs a TAI list; a TAI without weight has the lowest one, 1. -/
@[req "REQ-29510-6.1.6.2.45-003" "REQ-29510-6.1.6.2.45-004"]
def taiWeightListAllowed (hasTaiList hasRangeList hasWeights : Bool) : Bool :=
  !hasWeights || hasTaiList || hasRangeList

@[req "REQ-29510-6.1.6.2.45-005"]
def taiWeight {T : Type} [BEq T] (weights : List (T × Nat)) (tai : T) : Nat :=
  (weights.lookup tai).getD 1

theorem taiWeight_default {T : Type} [BEq T] (t : T) : taiWeight [] t = 1 := rfl

/-- An absent capability, serving NF type or set list means none is declared. -/
@[req "REQ-29510-6.1.6.2.45-006" "REQ-29510-6.1.6.2.45-007"]
def nwdafCapability (v : Option (List String)) : List String := v.getD []

@[req "REQ-29510-6.1.6.2.45-008" "REQ-29510-6.1.6.2.45-009"]
def servingFrom : List R :=
  [optionalIe "servingNfTypeList" "NF types data is collected from",
   optionalIe "servingNfSetIdList" "NF sets data is collected from"]

@[req "REQ-29510-6.1.6.2.45-010" "REQ-29510-6.1.6.2.45-011"]
def posCases (mlModelProvisionUePositioning : Bool) (cases : Option (List String)) : Bool :=
  cases.isNone || mlModelProvisionUePositioning

@[req "REQ-29510-6.1.6.2.76-001" "REQ-29510-6.1.6.2.76-002"
  "REQ-29510-6.1.6.2.76-003" "REQ-29510-6.1.6.2.76-004"]
def nwdafAnalyticsSupport := supports
@[req "REQ-29510-6.1.6.2.76-005"]
def nwdafRoamingExchange := supports

/-! ## `LmfInfo` and `GmlcInfo` -/

/-- An LMF dedicated to external client types lists them, and the NRF should only offer it for
those client types. -/
@[req "REQ-29510-6.1.6.2.46-001" "REQ-29510-6.1.6.2.46-002"]
def dedicatedCandidate (servingClientTypes : Option (List String)) (queried : String) : Bool :=
  (servingClientTypes.map (·.contains queried)).getD true

#guard dedicatedCandidate (some ["EMERGENCY_SERVICES"]) "EMERGENCY_SERVICES"
#guard !dedicatedCandidate (some ["EMERGENCY_SERVICES"]) "VALUE_ADDED_SERVICES"
#guard dedicatedCandidate none "VALUE_ADDED_SERVICES"

@[req "REQ-29510-6.1.6.2.46-003"]
def lmfId : R := optionalIe "lmfId" "LMF identification"

/-- A default LMF for EPS-initiated deferred location keeps the Deferred Routing Identifier of
TS 23.003 clause 28.20.2.4. -/
@[req "REQ-29510-6.1.6.2.46-004"]
def defaultLmfId : R :=
  shall "lmfId" (.is "default LMF for deferred location established in EPS")
    ["Deferred Routing Identifier for EPS Initiated Deferred Location"]

@[req "REQ-29510-6.1.6.2.46-005" "REQ-29510-6.1.6.2.46-006"]
def lmfAccessTypes (v : Option (List String)) : List String :=
  orAll v ["3GPP_ACCESS", "NON_3GPP_ACCESS"]

@[req "REQ-29510-6.1.6.2.46-007" "REQ-29510-6.1.6.2.46-008"]
def lmfAnNodeTypes (v : Option (List String)) : List String := orAll v ["GNB", "NG_ENB"]

@[req "REQ-29510-6.1.6.2.46-009" "REQ-29510-6.1.6.2.46-010"]
def lmfRatTypes (v : Option (List String)) (all : List String) : List String := orAll v all

theorem lmfRatTypes_absent (all : List String) : lmfRatTypes none all = all := rfl

@[req "REQ-29510-6.1.6.2.46-011" "REQ-29510-6.1.6.2.46-012"
  "REQ-29510-6.1.6.2.46-013" "REQ-29510-6.1.6.2.46-014"]
def lmfAreas : List R :=
  [optionalIe "taiList" "TAIs served, possibly non-3GPP",
   optionalIe "taiRangeList" "TAI ranges served, possibly non-3GPP"]

@[req "REQ-29510-6.1.6.2.46-015" "REQ-29510-6.1.6.2.46-016"]
def gadShapesAndPru : List R :=
  [optionalIe "supportedGADShapes" "GAD shapes supported",
   optionalIe "pruExistenceInfo" "PRU existence information"]

@[req "REQ-29510-6.1.6.2.46-017" "REQ-29510-6.1.6.2.46-018" "REQ-29510-6.1.6.2.46-019"]
def lmfPositioningSupport := supports

/-- `aimlPosInd` may only be `true` when present. -/
@[req "REQ-29510-6.1.6.2.46-020" "REQ-29510-6.1.6.2.46-021"]
def aimlPosIndRule : R := holds "aimlPosInd" ["true"]

@[req "REQ-29510-6.1.6.2.116-001" "REQ-29510-6.1.6.2.116-002"
  "REQ-29510-6.1.6.2.116-003" "REQ-29510-6.1.6.2.116-004"]
def pruAreas : List R :=
  [optionalIe "taiList" "PRU TAIs, possibly non-3GPP",
   optionalIe "taiRangeList" "PRU TAI ranges, possibly non-3GPP"]

@[req "REQ-29510-6.1.6.2.47-001" "REQ-29510-6.1.6.2.47-002"]
def gmlcCandidate := dedicatedCandidate

/-- The ISDN numbers of a GMLC in international format (E.164), TBCD encoded. -/
@[req "REQ-29510-6.1.6.2.47-003" "REQ-29510-6.1.6.2.47-004" "REQ-29510-6.1.6.2.47-005"]
def gmlcNumbers : R :=
  shall "gmlcNumbers" (.is "configured with GMLC numbers") ["TBCD ISDN international number"]

/-- TBCD: two digits per octet, the first in the low nibble, an odd count padded with `0xF`. -/
def tbcd : List Nat → List UInt8
  | [] => []
  | [a] => [UInt8.ofNat (0xF0 + a % 16)]
  | a :: b :: rest => UInt8.ofNat (b % 16 * 16 + a % 16) :: tbcd rest

#guard tbcd [3, 3, 1] == [0x33, 0xF1]

theorem tbcd_length : ∀ l : List Nat, (tbcd l).length = (l.length + 1) / 2
  | [] => rfl
  | [_] => by simp [tbcd]
  | a :: b :: rest => by
    simp only [tbcd, List.length_cons, tbcd_length rest]
    omega

@[req "REQ-29510-6.1.6.2.108-001"]
def scNumber : List Nat → List UInt8 := tbcd

/-! ## `NefInfo`, `AfEventExposureData`, `TrustAfInfo` -/

@[req "REQ-29510-6.1.6.2.48-001"]
def nefId : R := mandatoryIf "nefId" "NIDD service supported"
@[req "REQ-29510-6.1.6.2.48-002" "REQ-29510-6.1.6.2.48-003"]
def nefTaiAccepts {T : Type} [BEq T] := @taiListAccepts T _
@[req "REQ-29510-6.1.6.2.48-004"]
def unTrustAfInfoList : R := permitted "unTrustAfInfoList" (.is "AF supports VFL") ["VFL capability"]
@[req "REQ-29510-6.1.6.2.48-005" "REQ-29510-6.1.6.2.48-006" "REQ-29510-6.1.6.2.48-007"]
def nefFunctionSupport := supports

/-- `afIds` and `appIds`, when present, pair element by element with `afEvents`. -/
@[req "REQ-29510-6.1.6.2.50-001" "REQ-29510-6.1.6.2.50-002"]
def pairedWith {A B : Type} (events : List A) (ids : Option (List B)) : Bool :=
  (ids.map fun l => l.length == events.length).getD true

theorem pairedWith_absent {A B : Type} (e : List A) : pairedWith (B := B) e none = true := rfl

@[req "REQ-29510-6.1.6.2.50-003" "REQ-29510-6.1.6.2.50-004" "REQ-29510-6.1.6.2.50-005"]
def gnssTais : R := permitted "taiList" (.is "AfEvent GNSS_ASSISTANCE_DATA") ["TAIs served"]
@[req "REQ-29510-6.1.6.2.50-006" "REQ-29510-6.1.6.2.50-007" "REQ-29510-6.1.6.2.50-008"]
def gnssTaiRanges : R :=
  permitted "taiRangeList" (.is "AfEvent GNSS_ASSISTANCE_DATA") ["TAI ranges served"]

@[req "REQ-29510-6.1.6.2.96-001" "REQ-29510-6.1.6.2.96-002" "REQ-29510-6.1.6.2.96-003"]
def trustAfTais : R := gnssTais
@[req "REQ-29510-6.1.6.2.96-004" "REQ-29510-6.1.6.2.96-005" "REQ-29510-6.1.6.2.96-006"]
def trustAfTaiRanges : R := gnssTaiRanges

/-! ## `PcscfInfo`, `NfServiceSetCond`, `NfInfo`, `HssInfo`, `UdsfInfo`, `IwmscInfo` -/

@[req "REQ-29510-6.1.6.2.53-001" "REQ-29510-6.1.6.2.53-002"]
def pcscfAccessTypes (v : Option (List String)) : List String :=
  orAll v ["3GPP_ACCESS", "NON_3GPP_ACCESS"]
@[req "REQ-29510-6.1.6.2.53-003"]
def pcscfDnnOk := dnnOk
@[req "REQ-29510-6.1.6.2.53-004"]
def servingPlmns : R := optionalIe "servingPlmns" "PLMNs served by the P-CSCF"

@[req "REQ-29510-6.1.6.2.56-001"]
def nfInfoType : R := shall "nfType" .always ["type of the NF"]

@[req "REQ-29510-6.1.6.2.57-001"]
def additionalDiamAddresses : R :=
  permitted "additionalDiamAddresses" (.has "hssDiameterAddress")

@[req "REQ-29510-6.1.6.2.63-001"]
def storageIdRanges : R := mandatoryIf "storageIdRanges" "UDSF of this version"

/-! ## `ScpInfo` and `SeppInfo` -/

@[req "REQ-29510-6.1.6.2.65-001"]
def scpDomainKeys (keys : List String) : Bool := keys.eraseDups == keys

/-- Ports given per scheme: the keys are `http` or `https`, the values port numbers. -/
def portsOk (supported : List String) (ports : List (String × Nat)) : Bool :=
  ports.all (fun p => (p.1 == "http" || p.1 == "https") && p.2 < 65536) &&
  supported.all fun s => (ports.lookup s).isSome

@[req "REQ-29510-6.1.6.2.65-002" "REQ-29510-6.1.6.2.65-003" "REQ-29510-6.1.6.2.65-004"]
def scpPortRules : List R :=
  [mandatoryIf "scpPorts" "no port information per SCP domain",
   optionalIe "scpPorts" "default ports"]

@[req "REQ-29510-6.1.6.2.65-005" "REQ-29510-6.1.6.2.65-006"]
def scpPortsOk := portsOk

#guard portsOk ["http", "https"] [("http", 80), ("https", 443)]
#guard !portsOk ["http", "https"] [("http", 80)]
#guard !portsOk ["http"] [("ftp", 21)]

/-- Address lists reachable through the SCP. -/
@[req "REQ-29510-6.1.6.2.65-007" "REQ-29510-6.1.6.2.65-008"
  "REQ-29510-6.1.6.2.65-009" "REQ-29510-6.1.6.2.65-010"]
def scpReachableAddresses : List R :=
  [optionalIe "ipv4Addresses" "IPv4 reachable", optionalIe "ipv6Prefixes" "IPv6 reachable",
   optionalIe "ipv4AddrRanges" "IPv4 reachable", optionalIe "ipv6PrefixRanges" "IPv6 reachable"]

@[req "REQ-29510-6.1.6.2.65-011"]
def ipReachability : R := optionalIe "ipReachability" "reachable IP address types"

@[req "REQ-29510-6.1.6.2.65-012" "REQ-29510-6.1.6.2.65-013"]
def scpCapabilities : R := mandatoryIf "scpCapabilities" "supports an SCP capability"

/-- An absent capability list says nothing; an empty one says there is none. -/
@[req "REQ-29510-6.1.6.2.65-014"]
def scpSupports (v : Option (List String)) (cap : String) : Option Bool := v.map (·.contains cap)

theorem scpSupports_unknown (c : String) : scpSupports none c = none := rfl
theorem scpSupports_empty (c : String) : scpSupports (some []) c = some false := rfl

@[req "REQ-29510-6.1.6.2.66-001" "REQ-29510-6.1.6.2.66-002"
  "REQ-29510-6.1.6.2.66-003" "REQ-29510-6.1.6.2.66-004"]
def scpDomainPortRules : List R :=
  [mandatoryIf "scpPorts" "no port information for this domain",
   shallNot "scpPorts" (.is "ports in scpIpEndPoints"),
   optionalIe "scpPorts" "default ports"]

@[req "REQ-29510-6.1.6.2.66-005" "REQ-29510-6.1.6.2.66-006"]
def scpDomainPortsOk := portsOk

/-- The prefix of the domain prevails over the one of `ScpInfo`. -/
@[req "REQ-29510-6.1.6.2.66-007"]
def scpPrefixFor (domain info : Option String) : Option String := domain.orElse fun _ => info

@[req "REQ-29510-6.1.6.2.72-001" "REQ-29510-6.1.6.2.72-002" "REQ-29510-6.1.6.2.72-003"]
def seppPortRules : List R :=
  [mandatoryIf "seppPorts" "non default ports", optionalIe "seppPorts" "default ports"]
@[req "REQ-29510-6.1.6.2.72-004" "REQ-29510-6.1.6.2.72-005"]
def seppPortsOk := portsOk

/-- A SEPP that reaches no remote PLMN announces the dummy PLMN `000`-`00`. -/
@[req "REQ-29510-6.1.6.2.72-006"]
def remotePlmnList (remote : List (String × String)) : List (String × String) :=
  if remote.isEmpty then [("000", "00")] else remote

theorem remotePlmnList_nonempty (r : List (String × String)) : remotePlmnList r ≠ [] := by
  unfold remotePlmnList
  cases r <;> simp

@[req "REQ-29510-6.1.6.2.72-007" "REQ-29510-6.1.6.2.72-008"]
def n32Purposes : R :=
  should "n32Purposes" (.is "SEPP supports specific N32 purposes") ["N32 purposes"]

/-! ## `MfafInfo`, `EasdfInfo`, `DccfInfo`, `NsacfInfo` -/

@[req "REQ-29510-6.1.6.2.75-001" "REQ-29510-6.1.6.2.75-002"
  "REQ-29510-6.1.6.2.75-003" "REQ-29510-6.1.6.2.75-004"]
def mfafServing : List R :=
  [optionalIe "servingNfTypeList" "NF types served", optionalIe "servingNfSetIdList" "sets served",
   optionalIe "taiList" "possibly non-3GPP", optionalIe "taiRangeList" "possibly non-3GPP"]

@[req "REQ-29510-6.1.6.2.77-001" "REQ-29510-6.1.6.2.77-002"]
def easdfN6Tunnel : R :=
  permitted "n6TunnelInfoList" (.is "EASDF may serve as V-EASDF for HR-SBO") ["UPInterfaceType N6"]
@[req "REQ-29510-6.1.6.2.77-003"]
def easdfN6TunnelKeys : List String → Bool := validKeys
/-- Absent security protocols mean unknown support. -/
@[req "REQ-29510-6.1.6.2.77-004"]
def easdfSecurity (v : Option (List String)) (protocol : String) : Option Bool :=
  v.map (·.contains protocol)

@[req "REQ-29510-6.1.6.2.79-001"]
def easdfDnnOk := dnnOk

@[req "REQ-29510-6.1.6.2.80-001" "REQ-29510-6.1.6.2.80-002"]
def dccfServing : List R := Info.servingFrom
@[req "REQ-29510-6.1.6.2.80-003" "REQ-29510-6.1.6.2.80-004"]
def dccfTais : List R := lmfAreas
@[req "REQ-29510-6.1.6.2.80-005"]
def dccfRelocation := supports

/-- Only a primary NSACF lists the slices it is primary for over the entire PLMN. -/
@[req "REQ-29510-6.1.6.2.81-001" "REQ-29510-6.1.6.2.81-002"]
def primaryNsacfRules : List R :=
  [mandatoryIf "snssaiListForEntirePlmn" "primary NSACF for a slice",
   shallNot "snssaiListForEntirePlmn" (.not (.is "primary NSACF for a slice"))]
@[req "REQ-29510-6.1.6.2.81-003" "REQ-29510-6.1.6.2.81-004"]
def nsacfTais : List R := lmfAreas
@[req "REQ-29510-6.1.6.2.81-005"]
def nsacSaiList : R := optionalIe "nsacSaiList" "NSAC service areas"

/-! ## `MbSmfInfo`, `MbsSession`, TSCTSF, MB-UPF, `DnnInfoItem` -/

@[req "REQ-29510-6.1.6.2.85-001" "REQ-29510-6.1.6.2.85-002" "REQ-29510-6.1.6.2.85-003"]
def mbSmfKeys : List String → Bool := validKeys

/-- A location dependent MBS session registers one area session per MBS service area, keyed by the
`areaSessionId`. -/
@[req "REQ-29510-6.1.6.2.87-001" "REQ-29510-6.1.6.2.87-002"]
def areaSessionMap {A : Type} (areas : List (Nat × A)) : Bool :=
  (areas.map (·.1)).eraseDups == areas.map (·.1)

@[req "REQ-29510-6.1.6.2.89-001"]
def mbSmfDnnOk := dnnOk
@[req "REQ-29510-6.1.6.2.91-001"]
def tsctsfKeys : List String → Bool := validKeys
@[req "REQ-29510-6.1.6.2.93-001"]
def tsctsfDnnOk := dnnOk
@[req "REQ-29510-6.1.6.2.98-001"]
def infoDnnOk := dnnOk

@[req "REQ-29510-6.1.6.2.94-001"]
def mbUpfInterfaces : R := permitted "interfaceMbUpfInfoList" (.is "discovery response")
@[req "REQ-29510-6.1.6.2.94-002"]
def mbUpfExposedPriority := Profile.exposedPriority
@[req "REQ-29510-6.1.6.2.94-003"]
def mbUpfPfcpFeatures := pfcpFeatureOctets

/-- The collocations of this release. -/
@[req "REQ-29510-6.1.6.2.99-001" "REQ-29510-6.1.6.2.99-002"]
def collocationAllowed (a b : String) : Bool :=
  (a == "MB_SMF" && b == "SMF") || (a == "MB_UPF" && b == "UPF")

/-! ## PCF capabilities -/

@[req "REQ-29510-6.1.6.2.103-001" "REQ-29510-6.1.6.2.103-002"]
def v2xSupport := supports
@[req "REQ-29510-6.1.6.2.105-001" "REQ-29510-6.1.6.2.105-002"
  "REQ-29510-6.1.6.2.105-003" "REQ-29510-6.1.6.2.105-004"]
def proseDirectAndRelaySupport := supports
@[req "REQ-29510-6.1.6.2.105-005" "REQ-29510-6.1.6.2.105-006"
  "REQ-29510-6.1.6.2.105-007" "REQ-29510-6.1.6.2.105-008"]
def proseRemoteAndUeRelaySupport := supports
@[req "REQ-29510-6.1.6.2.105-009" "REQ-29510-6.1.6.2.105-010"
  "REQ-29510-6.1.6.2.105-011" "REQ-29510-6.1.6.2.105-012"]
def proseEndAndMultihopSupport := supports
@[req "REQ-29510-6.1.6.2.105-013" "REQ-29510-6.1.6.2.105-014" "REQ-29510-6.1.6.2.105-015"]
def proseMultihopRelaySupport := supports
@[req "REQ-29510-6.1.6.2.120-001" "REQ-29510-6.1.6.2.120-002"]
def a2xSupport := supports
@[req "REQ-29510-6.1.6.2.122-001" "REQ-29510-6.1.6.2.122-002"]
def adrfSupport := supports

/-! ## `PlmnOauth2`, `RuleSet` and `LocalityDescription` -/

/-- The two lists of consumer PLMNs with and without OAuth2. -/
@[req "REQ-29510-6.1.6.2.102-001" "REQ-29510-6.1.6.2.102-002"]
def plmnOauth2 {P : Type} [BEq P] (required notRequired : List P) (p : P) : Option Bool :=
  if required.contains p then some true else if notRequired.contains p then some false else none

@[req "REQ-29510-6.1.6.2.121-001"]
def ruleSetScopes (apiScopes serviceLevel scopes : List String) : Bool :=
  scopes.all fun s => apiScopes.contains s || serviceLevel.contains s

/-- A location description is a set of items that all have to match. -/
@[req "REQ-29510-6.1.6.2.112-001" "REQ-29510-6.1.6.2.112-002"]
def localityMatches (profile : List (String × String)) (items : List (String × String)) : Bool :=
  items.all fun i => profile.contains i

theorem localityMatches_and (p : List (String × String)) (a b : List (String × String)) :
    localityMatches p (a ++ b) = (localityMatches p a && localityMatches p b) := by
  simp [localityMatches, List.all_append]

/-! ## `SmsfInfo`, `MlModelInterInfo`, `AdmInfo`, `NssfInfo`, `OptionsResponse` -/

@[req "REQ-29510-6.1.6.2.113-001"]
def smsfRoamingUe := supports
@[req "REQ-29510-6.1.6.2.113-002"]
def remotePlmnRangeList : R := optionalIe "remotePlmnRangeList" "remote PLMN ranges served"

@[req "REQ-29510-6.1.6.2.115-001"]
def vendorList : R := optionalIe "vendorList" "vendors authorized to retrieve ML models"

@[req "REQ-29510-6.1.6.2.141-001" "REQ-29510-6.1.6.2.141-002"]
def admInfo : List R :=
  [optionalIe "deviceIdList" "device IDs served", optionalIe "afIdList" "AF IDs served"]

@[req "REQ-29510-6.1.6.2.140-001" "REQ-29510-6.1.6.2.140-002" "REQ-29510-6.1.6.2.140-003"]
def nssfEventSupported := maybeSupported

@[req "REQ-29510-6.1.6.2.68-001"]
def optionsSupportedFeatures : R := mandatoryIf "supportedFeatures" "NRF supports a feature"

/-! ## `MlAnalyticsInfo` and `VflInfo` -/

/-- All analytics identifiers of one instance share the same attribute values. -/
@[req "REQ-29510-6.1.6.2.84-001" "REQ-29510-6.1.6.2.84-002"]
def sameAttributes {A : Type} [BEq A] (ids : List (String × A)) : Bool :=
  (ids.map (·.2)).eraseDups.length ≤ 1

/-- With no analytics identifier listed, any is served and only attributes applying to all are
given. -/
@[req "REQ-29510-6.1.6.2.84-003"]
def servesAnalytics (ids : List String) (id : String) : Bool := ids.isEmpty || ids.contains id

theorem servesAnalytics_any (i : String) : servesAnalytics [] i = true := rfl

@[req "REQ-29510-6.1.6.2.84-004"]
def trackingAreaList : R := optionalIe "trackingAreaList" "TAIs, possibly non-3GPP"

@[req "REQ-29510-6.1.6.2.84-005" "REQ-29510-6.1.6.2.84-006"]
def mlModelInterInfo : R :=
  shall "mlModelInterInfo" (.is "MTLF supports ML model interoperability for FL")
    ["interoperability indicator"]

@[req "REQ-29510-6.1.6.2.84-007"]
def flTimeInterval : R := permitted "flTimeInterval" (.has "flCapabilityType")

@[req "REQ-29510-6.1.6.2.84-008" "REQ-29510-6.1.6.2.84-009"]
def flNfFilters : List R :=
  [permitted "nfTypeList" (.or (.has "flCapabilityType") (.has "vflCapabilityType")),
   permitted "nfSetIdList" (.or (.has "flCapabilityType") (.has "vflCapabilityType"))]

@[req "REQ-29510-6.1.6.2.84-010"]
def vflClientAggrCap : R :=
  shall "vflClientAggrCap" (.is "aggregates other VFL clients as VFL_CLIENT or server and client")

@[req "REQ-29510-6.1.6.2.84-011"]
def vflTimeInterval : R := permitted "vflTimeInterval" (.has "vflCapabilityType")

@[req "REQ-29510-6.1.6.2.84-012"]
def vflInterInfo : R :=
  shall "vflInterInfo" (.is "vflCapabilityType VFL_CLIENT or VFL_SERVER_AND_CLIENT")

@[req "REQ-29510-6.1.6.2.84-013" "REQ-29510-6.1.6.2.84-014"]
def featureIds : R := permitted "featureIds" .always ["features of the provided analytics"]

@[req "REQ-29510-6.1.6.2.138-001"]
def vflSameCapability {A : Type} [BEq A] := @sameAttributes A _
@[req "REQ-29510-6.1.6.2.138-002"]
def vflAggrCap : R := vflClientAggrCap
@[req "REQ-29510-6.1.6.2.138-003"]
def vflInterval : R := optionalIe "vflTimeInterval" "Time Period of Interest"
@[req "REQ-29510-6.1.6.2.138-004"]
def vflInter : R := vflInterInfo
@[req "REQ-29510-6.1.6.2.138-005" "REQ-29510-6.1.6.2.138-006"]
def vflFeatureIds : R := featureIds

/-! ## `CallbackUriPrefixItem`, shared data and shared scopes -/

/-- The prefix for a notification type: the item listing it, else the item with an empty list. -/
@[req "REQ-29510-6.1.6.2.127-001" "REQ-29510-6.1.6.2.127-002"]
def callbackPrefix (items : List (List String × String)) (notificationType : String) :
    Option String :=
  ((items.find? fun i => i.1.contains notificationType).orElse fun _ =>
    items.find? fun i => i.1.isEmpty).map (·.2)

#guard callbackPrefix [(["A"], "a"), ([], "d")] "A" == some "a"
#guard callbackPrefix [(["A"], "a"), ([], "d")] "B" == some "d"

@[req "REQ-29510-6.1.6.2.128-001" "REQ-29510-6.1.6.2.128-002"]
def sharedDataId (s : String) : Bool := isUuidV4 (senderUuid s)

/-- The mandatory attributes of a shared profile or service are filled in and then ignored. -/
@[req "REQ-29510-6.1.6.2.128-003" "REQ-29510-6.1.6.2.128-004"]
def sharedPart {α : Type} (individual shared : Option α) : Option α := mergeShared individual shared

@[req "REQ-29510-6.1.6.2.128-005"]
def authorizedWriteScope : List R :=
  [permitted "authorizedWriteScope" (.is "write access needs authorization"),
   shallNot "authorizedWriteScope" (.not (.is "write access needs authorization"))]

@[req "REQ-29510-6.1.6.2.130-001" "REQ-29510-6.1.6.2.130-002"]
def sharedDataIdListOk (ids : List String) : Bool := ids.all sharedDataId

@[req "REQ-29510-6.1.6.2.132-001" "REQ-29510-6.1.6.2.132-002"]
def sharedScopeSets : R :=
  shall "nfSetIdList" (.is "operation on the shared data authorized to NF sets")

end FiveGLean.TS29510.Data.Info
