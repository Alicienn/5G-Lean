/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.DataEnums
import FiveGLean.TS29510.ApiDisc
import FiveGLean.TS29510.DataSubscription

/-!
# TS 29.510 clause 6.2.6: data model of NF discovery

`SearchResult`, the `NFProfile` and `NFService` of discovery answers, stored searches, preference
results, SCP domain routing information and the related types.
-/

namespace FiveGLean.TS29510.DataDisc

open FiveGLean.Spec FiveGLean.TS29502.Data FiveGLean.TS29510.Data

@[req "REQ-29510-6.2.6.1-001"]
def uuidMatch (received stored : String) : Bool := Data.Enums.uuidMatch received stored

/-! ## `SearchResult` -/

@[req "REQ-29510-6.2.6.2.2-001" "REQ-29510-6.2.6.2.2-002"]
def validityPeriodConsistent (validity : Nat) (cacheControl : String) : Bool :=
  cacheControl == ApiDisc.cacheControl validity

/-- The answer holds the profiles matching the search criteria. -/
@[req "REQ-29510-6.2.6.2.2-003"]
def searchResults {α : Type} (criteria : α → Bool) (registered : List α) : List α :=
  registered.filter criteria

/-- A profile of a discovery answer has no authorization attributes. -/
@[req "REQ-29510-6.2.6.2.2-004"]
def discoveredAttributes (attrs : List (String × String)) : List (String × String) :=
  Data.Subscription.stripAuthorization attrs

/-- Complete profiles only with the feature, `complete-profile=true` and authorization. -/
@[req "REQ-29510-6.2.6.2.2-005" "REQ-29510-6.2.6.2.2-006"]
def completeResults {α : Type} (nrfFeature requested authorized : Bool) (profiles : List α) :
    Option (List α) :=
  if nrfFeature && requested && authorized then some profiles else none

theorem completeResults_needs_authorization {α : Type} (f r : Bool) (p : List α) :
    completeResults f r false p = none := by simp [completeResults]

@[req "REQ-29510-6.2.6.2.2-007"]
def searchId : R := permitted "searchId" (.is "NRF stores the search result")

/-- The number of instances found, when the answer holds fewer (`limit`, `max-payload-size`). -/
@[req "REQ-29510-6.2.6.2.2-008" "REQ-29510-6.2.6.2.2-009"]
def numNfInstComplete (found returned : Nat) : Option Nat :=
  if returned < found then some found else none

@[req "REQ-29510-6.2.6.2.2-010"]
def preferredSearch : R :=
  shall "preferredSearch" (.is "request has a parameter of PreferredSearch")

@[req "REQ-29510-6.2.6.2.2-011"]
def nrfSupportedFeatures : R := should "nrfSupportedFeatures" (.is "NRF supports a feature")

/-- The map of instance information is keyed by the NF instance identifier. -/
@[req "REQ-29510-6.2.6.2.2-012" "REQ-29510-6.2.6.2.2-013" "REQ-29510-6.2.6.2.2-014"]
def instanceInfoMap {I : Type} (enhDiscovery : Bool) (matching : List (String × I)) :
    Option (List (String × I)) :=
  if enhDiscovery then some matching else none

/-- The TAs of the request that no returned NF supports. -/
def unsatisfiedTais {T : Type} [BEq T] (requested served : List T) : List T :=
  requested.filter fun t => !served.contains t

@[req "REQ-29510-6.2.6.2.2-015"]
def searchResultInfo : R :=
  should "searchResultInfo" (.is "tai-list and nf-tai-list-ind, only a subset of TAs supported")

@[req "REQ-29510-6.2.6.2.2-016" "REQ-29510-6.2.6.2.2-017"]
def alteredPriorityInd (altered : Bool) : Option Bool := some altered

/-- `noProfileMatchInfo` only accompanies an empty answer. -/
@[req "REQ-29510-6.2.6.2.2-018" "REQ-29510-6.2.6.2.2-019"]
def noProfileMatchInfo {α R' : Type} (instances : List α) (hasInstanceList : Bool)
    (reason : R') : Option R' :=
  if instances.isEmpty && !hasInstanceList then some reason else none

theorem noProfileMatchInfo_nonempty {α R' : Type} (x : α) (l : List α) (h : Bool) (r : R') :
    noProfileMatchInfo (x :: l) h r = none := rfl

/-- The query parameters that the NRF ignored, each once. -/
@[req "REQ-29510-6.2.6.2.2-020" "REQ-29510-6.2.6.2.2-021" "REQ-29510-6.2.6.2.2-022"]
def ignoredQueryParams (supported requested : List String) : List String :=
  (requested.filter fun p => !supported.contains p).eraseDups

/-- Requested by the target domain's policy and asked for by the consumer. -/
@[req "REQ-29510-6.2.6.2.2-023" "REQ-29510-6.2.6.2.2-024"]
def indComWithDelDiscReq (received policy : Bool) : Option Bool :=
  if received && policy then some true else none

@[req "REQ-29510-6.2.6.2.2-025" "REQ-29510-6.2.6.2.2-026"]
def indComWoDelDiscReq := indComWithDelDiscReq

theorem indCom_never_false (r p : Bool) : indComWithDelDiscReq r p ≠ some false := by
  cases r <;> cases p <;> decide

@[req "REQ-29510-6.2.6.2.2-027" "REQ-29510-6.2.6.2.2-028"]
def indComAddInfo : List R :=
  [permitted "indComAddInfo" (.or (.has "indComWithDelDiscReq") (.has "indComWoDelDiscReq")),
   shallNot "indComAddInfo"
     (.and (.not (.has "indComWithDelDiscReq")) (.not (.has "indComWoDelDiscReq")))]

/-! ## `NFProfile` and `NFService` of the answer -/

@[req "REQ-29510-6.2.6.2.3-001"]
def plmnList : R := shall "plmnList" (.is "PLMN information available")

/-- Without registered PLMN or SNPN lists the NRF returns its own PLMNs. -/
@[req "REQ-29510-6.2.6.2.3-002"]
def returnedPlmns {P : Type} (registered : Option (List P)) (hasSnpns : Bool) (nrfPlmns : List P) :
    List P :=
  match registered with
  | some l => l
  | none => if hasSnpns then [] else nrfPlmns

/-- The slices of the returned profile contain those of its services. -/
@[req "REQ-29510-6.2.6.2.3-003"]
def coversServices {S : Type} [BEq S] := @Data.Profile.coversServices S _
@[req "REQ-29510-6.2.6.2.3-004"]
def coversServicesPerPlmn {P S : Type} [BEq P] [BEq S] :=
  @Data.Profile.coversServicesPerPlmn P S _ _

/-- `interPlmnFqdn` is only shown to requesters of the same PLMN. -/
@[req "REQ-29510-6.2.6.2.3-005" "REQ-29510-6.2.6.2.3-006"]
def returnedInterPlmnFqdn (requesterSamePlmn : Bool) (registered : Option String) :
    Option String :=
  if requesterSamePlmn then registered else none

theorem returnedInterPlmnFqdn_foreign (f : Option String) : returnedInterPlmnFqdn false f = none :=
  rfl

/-- Authorization attributes only appear in complete profiles. -/
def onlyComplete {α : Type} (complete : Bool) (value : Option α) : Option α :=
  if complete then value else none

@[req "REQ-29510-6.2.6.2.3-007" "REQ-29510-6.2.6.2.3-008"]
def allowedPlmns {α : Type} := @onlyComplete α
@[req "REQ-29510-6.2.6.2.3-009" "REQ-29510-6.2.6.2.3-010"]
def allowedSnpns {α : Type} := @onlyComplete α
@[req "REQ-29510-6.2.6.2.3-011"]
def serviceSnpnsPrevail {α : Type} (service profile : Option α) : Option α :=
  Data.Profile.effective service profile
@[req "REQ-29510-6.2.6.2.3-012" "REQ-29510-6.2.6.2.3-013"
  "REQ-29510-6.2.6.2.3-014" "REQ-29510-6.2.6.2.3-015"]
def allowedNfTypesAndDomains {α : Type} := @onlyComplete α
@[req "REQ-29510-6.2.6.2.3-016" "REQ-29510-6.2.6.2.3-017"]
def allowedNssais {α : Type} := @onlyComplete α

@[req "REQ-29510-6.2.6.2.3-018"]
def ruleSetKeys : List String → Bool := validKeys
@[req "REQ-29510-6.2.6.2.3-019" "REQ-29510-6.2.6.2.3-020"]
def allowedRuleSet {α : Type} (complete consumerSupports : Bool) (value : Option α) : Option α :=
  if complete && consumerSupports then value else none

@[req "REQ-29510-6.2.6.2.3-021"]
def extLocalityKeys : List String → Bool := validKeys
@[req "REQ-29510-6.2.6.2.3-022" "REQ-29510-6.2.6.2.3-023"]
def rankKey := Data.Profile.rankKey

@[req "REQ-29510-6.2.6.2.3-024" "REQ-29510-6.2.6.2.3-025"]
def udrInfoList := Data.Profile.infoList
@[req "REQ-29510-6.2.6.2.3-026" "REQ-29510-6.2.6.2.3-027"]
def udmInfoList := Data.Profile.infoList
@[req "REQ-29510-6.2.6.2.3-028" "REQ-29510-6.2.6.2.3-029"]
def ausfInfoList := Data.Profile.infoList
@[req "REQ-29510-6.2.6.2.3-030" "REQ-29510-6.2.6.2.3-031"]
def amfInfoList := Data.Profile.infoList
@[req "REQ-29510-6.2.6.2.3-032" "REQ-29510-6.2.6.2.3-033"]
def smfInfoList := Data.Profile.infoList
@[req "REQ-29510-6.2.6.2.3-034" "REQ-29510-6.2.6.2.3-035"]
def upfInfoList := Data.Profile.infoList
@[req "REQ-29510-6.2.6.2.3-036" "REQ-29510-6.2.6.2.3-037"]
def pcfInfoList := Data.Profile.infoList
@[req "REQ-29510-6.2.6.2.3-038" "REQ-29510-6.2.6.2.3-039"]
def bsfInfoList := Data.Profile.infoList
@[req "REQ-29510-6.2.6.2.3-040" "REQ-29510-6.2.6.2.3-041"]
def chfInfoList := Data.Profile.infoList
@[req "REQ-29510-6.2.6.2.3-042" "REQ-29510-6.2.6.2.3-043"]
def udsfInfoList := Data.Profile.infoList
@[req "REQ-29510-6.2.6.2.3-044" "REQ-29510-6.2.6.2.3-045"]
def nwdafInfoList := Data.Profile.infoList

@[req "REQ-29510-6.2.6.2.3-046" "REQ-29510-6.2.6.2.3-047"
  "REQ-29510-6.2.6.2.3-059" "REQ-29510-6.2.6.2.3-060"]
def infoListKeysA : List String → Bool := validKeys
@[req "REQ-29510-6.2.6.2.3-061" "REQ-29510-6.2.6.2.3-062"
  "REQ-29510-6.2.6.2.3-063" "REQ-29510-6.2.6.2.3-064"]
def infoListKeysB : List String → Bool := validKeys
@[req "REQ-29510-6.2.6.2.3-066" "REQ-29510-6.2.6.2.3-067"
  "REQ-29510-6.2.6.2.3-068" "REQ-29510-6.2.6.2.3-069"]
def infoListKeysC : List String → Bool := validKeys
@[req "REQ-29510-6.2.6.2.3-070" "REQ-29510-6.2.6.2.3-071"]
def infoListKeysD : List String → Bool := validKeys

@[req "REQ-29510-6.2.6.2.3-048" "REQ-29510-6.2.6.2.3-049"]
def serviceMap := Data.Profile.serviceMap
@[req "REQ-29510-6.2.6.2.3-050"]
def snpnList : R := shall "snpnList" (.is "NF pertains to SNPNs")
@[req "REQ-29510-6.2.6.2.3-051" "REQ-29510-6.2.6.2.3-052"]
def onePerNetwork {N : Type} [BEq N] := @Data.Profile.onePerNetwork N _
@[req "REQ-29510-6.2.6.2.3-053"]
def nfSetIdList : R := shall "nfSetIdList" (.is "NF set information available")
@[req "REQ-29510-6.2.6.2.3-054" "REQ-29510-6.2.6.2.3-055"]
def recoveryTimeOf := Data.Profile.recoveryTimeOf
@[req "REQ-29510-6.2.6.2.3-056"]
def scpDomains := Data.Profile.scpDomains
@[req "REQ-29510-6.2.6.2.3-057"]
def smiKey := Data.Profile.smiKey
@[req "REQ-29510-6.2.6.2.3-058"]
def vendorFeatures {F : Type} := @Data.Profile.vendorFeatures F
@[req "REQ-29510-6.2.6.2.3-065"]
def hniList : R := Data.Profile.hniList

@[req "REQ-29510-6.2.6.2.3-072"]
def selectionConditions : R := Data.Profile.selectionConditions
@[req "REQ-29510-6.2.6.2.3-073"]
def usableByConsumer := Data.Profile.usableByConsumer
@[req "REQ-29510-6.2.6.2.3-074" "REQ-29510-6.2.6.2.3-075" "REQ-29510-6.2.6.2.3-076"]
def candidate := Data.Profile.candidate
@[req "REQ-29510-6.2.6.2.3-077" "REQ-29510-6.2.6.2.3-078"]
def sharedProfileDataId := Data.Profile.sharedProfileDataId

@[req "REQ-29510-6.2.6.2.4-001"]
def versionsOk := Data.Profile.versionsOk
@[req "REQ-29510-6.2.6.2.4-002" "REQ-29510-6.2.6.2.4-003"]
def serviceInterPlmnFqdn := returnedInterPlmnFqdn
@[req "REQ-29510-6.2.6.2.4-004"]
def callbackUriPrefixList : R := Data.Profile.callbackUriPrefixList
@[req "REQ-29510-6.2.6.2.4-005" "REQ-29510-6.2.6.2.4-006"]
def serviceAllowedPlmns {α : Type} := @onlyComplete α
@[req "REQ-29510-6.2.6.2.4-007"]
def servicePlmnAllowed {P : Type} [BEq P] := @Data.Profile.plmnAllowed P _
@[req "REQ-29510-6.2.6.2.4-008" "REQ-29510-6.2.6.2.4-009"]
def serviceAllowedSnpns {α : Type} := @onlyComplete α
@[req "REQ-29510-6.2.6.2.4-010"]
def serviceSnpnsOverride {α : Type} := @serviceSnpnsPrevail α
@[req "REQ-29510-6.2.6.2.4-011"]
def serviceSnpnAllowed {P : Type} [BEq P] := @Data.Profile.plmnAllowed P _
@[req "REQ-29510-6.2.6.2.4-012" "REQ-29510-6.2.6.2.4-013"
  "REQ-29510-6.2.6.2.4-014" "REQ-29510-6.2.6.2.4-015"]
def serviceAllowedNfTypesAndDomains {α : Type} := @onlyComplete α
@[req "REQ-29510-6.2.6.2.4-016" "REQ-29510-6.2.6.2.4-017"]
def serviceAllowedNssais {α : Type} := @onlyComplete α
@[req "REQ-29510-6.2.6.2.4-018"]
def oneServiceSetPerNetwork {N : Type} [BEq N] := @Data.Profile.onePerNetwork N _
@[req "REQ-29510-6.2.6.2.4-019"]
def nfServiceSetIdList : R := Data.Profile.nfServiceSetIdList
@[req "REQ-29510-6.2.6.2.4-020"]
def serviceSlices {S : Type} := @Data.Profile.serviceSlices S
@[req "REQ-29510-6.2.6.2.4-021"]
def serviceSubsetPerPlmn {P S : Type} [BEq P] [BEq S] := @Data.Profile.serviceSubsetPerPlmn P S _ _
@[req "REQ-29510-6.2.6.2.4-022" "REQ-29510-6.2.6.2.4-023" "REQ-29510-6.2.6.2.4-024"]
def serviceSnssaisFor {P S : Type} [BEq P] := @Data.Profile.serviceSnssaisFor P S _
@[req "REQ-29510-6.2.6.2.4-025"]
def serviceSmiKey := Data.Profile.smiKey
@[req "REQ-29510-6.2.6.2.4-026"]
def serviceVendorFeatures {F : Type} := @Data.Profile.vendorFeatures F
@[req "REQ-29510-6.2.6.2.4-027" "REQ-29510-6.2.6.2.4-030"]
def scopesDefined := Data.Profile.scopesDefined
@[req "REQ-29510-6.2.6.2.4-028" "REQ-29510-6.2.6.2.4-029"
  "REQ-29510-6.2.6.2.4-031" "REQ-29510-6.2.6.2.4-032"]
def returnedOperations := Data.Profile.notifiedOperations
@[req "REQ-29510-6.2.6.2.4-033"]
def ruleSetKeysOfService : List String → Bool := validKeys
@[req "REQ-29510-6.2.6.2.4-034"]
def allowedScopesRuleSet : R :=
  permitted "allowedScopesRuleSet" (.is "consumer supports Allowed-ruleset")
/-- Only the highest priority matching rule set, or the complete attribute for an authorized
`complete-profile` request. -/
@[req "REQ-29510-6.2.6.2.4-035" "REQ-29510-6.2.6.2.4-036"]
def returnedRuleSets := Data.Profile.notifiedRuleSets
@[req "REQ-29510-6.2.6.2.4-037"]
def serviceSelectionConditions : R := Data.Profile.selectionConditions
@[req "REQ-29510-6.2.6.2.4-038"]
def serviceUsableByConsumer := Data.Profile.usableByConsumer
@[req "REQ-29510-6.2.6.2.4-039" "REQ-29510-6.2.6.2.4-040" "REQ-29510-6.2.6.2.4-041"]
def serviceCandidate := Data.Profile.candidate
@[req "REQ-29510-6.2.6.2.4-042" "REQ-29510-6.2.6.2.4-043"]
def sharedServiceDataId := Data.Profile.sharedProfileDataId
@[req "REQ-29510-6.2.6.2.4-044"]
def addressWithoutTls := Data.Profile.addressWithoutTls

/-! ## Stored search and preferences -/

@[req "REQ-29510-6.2.6.2.5-001"]
def storedAttributes := discoveredAttributes
@[req "REQ-29510-6.2.6.2.5-002" "REQ-29510-6.2.6.2.5-003"]
def storedCompleteResults {α : Type} := @completeResults α

/-- Whether all returned profiles match a preference parameter. -/
def allMatch {α : Type} (preference : α → Bool) (returned : List α) : Bool :=
  returned.all preference

@[req "REQ-29510-6.2.6.2.6-001" "REQ-29510-6.2.6.2.6-002" "REQ-29510-6.2.6.2.6-003"]
def preferenceIndications : List R :=
  [permitted "otherApiVersionsInd" (.is "preferred-api-versions given"),
   permitted "otherLocalityInd" (.is "preferred or ext preferred locality given"),
   permitted "preferredPgwMatchInd" (.is "preferred-pgw-ind given")]
@[req "REQ-29510-6.2.6.2.6-004"]
def pgwMatchInd {α : Type} := @allMatch α
@[req "REQ-29510-6.2.6.2.6-005"]
def analyticsDelaysInd : R :=
  shall "preferredAnalyticsDelaysInd" (.is "preferred-analytics-delays given")
@[req "REQ-29510-6.2.6.2.6-006"]
def analyticsDelaysMatch {α : Type} := @allMatch α
@[req "REQ-29510-6.2.6.2.6-007" "REQ-29510-6.2.6.2.6-008"]
def opConfigCapInd {α : Type} := @allMatch α
@[req "REQ-29510-6.2.6.2.6-009" "REQ-29510-6.2.6.2.6-010"]
def packetInspectionInd {α : Type} := @allMatch α
/-- In `nfInstanceList` these indications describe the single instance, and the "other version"
and "other locality" ones are absent. -/
@[req "REQ-29510-6.2.6.2.6-011"]
def perInstanceIndications : List R :=
  [shallNot "otherApiVersionsInd" (.is "per instance in nfInstanceList"),
   shallNot "otherLocalityInd" (.is "per instance in nfInstanceList")]

/-- The API URI of the NRF that holds the profile, when it is not the one answering. -/
@[req "REQ-29510-6.2.6.2.7-001" "REQ-29510-6.2.6.2.7-002"
  "REQ-29510-6.2.6.2.7-003" "REQ-29510-6.2.6.2.7-004"]
def nrfDiscApiUri (holderRoot : String) (isAnswering : Bool) : Option String :=
  if isAnswering then none else some (ApiDisc.apiUri holderRoot "")

theorem nrfDiscApiUri_other (r : String) : nrfDiscApiUri r false = some (r ++ "/nnrf-disc/v1" ++ "") :=
  rfl

/-- The per-instance `preferredSearch` takes precedence over the one of the search result. -/
@[req "REQ-29510-6.2.6.2.7-005" "REQ-29510-6.2.6.2.7-006"]
def effectivePreferredSearch {α : Type} (perInstance result : Option α) : Option α :=
  perInstance.orElse fun _ => result

/-- Altered priorities are keyed by the JSON pointer (RFC 6901) of the priority in the profile. -/
@[req "REQ-29510-6.2.6.2.7-007" "REQ-29510-6.2.6.2.7-008"]
def alteredPriority (altered : List (String × Nat)) (pointer : String) (registered : Nat) : Nat :=
  (altered.lookup pointer).getD registered

@[req "REQ-29510-6.2.6.2.7-009" "REQ-29510-6.2.6.2.7-010"]
def holderFeatures : R :=
  should "nrfSupportedFeatures" (.and (.has "nrfDiscApiUri") (.is "holder supports a feature"))

/-! ## SCP domain routing information -/

@[req "REQ-29510-6.2.6.2.8-001" "REQ-29510-6.2.6.2.8-002"]
def routingEntry {D : Type} (m : List (String × D)) (domain : String) : Option D := m.lookup domain

/-- The connectivity of the example: domain 2 joins domains 1 and 3, domain 4 is alone. -/
@[req "REQ-29510-6.2.6.2.8-003"]
def exampleRouting : List (String × List String) :=
  [("SCP_Domain_1", ["SCP_Domain_2"]), ("SCP_Domain_2", ["SCP_Domain_1", "SCP_Domain_3"]),
   ("SCP_Domain_3", ["SCP_Domain_2"]), ("SCP_Domain_4", [])]

#guard (routingEntry exampleRouting "SCP_Domain_4") == some []
#guard exampleRouting.all fun e => e.2.all fun d =>
  ((routingEntry exampleRouting d).map (·.contains e.1)).getD false

@[req "REQ-29510-6.2.6.2.9-001"]
def connectedScpDomains : R := shall "connectedScpDomainList" .always ["interconnected SCP domains"]

/-- The server always returns the validity time, whatever the client hinted. -/
@[req "REQ-29510-6.2.6.2.10-001"]
def validityTime (hint : Option Nat) (server : Option Nat → Nat) : Nat := server hint

@[req "REQ-29510-6.2.6.2.10-002"]
def reqInstanceId : R := permitted "reqInstanceId" .always ["NF instance id of the consumer"]

@[req "REQ-29510-6.2.6.2.10-003"]
def localSubscription (localInd : Option Bool) : String :=
  if flag localInd then "local" else "all"

@[req "REQ-29510-6.2.6.2.11-001"]
def routingInfo : R := shall "routingInfo" .always ["routing information after the change"]
@[req "REQ-29510-6.2.6.2.11-002"]
def localNotification := localSubscription

/-! ## No match, combinations, AF data and indirect communication -/

@[req "REQ-29510-6.2.6.2.13-001"]
def noMatchReason : R := shall "reason" .always ["why no NF instance matches"]
@[req "REQ-29510-6.2.6.2.13-002"]
def queryParamCombinations : R :=
  permitted "queryParamCombinationList" (.is "reason QUERY_PARAMS_COMBINATION_NO_MATCH")

@[req "REQ-29510-6.2.6.2.14-001"]
def queryParams : R := shall "queryParams" .always ["list of query parameters"]

@[req "REQ-29510-6.2.6.2.16-001" "REQ-29510-6.2.6.2.16-002" "REQ-29510-6.2.6.2.16-003"]
def afTaiList : R := Data.Info.gnssTais
@[req "REQ-29510-6.2.6.2.16-004" "REQ-29510-6.2.6.2.16-005" "REQ-29510-6.2.6.2.16-006"]
def afTaiRangeList : R := Data.Info.gnssTaiRanges

@[req "REQ-29510-6.2.6.2.17-001" "REQ-29510-6.2.6.2.17-002"]
def searchInfoUnsatisfied {T : Type} [BEq T] := @unsatisfiedTais T _

/-- With `allNfTypesInd` the indirect communication information applies to every NF type, else
only to the target type of the request. -/
@[req "REQ-29510-6.2.6.2.18-001" "REQ-29510-6.2.6.2.18-002"]
def appliesToType (allNfTypes : Option Bool) (target asked : String) : Bool :=
  flag allNfTypes || target == asked

theorem appliesToType_target (t : String) : appliesToType none t t = true := by
  simp [appliesToType, flag]

@[req "REQ-29510-6.2.6.2.18-003"]
def allNfTypesInd : R := holds "allNfTypesInd" ["true"]

@[req "REQ-29510-6.2.6.2.18-004" "REQ-29510-6.2.6.2.18-005"]
def scpApiRoot : R := permitted "scpApiRoot" .always ["apiRoot of an SCP or of several SCPs"]

/-! ## Simple types -/

@[req "REQ-29510-6.2.6.3.2-001"]
structure SimpleTypes where
  /-- The simple types of table 6.2.6.3.2-1. -/
  values : List String

end FiveGLean.TS29510.DataDisc
