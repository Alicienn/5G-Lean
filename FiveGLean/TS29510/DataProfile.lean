/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.DataCommon

/-!
# TS 29.510 clause 6.1.6.2.2: the `NFProfile` data type
-/

namespace FiveGLean.TS29510.Data.Profile

open FiveGLean.Spec FiveGLean.TS29502.Data FiveGLean.TS29510.Data

/-! ## Values inside shared data -/

/-- Inside `SharedData` the mandatory attributes hold placeholders that receivers ignore. -/
@[req "REQ-29510-6.1.6.2.2-001" "REQ-29510-6.1.6.2.2-002" "REQ-29510-6.1.6.2.2-003"]
def sharedDataMandatory : List R :=
  [holds "nfInstanceId" [nilUuid] (.is "shared data"),
   holds "nfType" [sharedPlaceholder] (.is "shared data"),
   holds "nfStatus" [sharedPlaceholder] (.is "shared data")]

@[req "REQ-29510-6.1.6.2.2-016"]
def sharedDataFqdn : R := shall "fqdn" (.is "shared data") ["www.example.com"] (.is "shared data")

#guard valid sharedDataMandatory (ctx ["shared data"])
  (msg [("nfInstanceId", nilUuid), ("nfType", "NULL"), ("nfStatus", "NULL")])
#guard !valid sharedDataMandatory (ctx ["shared data"]) (msg [("nfType", "AMF")])

/-! ## Heart-beat timer -/

/-- The timer of a registration answer: the proposal if the NRF accepts it under its local
configuration, else the preconfigured value. -/
@[req "REQ-29510-6.1.6.2.2-004" "REQ-29510-6.1.6.2.2-005"
  "REQ-29510-6.1.6.2.2-006" "REQ-29510-6.1.6.2.2-007"]
def heartBeatTimer (proposed : Option Nat) (acceptable : Nat → Bool) (preconfigured : Nat) : Nat :=
  match proposed with
  | some p => if acceptable p then p else preconfigured
  | none => preconfigured

theorem heartBeatTimer_acceptable (p d : Nat) (ok : Nat → Bool) (h : ok p = true) :
    heartBeatTimer (some p) ok d = p := by simp [heartBeatTimer, h]

theorem heartBeatTimer_override (p d : Nat) (ok : Nat → Bool) (h : ok p = false) :
    heartBeatTimer (some p) ok d = d := by simp [heartBeatTimer, h]

/-! ## Identification of the network and the slices -/

@[req "REQ-29510-6.1.6.2.2-008" "REQ-29510-6.1.6.2.2-009"]
def networkRules : List R :=
  [shall "plmnList" (.is "PLMN information available"),
   shall "snpnList" (.is "NF pertains to SNPNs")]

/-- The slices of the profile contain the slices of every service. -/
@[req "REQ-29510-6.1.6.2.2-010"]
def coversServices {S : Type} [BEq S] (profile : List S) (services : List (List S)) : Bool :=
  services.all fun l => l.all profile.contains

theorem coversServices_mem {S : Type} [BEq S] [LawfulBEq S] (p : List S) (svcs : List (List S))
    (h : coversServices p svcs = true) {l : List S} (hl : l ∈ svcs) {s : S} (hs : s ∈ l) :
    s ∈ p := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h l hl) s hs
  simpa using this

/-- Slices per PLMN, when given, override the flat list. -/
@[req "REQ-29510-6.1.6.2.2-011" "REQ-29510-6.1.6.2.2-012" "REQ-29510-6.1.6.2.2-013"]
def snssaisFor {P S : Type} [BEq P] (perPlmn : Option (List (P × List S))) (flat : List S)
    (plmn : P) : List S :=
  match perPlmn with
  | some m => ((m.find? fun e => e.1 == plmn).map (·.2)).getD []
  | none => flat

/-- The per-PLMN slices of the profile contain those of every service. -/
@[req "REQ-29510-6.1.6.2.2-014"]
def coversServicesPerPlmn {P S : Type} [BEq P] [BEq S] (profile : List (P × List S))
    (services : List (List (P × List S))) : Bool :=
  services.all fun m => m.all fun e =>
    profile.any fun q => q.1 == e.1 && e.2.all q.2.contains

/-! ## FQDNs -/

/-- The FQDN an AMF registers is its AMF Name (TS 23.003 clause 28.3.2.5). -/
@[req "REQ-29510-6.1.6.2.2-015"]
def amfFqdn (amfName configured : String) (isAmf : Bool) : String :=
  if isAmf then amfName else configured

@[req "REQ-29510-6.1.6.2.2-017"]
def interPlmnDiscoverable : R := shall "interPlmnFqdn" (.is "discoverable from another PLMN")

/-- What a subscriber is told about a change of `interPlmnFqdn`: in the same PLMN the attribute
itself (only with the `Inter-Plmn-Fqdn` feature), in another PLMN a change of `fqdn`. -/
@[req "REQ-29510-6.1.6.2.2-018" "REQ-29510-6.1.6.2.2-019"]
def interPlmnNotification (samePlmn hasFeature : Bool) (value : String) :
    Option (String × String) :=
  if !samePlmn then some ("fqdn", value)
  else if hasFeature then some ("interPlmnFqdn", value) else none

theorem interPlmnNotification_other (f : Bool) (v : String) :
    interPlmnNotification false f v = some ("fqdn", v) := rfl

/-! ## Authorization attributes -/

/-- Attributes that restrict who may access the NF. -/
def authorizationAttributes : List String :=
  ["allowedPlmns", "allowedSnpns", "allowedNfTypes", "allowedNfDomains", "allowedNssais",
    "canaryPrecedenceOverPreferred"]

/-- A profile change notification carries the authorization attributes only to a subscriber that
asked for the complete profile and was authorized. -/
@[req "REQ-29510-6.1.6.2.2-020" "REQ-29510-6.1.6.2.2-022"
  "REQ-29510-6.1.6.2.2-023" "REQ-29510-6.1.6.2.2-024"]
def notifiedAttributes (completeRequested authorized : Bool) (attrs : List (String × String)) :
    List (String × String) :=
  if completeRequested && authorized then attrs
  else attrs.filter fun a => !authorizationAttributes.contains a.1

@[req "REQ-29510-6.1.6.2.2-025" "REQ-29510-6.1.6.2.2-099"]
theorem notifiedAttributes_hidden (attrs : List (String × String)) (v : String)
    (a : String) (ha : a ∈ authorizationAttributes) :
    (a, v) ∉ notifiedAttributes false false attrs := by
  simp [notifiedAttributes, List.mem_filter, ha]

/-- Rule sets are never notified unless the complete profile was requested and authorized, in which
case the complete attribute is sent. -/
@[req "REQ-29510-6.1.6.2.2-028" "REQ-29510-6.1.6.2.2-029"]
def notifiedRuleSet {α : Type} (completeRequested authorized : Bool) (ruleSet : α) : Option α :=
  if completeRequested && authorized then some ruleSet else none

/-- The attribute of the service prevails over the one of the profile. -/
@[req "REQ-29510-6.1.6.2.2-021"]
def effective {α : Type} (service profile : Option α) : Option α := service.orElse fun _ => profile

/-- The rule sets are a map with unique keys of at most 32 characters. -/
@[req "REQ-29510-6.1.6.2.2-026"]
def ruleSetKeys : List String → Bool := validKeys

@[req "REQ-29510-6.1.6.2.2-027"]
def allowedRuleSet : R :=
  permitted "allowedRuleSet" (.and (.is "producer supports Allowed-ruleset")
    (.is "NRF supports Allowed-ruleset"))

/-! ## Priority and load -/

/-- `priority` is optional at every level. The priority of an `xxxInfo` only ranks instances with
the same profile or service priority. -/
@[req "REQ-29510-6.1.6.2.2-030" "REQ-29510-6.1.6.2.2-031"]
def rankKey (profilePriority infoPriority : Option Nat) : Nat × Nat :=
  (profilePriority.getD 65535, infoPriority.getD 65535)

/-- `a` is preferred to `b` (a lower value is a higher priority). -/
def preferred (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

theorem preferred_info_only_ties (a b : Nat × Nat) (h : a.1 < b.1) : preferred a b = true := by
  simp [preferred, h]

/-- The NRF may replace the priority it exposes in discovery. -/
@[req "REQ-29510-6.1.6.2.2-032"]
def exposedPriority (registered : Option Nat) (nrfOverride : Option Nat) : Option Nat :=
  nrfOverride.orElse fun _ => registered

/-- Without a timestamp from the NF, the NRF stamps the load with the time of reception. -/
@[req "REQ-29510-6.1.6.2.2-033"]
def loadTimeStamp (fromNf : Option String) (receivedAt : String) : String := fromNf.getD receivedAt

/-! ## Maps of the profile -/

/-- Keys of `extLocality`: locality types, at most 32 characters. -/
@[req "REQ-29510-6.1.6.2.2-034"]
def extLocalityKeys : List String → Bool := validKeys

/-- The `xxxInfoList` maps complete the single `xxxInfo` and may be given without it. -/
def infoList (single : Bool) (keys : List String) : Bool := (single || !single) && validKeys keys

@[req "REQ-29510-6.1.6.2.2-035" "REQ-29510-6.1.6.2.2-036"]
def udrInfoList := infoList
@[req "REQ-29510-6.1.6.2.2-037" "REQ-29510-6.1.6.2.2-038"]
def udmInfoList := infoList
@[req "REQ-29510-6.1.6.2.2-039" "REQ-29510-6.1.6.2.2-040"]
def ausfInfoList := infoList
@[req "REQ-29510-6.1.6.2.2-041" "REQ-29510-6.1.6.2.2-042"]
def amfInfoList := infoList
@[req "REQ-29510-6.1.6.2.2-043" "REQ-29510-6.1.6.2.2-044"]
def smfInfoList := infoList
@[req "REQ-29510-6.1.6.2.2-045" "REQ-29510-6.1.6.2.2-046"]
def upfInfoList := infoList
@[req "REQ-29510-6.1.6.2.2-047" "REQ-29510-6.1.6.2.2-048"]
def pcfInfoList := infoList
@[req "REQ-29510-6.1.6.2.2-049" "REQ-29510-6.1.6.2.2-050"]
def bsfInfoList := infoList
@[req "REQ-29510-6.1.6.2.2-051" "REQ-29510-6.1.6.2.2-052"]
def chfInfoList := infoList
@[req "REQ-29510-6.1.6.2.2-053" "REQ-29510-6.1.6.2.2-054"]
def udsfInfoList := infoList
@[req "REQ-29510-6.1.6.2.2-055" "REQ-29510-6.1.6.2.2-056"]
def nwdafInfoList := infoList

theorem infoList_without_single (keys : List String) : infoList false keys = validKeys keys := by
  simp [infoList]

@[req "REQ-29510-6.1.6.2.2-057" "REQ-29510-6.1.6.2.2-058" "REQ-29510-6.1.6.2.2-074"]
def pcscfHssAanfInfoListKeys : List String → Bool := validKeys
@[req "REQ-29510-6.1.6.2.2-075" "REQ-29510-6.1.6.2.2-076"
  "REQ-29510-6.1.6.2.2-077" "REQ-29510-6.1.6.2.2-078"]
def easdfNsacfMbSmfTsctsfInfoListKeys : List String → Bool := validKeys
@[req "REQ-29510-6.1.6.2.2-079" "REQ-29510-6.1.6.2.2-081"
  "REQ-29510-6.1.6.2.2-082" "REQ-29510-6.1.6.2.2-083"]
def mbUpfDcsfMrfMrfpInfoListKeys : List String → Bool := validKeys
@[req "REQ-29510-6.1.6.2.2-084" "REQ-29510-6.1.6.2.2-085" "REQ-29510-6.1.6.2.2-100"]
def mfAdrfAiotfInfoListKeys : List String → Bool := validKeys

/-! ## Services -/

/-- The services that other NFs can discover are listed; `nfServiceList` (a map keyed by the
service instance identifier) replaces the deprecated `nfServices` array. -/
@[req "REQ-29510-6.1.6.2.2-059" "REQ-29510-6.1.6.2.2-060" "REQ-29510-6.1.6.2.2-062"]
def discoverableServices (deprecated mapped : List String) (useMap : Bool) : List String :=
  if useMap then mapped else deprecated

@[req "REQ-29510-6.1.6.2.2-061"]
def serviceMap (services : List (String × String)) : List (String × String × String) :=
  services.map fun s => (s.1, s.1, s.2)

theorem serviceMap_keys (services : List (String × String)) :
    ∀ e ∈ serviceMap services, e.1 = e.2.1 := by
  intro e he
  simp [serviceMap] at he
  obtain ⟨a, b, _, rfl⟩ := he
  rfl

/-! ## Change indications -/

/-- Indications that are only meaningful in one direction. -/
@[req "REQ-29510-6.1.6.2.2-063" "REQ-29510-6.1.6.2.2-064" "REQ-29510-6.1.6.2.2-065"]
def changeIndications : List R :=
  [permitted "nfProfileChangesSupportInd" (.is "NFRegister or complete replacement request"),
   shallNot "nfProfileChangesSupportInd" (.is "response"),
   permitted "nfProfilePartialUpdateChangesSupportInd" (.is "NFRegister or NFUpdate request"),
   shallNot "nfProfilePartialUpdateChangesSupportInd" (.is "response"),
   shallNot "nfProfileChangesInd" (.is "request"),
   permitted "nfProfileChangesInd" (.is "response")]

#guard !valid changeIndications (ctx ["request"]) (msg [("nfProfileChangesInd", "true")])

/-! ## NF sets -/

/-- At most one set identifier per network (PLMN or SNPN). -/
@[req "REQ-29510-6.1.6.2.2-066" "REQ-29510-6.1.6.2.2-067"]
def onePerNetwork {N : Type} [BEq N] (sets : List (N × String)) : Bool :=
  (sets.map (·.1)).eraseDups == sets.map (·.1)

#guard onePerNetwork [("plmnA", "set1"), ("plmnB", "set2")]
#guard !onePerNetwork [("plmnA", "set1"), ("plmnA", "set2")]

@[req "REQ-29510-6.1.6.2.2-068"]
def nfSetIdList : R := shall "nfSetIdList" (.is "NF set information available")

/-- The recovery time of the set named by each key. -/
@[req "REQ-29510-6.1.6.2.2-069" "REQ-29510-6.1.6.2.2-070"]
def recoveryTimeOf (m : List (String × String)) (set : String) : Option String := m.lookup set

/-! ## SCP domains, vendor features, credentials holders -/

/-- The SCP domains of an SCP, or the domain of an NF or SEPP. -/
@[req "REQ-29510-6.1.6.2.2-071"]
def scpDomains (isScp : Bool) (domains : List String) : Bool := isScp || domains.length ≤ 1

/-- A Structure of Management Information code written with six decimal digits. -/
@[req "REQ-29510-6.1.6.2.2-072"]
def smiKey (code : Nat) : String :=
  let s := toString code
  String.ofList (List.replicate (6 - s.length) '0') ++ s

#guard smiKey 10415 == "010415"
#guard digitsOnly (smiKey 10415) && (smiKey 10415).length == 6

/-- Each entry of the map lists the features of one vendor. -/
@[req "REQ-29510-6.1.6.2.2-073"]
def vendorFeatures {F : Type} (m : List (String × List F)) (vendor : Nat) : List F :=
  (m.lookup (smiKey vendor)).getD []

@[req "REQ-29510-6.1.6.2.2-080"]
def hniList : R :=
  shall "hniList" (.is "access to an SNPN with credentials of a Credentials Holder or SNPN onboarding")

/-! ## Canary release -/

@[req "REQ-29510-6.1.6.2.2-086"]
def selectionConditions : R := permitted "selectionConditions" .always

/-- `canaryRelease` marks a registered instance that consumers should use only under the selection
conditions. -/
@[req "REQ-29510-6.1.6.2.2-087" "REQ-29510-6.1.6.2.2-088"]
def usableByConsumer (status : String) (canary : Option Bool) (conditionsMet : Bool) : Bool :=
  if status == "CANARY_RELEASE" || flag canary then conditionsMet else true

/-- With exclusive selection the consumer only takes producers in Canary Release. -/
@[req "REQ-29510-6.1.6.2.2-089" "REQ-29510-6.1.6.2.2-090"]
def candidate (exclusive : Option Bool) (inCanary : Bool) : Bool := !flag exclusive || inCanary

theorem candidate_default (c : Bool) : candidate none c = true := rfl

/-- With `canaryPrecedenceOverPreferred` the NRF ranks canary producers before the preference
matches, without touching priorities. -/
@[req "REQ-29510-6.1.6.2.2-095" "REQ-29510-6.1.6.2.2-096"
  "REQ-29510-6.1.6.2.2-097" "REQ-29510-6.1.6.2.2-098"]
def canaryRank (precedence : Option Bool) (inCanary matchesPreference : Bool) : Nat :=
  if flag precedence then (if inCanary then 0 else if matchesPreference then 1 else 2)
  else (if matchesPreference then 0 else 1)

theorem canaryRank_precedence (m : Bool) :
    canaryRank (some true) true false < canaryRank (some true) false m := by
  cases m <;> decide

theorem canaryRank_default_ignores_canary (c m : Bool) :
    canaryRank none c m = canaryRank none false m := rfl

/-! ## Shared profile data and shutdown -/

/-- The identifier of shared profile data: a UUID version 4, compared without case. -/
@[req "REQ-29510-6.1.6.2.2-091" "REQ-29510-6.1.6.2.2-092"]
def sharedProfileDataId (s : String) : Bool := isUuidV4 (senderUuid s)

@[req "REQ-29510-6.1.6.2.2-093" "REQ-29510-6.1.6.2.2-094"]
def shutdownTime : R := permitted "shutdownTime" (.is "UNDISCOVERABLE for a scheduled shutdown")

/-! ## Absent information and addressing -/

/-- Absence of an IE in an `xxxInfo` object only restricts the combination it is given in: a
TAI list limited to one DNN does not restrict the others. -/
@[req "REQ-29510-6.1.6.2.2-101" "REQ-29510-6.1.6.2.2-102" "REQ-29510-6.1.6.2.2-103"]
def smfServes (entries : List (String × Option (List Nat))) (dnn : String) (tai : Nat) : Bool :=
  entries.any fun e => e.1 == dnn && (e.2.map (·.contains tai)).getD true

#guard smfServes [("X", some [1]), ("Y", some [2]), ("Z", none)] "Z" 7
#guard smfServes [("X", some [1]), ("Y", some [2]), ("Z", none)] "X" 1
#guard !smfServes [("X", some [1]), ("Y", some [2]), ("Z", none)] "X" 2


/-! ## `NFService` (clause 6.1.6.2.3) -/

/-- Placeholders of the mandatory attributes of a service inside shared data. -/
@[req "REQ-29510-6.1.6.2.3-001" "REQ-29510-6.1.6.2.3-002"]
def serviceShared : List R :=
  [holds "serviceInstanceId" [sharedPlaceholder] (.is "shared data"),
   holds "serviceName" [sharedPlaceholder] (.is "shared data")]

@[req "REQ-29510-6.1.6.2.3-005" "REQ-29510-6.1.6.2.3-006"]
def serviceSharedStatus : List R :=
  [holds "scheme" [sharedPlaceholder] (.is "shared data"),
   holds "nfServiceStatus" [sharedPlaceholder] (.is "shared data")]

/-- One API version: the major version in the URI and the full version. -/
structure ServiceVersion where
  /-- `apiVersionInUri`. -/
  inUri : String
  /-- `apiFullVersion`. -/
  full : String
  deriving DecidableEq, Repr

/-- Distinct major versions, and the full version starts with a distinct major number. -/
@[req "REQ-29510-6.1.6.2.3-003"]
def versionsOk (vs : List ServiceVersion) : Bool :=
  (vs.map (·.inUri)).eraseDups == vs.map (·.inUri) &&
  (vs.map fun v => v.full.takeWhile (· != '.')).eraseDups ==
    vs.map fun v => v.full.takeWhile (· != '.')

#guard versionsOk [⟨"v1", "1.2.0"⟩, ⟨"v2", "2.0.0"⟩]
#guard !versionsOk [⟨"v1", "1.0.0"⟩, ⟨"v1", "1.1.0"⟩]

/-- Shared data holds a single placeholder version. -/
@[req "REQ-29510-6.1.6.2.3-004"]
def sharedVersions : List ServiceVersion := [⟨sharedPlaceholder, sharedPlaceholder⟩]

@[req "REQ-29510-6.1.6.2.3-007"]
def serviceInterPlmnDiscoverable : R :=
  permitted "interPlmnFqdn" (.is "discoverable from another PLMN")

@[req "REQ-29510-6.1.6.2.3-008" "REQ-29510-6.1.6.2.3-009"]
def serviceInterPlmnNotification := interPlmnNotification

@[req "REQ-29510-6.1.6.2.3-010"]
def callbackUriPrefixList : R := permitted "callbackUriPrefixList" .always

/-- The PLMNs of the profile are always allowed, whether or not listed. -/
@[req "REQ-29510-6.1.6.2.3-011" "REQ-29510-6.1.6.2.3-014"]
def plmnAllowed {P : Type} [BEq P] (own : List P) (allowed : Option (List P)) (requester : P) :
    Bool :=
  own.contains requester || (allowed.map (·.contains requester)).getD true

theorem plmnAllowed_own {P : Type} [BEq P] [LawfulBEq P] (own : List P) (a : Option (List P))
    (p : P) (h : p ∈ own) : plmnAllowed own a p = true := by
  simp [plmnAllowed, h]

@[req "REQ-29510-6.1.6.2.3-012" "REQ-29510-6.1.6.2.3-015"
  "REQ-29510-6.1.6.2.3-016" "REQ-29510-6.1.6.2.3-017"]
def serviceNotifiedAttributes := notifiedAttributes

@[req "REQ-29510-6.1.6.2.3-018"]
theorem allowedNssais_hidden (attrs : List (String × String)) (v : String) :
    ("allowedNssais", v) ∉ serviceNotifiedAttributes false false attrs :=
  notifiedAttributes_hidden attrs v _ (by simp [authorizationAttributes])

@[req "REQ-29510-6.1.6.2.3-013"]
def serviceAllowedSnpns {α : Type} := @effective α

/-! ## Operations allowed per consumer -/

/-- Scopes must be defined by the API of the service. -/
@[req "REQ-29510-6.1.6.2.3-019" "REQ-29510-6.1.6.2.3-023"]
def scopesDefined (apiScopes : List String) (m : List (String × List String)) : Bool :=
  m.all fun e => e.2.all apiScopes.contains

/-- What a registration should contain: the map when such scopes are used. -/
@[req "REQ-29510-6.1.6.2.3-020" "REQ-29510-6.1.6.2.3-024"]
def operationsMapRules : List R :=
  [should "allowedOperationsPerNfType"
     (.is "resource scopes configured for an NF type"),
   should "allowedOperationsPerNfInstance"
     (.is "resource scopes configured for an NF instance")]

/-- In a notification only the entry of the subscriber (by NF type or instance) is sent. -/
@[req "REQ-29510-6.1.6.2.3-021" "REQ-29510-6.1.6.2.3-022"
  "REQ-29510-6.1.6.2.3-025" "REQ-29510-6.1.6.2.3-026"]
def notifiedOperations (m : List (String × List String)) (subscriber : String) :
    Option (List (String × List String)) :=
  (m.lookup subscriber).map fun ops => [(subscriber, ops)]

theorem notifiedOperations_only (m : List (String × List String)) (s : String)
    (r : List (String × List String)) (h : notifiedOperations m s = some r) :
    ∀ e ∈ r, e.1 = s := by
  simp only [notifiedOperations, Option.map_eq_some_iff] at h
  obtain ⟨ops, _, rfl⟩ := h
  simp

@[req "REQ-29510-6.1.6.2.3-027"]
def scopesRuleSetKeys : List String → Bool := validKeys

@[req "REQ-29510-6.1.6.2.3-028"]
def allowedScopesRuleSet : R :=
  permitted "allowedScopesRuleSet" (.and (.is "producer supports Allowed-ruleset")
    (.is "NRF supports Allowed-ruleset"))

/-- A rule set matching the requester, with its priority (lower is higher). -/
structure ScopesRule where
  /-- Priority. -/
  priority : Nat
  /-- Whether it matches the requester's instance, type, PLMN, SNPN, domain and slices. -/
  applies : Bool
  /-- Scopes. -/
  scopes : List String
  deriving Repr

/-- The notification carries only the highest priority matching rule set, or the complete attribute
for an authorized complete-profile subscription. -/
@[req "REQ-29510-6.1.6.2.3-029" "REQ-29510-6.1.6.2.3-030"]
def notifiedRuleSets (complete : Bool) (rules : List ScopesRule) : List ScopesRule :=
  if complete then rules else ((rules.filter (·.applies)).mergeSort
    fun a b => a.priority ≤ b.priority).take 1

theorem notifiedRuleSets_length (rules : List ScopesRule) :
    (notifiedRuleSets false rules).length ≤ 1 := by
  simp [notifiedRuleSets, List.length_take, Nat.min_le_left]

@[req "REQ-29510-6.1.6.2.3-031"]
def serviceExposedPriority := exposedPriority

@[req "REQ-29510-6.1.6.2.3-032"]
def serviceLoadTimeStamp := loadTimeStamp

@[req "REQ-29510-6.1.6.2.3-033"]
def oneServiceSetPerNetwork {N : Type} [BEq N] := @onePerNetwork N _

@[req "REQ-29510-6.1.6.2.3-034"]
def nfServiceSetIdList : R := shall "nfServiceSetIdList" (.is "NF service set information available")

/-! ## Slices of a service -/

/-- The slices of the service are a subset of those of the NF and prevail over them. -/
@[req "REQ-29510-6.1.6.2.3-035" "REQ-29510-6.1.6.2.3-036"]
def serviceSlices {S : Type} (service : Option (List S)) (nf : List S) : List S := service.getD nf

@[req "REQ-29510-6.1.6.2.3-037"]
def serviceSubsetPerPlmn {P S : Type} [BEq P] [BEq S] (nf service : List (P × List S)) : Bool :=
  coversServicesPerPlmn nf [service]

/-- Per-PLMN slices of the service override the flat list and those of the NF. -/
@[req "REQ-29510-6.1.6.2.3-038" "REQ-29510-6.1.6.2.3-039" "REQ-29510-6.1.6.2.3-040"]
def serviceSnssaisFor {P S : Type} [BEq P] (service : Option (List (P × List S)))
    (nf : List S) (plmn : P) : List S :=
  snssaisFor service nf plmn

@[req "REQ-29510-6.1.6.2.3-041"]
def serviceSmiKey := smiKey

@[req "REQ-29510-6.1.6.2.3-042"]
def serviceVendorFeatures {F : Type} := @vendorFeatures F

/-! ## OAuth2 requirement per consumer PLMN -/

/-- The per-PLMN entry overrides `oauth2Required`; other PLMNs follow `oauth2Required`. -/
@[req "REQ-29510-6.1.6.2.3-043" "REQ-29510-6.1.6.2.3-044"
  "REQ-29510-6.1.6.2.3-045" "REQ-29510-6.1.6.2.3-046"]
def oauth2RequiredFor {P : Type} [BEq P] (perPlmn : List (P × Bool)) (general : Option Bool)
    (requester : P) : Option Bool :=
  (perPlmn.lookup requester).orElse fun _ => general

theorem oauth2RequiredFor_listed {P : Type} [BEq P] (l : List (P × Bool)) (g : Option Bool) (p : P)
    (b : Bool) (h : l.lookup p = some b) : oauth2RequiredFor l g p = some b := by
  simp [oauth2RequiredFor, h]

/-! ## Canary release of a service -/

@[req "REQ-29510-6.1.6.2.3-047"]
def serviceSelectionConditions : R := selectionConditions

@[req "REQ-29510-6.1.6.2.3-048" "REQ-29510-6.1.6.2.3-049"]
def serviceUsableByConsumer := usableByConsumer

@[req "REQ-29510-6.1.6.2.3-050" "REQ-29510-6.1.6.2.3-051"]
def serviceCandidate := candidate

@[req "REQ-29510-6.1.6.2.3-052" "REQ-29510-6.1.6.2.3-053"]
def sharedServiceDataId := sharedProfileDataId

@[req "REQ-29510-6.1.6.2.3-054" "REQ-29510-6.1.6.2.3-055"]
def serviceShutdownTime : R := shutdownTime

@[req "REQ-29510-6.1.6.2.3-056" "REQ-29510-6.1.6.2.3-057"
  "REQ-29510-6.1.6.2.3-058" "REQ-29510-6.1.6.2.3-059"]
def serviceCanaryRank := canaryRank

@[req "REQ-29510-6.1.6.2.3-060"]
theorem serviceCanaryRank_default (c m : Bool) :
    serviceCanaryRank none c m = serviceCanaryRank none false m := rfl

@[req "REQ-29510-6.1.6.2.3-061"]
theorem precedence_hidden (attrs : List (String × String)) (v : String) :
    ("canaryPrecedenceOverPreferred", v) ∉ serviceNotifiedAttributes false false attrs :=
  notifiedAttributes_hidden attrs v _ (by simp [authorizationAttributes])

/-! ## Addressing and allowed consumers -/

/-- Which address a consumer should use when TLS is not used. -/
@[req "REQ-29510-6.1.6.2.3-062"]
def addressWithoutTls (indirect : Bool) (fqdn ip : Option String) : Option String :=
  if indirect then fqdn else ip.orElse fun _ => fqdn

/-- With neither map the NRF grants service-level scope only. -/
@[req "REQ-29510-6.1.6.2.3-063"]
def grantedScopes (serviceScope : String) (resourceScopes : List String)
    (perType perInstance : Option (List (String × List String))) (consumerType consumerId : String) :
    List String :=
  match perType, perInstance with
  | none, none => [serviceScope]
  | _, _ =>
    let found := ((perInstance.bind (·.lookup consumerId)).orElse fun _ =>
      perType.bind (·.lookup consumerType))
    match found with
    | some ops => ops.filter fun s => s == serviceScope || resourceScopes.contains s
    | none => []

/-- When a map is present, consumers not listed get no access. -/
@[req "REQ-29510-6.1.6.2.3-064" "REQ-29510-6.1.6.2.3-065"]
theorem grantedScopes_unlisted (s : String) (rs : List String) (t : List (String × List String))
    (ct ci : String) (h : t.lookup ct = none) :
    grantedScopes s rs (some t) none ct ci = [] := by
  simp [grantedScopes, h]

end FiveGLean.TS29510.Data.Profile
