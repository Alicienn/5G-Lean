/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.DataProfile

/-!
# TS 29.510 clause 6.1.6.2: default subscriptions, subscriptions and notification data

`DefaultNotificationSubscription`, `SubscriptionData`, `NotificationData`, the notification
condition and the subscription conditions.
-/

namespace FiveGLean.TS29510.Data.Subscription

open FiveGLean.Spec FiveGLean.TS29502.Data FiveGLean.TS29510.Data

/-! ## `DefaultNotificationSubscription` -/

@[req "REQ-29510-6.1.6.2.4-001"]
def interPlmnCallbackUri : R :=
  shall "interPlmnCallbackUri"
    (.and (.is "notification may come from another PLMN")
      (.is "callbackUri does not support inter-PLMN access"))

/-- Producers of another PLMN use the inter-PLMN URI when there is one. -/
@[req "REQ-29510-6.1.6.2.4-002"]
def callbackFor (samePlmn : Bool) (callback : String) (interPlmn : Option String) : String :=
  if samePlmn then callback else interPlmn.getD callback

@[req "REQ-29510-6.1.6.2.4-003" "REQ-29510-6.1.6.2.4-004"]
def n1n2ClassRules : List R :=
  [shall "n1MessageClass" (.is "notification type N1_MESSAGES") ["N1 message class"],
   shall "n2InformationClass" (.is "notification type N2_INFORMATION") ["N2 information class"]]

#guard !valid n1n2ClassRules (ctx ["notification type N1_MESSAGES"]) (msg [])

@[req "REQ-29510-6.1.6.2.4-005"]
def binding : R := permitted "binding" .always ["value part of 3gpp-Sbi-Binding"]

/-- The codings the consumer registered; absence says nothing about what it supports. -/
@[req "REQ-29510-6.1.6.2.4-006" "REQ-29510-6.1.6.2.4-007"]
def acceptsEncoding (registered : Option (List String)) (coding : String) : Option Bool :=
  registered.map (·.contains coding)

theorem acceptsEncoding_unknown (c : String) : acceptsEncoding none c = none := rfl

@[req "REQ-29510-6.1.6.2.4-008"]
def supportedFeatures : R := permitted "supportedFeatures" .always ["features of the consumer"]

/-- `serviceInfoList` maps each service that may send the notification type to its information. -/
@[req "REQ-29510-6.1.6.2.4-009" "REQ-29510-6.1.6.2.4-010" "REQ-29510-6.1.6.2.4-011"]
def serviceInfoFor {I : Type} (serviceInfoList : List (String × I)) (service : String) : Option I :=
  serviceInfoList.lookup service

#guard serviceInfoFor [("namf-loc", 1), ("nlmf-loc", 2)] "nlmf-loc" == some 2

@[req "REQ-29510-6.1.6.2.110-001" "REQ-29510-6.1.6.2.110-002"]
def defSubServiceInfoRules : List R :=
  [permitted "apiVersion" .always ["API version of the indicated service"],
   permitted "supportedFeatures" .always ["features of the indicated service"]]

/-! ## `SubscriptionData` -/

@[req "REQ-29510-6.1.6.2.16-001"]
def reqNfInstanceId : R := permitted "reqNfInstanceId" .always ["NF instance id of the consumer"]

/-- Shared data identifiers are UUIDs version 4, written in lower case and compared without case. -/
@[req "REQ-29510-6.1.6.2.16-002" "REQ-29510-6.1.6.2.16-003"]
def sharedDataId (s : String) : Bool := isUuidV4 (senderUuid s)

@[req "REQ-29510-6.1.6.2.16-004"]
def subscrCond : R :=
  permitted "subscrCond" .always ["conditions identifying the monitored NF instances"]

@[req "REQ-29510-6.1.6.2.16-005"]
def subscriptionIdRules : List R :=
  [shallNot "subscriptionId" (.is "request"), shall "subscriptionId" (.is "creation response")]

@[req "REQ-29510-6.1.6.2.16-006"]
def validityTimeRules : List R :=
  [permitted "validityTime" (.is "request"), shall "validityTime" (.is "creation response")]

#guard valid (subscriptionIdRules ++ validityTimeRules) (ctx ["request"]) (msg [])
#guard !valid validityTimeRules (ctx ["creation response"]) (msg [])

@[req "REQ-29510-6.1.6.2.16-007"]
def reqNotifEvents (events : Option (List String)) (all : List String) : List String :=
  orAll events all

@[req "REQ-29510-6.1.6.2.16-008" "REQ-29510-6.1.6.2.16-009"]
def reqNfType : R := shall "reqNfType" (.is "consumer of this version") ["NF type of the consumer"]

/-- The attributes a requester presents. -/
structure Requester where
  /-- NF type. -/
  nfType : String
  /-- FQDN. -/
  fqdn : String := ""
  /-- Whether the request comes from the PLMN of the NRF. -/
  samePlmn : Bool := true
  deriving Repr

/-- The authorization parameters of an NF instance. -/
structure Authorization where
  /-- `allowedNfTypes`. -/
  nfTypes : Option (List String) := none
  /-- `allowedNfDomains`, compared as suffixes. -/
  nfDomains : Option (List String) := none
  deriving Repr

/-- As in discovery, the NRF authorizes by NF type and, only for the same PLMN, by FQDN. -/
@[req "REQ-29510-6.1.6.2.16-010" "REQ-29510-6.1.6.2.16-012"
  "REQ-29510-6.1.6.2.16-013" "REQ-29510-6.1.6.2.16-014"]
def authorized (a : Authorization) (r : Requester) : Bool :=
  (a.nfTypes.map (·.contains r.nfType)).getD true &&
  (!r.samePlmn || (a.nfDomains.map (·.any fun d => r.fqdn.endsWith d)).getD true)

/-- The FQDN of a requester from another PLMN is ignored. -/
@[req "REQ-29510-6.1.6.2.16-015"]
theorem foreign_fqdn_ignored (a : Authorization) (t f g : String) :
    authorized a ⟨t, f, false⟩ = authorized a ⟨t, g, false⟩ := by
  simp [authorized]

/-- A subscription for a set of instances may be accepted, but it only notifies about the instances
whose authorization allows the consumer. -/
@[req "REQ-29510-6.1.6.2.16-011" "REQ-29510-6.1.6.2.16-016"]
def notifiable {N : Type} (auth : N → Authorization) (r : Requester) (monitored : List N) :
    List N :=
  monitored.filter fun n => authorized (auth n) r

theorem notifiable_authorized {N : Type} (auth : N → Authorization) (r : Requester) (l : List N)
    (n : N) (h : n ∈ notifiable auth r l) : authorized (auth n) r = true :=
  (List.mem_filter.mp h).2

/-- In a subscription to another PLMN the slices are those of the target PLMN corresponding to the
requester's. -/
@[req "REQ-29510-6.1.6.2.16-017" "REQ-29510-6.1.6.2.16-018"]
def requesterSnssais {S : Type} (toTarget : S → S) (samePlmn : Bool) (own : List S) : List S :=
  if samePlmn then own else own.map toTarget

/-- Slice authorization, as for `requester-snssais` and `per-plmn-requester-snssais`. -/
@[req "REQ-29510-6.1.6.2.16-019" "REQ-29510-6.1.6.2.16-021" "REQ-29510-6.1.6.2.16-022"]
def slicesAllowed {S : Type} [BEq S] (allowed : Option (List S)) (requester : List S) : Bool :=
  (allowed.map fun l => requester.any l.contains).getD true

@[req "REQ-29510-6.1.6.2.16-020" "REQ-29510-6.1.6.2.16-023"]
def notifiableBySlice {N S : Type} [BEq S] (allowed : N → Option (List S)) (req : List S)
    (monitored : List N) : List N :=
  monitored.filter fun n => slicesAllowed (allowed n) req

/-- `notifCondition` only accompanies a subscription to profile changes; without it every
attribute change notifies. -/
@[req "REQ-29510-6.1.6.2.16-024" "REQ-29510-6.1.6.2.16-025"]
def notifConditionAllowed (events : Option (List String)) (hasCondition : Bool) : Bool :=
  !hasCondition || (events.map (·.contains "NF_PROFILE_CHANGED")).getD true

@[req "REQ-29510-6.1.6.2.16-026" "REQ-29510-6.1.6.2.16-027" "REQ-29510-6.1.6.2.16-028"]
def reqPlmnList : R :=
  shall "reqPlmnList" (.is "subscription to services of another PLMN") ["PLMN IDs of the requester"]

@[req "REQ-29510-6.1.6.2.16-029" "REQ-29510-6.1.6.2.16-030"]
def reqSnpnList : R :=
  shall "reqSnpnList" (.is "requester in SNPNs subscribing to services of a specific SNPN")
    ["SNPN IDs of the requester"]

@[req "REQ-29510-6.1.6.2.16-031"]
def notifiableSet {N : Type} := @notifiable N

@[req "REQ-29510-6.1.6.2.16-032"]
def requesterFeatures : R := shall "requesterFeatures" (.is "consumer supports a feature")

@[req "REQ-29510-6.1.6.2.16-033"]
def nrfSupportedFeatures : R := shall "nrfSupportedFeatures" (.is "NRF supports a feature")

/-- The home NRF URI is sent when the consumer got one from the NSSF. -/
@[req "REQ-29510-6.1.6.2.16-034" "REQ-29510-6.1.6.2.16-035"]
def hnrfUri : R :=
  shall "hnrfUri" (.is "URI of the home NRF received from the NSSF") ["NFManagement API URI"]

@[req "REQ-29510-6.1.6.2.16-036"]
def targetHni : R := permitted "targetHni" .always ["identification of the DCS or CH"]

/-- With a preferred locality the NRF should give a monitored instance a notification priority. -/
@[req "REQ-29510-6.1.6.2.16-037" "REQ-29510-6.1.6.2.16-039"]
def localityPriority (locality : String) (preferences : List String) : Nat :=
  preferences.idxOf locality + 1

/-- `extPreferredLocality` keys are the ranks `"1"` (highest) to `"n"`. -/
@[req "REQ-29510-6.1.6.2.16-038"]
def extLocalityRanks (keys : List String) : Bool :=
  keys.all fun k => (k.toNat?.map fun n => 1 ≤ n && n ≤ keys.length).getD false

#guard extLocalityRanks ["1", "2", "3"]
#guard !extLocalityRanks ["0", "1"]

/-- An SCP may ask to monitor the complete profile. -/
@[req "REQ-29510-6.1.6.2.16-040"]
def completeProfileSubscription (isScp requested : Bool) : Bool := isScp && requested

/-! ## `NotificationData` -/

/-- The events of a profile notification. -/
inductive Event where
  | registered | deregistered | profileChanged | sharedDataChanged
  deriving DecidableEq, Repr

/-- The values of `event` for NF instances. -/
@[req "REQ-29510-6.1.6.2.17-001"]
def Event.value : Event → String
  | .registered => "NF_REGISTERED"
  | .deregistered => "NF_DEREGISTERED"
  | .profileChanged => "NF_PROFILE_CHANGED"
  | .sharedDataChanged => "SHARED_DATA_CHANGED"

/-- Presence of the profile attributes by event. -/
@[req "REQ-29510-6.1.6.2.17-002" "REQ-29510-6.1.6.2.17-004" "REQ-29510-6.1.6.2.17-005"]
def notificationRules : List R :=
  [shall "nfProfile" (.is "NF_REGISTERED"),
   permitted "nfProfile" (.is "NF_PROFILE_CHANGED"),
   permitted "profileChanges" (.is "NF_PROFILE_CHANGED"),
   shall "sharedDataChanges" (.is "SHARED_DATA_CHANGED")]

#guard !valid notificationRules (ctx ["NF_REGISTERED"]) (msg [])
#guard valid notificationRules (ctx ["NF_DEREGISTERED"]) (msg [])

/-- `nfProfile` never carries authorization attributes. -/
@[req "REQ-29510-6.1.6.2.17-003"]
def stripAuthorization (attrs : List (String × String)) : List (String × String) :=
  Profile.notifiedAttributes false false attrs

/-- A change can also mean that the consumer gains or loses access to the instance. -/
@[req "REQ-29510-6.1.6.2.17-006"]
def conditionEvent (before after : Bool) : Option String :=
  if before && !after then some "NF_REMOVED"
  else if !before && after then some "NF_ADDED" else none

@[req "REQ-29510-6.1.6.2.17-007" "REQ-29510-6.1.6.2.17-008"]
def subscriptionContext : R :=
  shall "subscriptionContext" .always ["subscription ID and subscription conditions"]

/-- `completeNfProfile` is only for authorized complete-profile subscriptions. -/
@[req "REQ-29510-6.1.6.2.17-009" "REQ-29510-6.1.6.2.17-010"]
def completeNfProfileRules : List R :=
  [shall "completeNfProfile" (.and (.is "NF_REGISTERED") (.is "complete profile authorized")),
   shallNot "completeNfProfile" (.not (.is "complete profile authorized"))]

/-- It should contain every attribute, the authorization ones included. -/
@[req "REQ-29510-6.1.6.2.17-011"]
def completeAttributes (attrs : List (String × String)) : List (String × String) :=
  Profile.notifiedAttributes true true attrs

theorem completeAttributes_all (a : List (String × String)) : completeAttributes a = a := by
  simp [completeAttributes, Profile.notifiedAttributes]

/-- An instance that leaves the monitored set, or is no longer accessible, is reported with
`NF_REMOVED` and the profile or its changes. -/
@[req "REQ-29510-6.1.6.2.17-012"]
theorem conditionEvent_removed : conditionEvent true false = some "NF_REMOVED" := rfl

/-- Between `nfProfile` and `profileChanges`, the NRF should send the one with less content. -/
@[req "REQ-29510-6.1.6.2.17-013"]
def smallerContent (profile changes : String) : String :=
  if profile.length ≤ changes.length then "nfProfile" else "profileChanges"

/-! ## `NotifCondition` -/

/-- Whether a change of `attribute` notifies: only monitored attributes, or all but the unmonitored
ones. -/
@[req "REQ-29510-6.1.6.2.43-001" "REQ-29510-6.1.6.2.43-002"]
def notifies (monitored unmonitored : Option (List String)) (attr : String) : Bool :=
  (monitored.map (·.contains attr)).getD true &&
  !(unmonitored.map (·.contains attr)).getD false

#guard notifies (some ["load"]) none "load"
#guard !notifies (some ["load"]) none "nfStatus"
#guard !notifies none (some ["load"]) "load"

/-! ## Subscription conditions -/

@[req "REQ-29510-6.1.6.2.55-001"]
def nfSetIdCond : R :=
  shall "nfSetId" (.is "monitoring the equivalent service instances of an NF set and service set")

@[req "REQ-29510-6.1.6.2.60-001" "REQ-29510-6.1.6.2.60-002" "REQ-29510-6.1.6.2.60-003"]
def upfCondRules : List R :=
  [shall "conditionType" .always ["UPF_COND"],
   shall "smfServingArea" (.is "granularity SMF service area"),
   shall "taiList" (.is "granularity TAI list")]

@[req "REQ-29510-6.1.6.2.67-001" "REQ-29510-6.1.6.2.67-002"]
def scpDomainCond : R :=
  shall "nfTypeList" (.is "NF types available") ["types in the monitored SCP domains"]

/-- The `conditionType` of each typed condition. -/
def conditionType (value : String) : R := shall "conditionType" .always [value]

@[req "REQ-29510-6.1.6.2.69-001"]
def nwdafCondType : R := conditionType "NWDAF_COND"
@[req "REQ-29510-6.1.6.2.69-002"]
def nwdafCondAnalytics : R :=
  permitted "analyticsIds" .always ["NwdafEvent or EventId of nwdafInfo"]
@[req "REQ-29510-6.1.6.2.69-003" "REQ-29510-6.1.6.2.69-004"]
def nwdafCondTais : List R :=
  [permitted "taiList" .always ["TAIs, possibly non-3GPP"],
   permitted "taiRangeList" .always ["TAI ranges, possibly non-3GPP"]]

@[req "REQ-29510-6.1.6.2.70-001"]
def nefCondType : R := conditionType "NEF_COND"

@[req "REQ-29510-6.1.6.2.83-001"]
def dccfCondType : R := conditionType "DCCF_COND"
@[req "REQ-29510-6.1.6.2.83-002" "REQ-29510-6.1.6.2.83-003"]
def dccfCondTais : List R := nwdafCondTais

@[req "REQ-29510-6.1.6.2.100-001"]
def serviceNameListCondType : R := conditionType "SERVICE_NAME_LIST_COND"

@[req "REQ-29510-6.1.6.2.101-001"]
def nfGroupListCondType : R := conditionType "NF_GROUP_LIST_COND"

@[req "REQ-29510-6.1.6.2.107-001"]
def contextSubscrCond : R :=
  permitted "subscrCond" .always ["conditions of the originating subscription"]

end FiveGLean.TS29510.Data.Subscription
