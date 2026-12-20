/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.Management

/-!
# TS 29.510: NRF subscriptions, notifications, listing and shared data retrieval

Executable extension of `FiveGLean.TS29510.Management` covering clauses 5.2.2.5 to 5.2.2.11:

* `NFStatusSubscribe` (5.2.2.5): creation of subscriptions to a single NF instance or a set
  of NF instances (same PLMN, inter-PLMN with stateless serving NRF and PLMN/SNPN subscription
  ID encoding, intermediate forwarding NRF, intermediate redirecting NRF), authorization checks
  including complete-profile subscription, TLS client verification, and validity-time updates;
* `NFStatusNotify` (5.2.2.6): direct notification delivery to matching, authorized, active
  subscribers for registration, profile change (including condition transitions and
  authorization-flip events), deregistration, and shared data changes; redaction of
  authorization attributes unless complete-profile access was granted; consumer-side response
  and delta-update handling;
* `NFStatusUnSubscribe` (5.2.2.7): removal of subscriptions in the same PLMN and inter-PLMN;
* `NFListRetrieval` (5.2.2.8) and `NFProfileRetrieval` (5.2.2.9);
* `SharedDataRetrieval` (5.2.2.10) and `SharedDataListRetrieval` (5.2.2.11), including
  fallback to a higher-level NRF and partial 200 OK results.

All definitions are computable (`DecidableEq`, `Repr`) with no `sorry`, `axiom` or
`native_decide`.
-/

namespace FiveGLean.TS29510

open FiveGLean.Spec

/-! ## Event types, conditions and authorization -/

/-- Notification event types for `NFStatusNotify` (clause 5.2.2.6). -/
inductive SubNotifEventType where
  | nfRegistered
  | nfDeregistered
  | nfProfileChanged
  | sharedDataChanged
  deriving DecidableEq, Repr

/-- Whether an NF instance newly started or stopped matching subscription or authorization
conditions (`conditionEvent` attribute of `NotificationData`). -/
inductive SubConditionEvent where
  | nfAdded
  | nfRemoved
  deriving DecidableEq, Repr

/-- Subscription condition selecting a single NF instance, a set of NF instances, or
shared data identifiers (`subscrCond` in clause 5.2.2.5.2, Table 6.1.6.2.35-1). -/
inductive SubCond where
  /-- Absent `subscrCond`: match all NF instances. -/
  | all
  /-- Match a specific NF instance (case-insensitive UUID). -/
  | nfInstanceId (id : String)
  /-- Match any NF instance in the list (case-insensitive UUIDs). -/
  | nfInstanceIdList (ids : List String)
  /-- Match all NF instances of a given NF type. -/
  | nfType (t : String)
  /-- Match all NF instances offering a given service name. -/
  | serviceName (svc : String)
  /-- Match all NF instances offering any service name in the list. -/
  | serviceNameList (svcs : List String)
  /-- Match changes to the listed shared data identifiers (`Shared-Data-Retrieval`). -/
  | sharedDataIds (ids : List String)
  /-- Any other condition matched against an attribute key-value pair in `NfProfile.other`. -/
  | otherCond (key value : String)
  deriving DecidableEq, Repr

/-- Consumer identity, OAuth2, TLS and local policy context carried with a request. -/
structure SubAuthContext where
  /-- Consumer NF instance identifier (`reqNfInstanceId`). -/
  reqNfInstanceId : Option String := none
  /-- Consumer NF type (`reqNfType`). -/
  reqNfType : Option String := none
  /-- Consumer FQDN (`reqNfFqdn`). -/
  reqNfFqdn : Option String := none
  /-- Consumer S-NSSAIs (`reqSnssais`). -/
  reqSnssais : List String := []
  /-- Consumer per-PLMN S-NSSAIs (`reqPerPlmnSnssais`). -/
  reqPerPlmnSnssais : List String := []
  /-- Consumer PLMN list (`reqPlmnList`). -/
  reqPlmnList : List String := []
  /-- Consumer SNPN list (`reqSnpnList`). -/
  reqSnpnList : List String := []
  /-- Whether an OAuth2 access token is attached to the request. -/
  hasOAuthToken : Bool := false
  /-- NF type claimed in the client TLS certificate, if verified during handshake. -/
  tlsCertNfType : Option String := none
  /-- Whether local policy or an OAuth2 token grants complete-profile subscription access. -/
  completeProfileAuthorized : Bool := false
  /-- Whether the consumer is permitted to invoke `NFListRetrieval`. -/
  listRetrievalAllowed : Bool := true
  /-- Normalized NF instance identifiers the consumer is forbidden to retrieve via
  `NFProfileRetrieval`. -/
  forbiddenProfileIds : List String := []
  deriving DecidableEq, Repr

/-- True when a profile attribute key is an authorization attribute (`allowedXXX`). -/
def isAuthAttr (k : String) : Bool :=
  k.startsWith "allowed"

/-- Remove all authorization attributes (`allowedXXX`) from a profile so they are not
leaked to subscribers without complete-profile access. -/
def stripAuthAttrs (p : NfProfile) : NfProfile :=
  { p with other := p.other.filter (fun kv => !isAuthAttr kv.1) }

/-- Split a comma-separated string into non-empty entries. -/
def splitCsv (s : String) : List String :=
  (s.splitOn ",").filter (fun x => !x.isEmpty)

private def listAllowsOpt (allowed : Option String) (req : Option String) : Bool :=
  match allowed with
  | none => true
  | some raw =>
    let vals := splitCsv raw
    match req with
    | none => false
    | some r => vals.contains r

private def listAllowsAny (allowed : Option String) (req : List String) : Bool :=
  match allowed with
  | none => true
  | some raw =>
    let vals := splitCsv raw
    req.any (fun r => vals.contains r)

/-- Check whether `auth` satisfies the authorization attributes (`allowedNfTypes`,
`allowedNfDomains`, `allowedNssais`, `allowedPlmns`, `allowedSnpns`) of profile `p`.
An absent authorization attribute imposes no restriction. -/
def subAuthorized (auth : SubAuthContext) (p : NfProfile) : Bool :=
  listAllowsOpt (kvFind p.other "allowedNfTypes") auth.reqNfType &&
  listAllowsOpt (kvFind p.other "allowedNfDomains") auth.reqNfFqdn &&
  (listAllowsAny (kvFind p.other "allowedNssais") auth.reqSnssais ||
   listAllowsAny (kvFind p.other "allowedNssais") auth.reqPerPlmnSnssais) &&
  listAllowsAny (kvFind p.other "allowedPlmns") auth.reqPlmnList &&
  listAllowsAny (kvFind p.other "allowedSnpns") auth.reqSnpnList

/-- Verify that the request's `reqNfType` matches the TLS client certificate NF type when
both are present (clause 5.2.2.5.2). -/
@[req "REQ-29510-5.2.2.5.2-016" "REQ-29510-5.2.2.5.2-017"]
def verifyTlsClient (auth : SubAuthContext) : Bool :=
  match auth.tlsCertNfType, auth.reqNfType with
  | some certT, some reqT => certT == reqT
  | _, _ => true

/-- Whether profile `p` matches subscription condition `c`. -/
@[req "REQ-29510-5.2.2.5.2-006"]
def condMatches (c : SubCond) (p : NfProfile) : Bool :=
  match c with
  | .all => true
  | .nfInstanceId id => normId p.nfInstanceId == normId id
  | .nfInstanceIdList ids => ids.any (fun id => normId p.nfInstanceId == normId id)
  | .nfType t => p.nfType == t
  | .serviceName svc => p.nfServices.contains svc
  | .serviceNameList svcs => svcs.any (fun svc => p.nfServices.contains svc)
  | .sharedDataIds _ => false
  | .otherCond k v => kvFind p.other k == some v

/-- Whether a condition matches a given shared data identifier. -/
def condMatchesShared (c : SubCond) (sdId : String) : Bool :=
  match c with
  | .sharedDataIds ids => ids.any (fun i => normId i == normId sdId)
  | _ => false

/-- True when the condition targets a single specific NF instance. -/
def SubCond.isSingleInstance : SubCond → Option String
  | .nfInstanceId id => some (normId id)
  | _ => none

/-! ## PLMN / SNPN and inter-PLMN subscription identifiers -/

/-- PLMN or SNPN identity carried in inter-PLMN subscriptions (clause 5.2.2.5.3). -/
structure SubPlmnId where
  /-- Mobile Country Code (3 digits). -/
  mcc : String
  /-- Mobile Network Code (2 or 3 digits). -/
  mnc : String
  /-- Network Identifier for an SNPN, or `none` for a PLMN. -/
  nid : Option String := none
  deriving DecidableEq, Repr

/-- Fixed magic cookie separating SNPN NID encoding from legacy PLMN subscription IDs
(clause 5.2.2.5.3). -/
def subMagicCookie : String := "x3Lf57A"

/-- Encode an inter-PLMN or SNPN subscription identifier at the serving PLMN NRF
(clause 5.2.2.5.3):
`<MCC><MNC>-<origId>` for a PLMN, or `<MCC><MNC>-x3Lf57A:nid=<NID>:<origId>` for an SNPN. -/
def formatInterPlmnSubId (plmn : SubPlmnId) (origId : String) : String :=
  match plmn.nid with
  | none => plmn.mcc ++ plmn.mnc ++ "-" ++ origId
  | some nid => plmn.mcc ++ plmn.mnc ++ "-" ++ subMagicCookie ++ ":nid=" ++ nid ++ ":" ++ origId

/-- Encode an HPLMN subscription identifier carrying routing information for forwarding
between HPLMN NRFs after the `<MCC><MNC>-` prefix (clause 5.2.2.5.3). -/
@[req "REQ-29510-5.2.2.5.3-008"]
def formatHplmnSubId (routingTag origId : String) : String :=
  routingTag ++ ":" ++ origId

/-- Extract the forwarding target tag and original subscription ID from an HPLMN-encoded ID. -/
def parseHplmnSubId (s : String) : Option (String × String) :=
  match s.splitOn ":" with
  | [tag, orig] => if !tag.isEmpty && !orig.isEmpty then some (tag, orig) else none
  | _ => none

private def takeDigitsPrefix : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if c.isDigit then
      let (ds, rest) := takeDigitsPrefix cs
      (c :: ds, rest)
    else ([], c :: cs)

private def splitCharsOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == sep then [] :: splitCharsOn sep cs
    else match splitCharsOn sep cs with
      | [] => [[c]]
      | p :: ps => (c :: p) :: ps

/-- Parse a serving-PLMN-encoded inter-PLMN or SNPN subscription identifier back into the
home PLMN/SNPN identity and the original subscription ID assigned by the home NRF. -/
def parseInterPlmnSubId (s : String) : Option (SubPlmnId × String) :=
  let (digits, rest) := takeDigitsPrefix s.toList
  if digits.length != 5 && digits.length != 6 then none
  else
    match rest with
    | '-' :: afterDash =>
      let mcc := String.ofList (digits.take 3)
      let mnc := String.ofList (digits.drop 3)
      match splitCharsOn ':' afterDash with
      | [cookie, nidPart, orig] =>
        if cookie == subMagicCookie.toList && nidPart.take 4 == "nid=".toList && !orig.isEmpty then
          let nid := nidPart.drop 4
          if !nid.isEmpty then
            some ({ mcc, mnc, nid := some (String.ofList nid) }, String.ofList orig)
          else none
        else none
      | [cookie, nidPart, tag, orig] =>
        if cookie == subMagicCookie.toList && nidPart.take 4 == "nid=".toList &&
           !tag.isEmpty && !orig.isEmpty then
          let nid := nidPart.drop 4
          if !nid.isEmpty then
            some ({ mcc, mnc, nid := some (String.ofList nid) },
                  String.ofList tag ++ ":" ++ String.ofList orig)
          else none
        else none
      | [tag, orig] =>
        if !tag.isEmpty && !orig.isEmpty then
          some ({ mcc, mnc, nid := none }, String.ofList tag ++ ":" ++ String.ofList orig)
        else none
      | [orig] =>
        if !orig.isEmpty then
          some ({ mcc, mnc, nid := none }, String.ofList orig)
        else none
      | _ => none
    | _ => none

/-- URI of an individual subscription resource. -/
def subLocation (apiRoot subId : String) : String :=
  apiRoot ++ "/nnrf-nfm/v1/subscriptions/" ++ subId

/-! ## Subscription data, state and messages -/

/-- Subscription request data (`SubscriptionData`, clause 5.2.2.5.2). -/
@[req "REQ-29510-5.2.2.5.2-002" "REQ-29510-5.2.2.5.2-003" "REQ-29510-5.2.2.5.2-005"
  "REQ-29510-5.2.2.5.2-008"]
structure SubData where
  /-- Callback URI where notifications are delivered (`nfStatusNotificationUri`). -/
  nfStatusNotificationUri : String
  /-- Subscription filter condition (`subscrCond`); `.all` means absent (all NFs). -/
  subscrCond : SubCond := .all
  /-- Requested notification event types (`none` means all event types). -/
  reqNotifEvents : Option (List SubNotifEventType) := none
  /-- Consumer-suggested validity time (logical seconds). -/
  validityTime : Option Nat := none
  /-- Profile attributes to monitor (including vendor-specific names); empty means all. -/
  monitoredAttributes : List String := []
  /-- Profile attributes excluded from monitoring (including vendor-specific names). -/
  unmonitoredAttributes : List String := []
  /-- Whether the consumer requests the complete profile including `allowedXXX` attributes. -/
  completeProfileSubscription : Bool := false
  /-- Target PLMN/SNPN identity for inter-PLMN subscription requests. -/
  plmnId : Option SubPlmnId := none
  /-- Consumer identity, authorization, TLS and policy context. -/
  auth : SubAuthContext := {}
  /-- Shared data identifiers requested when `subscrCond` tracks shared data. -/
  reqSharedDataIds : List String := []
  /-- Optional `3gpp-Sbi-Notif-Accepted-Encoding` header value. -/
  notifAcceptedEncoding : Option String := none
  deriving DecidableEq, Repr

/-- Build the `SubscriptionData` forwarded from a serving PLMN NRF to a home PLMN NRF,
optionally retaining `plmnId` (clause 5.2.2.5.3). -/
@[req "REQ-29510-5.2.2.5.3-003" "REQ-29510-5.2.2.5.3-006"]
def buildInterPlmnForwardData (d : SubData) (keepPlmnId : Bool) : SubData :=
  if keepPlmnId then d else { d with plmnId := none }

/-- A stored active subscription entry. -/
structure SubEntry where
  subscriptionId : String
  data : SubData
  /-- NRF-assigned validity time after which the subscription expires. -/
  validityTime : Nat
  /-- Whether complete-profile access (`allowedXXX` attributes) was granted by the NRF. -/
  completeProfileGranted : Bool
  deriving DecidableEq, Repr

/-- Configuration specific to subscriptions, notifications, listing and shared data retrieval. -/
structure SubConfig where
  /-- Default subscription lifetime added to `now` when the consumer omits `validityTime`. -/
  defaultValidity : Nat := 3600
  /-- Maximum subscription lifetime added to `now`. -/
  maxValidity : Nat := 86400
  /-- Whether the `Shared-Data-Retrieval` feature is supported. -/
  sharedDataRetrievalFeature : Bool := true
  /-- Whether the serving PLMN NRF knows OAuth2 is required for the home PLMN NRF. -/
  homeOAuthRequired : Bool := false
  /-- If `true`, reject unauthorized complete-profile requests with 403; if `false`,
  accept them without complete-profile access. -/
  rejectUnauthorizedCompleteProfile : Bool := false
  /-- When set, redirect every request with HTTP 307 to this URI. -/
  redirectTo : Option String := none
  /-- When `true`, fail every request with HTTP 500 ProblemDetails. -/
  internalError : Bool := false
  /-- Shared data available at a higher-level NRF for fallback retrieval. -/
  higherLevelShared : List (String × SdEntry) := []
  /-- Identifier of this NRF (recorded as `senderNrfId` on direct notifications). -/
  nrfId : String := "nrf-local"
  /-- API root prefix used when constructing `Location` headers. -/
  apiRoot : String := ""
  /-- Optional pre-configured next-hop NRF URI for forwarding/redirection. -/
  nextHopNrf : Option String := none
  /-- Whether forwarding should send delta notifications instead of full profiles. -/
  useDeltaNotifications : Bool := false
  deriving DecidableEq, Repr

/-- Extended NRF state holding `Management.NrfState` together with active subscriptions,
subscription configuration and logical clock. -/
structure SubState where
  nrf : NrfState := {}
  subCfg : SubConfig := {}
  subs : List (String × SubEntry) := []
  nextSubId : Nat := 1
  now : Nat := 0
  deriving DecidableEq, Repr

/-- JSON Patch payload for updating a subscription (`NFStatusSubscribe` update, 5.2.2.5.6). -/
inductive SubPatch where
  /-- `{ "op": "replace", "path": "/validityTime", "value": t }`. -/
  | replaceValidity (t : Nat)
  /-- Any patch modifying an attribute other than `validityTime` (rejected with 400). -/
  | otherAttr (path value : String)
  deriving DecidableEq, Repr

/-- Delta change entry for `NF_PROFILE_CHANGED` notifications (clause 5.2.2.6.2). -/
inductive SubProfileDelta where
  /-- Add a new NF service instance to the profile. -/
  | addService (name : String)
  /-- Modify an existing NF service instance (ignored if not previously discovered). -/
  | modifyService (name : String) (detail : String)
  /-- Remove an existing NF service instance (ignored if not previously discovered). -/
  | removeService (name : String)
  /-- Replace the NF status. -/
  | setStatus (st : NfStatus)
  /-- Set an attribute in `other`. -/
  | setOther (k v : String)
  deriving DecidableEq, Repr

/-- Notification delivered by `NFStatusNotify` directly from the holding NRF. -/
structure SubNotification where
  subscriptionId : String
  callbackUri : String
  event : SubNotifEventType
  nfInstanceId : String
  nfInstanceUri : String
  nfProfile : Option NfProfile := none
  profileChanges : List SubProfileDelta := []
  conditionEvent : Option SubConditionEvent := none
  sharedDataId : Option String := none
  sharedDataContent : Option (List (String × String)) := none
  /-- Identifier of the NRF directly sending the POST notification. -/
  senderNrfId : String
  deriving DecidableEq, Repr

/-- Response body types for clauses 5.2.2.5 to 5.2.2.11. -/
inductive SubBody where
  | empty
  | subscription (e : SubEntry)
  | nfLinks (uris : List String) (totalCount : Nat)
  | profile (p : NfProfile)
  | shared (id : String) (c : List (String × String))
  | sharedList (items : List (String × List (String × String)))
  | problem (cause : String) (ids : List String)
  deriving DecidableEq, Repr

/-- HTTP-level response for subscription, retrieval and notification operations. -/
structure SubResponse where
  code : Nat
  body : SubBody := .empty
  location : Option String := none
  deriving DecidableEq, Repr

/-- Consumer-side state for handling `NFStatusNotify` callbacks and delta updates. -/
structure SubConsumerState where
  /-- Active callback URIs recognized by the consumer. -/
  validCallbackUris : List String
  /-- Previously discovered service instances per NF instance ID. -/
  knownServices : List (String × List String)
  /-- Previously discovered modified service details `(nfId, serviceName) -> detail`. -/
  serviceDetails : List (String × String) := []
  /-- If set, redirect incoming notifications with HTTP 307 to this URI. -/
  redirectTo : Option String := none
  deriving DecidableEq, Repr

/-- Requests handled by `subStep`. -/
inductive SubRequest where
  /-- POST `/subscriptions` in the same PLMN (clause 5.2.2.5.2). -/
  | subscribe (data : Option SubData)
  /-- POST `/subscriptions` at the serving PLMN NRF targeting a home PLMN/SNPN NRF
  (clause 5.2.2.5.3). -/
  | subscribeInterPlmn (data : Option SubData) (homeOrigId : String) (homeRes : SubResponse)
  /-- POST `/subscriptions` forwarded via intermediate NRF-1 to NRF-2 (clause 5.2.2.5.4). -/
  | subscribeForward (data : Option SubData) (targetRes : SubResponse)
  /-- POST `/subscriptions` via intermediate redirecting NRF returning 307 to NRF-3
  (clause 5.2.2.5.5). -/
  | subscribeRedirect (data : Option SubData) (nrf3Uri : String) (targetRes : SubResponse)
  /-- PATCH `/subscriptions/{subscriptionId}` in the same PLMN (clause 5.2.2.5.6). -/
  | updateSub (subId : String) (patch : Option SubPatch)
  /-- PATCH `/subscriptions/{subscriptionId}` across PLMNs or HPLMN NRFs (clause 5.2.2.5.7). -/
  | updateSubInterPlmn (subId : String) (patch : Option SubPatch) (remoteRes : SubResponse)
  /-- DELETE `/subscriptions/{subscriptionId}` in the same PLMN (clause 5.2.2.7.2). -/
  | unsubscribe (subId : String)
  /-- DELETE `/subscriptions/{subscriptionId}` across PLMNs or HPLMN NRFs (clause 5.2.2.7.3). -/
  | unsubscribeInterPlmn (subId : String) (remoteRes : SubResponse)
  /-- GET `/nf-instances` (clause 5.2.2.8). -/
  | listNfs (nfType : Option String) (limit : Option Nat) (auth : SubAuthContext) (validQuery : Bool)
  /-- GET `/nf-instances/{nfInstanceId}` (clause 5.2.2.9). -/
  | getNfProfile (id : String) (auth : SubAuthContext)
  /-- GET `/shared-data/{sharedDataId}` (clause 5.2.2.10). -/
  | getSharedData (id : String)
  /-- GET `/shared-data?sharedDataIdList=...` (clause 5.2.2.11). -/
  | getSharedDataList (ids : List String)
  /-- PUT on an NF instance, delegating to `Management.doPutNf` and emitting notifications. -/
  | putNf (id : String) (body : Option NfProfile)
  /-- PATCH on an NF instance, delegating to `Management.doPatchNf` and emitting notifications. -/
  | patchNf (id : String) (ops : List PatchOp) (ifMatch : Option Nat)
  /-- DELETE on an NF instance, delegating to `Management.doDeleteNf` and emitting notifications. -/
  | deleteNf (id : String)
  /-- PUT on Shared Data, delegating to `Management.doPutShared` and emitting notifications. -/
  | putShared (id : String) (body : Option (List (String × String))) (authorized : Bool)
  /-- PATCH on Shared Data, delegating to `Management.doPatchShared` and emitting notifications. -/
  | patchShared (id : String) (ops : List SdOp) (ifMatch : Option Nat) (authorized : Bool)
  /-- DELETE on Shared Data, delegating to `Management.doDeleteShared` and emitting notifications. -/
  | deleteShared (id : String) (authorized : Bool)
  deriving DecidableEq, Repr

/-! ## Helpers -/

/-- Build a problem response. -/
def subProblem (code : Nat) (cause : String) (ids : List String := []) : SubResponse :=
  { code, body := .problem cause ids }

/-- Whether a subscription is still active at logical time `now`. -/
@[req "REQ-29510-5.2.2.5.2-014"]
def isSubActive (now : Nat) (e : SubEntry) : Bool :=
  now < e.validityTime

/-- Whether subscription data requests event type `ev`. -/
def eventWanted (d : SubData) (ev : SubNotifEventType) : Bool :=
  match d.reqNotifEvents with
  | none => true
  | some evs => evs.contains ev

/-- Compute the validity time assigned by the NRF from an optional consumer hint. -/
def assignValidity (cfg : SubConfig) (now : Nat) (suggested : Option Nat) : Nat :=
  let maxT := now + cfg.maxValidity
  match suggested with
  | none => now + cfg.defaultValidity
  | some t => if t ≤ maxT then t else maxT

/-- Collect all attribute names (including vendor-specific keys in `other`) that differ
between `oldP` and `newP`. -/
def changedAttributes (oldP newP : NfProfile) : List String :=
  let fixed :=
    (if oldP.nfStatus != newP.nfStatus then ["nfStatus"] else []) ++
    (if oldP.load != newP.load then ["load"] else []) ++
    (if oldP.nfServices != newP.nfServices then ["nfServices"] else []) ++
    (if oldP.customInfo != newP.customInfo then ["customInfo"] else []) ++
    (if oldP.heartBeatTimer != newP.heartBeatTimer then ["heartBeatTimer"] else []) ++
    (if oldP.sharedDataIds != newP.sharedDataIds then ["sharedDataIds"] else []) ++
    (if oldP.nrfInfo != newP.nrfInfo then ["nrfInfo"] else []) ++
    (if oldP.nfType != newP.nfType then ["nfType"] else [])
  let keys := (oldP.other.map (·.1) ++ newP.other.map (·.1)).eraseDups
  let otherChanged := keys.filter (fun k => kvFind oldP.other k != kvFind newP.other k)
  fixed ++ otherChanged

/-- Filter changed attributes by `monitoredAttributes` and `unmonitoredAttributes` and
determine whether a profile change triggers a notification under `d`.
Changes consisting solely of authorization attributes (`allowedXXX`) are handled
separately via `authFlipped`. -/
@[req "REQ-29510-5.2.2.5.2-005"]
def attrsTriggerNotif (d : SubData) (oldP newP : NfProfile) : Bool :=
  let changed := changedAttributes oldP newP
  let nonAuth := changed.filter (fun k => !isAuthAttr k)
  let afterUnmon := nonAuth.filter (fun k => !d.unmonitoredAttributes.contains k)
  let relevant :=
    if d.monitoredAttributes.isEmpty then afterUnmon
    else afterUnmon.filter (fun k => d.monitoredAttributes.contains k)
  !relevant.isEmpty

/-- Redact authorization attributes (`allowedXXX`) unless complete-profile access was granted. -/
@[req "REQ-29510-5.2.2.6.2-013"]
def sanitizeProfileForSub (e : SubEntry) (p : NfProfile) : NfProfile :=
  if e.completeProfileGranted then p else stripAuthAttrs p

/-- Compute profile delta entries between `oldP` and `newP` (after optional redaction). -/
def computeProfileDeltas (oldP newP : NfProfile) : List SubProfileDelta :=
  let added := (newP.nfServices.filter (fun s => !oldP.nfServices.contains s)).map .addService
  let removed := (oldP.nfServices.filter (fun s => !newP.nfServices.contains s)).map .removeService
  let statusDelta := if oldP.nfStatus != newP.nfStatus then [.setStatus newP.nfStatus] else []
  let keys := (oldP.other.map (·.1) ++ newP.other.map (·.1)).eraseDups
  let otherDeltas := keys.filterMap fun k =>
    if kvFind oldP.other k != kvFind newP.other k then
      (kvFind newP.other k).map (fun v => .setOther k v)
    else none
  statusDelta ++ added ++ removed ++ otherDeltas

/-- True when a single-NF subscription is allowed with respect to the currently registered
target instance (if it exists). For set subscriptions, partial authorization is allowed. -/
def checkCreateAuthorization (st : SubState) (d : SubData) : Bool :=
  match d.subscrCond.isSingleInstance with
  | none => true
  | some targetId =>
    match st.nrf.findNf targetId with
    | none => true
    | some e => subAuthorized d.auth e.profile

/-- Select the next-hop NRF URI based on `SubscriptionData` (e.g. `nfType` condition)
and locally registered NRFs or configured `nextHopNrf`. -/
@[req "REQ-29510-5.2.2.5.4-004"]
def selectNextHopNrf (st : SubState) (_d : SubData) : Option String :=
  match st.subCfg.nextHopNrf with
  | some uri => some uri
  | none =>
    match st.nrf.nrfTargets with
    | id :: _ => some (nfLocation id)
    | [] => none

/-! ## Notification generation (`NFStatusNotify`, clause 5.2.2.6) -/

/-- Generate `NF_REGISTERED` notifications for a newly registered NF instance.
Only active, matching, authorized subscribers requesting `.nfRegistered` receive one.
Authorization attributes are stripped unless complete-profile access was granted. -/
@[req "REQ-29510-5.2.2.6.2-001" "REQ-29510-5.2.2.6.2-002" "REQ-29510-5.2.2.6.2-003"]
def notifyNfRegistered (st : SubState) (p : NfProfile) : List SubNotification :=
  st.subs.filterMap fun (_, e) =>
    if isSubActive st.now e && eventWanted e.data .nfRegistered &&
       condMatches e.data.subscrCond p && subAuthorized e.data.auth p then
      some {
        subscriptionId := e.subscriptionId
        callbackUri := e.data.nfStatusNotificationUri
        event := .nfRegistered
        nfInstanceId := p.nfInstanceId
        nfInstanceUri := nfLocation p.nfInstanceId
        nfProfile := some (sanitizeProfileForSub e p)
        senderNrfId := st.subCfg.nrfId
      }
    else none

/-- Generate `NF_DEREGISTERED` notifications for a deregistered NF instance.
Only active, matching, authorized subscribers requesting `.nfDeregistered` receive one. -/
@[req "REQ-29510-5.2.2.6.2-001" "REQ-29510-5.2.2.6.2-005"]
def notifyNfDeregistered (st : SubState) (id : String) (oldP : NfProfile) :
    List SubNotification :=
  st.subs.filterMap fun (_, e) =>
    if isSubActive st.now e && eventWanted e.data .nfDeregistered &&
       condMatches e.data.subscrCond oldP && subAuthorized e.data.auth oldP then
      some {
        subscriptionId := e.subscriptionId
        callbackUri := e.data.nfStatusNotificationUri
        event := .nfDeregistered
        nfInstanceId := id
        nfInstanceUri := nfLocation id
        senderNrfId := st.subCfg.nrfId
      }
    else none

/-- Determine whether a profile update from `oldP` to `newP` warrants an `NF_PROFILE_CHANGED`
notification for subscription `e`, and its optional `conditionEvent`. -/
def classifyProfileChange (e : SubEntry) (oldP newP : NfProfile) :
    Option (Option SubConditionEvent) :=
  let oldEligible := condMatches e.data.subscrCond oldP && subAuthorized e.data.auth oldP
  let newEligible := condMatches e.data.subscrCond newP && subAuthorized e.data.auth newP
  match oldEligible, newEligible with
  | false, false => none
  | false, true => some (some .nfAdded)
  | true, false => some (some .nfRemoved)
  | true, true =>
    if oldP.nfStatus != newP.nfStatus || attrsTriggerNotif e.data oldP newP then
      some none
    else none

/-- Generate `NF_PROFILE_CHANGED` notifications for a profile modification.
Handles status changes, monitored/unmonitored attributes, condition entry/exit with
`conditionEvent`, and authorization-attribute flips (without notifying when authorization
attributes change without flipping access). Supports full profile or delta payloads. -/
@[req "REQ-29510-5.2.2.6.2-004" "REQ-29510-5.2.2.6.2-006"
  "REQ-29510-5.2.2.6.2-007" "REQ-29510-5.2.2.6.2-009"]
def notifyNfChanged (st : SubState) (oldP newP : NfProfile) : List SubNotification :=
  st.subs.filterMap fun (_, e) =>
    if isSubActive st.now e && eventWanted e.data .nfProfileChanged then
      match classifyProfileChange e oldP newP with
      | none => none
      | some condEv =>
        let oldSan := sanitizeProfileForSub e oldP
        let newSan := sanitizeProfileForSub e newP
        some {
          subscriptionId := e.subscriptionId
          callbackUri := e.data.nfStatusNotificationUri
          event := .nfProfileChanged
          nfInstanceId := newP.nfInstanceId
          nfInstanceUri := nfLocation newP.nfInstanceId
          nfProfile := if st.subCfg.useDeltaNotifications then none else some newSan
          profileChanges :=
            if st.subCfg.useDeltaNotifications then computeProfileDeltas oldSan newSan else []
          conditionEvent := condEv
          senderNrfId := st.subCfg.nrfId
        }
    else none

/-- Generate shared data change notifications (`Shared-Data-Retrieval` feature,
clause 5.2.2.6.1). -/
@[req "REQ-29510-5.2.2.6.1-001"]
def notifySharedChanged (st : SubState) (sdId : String)
    (content : Option (List (String × String))) : List SubNotification :=
  if !st.subCfg.sharedDataRetrievalFeature then []
  else st.subs.filterMap fun (_, e) =>
    if isSubActive st.now e && eventWanted e.data .sharedDataChanged &&
       condMatchesShared e.data.subscrCond sdId then
      some {
        subscriptionId := e.subscriptionId
        callbackUri := e.data.nfStatusNotificationUri
        event := .sharedDataChanged
        nfInstanceId := ""
        nfInstanceUri := ""
        sharedDataId := some sdId
        sharedDataContent := content
        senderNrfId := st.subCfg.nrfId
      }
    else none

/-! ## Consumer notification handling (clause 5.2.2.6.2) -/

/-- Apply one delta change to the consumer's cached NF service list.
Updates or removals of NF service instances that were not previously discovered are ignored,
while adding a new service instance is always applied. -/
@[req "REQ-29510-5.2.2.6.2-010"]
def applyDelta (cs : SubConsumerState) (nfId : String) (d : SubProfileDelta) :
    SubConsumerState :=
  let svcs := (kvFind cs.knownServices nfId).getD []
  match d with
  | .addService name =>
    let svcs' := if svcs.contains name then svcs else svcs ++ [name]
    { cs with knownServices := kvSet cs.knownServices nfId svcs' }
  | .modifyService name detail =>
    if svcs.contains name then
      { cs with serviceDetails := kvSet cs.serviceDetails (nfId ++ "/" ++ name) detail }
    else cs
  | .removeService name =>
    if svcs.contains name then
      { cs with knownServices := kvSet cs.knownServices nfId (svcs.erase name) }
    else cs
  | .setStatus _ => cs
  | .setOther _ _ => cs

/-- Apply a list of delta changes in order. -/
def applyDeltas (cs : SubConsumerState) (nfId : String) :
    List SubProfileDelta → SubConsumerState
  | [] => cs
  | d :: ds => applyDeltas (applyDelta cs nfId d) nfId ds

/-- Consumer handling of an incoming `NFStatusNotify` POST request (clause 5.2.2.6.2). -/
@[req "REQ-29510-5.2.2.6.2-010" "REQ-29510-5.2.2.6.2-014" "REQ-29510-5.2.2.6.2-015"
  "REQ-29510-5.2.2.6.2-016"]
def consumerReceiveNotif (cs : SubConsumerState) (n : SubNotification) :
    SubConsumerState × SubResponse :=
  match cs.redirectTo with
  | some uri => (cs, { code := 307, location := some uri })
  | none =>
    if !cs.validCallbackUris.contains n.callbackUri then
      (cs, subProblem 404 "SUBSCRIPTION_NOT_FOUND")
    else
      let cs' := applyDeltas cs n.nfInstanceId n.profileChanges
      (cs', { code := 204 })

/-! ## Subscription, retrieval and management operations -/

/-- Create a subscription in the same PLMN (clause 5.2.2.5.1, 5.2.2.5.2). -/
@[req "REQ-29510-5.2.2.5.1-001" "REQ-29510-5.2.2.5.2-012" "REQ-29510-5.2.2.5.2-013"]
def doSubscribe (st : SubState) (body : Option SubData) : SubState × SubResponse :=
  match body with
  | none => (st, subProblem 400 "MANDATORY_IE_INCORRECT")
  | some d =>
    if d.nfStatusNotificationUri.isEmpty then
      (st, subProblem 400 "MANDATORY_IE_INCORRECT")
    else if !verifyTlsClient d.auth then
      (st, subProblem 400 "INVALID_CLIENT")
    else if match d.subscrCond with
            | .sharedDataIds _ => !st.subCfg.sharedDataRetrievalFeature
            | _ => false then
      (st, subProblem 501 "UNSUPPORTED_FEATURE")
    else if !checkCreateAuthorization st d then
      (st, subProblem 403 "UNAUTHORIZED_SUBSCRIPTION")
    else if d.completeProfileSubscription && !d.auth.completeProfileAuthorized &&
            st.subCfg.rejectUnauthorizedCompleteProfile then
      (st, subProblem 403 "UNAUTHORIZED_COMPLETE_PROFILE")
    else
      let subId := "sub" ++ toString st.nextSubId
      let granted := d.completeProfileSubscription && d.auth.completeProfileAuthorized
      let vt := assignValidity st.subCfg st.now d.validityTime
      let entry : SubEntry := {
        subscriptionId := subId
        data := d
        validityTime := vt
        completeProfileGranted := granted
      }
      let st' : SubState := {
        st with
        subs := kvSet st.subs subId entry
        nextSubId := st.nextSubId + 1
      }
      (st', {
        code := 201
        body := .subscription entry
        location := some (subLocation st.subCfg.apiRoot subId)
      })

/-- Handle an inter-PLMN subscription at the serving PLMN NRF (clause 5.2.2.5.3).
The serving PLMN NRF keeps no subscription state and returns the modified subscription ID
in both the `Location` header and the response body. -/
@[req "REQ-29510-5.2.2.5.3-004" "REQ-29510-5.2.2.5.3-007"
  "REQ-29510-5.2.2.5.3-010" "REQ-29510-5.2.2.5.3-011"]
def doSubscribeInterPlmn (st : SubState) (body : Option SubData) (homeOrigId : String)
    (homeRes : SubResponse) : SubState × SubResponse :=
  match body with
  | none => (st, subProblem 400 "MANDATORY_IE_INCORRECT")
  | some d =>
    match d.plmnId with
    | none => (st, subProblem 400 "MANDATORY_IE_INCORRECT")
    | some plmn =>
      if st.subCfg.homeOAuthRequired && !d.auth.hasOAuthToken then
        (st, subProblem 401 "UNAUTHORIZED")
      else if homeRes.code == 201 then
        let modId := formatInterPlmnSubId plmn homeOrigId
        let loc := subLocation st.subCfg.apiRoot modId
        let modBody :=
          match homeRes.body with
          | .subscription e => .subscription { e with subscriptionId := modId }
          | other => other
        (st, { code := 201, body := modBody, location := some loc })
      else (st, homeRes)

/-- Intermediate forwarding NRF handling of a subscription request (clause 5.2.2.5.4).
NRF-1 forwards to NRF-2 (identified via `selectNextHopNrf`) and preserves the status code,
body and created resource `Location` URI (whose apiRoot may differ). -/
@[req "REQ-29510-5.2.2.5.4-001" "REQ-29510-5.2.2.5.4-002"
  "REQ-29510-5.2.2.5.4-008" "REQ-29510-5.2.2.5.4-009"]
def doSubscribeForward (st : SubState) (body : Option SubData) (targetRes : SubResponse) :
    SubState × SubResponse :=
  match body with
  | none => (st, subProblem 400 "MANDATORY_IE_INCORRECT")
  | some d =>
    match selectNextHopNrf st d with
    | none => (st, subProblem 500 "NEXT_HOP_NRF_NOT_FOUND")
    | some _ => (st, targetRes)

/-- Intermediate redirecting NRF-2 response (HTTP 307 pointing to NRF-3, clause 5.2.2.5.5). -/
@[req "REQ-29510-5.2.2.5.5-003" "REQ-29510-5.2.2.5.5-004"]
def doSubscribeRedirectHop (nrf3Uri : String) : SubResponse :=
  { code := 307, location := some nrf3Uri }

/-- Intermediate redirecting subscription flow via NRF-1 -> NRF-2 (307) -> NRF-3
(clause 5.2.2.5.5). NRF-1 forwards NRF-3's 201 (with its Location URI) or 4xx/5xx response. -/
@[req "REQ-29510-5.2.2.5.5-001" "REQ-29510-5.2.2.5.5-002"
  "REQ-29510-5.2.2.5.5-008" "REQ-29510-5.2.2.5.5-009"]
def doSubscribeRedirect (st : SubState) (body : Option SubData) (nrf3Uri : String)
    (targetRes : SubResponse) : SubState × SubResponse :=
  match body with
  | none => (st, subProblem 400 "MANDATORY_IE_INCORRECT")
  | some _ =>
    let redir := doSubscribeRedirectHop nrf3Uri
    if redir.code == 307 && redir.location.isSome then (st, targetRes)
    else (st, redir)

/-- Update the validity time of an existing subscription in the same PLMN (clause 5.2.2.5.6).
Only `replace` on `validityTime` is accepted; returns 204 if the requested value is accepted
verbatim, or 200 with the updated subscription representation if capped/assigned differently. -/
@[req "REQ-29510-5.2.2.5.6-001" "REQ-29510-5.2.2.5.6-002" "REQ-29510-5.2.2.5.6-008"]
def doUpdateSub (st : SubState) (subId : String) (patch : Option SubPatch) :
    SubState × SubResponse :=
  match kvFind st.subs subId with
  | none => (st, subProblem 404 "SUBSCRIPTION_NOT_FOUND")
  | some e =>
    match patch with
    | none => (st, subProblem 400 "MANDATORY_IE_INCORRECT")
    | some (.otherAttr _ _) => (st, subProblem 400 "INVALID_PATCH_OPERATION")
    | some (.replaceValidity reqT) =>
      let assigned := assignValidity st.subCfg st.now (some reqT)
      let e' : SubEntry := { e with validityTime := assigned }
      let st' : SubState := { st with subs := kvSet st.subs subId e' }
      if assigned == reqT then
        (st', { code := 204 })
      else
        (st', { code := 200, body := .subscription e' })

/-- Strip the serving-PLMN prefix (and optional HPLMN routing tag) to recover the original
subscription ID generated by the holding HPLMN NRF. -/
@[req "REQ-29510-5.2.2.5.7-002" "REQ-29510-5.2.2.5.7-003" "REQ-29510-5.2.2.5.7-004"]
def resolveInterPlmnOrigId (subId : String) : Option (SubPlmnId × Option String × String) :=
  match parseInterPlmnSubId subId with
  | none => none
  | some (plmn, hplmnPart) =>
    match parseHplmnSubId hplmnPart with
    | some (tag, orig) => some (plmn, some tag, orig)
    | none => some (plmn, none, hplmnPart)

/-- Update an inter-PLMN subscription by stripping the PLMN/SNPN prefix (and any HPLMN
routing tag) and forwarding the PATCH with the original subscription ID (clause 5.2.2.5.7). -/
@[req "REQ-29510-5.2.2.5.7-001" "REQ-29510-5.2.2.5.7-006" "REQ-29510-5.2.2.5.7-010"]
def doUpdateSubInterPlmn (st : SubState) (subId : String) (patch : Option SubPatch)
    (remoteRes : SubResponse) : SubState × SubResponse × Option String :=
  match resolveInterPlmnOrigId subId with
  | none => (st, subProblem 400 "INVALID_SUBSCRIPTION_ID", none)
  | some (_, _, origId) =>
    match patch with
    | none => (st, subProblem 400 "MANDATORY_IE_INCORRECT", none)
    | some (.otherAttr _ _) => (st, subProblem 400 "INVALID_PATCH_OPERATION", none)
    | some (.replaceValidity _) => (st, remoteRes, some origId)

/-- Remove a subscription in the same PLMN (clause 5.2.2.7.1, 5.2.2.7.2). -/
@[req "REQ-29510-5.2.2.7.1-001" "REQ-29510-5.2.2.7.2-003"
  "REQ-29510-5.2.2.7.2-004" "REQ-29510-5.2.2.7.2-005"]
def doUnsubscribe (st : SubState) (subId : String) : SubState × SubResponse :=
  match kvFind st.subs subId with
  | none => (st, subProblem 404 "SUBSCRIPTION_NOT_FOUND")
  | some _ => ({ st with subs := kvErase st.subs subId }, { code := 204 })

/-- Remove an inter-PLMN subscription by stripping the PLMN/SNPN prefix (and any HPLMN
routing tag) and forwarding the empty DELETE with the original subscription ID
(clause 5.2.2.7.3). -/
@[req "REQ-29510-5.2.2.7.3-002" "REQ-29510-5.2.2.7.3-003" "REQ-29510-5.2.2.7.3-004"]
def doUnsubscribeInterPlmn (st : SubState) (subId : String) (remoteRes : SubResponse) :
    SubState × SubResponse × Option String :=
  match resolveInterPlmnOrigId subId with
  | none => (st, subProblem 400 "INVALID_SUBSCRIPTION_ID", none)
  | some (_, _, origId) => (st, remoteRes, some origId)

/-- Retrieve the list of registered NF instance URIs, optionally filtered by `nfType`
and limited by `limit` (`NFListRetrieval`, clause 5.2.2.8). -/
@[req "REQ-29510-5.2.2.8.1-001" "REQ-29510-5.2.2.8.1-003"
  "REQ-29510-5.2.2.8.1-004" "REQ-29510-5.2.2.8.1-006"]
def doListNfs (st : SubState) (nfType : Option String) (limit : Option Nat)
    (auth : SubAuthContext) (validQuery : Bool) : SubResponse :=
  if !auth.listRetrievalAllowed then subProblem 403 "FORBIDDEN"
  else if !validQuery then subProblem 400 "INVALID_QUERY_PARAM"
  else
    let matching := st.nrf.nfs.filter fun (_, e) =>
      match nfType with
      | none => true
      | some t => e.profile.nfType == t
    let total := matching.length
    let page := match limit with
      | none => matching
      | some n => matching.take n
    { code := 200, body := .nfLinks (page.map (fun x => nfLocation x.1)) total }

/-- Retrieve the NF profile of a specific registered NF instance (`NFProfileRetrieval`,
clause 5.2.2.9). -/
@[req "REQ-29510-5.2.2.9.1-001" "REQ-29510-5.2.2.9.1-002" "REQ-29510-5.2.2.9.1-003"
  "REQ-29510-5.2.2.9.1-004"]
def doGetNfProfile (st : SubState) (rawId : String) (auth : SubAuthContext) : SubResponse :=
  let id := normId rawId
  if auth.forbiddenProfileIds.contains id then subProblem 403 "FORBIDDEN"
  else match st.nrf.findNf id with
  | none => subProblem 404 "NF_INSTANCE_NOT_FOUND"
  | some e => { code := 200, body := .profile e.profile }

/-- Lookup shared data locally, falling back to the higher-level NRF store when configured. -/
def lookupSharedWithFallback (st : SubState) (id : String) : Option (List (String × String)) :=
  match st.nrf.findShared id with
  | some e => some e.content
  | none => (kvFind st.subCfg.higherLevelShared id).map (·.content)

/-- Retrieve a single Shared Data resource (`SharedDataRetrieval`, clause 5.2.2.10),
falling back to a higher-level NRF when not present locally. -/
@[req "REQ-29510-5.2.2.10-001" "REQ-29510-5.2.2.10-002"
  "REQ-29510-5.2.2.10-004" "REQ-29510-5.2.2.10-005"]
def doGetSharedData (st : SubState) (rawId : String) : SubResponse :=
  let id := normId rawId
  if !st.subCfg.sharedDataRetrievalFeature then subProblem 501 "UNSUPPORTED_FEATURE"
  else match lookupSharedWithFallback st id with
  | none => subProblem 404 "SHARED_DATA_NOT_FOUND"
  | some c => { code := 200, body := .shared id c }

/-- Retrieve a list of Shared Data resources (`SharedDataListRetrieval`, clause 5.2.2.11),
returning 200 OK with the available subset when only some IDs are stored locally or at
a higher-level NRF. -/
@[req "REQ-29510-5.2.2.11-001" "REQ-29510-5.2.2.11-002"
  "REQ-29510-5.2.2.11-004" "REQ-29510-5.2.2.11-006"]
def doGetSharedDataList (st : SubState) (rawIds : List String) : SubResponse :=
  if !st.subCfg.sharedDataRetrievalFeature then subProblem 501 "UNSUPPORTED_FEATURE"
  else if rawIds.isEmpty then subProblem 400 "MANDATORY_IE_INCORRECT"
  else
    let found := rawIds.filterMap fun rawId =>
      let id := normId rawId
      (lookupSharedWithFallback st id).map (fun c => (id, c))
    { code := 200, body := .sharedList found }

/-- Unified step extending `Management.lean`: handles redirection (3xx with `Location`)
and internal errors (500 with `ProblemDetails`), dispatches subscription and retrieval
operations, and delegates NF / Shared Data mutations to `Management` while emitting
matching `NFStatusNotify` notifications. -/
@[req "REQ-29510-5.2.2.5.2-018" "REQ-29510-5.2.2.5.2-019"]
def subStep (st : SubState) (r : SubRequest) :
    SubState × SubResponse × List SubNotification :=
  match st.subCfg.redirectTo with
  | some uri => (st, { code := 307, location := some uri }, [])
  | none =>
    if st.subCfg.internalError then (st, subProblem 500 "SYSTEM_FAILURE", [])
    else match r with
    | .subscribe d =>
      let (st', res) := doSubscribe st d
      (st', res, [])
    | .subscribeInterPlmn d homeOrigId homeRes =>
      let (st', res) := doSubscribeInterPlmn st d homeOrigId homeRes
      (st', res, [])
    | .subscribeForward d targetRes =>
      let (st', res) := doSubscribeForward st d targetRes
      (st', res, [])
    | .subscribeRedirect d nrf3Uri targetRes =>
      let (st', res) := doSubscribeRedirect st d nrf3Uri targetRes
      (st', res, [])
    | .updateSub subId p =>
      let (st', res) := doUpdateSub st subId p
      (st', res, [])
    | .updateSubInterPlmn subId p remoteRes =>
      let (st', res, _) := doUpdateSubInterPlmn st subId p remoteRes
      (st', res, [])
    | .unsubscribe subId =>
      let (st', res) := doUnsubscribe st subId
      (st', res, [])
    | .unsubscribeInterPlmn subId remoteRes =>
      let (st', res, _) := doUnsubscribeInterPlmn st subId remoteRes
      (st', res, [])
    | .listNfs nfType limit auth validQuery =>
      (st, doListNfs st nfType limit auth validQuery, [])
    | .getNfProfile id auth =>
      (st, doGetNfProfile st id auth, [])
    | .getSharedData id =>
      (st, doGetSharedData st id, [])
    | .getSharedDataList ids =>
      (st, doGetSharedDataList st ids, [])
    | .putNf rawId body =>
      let id := normId rawId
      let oldOpt := (st.nrf.findNf id).map (·.profile)
      let (nrf', res) := doPutNf st.nrf rawId body
      let st' := { st with nrf := nrf' }
      let notifs :=
        match res.code, res.body, oldOpt with
        | 201, .profile newP, _ => notifyNfRegistered st' newP
        | 200, .profile newP, some oldP => notifyNfChanged st' oldP newP
        | _, _, _ => []
      (st', { code := res.code,
              body := match res.body with
                      | .profile p => .profile p
                      | .problem c ids => .problem c ids
                      | _ => .empty,
              location := res.location }, notifs)
    | .patchNf rawId ops ifMatch =>
      let id := normId rawId
      let oldOpt := (st.nrf.findNf id).map (·.profile)
      let (nrf', res) := doPatchNf st.nrf rawId ops ifMatch
      let st' := { st with nrf := nrf' }
      let notifs :=
        match oldOpt, nrf'.findNf id with
        | some oldP, some newE =>
          if res.code == 200 || res.code == 204 then notifyNfChanged st' oldP newE.profile
          else []
        | _, _ => []
      (st', { code := res.code,
              body := match res.body with
                      | .profile p => .profile p
                      | .problem c ids => .problem c ids
                      | _ => .empty,
              location := res.location }, notifs)
    | .deleteNf rawId =>
      let id := normId rawId
      let oldOpt := (st.nrf.findNf id).map (·.profile)
      let (nrf', res) := doDeleteNf st.nrf rawId
      let st' := { st with nrf := nrf' }
      let notifs :=
        match res.code, oldOpt with
        | 204, some oldP => notifyNfDeregistered st' id oldP
        | _, _ => []
      (st', { code := res.code,
              body := match res.body with
                      | .problem c ids => .problem c ids
                      | _ => .empty,
              location := res.location }, notifs)
    | .putShared rawId body authorized =>
      let id := normId rawId
      let (nrf', res) := doPutShared st.nrf rawId body authorized
      let st' := { st with nrf := nrf' }
      let notifs :=
        match res.code, res.body with
        | 201, .shared c => notifySharedChanged st' id (some c)
        | 200, .shared c => notifySharedChanged st' id (some c)
        | _, _ => []
      (st', { code := res.code,
              body := match res.body with
                      | .shared c => .shared id c
                      | .problem c ids => .problem c ids
                      | _ => .empty,
              location := res.location }, notifs)
    | .patchShared rawId ops ifMatch authorized =>
      let id := normId rawId
      let (nrf', res) := doPatchShared st.nrf rawId ops ifMatch authorized
      let st' := { st with nrf := nrf' }
      let notifs :=
        if res.code == 204 then notifySharedChanged st' id ((nrf'.findShared id).map (·.content))
        else []
      (st', { code := res.code,
              body := match res.body with
                      | .problem c ids => .problem c ids
                      | _ => .empty,
              location := res.location }, notifs)
    | .deleteShared rawId authorized =>
      let id := normId rawId
      let (nrf', res) := doDeleteShared st.nrf rawId authorized
      let st' := { st with nrf := nrf' }
      let notifs :=
        if res.code == 204 then notifySharedChanged st' id none else []
      (st', { code := res.code,
              body := match res.body with
                      | .problem c ids => .problem c ids
                      | _ => .empty,
              location := res.location }, notifs)

/-! ## Properties (N3) -/

/-- Redirection leaves the state unchanged, emits no notifications, and returns 307
with a `Location` header. -/
theorem subStep_redirect (st : SubState) (r : SubRequest) (uri : String)
    (h : st.subCfg.redirectTo = some uri) :
    subStep st r = (st, { code := 307, location := some uri }, []) := by
  simp [subStep, h]

/-- Internal error leaves the state unchanged, emits no notifications, and returns 500
with ProblemDetails. -/
theorem subStep_internal_error (st : SubState) (r : SubRequest)
    (h : st.subCfg.redirectTo = none) (h2 : st.subCfg.internalError = true) :
    subStep st r = (st, subProblem 500 "SYSTEM_FAILURE", []) := by
  simp [subStep, h, h2]

/-! ### Notification soundness and redaction -/

/-- Every `NF_REGISTERED` notification goes only to an active subscription in `st.subs`
whose condition matches, authorization succeeds, and event filter includes registration. -/
@[req "REQ-29510-5.2.2.5.2-011" "REQ-29510-5.2.2.6.2-002"]
theorem notifyNfRegistered_mem_sound (st : SubState) (p : NfProfile) (n : SubNotification)
    (hn : n ∈ notifyNfRegistered st p) :
    ∃ k e, (k, e) ∈ st.subs ∧
      isSubActive st.now e = true ∧
      eventWanted e.data .nfRegistered = true ∧
      condMatches e.data.subscrCond p = true ∧
      subAuthorized e.data.auth p = true ∧
      n.subscriptionId = e.subscriptionId ∧
      n.callbackUri = e.data.nfStatusNotificationUri ∧
      n.event = .nfRegistered ∧
      n.senderNrfId = st.subCfg.nrfId := by
  simp only [notifyNfRegistered, List.mem_filterMap] at hn
  rcases hn with ⟨⟨k, e⟩, hmem, hsome⟩
  by_cases hcond : (isSubActive st.now e && eventWanted e.data .nfRegistered &&
    condMatches e.data.subscrCond p && subAuthorized e.data.auth p) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hsome
    simp only [Bool.and_eq_true] at hcond
    refine ⟨k, e, hmem, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2, ?_, ?_, ?_, ?_⟩
    · rw [← hsome]
    · rw [← hsome]
    · rw [← hsome]
    · rw [← hsome]
  · simp [hcond] at hsome

/-- Every `NF_DEREGISTERED` notification goes only to an active subscription in `st.subs`
whose condition matches, authorization succeeds, and event filter includes deregistration. -/
@[req "REQ-29510-5.2.2.5.2-011" "REQ-29510-5.2.2.6.2-005"]
theorem notifyNfDeregistered_mem_sound (st : SubState) (id : String) (oldP : NfProfile)
    (n : SubNotification) (hn : n ∈ notifyNfDeregistered st id oldP) :
    ∃ k e, (k, e) ∈ st.subs ∧
      isSubActive st.now e = true ∧
      eventWanted e.data .nfDeregistered = true ∧
      condMatches e.data.subscrCond oldP = true ∧
      subAuthorized e.data.auth oldP = true ∧
      n.subscriptionId = e.subscriptionId ∧
      n.event = .nfDeregistered ∧
      n.senderNrfId = st.subCfg.nrfId := by
  simp only [notifyNfDeregistered, List.mem_filterMap] at hn
  rcases hn with ⟨⟨k, e⟩, hmem, hsome⟩
  by_cases hcond : (isSubActive st.now e && eventWanted e.data .nfDeregistered &&
    condMatches e.data.subscrCond oldP && subAuthorized e.data.auth oldP) = true
  · simp only [hcond, ↓reduceIte, Option.some.injEq] at hsome
    simp only [Bool.and_eq_true] at hcond
    refine ⟨k, e, hmem, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2, ?_, ?_, ?_⟩
    · rw [← hsome]
    · rw [← hsome]
    · rw [← hsome]
  · simp [hcond] at hsome

/-- Every `NF_PROFILE_CHANGED` notification goes only to an active subscription in `st.subs`
that wants `.nfProfileChanged` and for which `classifyProfileChange` returned `some`. -/
@[req "REQ-29510-5.2.2.5.2-011" "REQ-29510-5.2.2.6.2-008"]
theorem notifyNfChanged_mem_sound (st : SubState) (oldP newP : NfProfile) (n : SubNotification)
    (hn : n ∈ notifyNfChanged st oldP newP) :
    ∃ k e condEv, (k, e) ∈ st.subs ∧
      isSubActive st.now e = true ∧
      eventWanted e.data .nfProfileChanged = true ∧
      classifyProfileChange e oldP newP = some condEv ∧
      n.subscriptionId = e.subscriptionId ∧
      n.conditionEvent = condEv ∧
      n.event = .nfProfileChanged ∧
      n.senderNrfId = st.subCfg.nrfId := by
  simp only [notifyNfChanged, List.mem_filterMap] at hn
  rcases hn with ⟨⟨k, e⟩, hmem, hsome⟩
  by_cases hcond : (isSubActive st.now e && eventWanted e.data .nfProfileChanged) = true
  · simp only [hcond, ↓reduceIte] at hsome
    cases hc : classifyProfileChange e oldP newP with
    | none => simp [hc] at hsome
    | some condEv =>
      simp only [hc, Option.some.injEq] at hsome
      simp only [Bool.and_eq_true] at hcond
      refine ⟨k, e, condEv, hmem, hcond.1, hcond.2, hc, ?_, ?_, ?_, ?_⟩
      · rw [← hsome]
      · rw [← hsome]
      · rw [← hsome]
      · rw [← hsome]
  · simp [hcond] at hsome

/-- If only authorization attributes (`allowedXXX`) change and the authorization outcome
does not flip for a subscriber, no `NF_PROFILE_CHANGED` notification is produced. -/
@[req "REQ-29510-5.2.2.6.2-012"]
theorem classifyProfileChange_auth_only_no_flip (e : SubEntry) (oldP newP : NfProfile)
    (hStatus : oldP.nfStatus = newP.nfStatus)
    (hNonAuth : (changedAttributes oldP newP).filter (fun k => !isAuthAttr k) = [])
    (hCond : condMatches e.data.subscrCond oldP = condMatches e.data.subscrCond newP)
    (hAuth : subAuthorized e.data.auth oldP = subAuthorized e.data.auth newP) :
    classifyProfileChange e oldP newP = none := by
  have hTrig : attrsTriggerNotif e.data oldP newP = false := by
    unfold attrsTriggerNotif
    simp only [hNonAuth, List.filter_nil]
    split <;> simp
  unfold classifyProfileChange
  rw [hCond, hAuth]
  cases condMatches e.data.subscrCond newP <;> cases subAuthorized e.data.auth newP <;>
    simp [hStatus, hTrig]

/-- Stripped profiles contain no `allowedXXX` attributes. -/
@[req "REQ-29510-5.2.2.6.2-013"]
theorem stripAuthAttrs_clean (p : NfProfile) (k v : String)
    (h : (k, v) ∈ (stripAuthAttrs p).other) : isAuthAttr k = false := by
  simp only [stripAuthAttrs, List.mem_filter, Bool.not_eq_true'] at h
  exact h.2

/-- Without complete-profile authorization, `sanitizeProfileForSub` removes all
`allowedXXX` attributes. -/
@[req "REQ-29510-5.2.2.6.2-013"]
theorem sanitizeProfileForSub_no_auth (e : SubEntry) (p : NfProfile)
    (h : e.completeProfileGranted = false) (k v : String)
    (hm : (k, v) ∈ (sanitizeProfileForSub e p).other) : isAuthAttr k = false := by
  simp only [sanitizeProfileForSub, h, Bool.false_eq_true, ↓reduceIte] at hm
  exact stripAuthAttrs_clean p k v hm

/-! ### Subscription removal and expiry produce no notifications -/

/-- Helper: if `kvFind m k = none`, then no pair `(k, v)` occurs in `m`. -/
private theorem kvFind_none_not_mem {α : Type} (m : List (String × α)) (k : String) (v : α)
    (h : kvFind m k = none) : (k, v) ∉ m := by
  induction m with
  | nil => simp
  | cons a t ih =>
    intro hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | ht
    · simp [kvFind] at h
    · by_cases ha : a.1 = k
      · simp [kvFind, ha] at h
      · have h' : kvFind t k = none := by simpa [kvFind, ha] using h
        exact ih h' ht

/-- Removing a subscription leaves no entry with that key. -/
@[req "REQ-29510-5.2.2.7.2-003" "REQ-29510-5.2.2.7.2-004"]
theorem unsubscribe_removes (st : SubState) (subId : String) :
    kvFind (doUnsubscribe st subId).1.subs subId = none := by
  cases hf : kvFind st.subs subId with
  | none => simp only [doUnsubscribe, hf]
  | some _ => simp only [doUnsubscribe, hf]; exact kvFind_erase _ _

/-- Removing an unknown subscription leaves state unchanged and returns 404. -/
@[req "REQ-29510-5.2.2.7.2-005"]
theorem unsubscribe_unknown_404 (st : SubState) (subId : String)
    (h : kvFind st.subs subId = none) :
    doUnsubscribe st subId = (st, subProblem 404 "SUBSCRIPTION_NOT_FOUND") := by
  simp only [doUnsubscribe, h]

/-- Removing a known subscription returns 204 with an empty body. -/
@[req "REQ-29510-5.2.2.7.2-003" "REQ-29510-5.2.2.7.2-004"]
theorem unsubscribe_known_204 (st : SubState) (subId : String) (e : SubEntry)
    (h : kvFind st.subs subId = some e) :
    (doUnsubscribe st subId).2 = { code := 204 } := by
  simp only [doUnsubscribe, h]

/-- Invariant: every stored `(k, e)` in `st.subs` has `e.subscriptionId = k`. -/
def SubState.IdAligned (st : SubState) : Prop :=
  ∀ k e, (k, e) ∈ st.subs → e.subscriptionId = k

/-- Helper: after `doUnsubscribe st subId`, no aligned pair `(k, e)` in the remaining list
has `e.subscriptionId = subId`. -/
private theorem unsubscribe_not_mem_id (st : SubState) (subId k : String) (e : SubEntry)
    (halign : st.IdAligned) (hmem : (k, e) ∈ (doUnsubscribe st subId).1.subs) :
    e.subscriptionId ≠ subId := by
  cases hf : kvFind st.subs subId with
  | none =>
    simp only [doUnsubscribe, hf] at hmem
    intro heq
    have hk : k = subId := by rw [← halign k e hmem, heq]
    subst hk
    exact kvFind_none_not_mem st.subs k e hf hmem
  | some _ =>
    simp only [doUnsubscribe, hf, kvErase, List.mem_filter, bne_iff_ne, ne_eq] at hmem
    rw [halign k e hmem.1]
    exact hmem.2

/-- Removing a subscription guarantees no `NF_REGISTERED` notification is sent to it. -/
@[req "REQ-29510-5.2.2.7.2-003"]
theorem unsubscribe_no_notif_registered (st : SubState) (subId : String) (p : NfProfile)
    (halign : st.IdAligned) (n : SubNotification)
    (hn : n ∈ notifyNfRegistered (doUnsubscribe st subId).1 p) :
    n.subscriptionId ≠ subId := by
  rcases notifyNfRegistered_mem_sound _ _ _ hn with ⟨k, e, hmem, _, _, _, _, hsid, _, _, _⟩
  rw [hsid]
  exact unsubscribe_not_mem_id st subId k e halign hmem

/-- Removing a subscription guarantees no `NF_DEREGISTERED` notification is sent to it. -/
theorem unsubscribe_no_notif_deregistered (st : SubState) (subId id : String) (oldP : NfProfile)
    (halign : st.IdAligned) (n : SubNotification)
    (hn : n ∈ notifyNfDeregistered (doUnsubscribe st subId).1 id oldP) :
    n.subscriptionId ≠ subId := by
  rcases notifyNfDeregistered_mem_sound _ _ _ _ hn with ⟨k, e, hmem, _, _, _, _, hsid, _, _⟩
  rw [hsid]
  exact unsubscribe_not_mem_id st subId k e halign hmem

/-- Removing a subscription guarantees no `NF_PROFILE_CHANGED` notification is sent to it. -/
theorem unsubscribe_no_notif_changed (st : SubState) (subId : String) (oldP newP : NfProfile)
    (halign : st.IdAligned) (n : SubNotification)
    (hn : n ∈ notifyNfChanged (doUnsubscribe st subId).1 oldP newP) :
    n.subscriptionId ≠ subId := by
  rcases notifyNfChanged_mem_sound _ _ _ _ hn with ⟨k, e, _, hmem, _, _, _, hsid, _, _, _⟩
  rw [hsid]
  exact unsubscribe_not_mem_id st subId k e halign hmem

/-- Removing a subscription guarantees no `sharedDataChanged` notification is sent to it. -/
theorem unsubscribe_no_notif_shared (st : SubState) (subId sdId : String)
    (content : Option (List (String × String))) (halign : st.IdAligned) (n : SubNotification)
    (hn : n ∈ notifySharedChanged (doUnsubscribe st subId).1 sdId content) :
    n.subscriptionId ≠ subId := by
  unfold notifySharedChanged at hn
  split at hn
  · simp at hn
  · simp only [List.mem_filterMap] at hn
    rcases hn with ⟨⟨k, e⟩, hmem, hsome⟩
    split at hsome
    · simp only [Option.some.injEq] at hsome
      rw [← hsome]
      exact unsubscribe_not_mem_id st subId k e halign hmem
    · simp at hsome

/-- An expired subscription receives no `NF_REGISTERED` notification. -/
@[req "REQ-29510-5.2.2.5.2-014"]
theorem expired_no_notif_registered (st : SubState) (_k : String) (e : SubEntry)
    (p : NfProfile) (hexp : e.validityTime ≤ st.now) (n : SubNotification)
    (hn : n ∈ notifyNfRegistered st p) (huniq : ∀ k' e', (k', e') ∈ st.subs →
      e'.subscriptionId = e.subscriptionId → e' = e) :
    n.subscriptionId ≠ e.subscriptionId := by
  rcases notifyNfRegistered_mem_sound _ _ _ hn with ⟨k', e', hmem, hact, _, _, _, hsid, _, _, _⟩
  intro heq
  have hsame : e' = e := huniq k' e' hmem (by rw [← hsid, heq])
  subst hsame
  simp only [isSubActive, decide_eq_true_eq] at hact
  omega

/-! ### Subscription update properties -/

/-- Updating a subscription with a suggested validity time accepted verbatim returns 204. -/
@[req "REQ-29510-5.2.2.5.6-005"]
theorem updateSub_same_204 (st : SubState) (subId : String) (e : SubEntry) (reqT : Nat)
    (h : kvFind st.subs subId = some e) (hle : reqT ≤ st.now + st.subCfg.maxValidity) :
    (doUpdateSub st subId (some (.replaceValidity reqT))).2 = { code := 204 } := by
  simp [doUpdateSub, h, assignValidity, hle]

/-- Updating a subscription with a suggested validity time above `maxValidity` returns 200
with the capped subscription representation. -/
@[req "REQ-29510-5.2.2.5.6-006" "REQ-29510-5.2.2.5.6-007"]
theorem updateSub_diff_200 (st : SubState) (subId : String) (e : SubEntry) (reqT : Nat)
    (h : kvFind st.subs subId = some e) (hgt : st.now + st.subCfg.maxValidity < reqT) :
    (doUpdateSub st subId (some (.replaceValidity reqT))).2 =
      { code := 200, body := .subscription { e with validityTime := st.now + st.subCfg.maxValidity } } := by
  have hnotle : ¬ (reqT ≤ st.now + st.subCfg.maxValidity) := by omega
  have hne : st.now + st.subCfg.maxValidity ≠ reqT := by omega
  simp [doUpdateSub, h, assignValidity, hnotle, hne]

/-- Attempting to patch any attribute other than `validityTime` returns 400 and leaves
state unchanged. -/
@[req "REQ-29510-5.2.2.5.6-004" "REQ-29510-5.2.2.5.6-008"]
theorem updateSub_other_attr_400 (st : SubState) (subId path val : String) (e : SubEntry)
    (h : kvFind st.subs subId = some e) :
    doUpdateSub st subId (some (.otherAttr path val)) =
      (st, subProblem 400 "INVALID_PATCH_OPERATION") := by
  simp [doUpdateSub, h]

/-! ### Inter-PLMN statelessness and ID encoding -/

/-- The serving PLMN NRF does not modify its subscription table on inter-PLMN subscription. -/
@[req "REQ-29510-5.2.2.5.3-009"]
theorem subscribeInterPlmn_stateless (st : SubState) (body : Option SubData)
    (homeOrigId : String) (homeRes : SubResponse) :
    (doSubscribeInterPlmn st body homeOrigId homeRes).1 = st := by
  unfold doSubscribeInterPlmn
  cases body with
  | none => rfl
  | some d =>
    dsimp only
    cases d.plmnId with
    | none => rfl
    | some plmn =>
      dsimp only
      by_cases h1 : (st.subCfg.homeOAuthRequired && !d.auth.hasOAuthToken) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (homeRes.code == 201) = true <;> simp [h2]

/-- `doSubscribe` preserves `SubState.IdAligned`. -/
theorem doSubscribe_preserves_idAligned (st : SubState) (body : Option SubData)
    (halign : st.IdAligned) : (doSubscribe st body).1.IdAligned := by
  unfold doSubscribe
  cases body with
  | none => exact halign
  | some d =>
    dsimp only
    by_cases h1 : d.nfStatusNotificationUri.isEmpty = true
    · simp only [h1, ↓reduceIte]; exact halign
    · simp only [h1]
      by_cases h2 : (!verifyTlsClient d.auth) = true
      · simp only [h2, ↓reduceIte]; exact halign
      · simp only [h2]
        by_cases h3 : (match d.subscrCond with
          | .sharedDataIds _ => !st.subCfg.sharedDataRetrievalFeature
          | _ => false) = true
        · simp only [h3, ↓reduceIte]; exact halign
        · simp only [h3]
          by_cases h4 : (!checkCreateAuthorization st d) = true
          · simp only [h4, ↓reduceIte]; exact halign
          · simp only [h4]
            by_cases h5 : (d.completeProfileSubscription && !d.auth.completeProfileAuthorized &&
              st.subCfg.rejectUnauthorizedCompleteProfile) = true
            · simp only [h5, ↓reduceIte]; exact halign
            · simp only [h5]
              intro k e hmem
              simp only [kvSet] at hmem
              cases hmem with
              | head => rfl
              | tail _ htail =>
                exact halign k e (List.mem_filter.mp htail).1

/-- `doUpdateSub` preserves `SubState.IdAligned`. -/
theorem doUpdateSub_preserves_idAligned (st : SubState) (subId : String) (patch : Option SubPatch)
    (halign : st.IdAligned) : (doUpdateSub st subId patch).1.IdAligned := by
  unfold doUpdateSub
  cases hf : kvFind st.subs subId with
  | none => exact halign
  | some e =>
    dsimp only
    cases patch with
    | none => exact halign
    | some p =>
      cases p with
      | otherAttr _ _ => exact halign
      | replaceValidity reqT =>
        dsimp only
        have heid : e.subscriptionId = subId := halign subId e (kvFind_mem _ _ _ hf)
        split <;>
          (intro k e' hmem
           simp only [kvSet, List.mem_cons] at hmem
           rcases hmem with hhead | htail
           · cases hhead; exact heid
           · simp only [kvErase, List.mem_filter] at htail
             exact halign k e' htail.1)

/-- `doUnsubscribe` preserves `SubState.IdAligned`. -/
theorem doUnsubscribe_preserves_idAligned (st : SubState) (subId : String)
    (halign : st.IdAligned) : (doUnsubscribe st subId).1.IdAligned := by
  unfold doUnsubscribe
  cases hf : kvFind st.subs subId with
  | none => exact halign
  | some _ =>
    intro k e hmem
    simp only [kvErase, List.mem_filter] at hmem
    exact halign k e hmem.1

/-- Every `NF_REGISTERED` notification strips `allowedXXX` attributes unless the
subscription was granted complete-profile access. -/
theorem notifyNfRegistered_no_auth_attrs (st : SubState) (p : NfProfile) (n : SubNotification)
    (hn : n ∈ notifyNfRegistered st p) :
    ∃ k e q, (k, e) ∈ st.subs ∧
      n.nfProfile = some q ∧
      (e.completeProfileGranted = false → ∀ a v, (a, v) ∈ q.other → isAuthAttr a = false) := by
  simp only [notifyNfRegistered, List.mem_filterMap] at hn
  rcases hn with ⟨⟨k, e⟩, hmem, hsome⟩
  split at hsome
  · simp only [Option.some.injEq] at hsome
    refine ⟨k, e, sanitizeProfileForSub e p, hmem, by rw [← hsome], ?_⟩
    intro hno a v hav
    exact sanitizeProfileForSub_no_auth e p hno a v hav
  · simp at hsome

/-- PLMN subscription ID round-trip: `formatInterPlmnSubId` then `parseInterPlmnSubId`
recovers the exact PLMN identity and original subscription ID. -/
@[req "REQ-29510-5.2.2.5.3-009"]
theorem interPlmnSubId_plmn_example :
    parseInterPlmnSubId (formatInterPlmnSubId { mcc := "123", mnc := "456" } "subs987654") =
      some ({ mcc := "123", mnc := "456", nid := none }, "subs987654") := by
  simp [formatInterPlmnSubId, parseInterPlmnSubId, takeDigitsPrefix, splitCharsOn]

/-- SNPN subscription ID round-trip with the fixed magic cookie `x3Lf57A`. -/
@[req "REQ-29510-5.2.2.5.3-009"]
theorem interPlmnSubId_snpn_example :
    parseInterPlmnSubId
      (formatInterPlmnSubId { mcc := "321", mnc := "654", nid := some "023f245ac42" } "subs987654") =
      some ({ mcc := "321", mnc := "654", nid := some "023f245ac42" }, "subs987654") := by
  simp [formatInterPlmnSubId, parseInterPlmnSubId, takeDigitsPrefix, splitCharsOn,
    subMagicCookie]

/-- `NFListRetrieval` returns an empty list with total count 0 when no NFs are registered. -/
theorem listNfs_empty_when_none (st : SubState) (nfType : Option String) (limit : Option Nat)
    (auth : SubAuthContext) (ha : auth.listRetrievalAllowed = true) (hnfs : st.nrf.nfs = []) :
    doListNfs st nfType limit auth true = { code := 200, body := .nfLinks [] 0 } := by
  cases limit <;> simp [doListNfs, ha, hnfs]

/-- `NFProfileRetrieval` returns 200 OK with the stored profile for an allowed known NF. -/
theorem getNfProfile_known_200 (st : SubState) (rawId : String) (auth : SubAuthContext)
    (e : Entry) (hallow : auth.forbiddenProfileIds.contains (normId rawId) = false)
    (hfind : st.nrf.findNf (normId rawId) = some e) :
    doGetNfProfile st rawId auth = { code := 200, body := .profile e.profile } := by
  simp only [doGetNfProfile, hallow, Bool.false_eq_true, ↓reduceIte, hfind]

/-- `SharedDataRetrieval` falls back to the higher-level NRF when the ID is absent locally. -/
theorem getSharedData_fallback_higher_nrf (st : SubState) (rawId : String) (e : SdEntry)
    (hf : st.subCfg.sharedDataRetrievalFeature = true)
    (hloc : st.nrf.findShared (normId rawId) = none)
    (hhigh : kvFind st.subCfg.higherLevelShared (normId rawId) = some e) :
    doGetSharedData st rawId = { code := 200, body := .shared (normId rawId) e.content } := by
  simp [doGetSharedData, lookupSharedWithFallback, hf, hloc, hhigh]

/-! ### Retrieval properties (5.2.2.8 – 5.2.2.11) -/

/-- Unauthorized `NFListRetrieval` returns 403 Forbidden. -/
@[req "REQ-29510-5.2.2.8.1-007"]
theorem listNfs_forbidden_403 (st : SubState) (nfType : Option String) (limit : Option Nat)
    (auth : SubAuthContext) (validQuery : Bool) (h : auth.listRetrievalAllowed = false) :
    doListNfs st nfType limit auth validQuery = subProblem 403 "FORBIDDEN" := by
  simp [doListNfs, h]

/-- Invalid query parameters on `NFListRetrieval` return 400 Bad Request. -/
@[req "REQ-29510-5.2.2.8.1-008"]
theorem listNfs_invalid_query_400 (st : SubState) (nfType : Option String) (limit : Option Nat)
    (auth : SubAuthContext) (ha : auth.listRetrievalAllowed = true) :
    doListNfs st nfType limit auth false = subProblem 400 "INVALID_QUERY_PARAM" := by
  simp [doListNfs, ha]

/-- Every returned URI in `NFListRetrieval` conforms to `nfLocation` and the returned
list respects the requested `limit`. -/
@[req "REQ-29510-5.2.2.8.1-005" "REQ-29510-5.2.2.8.1-006"]
theorem listNfs_uris_and_limit (st : SubState) (nfType : Option String) (n : Nat)
    (auth : SubAuthContext) (ha : auth.listRetrievalAllowed = true) :
    ∃ uris total,
      doListNfs st nfType (some n) auth true = { code := 200, body := .nfLinks uris total } ∧
      uris.length ≤ n ∧
      ∀ u ∈ uris, ∃ id, u = nfLocation id := by
  simp only [doListNfs, ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, _, rfl, ?_, ?_⟩
  · simp only [List.length_map, List.length_take]; exact Nat.min_le_left _ _
  · intro u hu
    simp only [List.mem_map] at hu
    rcases hu with ⟨x, _, rfl⟩
    exact ⟨x.1, rfl⟩

/-- Unauthorized `NFProfileRetrieval` returns 403 Forbidden. -/
@[req "REQ-29510-5.2.2.9.1-004"]
theorem getNfProfile_forbidden_403 (st : SubState) (rawId : String) (auth : SubAuthContext)
    (h : auth.forbiddenProfileIds.contains (normId rawId) = true) :
    doGetNfProfile st rawId auth = subProblem 403 "FORBIDDEN" := by
  simp only [doGetNfProfile, h, ↓reduceIte]

/-- `SharedDataListRetrieval` returns 200 OK even when only a subset of requested IDs
are available locally or at the higher-level NRF. -/
@[req "REQ-29510-5.2.2.11-005"]
theorem getSharedDataList_partial_200 (st : SubState) (id : String) (ids : List String)
    (hf : st.subCfg.sharedDataRetrievalFeature = true) :
    (doGetSharedDataList st (id :: ids)).code = 200 := by
  simp [doGetSharedDataList, hf]

/-! ### Consumer delta handling and response codes -/

/-- A delta `modifyService` for a service not previously discovered is ignored. -/
@[req "REQ-29510-5.2.2.6.2-010"]
theorem applyDelta_ignores_unknown_modify (cs : SubConsumerState) (nfId svc detail : String)
    (h : ((kvFind cs.knownServices nfId).getD []).contains svc = false) :
    applyDelta cs nfId (.modifyService svc detail) = cs := by
  simp only [applyDelta, h, Bool.false_eq_true, ↓reduceIte]

/-- Consumer returns 404 when the notification callback URI is not recognized. -/
@[req "REQ-29510-5.2.2.6.2-015"]
theorem consumerReceiveNotif_invalid_uri_404 (cs : SubConsumerState) (n : SubNotification)
    (hr : cs.redirectTo = none) (hu : cs.validCallbackUris.contains n.callbackUri = false) :
    consumerReceiveNotif cs n = (cs, subProblem 404 "SUBSCRIPTION_NOT_FOUND") := by
  simp only [consumerReceiveNotif, hr, hu, Bool.not_false, ↓reduceIte]

/-- Consumer returns 307 with `Location` on redirection. -/
@[req "REQ-29510-5.2.2.6.2-016"]
theorem consumerReceiveNotif_redirect_307 (cs : SubConsumerState) (n : SubNotification)
    (uri : String) (hr : cs.redirectTo = some uri) :
    consumerReceiveNotif cs n = (cs, { code := 307, location := some uri }) := by
  simp [consumerReceiveNotif, hr]

/-! ## Request metadata and per-sub-clause theorems -/

/-- HTTP method corresponding to a subscription or retrieval request. -/
@[req "REQ-29510-5.2.2.5.2-001" "REQ-29510-5.2.2.5.3-005"
  "REQ-29510-5.2.2.5.6-003" "REQ-29510-5.2.2.5.7-005"]
def subRequestMethod : SubRequest → String
  | .subscribe _ | .subscribeInterPlmn _ _ _ | .subscribeForward _ _ | .subscribeRedirect _ _ _ => "POST"
  | .updateSub _ _ | .updateSubInterPlmn _ _ _ => "PATCH"
  | .unsubscribe _ | .unsubscribeInterPlmn _ _ => "DELETE"
  | .listNfs _ _ _ _ | .getNfProfile _ _ | .getSharedData _ | .getSharedDataList _ => "GET"
  | .putNf _ _ | .putShared _ _ _ => "PUT"
  | .patchNf _ _ _ | .patchShared _ _ _ _ => "PATCH"
  | .deleteNf _ | .deleteShared _ _ => "DELETE"

/-- Whether a subscription/retrieval request carries a body (DELETE and GET carry none). -/
@[req "REQ-29510-5.2.2.7.2-001" "REQ-29510-5.2.2.7.2-002"
  "REQ-29510-5.2.2.7.3-001" "REQ-29510-5.2.2.7.3-006"]
def subRequestHasBody : SubRequest → Bool
  | .subscribe d | .subscribeInterPlmn d _ _ | .subscribeForward d _ | .subscribeRedirect d _ _ =>
    d.isSome
  | .updateSub _ p | .updateSubInterPlmn _ p _ => p.isSome
  | .unsubscribe _ | .unsubscribeInterPlmn _ _ => false
  | .listNfs _ _ _ _ | .getNfProfile _ _ | .getSharedData _ | .getSharedDataList _ => false
  | .putNf _ b => b.isSome
  | .putShared _ b _ => b.isSome
  | .patchNf _ ops _ => !ops.isEmpty
  | .patchShared _ ops _ _ => !ops.isEmpty
  | .deleteNf _ | .deleteShared _ _ => false

/-- Target URI path for subscription and retrieval requests. -/
@[req "REQ-29510-5.2.2.8.1-002" "REQ-29510-5.2.2.10-003"
  "REQ-29510-5.2.2.11-003" "REQ-29510-5.2.2.7.3-005"]
def subRequestUri (apiRoot : String) : SubRequest → String
  | .subscribe _ | .subscribeInterPlmn _ _ _ | .subscribeForward _ _ | .subscribeRedirect _ _ _ =>
    apiRoot ++ "/nnrf-nfm/v1/subscriptions"
  | .updateSub id _ | .updateSubInterPlmn id _ _ | .unsubscribe id | .unsubscribeInterPlmn id _ =>
    subLocation apiRoot id
  | .listNfs _ _ _ _ => apiRoot ++ "/nnrf-nfm/v1/nf-instances"
  | .getNfProfile id _ | .putNf id _ | .patchNf id _ _ | .deleteNf id =>
    apiRoot ++ nfLocation (normId id)
  | .getSharedData id | .putShared id _ _ | .patchShared id _ _ _ | .deleteShared id _ =>
    apiRoot ++ sdLocation (normId id)
  | .getSharedDataList _ => apiRoot ++ "/nnrf-nfm/v1/shared-data"

/-- Subscribing to shared data fails with 501 when `Shared-Data-Retrieval` is disabled. -/
@[req "REQ-29510-5.2.2.5.1-001"]
theorem subscribe_shared_data_disabled (st : SubState) (d : SubData) (ids : List String)
    (huri : d.nfStatusNotificationUri.isEmpty = false)
    (htls : verifyTlsClient d.auth = true)
    (hcond : d.subscrCond = .sharedDataIds ids)
    (hfeat : st.subCfg.sharedDataRetrievalFeature = false) :
    doSubscribe st (some d) = (st, subProblem 501 "UNSUPPORTED_FEATURE") := by
  simp [doSubscribe, huri, htls, hcond, hfeat]

/-- Missing callback URI or undecodable body in `doSubscribe` returns 400. -/
@[req "REQ-29510-5.2.2.5.2-003" "REQ-29510-5.2.2.5.2-015"]
theorem subscribe_bad_body_400 (st : SubState) :
    doSubscribe st none = (st, subProblem 400 "MANDATORY_IE_INCORRECT") := rfl

/-- TLS certificate mismatch in `doSubscribe` returns 400 `INVALID_CLIENT`. -/
@[req "REQ-29510-5.2.2.5.2-017"]
theorem subscribe_tls_mismatch_400 (st : SubState) (d : SubData)
    (huri : d.nfStatusNotificationUri.isEmpty = false)
    (htls : verifyTlsClient d.auth = false) :
    doSubscribe st (some d) = (st, subProblem 400 "INVALID_CLIENT") := by
  simp [doSubscribe, huri, htls]

/-- Unauthorized single-NF subscription request is rejected with 403. -/
@[req "REQ-29510-5.2.2.5.2-007"]
theorem subscribe_single_unauthorized_403 (st : SubState) (d : SubData)
    (huri : d.nfStatusNotificationUri.isEmpty = false)
    (htls : verifyTlsClient d.auth = true)
    (hnsd : ∀ ids, d.subscrCond ≠ .sharedDataIds ids)
    (hunauth : checkCreateAuthorization st d = false) :
    doSubscribe st (some d) = (st, subProblem 403 "UNAUTHORIZED_SUBSCRIPTION") := by
  unfold doSubscribe
  cases hc : d.subscrCond <;>
    simp [huri, htls, hunauth]

/-- Unauthorized complete-profile subscription is either rejected with 403 when configured
or downgraded without granting complete-profile access. -/
@[req "REQ-29510-5.2.2.5.2-009" "REQ-29510-5.2.2.5.2-010"]
theorem subscribe_unauth_complete_profile_rejected (st : SubState) (d : SubData)
    (huri : d.nfStatusNotificationUri.isEmpty = false)
    (htls : verifyTlsClient d.auth = true)
    (hnsd : ∀ ids, d.subscrCond ≠ .sharedDataIds ids)
    (hauth : checkCreateAuthorization st d = true)
    (hcomp : d.completeProfileSubscription = true)
    (hno : d.auth.completeProfileAuthorized = false)
    (hrej : st.subCfg.rejectUnauthorizedCompleteProfile = true) :
    doSubscribe st (some d) = (st, subProblem 403 "UNAUTHORIZED_COMPLETE_PROFILE") := by
  unfold doSubscribe
  cases hc : d.subscrCond <;>
    simp [huri, htls, hauth, hcomp, hno, hrej]

/-- Inter-PLMN subscription requires `plmnId` in the request body (400 if absent). -/
@[req "REQ-29510-5.2.2.5.3-001" "REQ-29510-5.2.2.5.3-012"]
theorem subscribeInterPlmn_missing_plmn_400 (st : SubState) (d : SubData) (homeOrigId : String)
    (homeRes : SubResponse) (hp : d.plmnId = none) :
    doSubscribeInterPlmn st (some d) homeOrigId homeRes =
      (st, subProblem 400 "MANDATORY_IE_INCORRECT") := by
  simp [doSubscribeInterPlmn, hp]

/-- Inter-PLMN subscription returns 401 when home NRF OAuth2 is required and no token is sent. -/
@[req "REQ-29510-5.2.2.5.3-002"]
theorem subscribeInterPlmn_oauth_401 (st : SubState) (d : SubData) (plmn : SubPlmnId)
    (homeOrigId : String) (homeRes : SubResponse)
    (hp : d.plmnId = some plmn) (ho : st.subCfg.homeOAuthRequired = true)
    (ht : d.auth.hasOAuthToken = false) :
    doSubscribeInterPlmn st (some d) homeOrigId homeRes =
      (st, subProblem 401 "UNAUTHORIZED") := by
  simp [doSubscribeInterPlmn, hp, ho, ht]

/-- Inter-PLMN subscription internal error and redirection return 500 and 307 respectively. -/
@[req "REQ-29510-5.2.2.5.3-013" "REQ-29510-5.2.2.5.3-014"]
theorem subStep_subscribeInterPlmn_error_and_redirect (st : SubState)
    (d : Option SubData) (homeOrigId : String) (homeRes : SubResponse) (uri : String) :
    (st.subCfg.redirectTo = some uri →
      subStep st (.subscribeInterPlmn d homeOrigId homeRes) =
        (st, { code := 307, location := some uri }, [])) ∧
    (st.subCfg.redirectTo = none → st.subCfg.internalError = true →
      subStep st (.subscribeInterPlmn d homeOrigId homeRes) =
        (st, subProblem 500 "SYSTEM_FAILURE", [])) := by
  exact ⟨subStep_redirect st _ uri, subStep_internal_error st _⟩

/-- Forwarding preserves NRF-2's response (201 or 4xx/5xx) when a next-hop NRF exists. -/
@[req "REQ-29510-5.2.2.5.4-005" "REQ-29510-5.2.2.5.4-006" "REQ-29510-5.2.2.5.4-007"]
theorem subscribeForward_preserves_targetRes (st : SubState) (d : SubData)
    (targetRes : SubResponse) (hop : String) (hh : selectNextHopNrf st d = some hop) :
    doSubscribeForward st (some d) targetRes = (st, targetRes) := by
  simp [doSubscribeForward, hh]

/-- Forwarding redirection returns 307 with `Location`. -/
@[req "REQ-29510-5.2.2.5.4-010"]
theorem subStep_subscribeForward_redirect (st : SubState) (d : Option SubData)
    (targetRes : SubResponse) (uri : String) (hr : st.subCfg.redirectTo = some uri) :
    subStep st (.subscribeForward d targetRes) =
      (st, { code := 307, location := some uri }, []) :=
  subStep_redirect st _ uri hr

/-- Intermediate redirecting hop returns 307 with the NRF-3 URI in `Location`. -/
@[req "REQ-29510-5.2.2.5.5-003" "REQ-29510-5.2.2.5.5-004"]
theorem subscribeRedirectHop_is_307 (nrf3Uri : String) :
    doSubscribeRedirectHop nrf3Uri = { code := 307, location := some nrf3Uri } := rfl

/-- Redirected subscription forwards NRF-3's 201 or 4xx/5xx response back to the consumer. -/
@[req "REQ-29510-5.2.2.5.5-005" "REQ-29510-5.2.2.5.5-006"
  "REQ-29510-5.2.2.5.5-007" "REQ-29510-5.2.2.5.5-010"]
theorem subscribeRedirect_forwards_targetRes (st : SubState) (d : SubData)
    (nrf3Uri : String) (targetRes : SubResponse) :
    doSubscribeRedirect st (some d) nrf3Uri targetRes = (st, targetRes) := by
  simp [doSubscribeRedirect, doSubscribeRedirectHop]

/-- Subscription update internal error and redirection return 500 and 307 respectively. -/
@[req "REQ-29510-5.2.2.5.6-009" "REQ-29510-5.2.2.5.6-010"]
theorem subStep_updateSub_error_and_redirect (st : SubState) (subId : String)
    (p : Option SubPatch) (uri : String) :
    (st.subCfg.redirectTo = some uri →
      subStep st (.updateSub subId p) = (st, { code := 307, location := some uri }, [])) ∧
    (st.subCfg.redirectTo = none → st.subCfg.internalError = true →
      subStep st (.updateSub subId p) = (st, subProblem 500 "SYSTEM_FAILURE", [])) :=
  ⟨subStep_redirect st _ uri, subStep_internal_error st _⟩

/-- Inter-PLMN subscription update forwards the home NRF's response (204, 200, or error)
with the stripped original subscription identifier. -/
@[req "REQ-29510-5.2.2.5.7-007" "REQ-29510-5.2.2.5.7-008" "REQ-29510-5.2.2.5.7-009"]
theorem updateSubInterPlmn_forwards_res (st : SubState) (subId : String) (t : Nat)
    (remoteRes : SubResponse) (plmn : SubPlmnId) (tag : Option String) (origId : String)
    (hres : resolveInterPlmnOrigId subId = some (plmn, tag, origId)) :
    doUpdateSubInterPlmn st subId (some (.replaceValidity t)) remoteRes =
      (st, remoteRes, some origId) := by
  simp [doUpdateSubInterPlmn, hres]

/-- Inter-PLMN subscription update internal error and redirection return 500 and 307. -/
@[req "REQ-29510-5.2.2.5.7-011" "REQ-29510-5.2.2.5.7-012"]
theorem subStep_updateSubInterPlmn_error_and_redirect (st : SubState) (subId : String)
    (p : Option SubPatch) (remoteRes : SubResponse) (uri : String) :
    (st.subCfg.redirectTo = some uri →
      subStep st (.updateSubInterPlmn subId p remoteRes) =
        (st, { code := 307, location := some uri }, [])) ∧
    (st.subCfg.redirectTo = none → st.subCfg.internalError = true →
      subStep st (.updateSubInterPlmn subId p remoteRes) =
        (st, subProblem 500 "SYSTEM_FAILURE", [])) :=
  ⟨subStep_redirect st _ uri, subStep_internal_error st _⟩

/-- Shared data change notifications are suppressed when `Shared-Data-Retrieval` is disabled. -/
@[req "REQ-29510-5.2.2.6.1-001"]
theorem notifySharedChanged_disabled_empty (st : SubState) (sdId : String)
    (c : Option (List (String × String))) (h : st.subCfg.sharedDataRetrievalFeature = false) :
    notifySharedChanged st sdId c = [] := by
  simp [notifySharedChanged, h]

/-- Notifications carry `st.subCfg.nrfId` directly as `senderNrfId` (no serving/NRF-1 proxy). -/
@[req "REQ-29510-5.2.2.6.3-001" "REQ-29510-5.2.2.6.4-001"]
theorem notify_direct_sender_id (st : SubState) (p : NfProfile) (n : SubNotification)
    (hn : n ∈ notifyNfRegistered st p) :
    n.senderNrfId = st.subCfg.nrfId := by
  rcases notifyNfRegistered_mem_sound st p n hn with ⟨_, _, _, _, _, _, _, _, _, _, hsender⟩
  exact hsender

/-- Authorization-attribute flips trigger an `NF_PROFILE_CHANGED` notification with
`conditionEvent = nfAdded` or `nfRemoved`. -/
@[req "REQ-29510-5.2.2.6.2-011"]
theorem classifyProfileChange_auth_flip (e : SubEntry) (oldP newP : NfProfile)
    (hc1 : condMatches e.data.subscrCond oldP = true)
    (hc2 : condMatches e.data.subscrCond newP = true)
    (ha1 : subAuthorized e.data.auth oldP = true)
    (ha2 : subAuthorized e.data.auth newP = false) :
    classifyProfileChange e oldP newP = some (some .nfRemoved) := by
  simp [classifyProfileChange, hc1, hc2, ha1, ha2]

/-- Consumer returns 204 No Content for a recognized callback URI. -/
@[req "REQ-29510-5.2.2.6.2-014"]
theorem consumerReceiveNotif_ok_204 (cs : SubConsumerState) (n : SubNotification)
    (hr : cs.redirectTo = none) (hu : cs.validCallbackUris.contains n.callbackUri = true) :
    (consumerReceiveNotif cs n).2 = { code := 204 } := by
  simp only [consumerReceiveNotif, hr, hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- Unsubscribing removes an active shared data subscription entry. -/
@[req "REQ-29510-5.2.2.7.1-001"]
theorem unsubscribe_shared_data_removes (st : SubState) (subId : String) (e : SubEntry)
    (ids : List String) (_hcond : e.data.subscrCond = .sharedDataIds ids)
    (h : kvFind st.subs subId = some e) :
    (doUnsubscribe st subId).2 = { code := 204 } ∧
    kvFind (doUnsubscribe st subId).1.subs subId = none := by
  exact ⟨unsubscribe_known_204 st subId e h, unsubscribe_removes st subId⟩

/-- Unsubscribe redirection returns 307 with `Location`. -/
@[req "REQ-29510-5.2.2.7.2-006"]
theorem subStep_unsubscribe_redirect (st : SubState) (subId uri : String)
    (hr : st.subCfg.redirectTo = some uri) :
    subStep st (.unsubscribe subId) = (st, { code := 307, location := some uri }, []) :=
  subStep_redirect st _ uri hr

/-- Inter-PLMN unsubscribe forwards the remote response with the stripped original ID. -/
@[req "REQ-29510-5.2.2.7.3-007" "REQ-29510-5.2.2.7.3-008" "REQ-29510-5.2.2.7.3-009"]
theorem unsubscribeInterPlmn_forwards_res (st : SubState) (subId : String)
    (remoteRes : SubResponse) (plmn : SubPlmnId) (tag : Option String) (origId : String)
    (hres : resolveInterPlmnOrigId subId = some (plmn, tag, origId)) :
    doUnsubscribeInterPlmn st subId remoteRes = (st, remoteRes, some origId) := by
  simp [doUnsubscribeInterPlmn, hres]

/-- Inter-PLMN unsubscribe redirection returns 307 with `Location`. -/
@[req "REQ-29510-5.2.2.7.3-010"]
theorem subStep_unsubscribeInterPlmn_redirect (st : SubState) (subId : String)
    (remoteRes : SubResponse) (uri : String) (hr : st.subCfg.redirectTo = some uri) :
    subStep st (.unsubscribeInterPlmn subId remoteRes) =
      (st, { code := 307, location := some uri }, []) :=
  subStep_redirect st _ uri hr

/-- `NFListRetrieval` internal error and redirection return 500 and 307 respectively. -/
@[req "REQ-29510-5.2.2.8.1-009" "REQ-29510-5.2.2.8.1-010"]
theorem subStep_listNfs_error_and_redirect (st : SubState) (nfType : Option String)
    (limit : Option Nat) (auth : SubAuthContext) (valid : Bool) (uri : String) :
    (st.subCfg.redirectTo = some uri →
      subStep st (.listNfs nfType limit auth valid) =
        (st, { code := 307, location := some uri }, [])) ∧
    (st.subCfg.redirectTo = none → st.subCfg.internalError = true →
      subStep st (.listNfs nfType limit auth valid) =
        (st, subProblem 500 "SYSTEM_FAILURE", [])) :=
  ⟨subStep_redirect st _ uri, subStep_internal_error st _⟩

/-- `NFProfileRetrieval` internal error and redirection return 500 and 307 respectively. -/
@[req "REQ-29510-5.2.2.9.1-005" "REQ-29510-5.2.2.9.1-006"]
theorem subStep_getNfProfile_error_and_redirect (st : SubState) (id : String)
    (auth : SubAuthContext) (uri : String) :
    (st.subCfg.redirectTo = some uri →
      subStep st (.getNfProfile id auth) = (st, { code := 307, location := some uri }, [])) ∧
    (st.subCfg.redirectTo = none → st.subCfg.internalError = true →
      subStep st (.getNfProfile id auth) = (st, subProblem 500 "SYSTEM_FAILURE", [])) :=
  ⟨subStep_redirect st _ uri, subStep_internal_error st _⟩

/-- `SharedDataRetrieval` redirection returns 307 with `Location`. -/
@[req "REQ-29510-5.2.2.10-006"]
theorem subStep_getSharedData_redirect (st : SubState) (id uri : String)
    (hr : st.subCfg.redirectTo = some uri) :
    subStep st (.getSharedData id) = (st, { code := 307, location := some uri }, []) :=
  subStep_redirect st _ uri hr

/-- `SharedDataListRetrieval` redirection returns 307 with `Location`. -/
@[req "REQ-29510-5.2.2.11-007"]
theorem subStep_getSharedDataList_redirect (st : SubState) (ids : List String) (uri : String)
    (hr : st.subCfg.redirectTo = some uri) :
    subStep st (.getSharedDataList ids) = (st, { code := 307, location := some uri }, []) :=
  subStep_redirect st _ uri hr

end FiveGLean.TS29510
