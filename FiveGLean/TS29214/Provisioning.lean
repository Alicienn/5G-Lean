/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29214.Media

/-!
# TS 29.214 clauses 4.3, 4.4.1 and 4.4.2: provisioning and modification of session information

The AF sends the service information in an AA-Request; the PCRF binds it to an IP-CAN
session, authorizes it and answers with an AA-Answer. The request is a structure, the PCRF's
decision a function of the request and of what the PCRF knows.
-/

namespace FiveGLean.TS29214

open FiveGLean.Spec

/-- `Sponsored-Connectivity-Data` (clause 5.3.27). -/
structure SponsoredData where
  sponsorId : Option String := none
  applicationServiceProvider : Option String := none
  action : Option SponsoringAction := none
  grantedOctets : Option Nat := none
  grantedSeconds : Option Nat := none
  usedOctets : Option Nat := none
  usedSeconds : Option Nat := none
  deriving DecidableEq, Repr

/-- The content of an AA-Request which the PCRF acts on. -/
structure AaRequest where
  requestType : Option RxRequestType := none
  framedIp : Option Nat := none
  ipv6Prefix : Option (List UInt8) := none
  calledStationId : Option String := none
  ipDomainId : Option String := none
  components : List MediaComponent := []
  afAppId : Option String := none
  chargingId : Option String := none
  specificActions : List SpecificAction := []
  serviceUrn : Option String := none
  epcIdentitiesRequested : Bool := false
  mpsIdentifier : Option String := none
  mcpttIdentifier : Option String := none
  mcVideoIdentifier : Option String := none
  gcsIdentifier : Option String := none
  subscriptionId : Option String := none
  reservationPriority : Option Nat := none
  serviceInfoStatus : Option ServiceInfoStatus := none
  sipForking : Option SipForking := none
  sponsored : Option SponsoredData := none
  referenceId : Option String := none
  imsContentIdentifier : Option String := none
  imsContentType : Option ImsContentType := none
  callingParty : Option String := none
  calleeInformation : Option String := none
  requiredAccessInfo : List RequiredAccessInfo := []
  authSessionState : Option Bool := none
  mpsAction : Option MpsAction := none
  preemptionControl : Option PreemptionChoice := none
  deriving DecidableEq, Repr

/-! ## What the AF sends -/

/-- The AF opens an Rx session when a new AF session has media which need PCC supervision,
unless a session exists already. -/
@[req "REQ-29214-4.3.1-001" "REQ-29214-4.4.1-001"]
def afMustOpenSession (mediaAvailable needsPcc sessionExists : Bool) : Bool :=
  mediaAvailable && needsPcc && !sessionExists

theorem no_second_session (m p : Bool) : afMustOpenSession m p true = false := by
  cases m <;> cases p <;> rfl

/-- The request carries the full IP address of the UE. -/
def AaRequest.hasUeAddress (r : AaRequest) : Bool := r.framedIp.isSome || r.ipv6Prefix.isSome

/-- Media types of circuit switched bearers are left out: the service information lists only
the media which pass the filter. -/
@[req "REQ-29214-4.4.1-003"]
def packetSwitchedOnly (circuitSwitched : MediaComponent → Bool) (cs : List MediaComponent) :
    List MediaComponent :=
  cs.filter (fun c => !circuitSwitched c)

theorem packetSwitched_excluded (cs : MediaComponent → Bool) (l : List MediaComponent)
    (c : MediaComponent) (h : c ∈ packetSwitchedOnly cs l) : cs c = false := by
  simp only [packetSwitchedOnly, List.mem_filter, Bool.not_eq_true'] at h
  exact h.2

/-- A minimal initial request: UE address, media components and their gate status. -/
@[req "REQ-29214-4.4.1-002" "REQ-29214-4.4.1-004"]
def AaRequest.wellFormedInitial (r : AaRequest) : Bool :=
  r.hasUeAddress && r.components.all (fun c => c.flowStatus.isSome ||
    c.subs.all (·.flowStatus.isSome))

theorem wellFormed_has_address (r : AaRequest) (h : r.wellFormedInitial = true) :
    r.framedIp.isSome = true ∨ r.ipv6Prefix.isSome = true := by
  simp only [AaRequest.wellFormedInitial, AaRequest.hasUeAddress, Bool.and_eq_true,
    Bool.or_eq_true] at h
  exact h.1

/-- The identification attributes which the AF may add for the service: application
identifier at media component and at session level, charging identifier, specific actions. -/
@[req "REQ-29214-4.4.1-005" "REQ-29214-4.4.1-006" "REQ-29214-4.4.1-007"
  "REQ-29214-4.4.1-008"]
def withIdentification (r : AaRequest) (appId chargingId : Option String)
    (actions : List SpecificAction) : AaRequest :=
  { r with afAppId := appId, chargingId := chargingId, specificActions := actions }

theorem withIdentification_keeps (r : AaRequest) (a c : Option String) (s : List SpecificAction) :
    (withIdentification r a c s).components = r.components := rfl

/-- The service URN marks emergency or RLOS traffic; the AF may ask for user identities. -/
@[req "REQ-29214-4.4.1-009"]
def withEmergency (r : AaRequest) (urn : String) (identities : Bool) : AaRequest :=
  { r with serviceUrn := some urn, epcIdentitiesRequested := identities }

/-- Whether a service URN (without `urn:service:`) is an emergency one. -/
def emergencyUrn (urn : String) : Bool := urn == "sos" || urn.startsWith "sos."

def AaRequest.isEmergency (r : AaRequest) : Bool := (r.serviceUrn.map emergencyUrn).getD false

/-- Priority identifiers which mark an MPS, MCPTT, MCVideo or group communication session. -/
@[req "REQ-29214-4.4.1-012" "REQ-29214-4.4.1-014" "REQ-29214-4.4.1-016"
  "REQ-29214-4.4.1-025"]
def AaRequest.isPrioritized (r : AaRequest) : Bool :=
  r.mpsIdentifier.isSome || r.mcpttIdentifier.isSome || r.mcVideoIdentifier.isSome ||
    r.gcsIdentifier.isSome

/-- Actions which the PCRF may take on the IP-CAN for a prioritized session. -/
@[req "REQ-29214-4.4.1-013" "REQ-29214-4.4.1-015" "REQ-29214-4.4.1-017"
  "REQ-29214-4.4.1-026"]
def priorityActions (operatorAllows : Bool) (r : AaRequest) : List String :=
  if operatorAllows && r.isPrioritized then ["prioritize the IP-CAN session"] else []

theorem priorityActions_only_prioritized (op : Bool) (r : AaRequest) (h : r.isPrioritized = false) :
    priorityActions op r = [] := by
  simp [priorityActions, h]

/-- Emergency sessions may get special policies: priority or free of charge. -/
@[req "REQ-29214-4.4.1-010"]
def emergencyPolicies (operatorSpecial : Bool) (r : AaRequest) : Bool × Bool :=
  if operatorSpecial && r.isEmergency then (true, true) else (false, false)

/-- Delay and loss demands, with `QoSHint` or for FLUS media. -/
@[req "REQ-29214-4.4.1-018" "REQ-29214-4.4.1-019" "REQ-29214-4.4.1-020"]
def withQosHint (c : MediaComponent) (latency loss : Option Nat) (flus : Option String) :
    MediaComponent :=
  { c with maxLatencyMs := latency, maxLossTenthPercent := loss, flusIdentifier := flus }

theorem withQosHint_usable (f : FeatureSet) (c : MediaComponent) (l o : Option Nat)
    (s : Option String) (hq : "QoSHint" ∈ f) (hf : "FLUS" ∈ f) :
    hintsUsable f (withQosHint c l o s) = true := by
  simp [hintsUsable, withQosHint, hq, hf]

/-- The priority of the AF session (command level) and of one media flow (component
level). -/
@[req "REQ-29214-4.4.1-060"]
def withReservationPriority (r : AaRequest) (session : Nat) (component : Nat)
    (flow : Nat) : AaRequest :=
  { r with
    reservationPriority := some session
    components := r.components.map (fun c =>
      if c.number = component then { c with reservationPriority := some flow } else c) }

theorem withReservationPriority_session (r : AaRequest) (s c f : Nat) :
    (withReservationPriority r s c f).reservationPriority = some s := rfl

/-! ### Final and preliminary service information -/

/-- Negotiated (SDP answer) information is final; the AF marks earlier information, such as
that of an SDP offer, as preliminary. -/
@[req "REQ-29214-4.4.1-027" "REQ-29214-4.4.1-029" "REQ-29214-4.4.1-030"]
def afServiceInfoStatus (negotiated : Bool) : ServiceInfoStatus :=
  if negotiated then .finalInformation else .preliminaryInformation

/-- What the PCRF does with the service information. -/
inductive ProvisioningAction where
  | authorizeAndProvision
  | earlyAuthorizationCheck
  | waitForPcefRequest
  | configureAccessReport
  deriving DecidableEq, Repr

/-- Final information is authorized and provisioned. Preliminary information is only checked,
nothing is pushed to a GPRS PCEF, which may still ask for the rules; a request for access
network information is configured at once. -/
@[req "REQ-29214-4.4.1-028" "REQ-29214-4.4.1-031" "REQ-29214-4.4.1-032"
  "REQ-29214-4.4.1-034"]
def pcrfActions (status : ServiceInfoStatus) (gprs netlocRequested : Bool) :
    List ProvisioningAction :=
  match status with
  | .finalInformation => [.authorizeAndProvision]
  | .preliminaryInformation =>
    .earlyAuthorizationCheck :: (if gprs then [.waitForPcefRequest] else []) ++
      (if netlocRequested then [.configureAccessReport] else [])

theorem preliminary_never_provisioned (g n : Bool) :
    ProvisioningAction.authorizeAndProvision ∉ pcrfActions .preliminaryInformation g n := by
  cases g <;> cases n <;> decide

/-- With GPRS a PCC rule request from the PCEF or BBERF may still be authorized. -/
@[req "REQ-29214-4.4.1-033" "REQ-29214-4.4.2-009"]
def authorizeRuleRequest (requested earlyCheckPassed : Bool) : Bool := requested && earlyCheckPassed

/-! ### Sponsored data connectivity -/

/-- The AF identifies provider and sponsor, and states whether sponsoring is enabled when
`SponsorChange` is supported; it may add a usage threshold and subscribe to `USAGE_REPORT`. -/
@[req "REQ-29214-4.4.1-035" "REQ-29214-4.4.1-036" "REQ-29214-4.4.1-037"
  "REQ-29214-5.3.27-001"]
def sponsoredRequest (r : AaRequest) (provider sponsor : String) (sponsorChange enable : Bool)
    (thresholdOctets : Option Nat) : AaRequest :=
  { r with
    sponsored := some
      { sponsorId := some sponsor
        applicationServiceProvider := some provider
        action := if sponsorChange then
          some (if enable then .enable else .disable) else none
        grantedOctets := thresholdOctets }
    specificActions := if thresholdOctets.isSome then
      .usageReport :: r.specificActions else r.specificActions }

theorem sponsoredRequest_threshold_subscribes (r : AaRequest) (p s : String) (c e : Bool)
    (t : Nat) :
    SpecificAction.usageReport ∈ (sponsoredRequest r p s c e (some t)).specificActions := by
  simp [sponsoredRequest]

/-- A disabling request names no sponsor; any other sponsored data names sponsor and
provider. -/
@[req "REQ-29214-5.3.27-002" "REQ-29214-5.3.27-006"]
def SponsoredData.wellFormed (d : SponsoredData) : Bool :=
  d.action == some .disable || (d.sponsorId.isSome && d.applicationServiceProvider.isSome)

theorem sponsoredRequest_wellFormed (r : AaRequest) (p s : String) (c e : Bool) (t : Option Nat)
    (d : SponsoredData) (h : (sponsoredRequest r p s c e t).sponsored = some d) :
    d.wellFormed = true := by
  simp only [sponsoredRequest, Option.some.injEq] at h
  subst h
  simp [SponsoredData.wellFormed]

/-- The thresholds which the AF gives (`Granted-Service-Unit`) when usage is monitored. -/
@[req "REQ-29214-5.3.27-003"]
def monitoredThreshold (d : SponsoredData) : Bool :=
  d.grantedOctets.isSome || d.grantedSeconds.isSome

/-- The measured usage which the PCRF returns, in the unit the AF asked for. -/
@[req "REQ-29214-5.3.27-004" "REQ-29214-5.3.27-005"]
def usageReport (requested : SponsoredData) (octets seconds : Nat) : SponsoredData :=
  { usedOctets := requested.grantedOctets.map (fun _ => octets)
    usedSeconds := requested.grantedSeconds.map (fun _ => seconds) }

theorem usageReport_unrequested (d : SponsoredData) (o s : Nat) (h : d.grantedOctets = none) :
    (usageReport d o s).usedOctets = none := by
  simp [usageReport, h]

/-! ## What the PCRF knows when it decides -/

/-- The environment of one authorization decision. -/
structure PcrfContext where
  pcefFailed : Bool := false
  pcefFailureDetection : Bool := false
  temporaryNetworkFailure : Bool := false
  /-- The IP-CAN session found by session binding, if any. -/
  boundSession : Option Nat := none
  /-- The APN of the bound session is an emergency APN. -/
  emergencyApn : Bool := false
  rlosApn : Bool := false
  /-- An AF charging identifier already in use. -/
  chargingIdsInUse : List String := []
  /-- The UE roams with visited access and the AF is in the home network, or home routed, and
  policies forbid sponsored data there; or the AF is in the visited network. -/
  sponsoredRoamingForbidden : Bool := false
  pcefSupportsSponsoring : Bool := true
  sponsoredLevelRequired : Bool := false
  sponsorProfiles : List (String × String) := []
  validateSponsorProfile : Bool := false
  /-- Verdict of the operator policy and subscription on the media. -/
  policyAccepts : Bool := true
  /-- The user plane of the cell is congested. -/
  congested : Bool := false
  /-- Whether the AF supports `DeferredService` and the PCRF offers a retry interval. -/
  retryInterval : Option Nat := none
  maxAcceptableUl : Option Nat := none
  maxAcceptableDl : Option Nat := none
  deriving DecidableEq, Repr

/-- The sponsor profile lists the providers each sponsor may pay for. -/
@[req "REQ-29214-4.4.1-043"]
def profileAllows (profiles : List (String × String)) (d : SponsoredData) : Bool :=
  match d.sponsorId, d.applicationServiceProvider with
  | some s, some p => profiles.contains (s, p)
  | _, _ => false

/-- Errors of the sponsored data checks: the roaming case is checked first. -/
@[req "REQ-29214-4.4.1-038" "REQ-29214-4.4.1-039" "REQ-29214-4.4.1-040"
  "REQ-29214-4.4.1-041"]
def sponsorCheck (ctx : PcrfContext) (d : SponsoredData) : Option RxError :=
  if ctx.sponsoredRoamingForbidden then some .unauthorizedSponsoredData
  else if !ctx.pcefSupportsSponsoring && ctx.sponsoredLevelRequired then
    some .serviceNotAuthorized
  else if ctx.validateSponsorProfile && !profileAllows ctx.sponsorProfiles d then
    some .unauthorizedSponsoredData
  else none

theorem sponsorCheck_roaming (ctx : PcrfContext) (d : SponsoredData)
    (h : ctx.sponsoredRoamingForbidden = true) :
    sponsorCheck ctx d = some .unauthorizedSponsoredData := by
  simp [sponsorCheck, h]

theorem sponsorCheck_unsupported (ctx : PcrfContext) (d : SponsoredData)
    (h1 : ctx.sponsoredRoamingForbidden = false) (h2 : ctx.pcefSupportsSponsoring = false)
    (h3 : ctx.sponsoredLevelRequired = true) :
    sponsorCheck ctx d = some .serviceNotAuthorized := by
  simp [sponsorCheck, h1, h2, h3]

/-- When validation is required, the data passes only if the profile of the sponsor lists the
provider. -/
@[req "REQ-29214-4.4.1-042"]
theorem sponsorCheck_validated (ctx : PcrfContext) (d : SponsoredData)
    (hv : ctx.validateSponsorProfile = true) (h : sponsorCheck ctx d = none) :
    profileAllows ctx.sponsorProfiles d = true := by
  unfold sponsorCheck at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · simp_all

/-- Emergency APN binding of a non-emergency session, or RLOS APN binding of a non-RLOS
session. -/
@[req "REQ-29214-A.1-028"]
def apnCheck (ctx : PcrfContext) (r : AaRequest) : Option RxError :=
  if ctx.emergencyApn && !r.isEmergency then some .unauthorizedNonEmergencySession
  else if ctx.rlosApn && r.serviceUrn != some "g.3gpp.rlos" then
    some .unauthorizedNonRlosSession
  else none

theorem apnCheck_non_emergency (ctx : PcrfContext) (r : AaRequest) (h : ctx.emergencyApn = true)
    (hr : r.serviceUrn = none) : apnCheck ctx r = some .unauthorizedNonEmergencySession := by
  simp [apnCheck, h, AaRequest.isEmergency, hr]

/-- The authorization decision of the initial or updated service information. -/
@[req "REQ-29214-4.4.1-049" "REQ-29214-4.4.1-050" "REQ-29214-4.4.1-053"
  "REQ-29214-4.4.1-054"]
def authorize (ctx : PcrfContext) (r : AaRequest) : Result :=
  if ctx.pcefFailureDetection && ctx.pcefFailed then .error .pcefFailure
  else if ctx.temporaryNetworkFailure then .error .temporaryNetworkFailure
  else if ctx.boundSession.isNone then .error .ipCanSessionNotAvailable
  else if (r.chargingId.map ctx.chargingIdsInUse.contains).getD false then
    .error .duplicatedAfSession
  else
    match apnCheck ctx r, (r.sponsored.bind (sponsorCheck ctx)) with
    | some e, _ => .error e
    | _, some e => .error e
    | none, none =>
      match checkFilters (r.components.flatMap flowKeys) with
      | .success =>
        if !singleDescription r.components then .error .invalidServiceInformation
        else if ctx.congested then .error .temporarilyNotAuthorized
        else if !ctx.policyAccepts then .error .serviceNotAuthorized
        else .success
      | e => e

/-- A success means that every check passed. -/
theorem authorize_success (ctx : PcrfContext) (r : AaRequest) (h : authorize ctx r = .success) :
    ctx.boundSession.isSome = true ∧ ctx.policyAccepts = true ∧ ctx.congested = false ∧
      ctx.temporaryNetworkFailure = false ∧ singleDescription r.components = true := by
  unfold authorize at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · cases h
  split at h
  · split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp_all [Option.isSome_iff_ne_none]
  · simp_all

/-- The PCEF failure is only reported when the PCRF supports the detection feature. -/
@[req "REQ-29214-4.4.1-048" "REQ-29214-4.4.2-053"]
theorem pcefFailure_needs_feature (ctx : PcrfContext) (r : AaRequest)
    (h : ctx.pcefFailed = true) (hf : ctx.pcefFailureDetection = true) :
    authorize ctx r = .error .pcefFailure := by
  simp [authorize, h, hf]

/-- A temporary failure of the access network rejects establishment and modification. -/
@[req "REQ-29214-4.4.6.8-001"]
theorem networkFailure_rejects (ctx : PcrfContext) (r : AaRequest)
    (h : ctx.temporaryNetworkFailure = true) (hp : ctx.pcefFailed = false) :
    authorize ctx r = .error .temporaryNetworkFailure := by
  simp [authorize, h, hp]

/-- The policy may take the priority of the request into account: among equal verdicts, a
higher reservation priority may still be admitted. -/
@[req "REQ-29214-4.4.1-051"]
def admitByPriority (threshold : Nat) (r : AaRequest) (policyAccepts : Bool) : Bool :=
  policyAccepts || threshold ≤ r.reservationPriority.getD 0

/-- For remote UEs reached through a ProSe relay, the service and roaming agreement and the
policies of the dedicated APN decide. -/
@[req "REQ-29214-4.4.1-052"]
def proseRelayAccepts (agreementAllows apnPolicyAllows : Bool) : Bool :=
  agreementAllows && apnPolicyAllows

/-- The retry interval and the acceptable bandwidth which accompany a rejection. -/
@[req "REQ-29214-4.4.1-055" "REQ-29214-4.4.1-057" "REQ-29214-4.4.2-050"
  "REQ-29214-4.4.2-052"]
def rejectionInfo (ctx : PcrfContext) (res : Result) : Option Nat × List MediaComponent :=
  match res with
  | .error .temporarilyNotAuthorized => (ctx.retryInterval, [])
  | .error .serviceNotAuthorized =>
    (none, if ctx.maxAcceptableUl.isSome || ctx.maxAcceptableDl.isSome then
      [acceptableEntry 1 ctx.maxAcceptableUl ctx.maxAcceptableDl] else [])
  | _ => (none, [])

theorem rejectionInfo_success (ctx : PcrfContext) : rejectionInfo ctx .success = (none, []) := rfl

/-! ## Session binding -/

/-- The information which identifies the IP-CAN session of a request. -/
structure BindingKey where
  address : Option Nat := none
  ipv6 : Option (List UInt8) := none
  apn : Option String := none
  domain : Option String := none
  deriving DecidableEq, Repr

/-- The PCRF binds the initial request using the UE address, with the APN and the IP domain
when private addresses are used. -/
@[req "REQ-29214-4.4.1-044" "REQ-29214-4.4.1-045" "REQ-29214-4.4.1-046"
  "REQ-29214-4.4.1-047"]
def bindingKey (r : AaRequest) : Option BindingKey :=
  if r.hasUeAddress then
    some ⟨r.framedIp, r.ipv6Prefix, r.calledStationId, r.ipDomainId⟩
  else none

theorem bindingKey_iff (r : AaRequest) : (bindingKey r).isSome = r.hasUeAddress := by
  unfold bindingKey
  split <;> simp_all

/-! ## Transfer policies (background data transfer, Nt) -/

/-- The window of a transfer policy, in seconds. -/
structure TransferPolicy where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- The PCRF reads the policy of the reference id from the SPR and reports why it cannot be
used: unknown, expired, or not yet started. -/
@[req "REQ-29214-4.4.1-065" "REQ-29214-4.4.1-066" "REQ-29214-4.4.1-067"
  "REQ-29214-4.4.1-068"]
def transferPolicyCheck (spr : List (String × TransferPolicy)) (ref : String) (now : Nat) :
    ServiceAuthorization :=
  match spr.find? (·.1 == ref) with
  | none => { unknownPolicy := true }
  | some (_, p) =>
    if p.stop < now then { expired := true }
    else if now < p.start then { notYetOccurred := true }
    else {}

/-- At most one of the three bits is set. -/
theorem transferPolicyCheck_one_bit (spr : List (String × TransferPolicy)) (ref : String)
    (now : Nat) :
    let a := transferPolicyCheck spr ref now
    (a.unknownPolicy.toNat + a.expired.toNat + a.notYetOccurred.toNat) ≤ 1 := by
  unfold transferPolicyCheck
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- The modification procedure gives the same three answers. -/
-- see AMB-2921401
@[req "REQ-29214-4.4.2-014" "REQ-29214-4.4.2-015" "REQ-29214-4.4.2-016"
  "REQ-29214-4.4.2-013"]
def transferPolicyAnswer (spr : List (String × TransferPolicy)) (r : AaRequest) (now : Nat) :
    Option Nat :=
  r.referenceId.map (fun ref => (transferPolicyCheck spr ref now).value)

/-- The reference id which the AF may include in the initial or updated request. -/
@[req "REQ-29214-4.4.1-064" "REQ-29214-4.4.2-012"]
def withReferenceId (r : AaRequest) (ref : String) : AaRequest := { r with referenceId := some ref }

/-! ## Initial answer and provisioning -/

/-- What the PCRF has been asked to report before and already knows. -/
structure AccessKnowledge where
  chargingIds : List String := []
  chargingAddress : Option Nat := none
  anGwAddress : Option Nat := none
  plmn : Option String := none
  ipCanType : Option Nat := none
  ratType : Option Nat := none
  anTrusted : Option Bool := none
  requestedAnGw : Bool := false
  requestedPlmn : Bool := false
  requestedIpCan : Bool := false
  deriving DecidableEq, Repr

/-- The AA-Answer. -/
structure AaAnswer where
  result : Result
  chargingIds : List String := []
  chargingAddress : Option Nat := none
  anGwAddress : Option Nat := none
  plmn : Option String := none
  ipCanType : Option Nat := none
  ratType : Option Nat := none
  anTrusted : Option Bool := none
  acceptable : List MediaComponent := []
  retryInterval : Option Nat := none
  serviceAuthorization : Option Nat := none
  userIdentities : List String := []
  netlocAccessSupport : Option Nat := none
  deriving DecidableEq, Repr

/-- The answer of the PCRF: the access network information which was requested earlier, the
charging identifiers which are known and, on rejection, what would be acceptable. -/
@[req "REQ-29214-4.4.1-075" "REQ-29214-4.4.1-076" "REQ-29214-4.4.1-077"
  "REQ-29214-4.4.1-078"]
def buildAnswer (ctx : PcrfContext) (k : AccessKnowledge) (res : Result) : AaAnswer :=
  let ok := res.successful
  { result := res
    chargingIds := if ok then k.chargingIds else []
    chargingAddress := if ok then k.chargingAddress else none
    anGwAddress := if ok && k.requestedAnGw then k.anGwAddress else none
    plmn := if ok && k.requestedPlmn then k.plmn else none
    ipCanType := if ok && k.requestedIpCan then k.ipCanType else none
    ratType := if ok && k.requestedIpCan then k.ratType else none
    anTrusted := if ok && k.requestedIpCan then k.anTrusted else none
    acceptable := (rejectionInfo ctx res).2
    retryInterval := (rejectionInfo ctx res).1 }

/-- A successful answer carries the identifiers which the PCRF already has. -/
theorem buildAnswer_charging (ctx : PcrfContext) (k : AccessKnowledge) :
    (buildAnswer ctx k .success).chargingIds = k.chargingIds := rfl

/-- IP-CAN type and RAT type go together in the answer. -/
@[req "REQ-29214-4.4.1-079" "REQ-29214-4.4.1-080"]
theorem buildAnswer_rat_with_ipCan (ctx : PcrfContext) (k : AccessKnowledge) (res : Result) :
    (buildAnswer ctx k res).ratType.isSome = true → k.requestedIpCan = true := by
  intro h
  simp only [buildAnswer] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact hc.2
  · cases h

/-- Without a request for the access gateway, its address is not given. -/
theorem buildAnswer_no_anGw (ctx : PcrfContext) (k : AccessKnowledge) (res : Result)
    (h : k.requestedAnGw = false) : (buildAnswer ctx k res).anGwAddress = none := by
  simp [buildAnswer, h]

/-- With IP flow mobility the IP-CAN and RAT types of the moved flows are reported too. -/
@[req "REQ-29214-4.4.1-081" "REQ-29214-4.4.2-063"]
def mobilityFlows (moved : List (Nat × Nat)) : List Flows :=
  moved.map (fun p => { component := p.1, flowNumbers := [p.2] })

theorem mobilityFlows_length (m : List (Nat × Nat)) : (mobilityFlows m).length = m.length := by
  simp [mobilityFlows]

/-- The PCRF checks whether PCC or QoS rules have to be created, and provisions them over Gx or
Gxx. -/
@[req "REQ-29214-4.4.1-072" "REQ-29214-4.4.1-073" "REQ-29214-4.3.2-017"]
def ruleProvisioning (res : Result) (r : AaRequest) : List (Nat × Nat) :=
  if res.successful then
    r.components.flatMap (fun c => c.subs.map (fun s => (c.number, s.flowNumber)))
  else []

theorem ruleProvisioning_rejected (e : RxError) (r : AaRequest) :
    ruleProvisioning (.error e) r = [] := rfl

/-! ## The PCRF and the information of the AF (clause 4.3.2) -/

/-- The PCRF may check the information against the operator policy before it stores it. -/
@[req "REQ-29214-4.3.2-001" "REQ-29214-4.3.2-003"]
def acceptOrPropose (ctx : PcrfContext) (r : AaRequest) : AaAnswer :=
  buildAnswer ctx {} (authorize ctx r)

/-- The bandwidth from which the QoS of the service is derived in one direction: the sum of
the maximum requested bandwidths of the components which are not removed. -/
@[req "REQ-29214-4.3.2-002"]
def serviceBandwidth (d : Direction) (components : List MediaComponent) : Nat :=
  ((components.filter (fun c => c.flowStatus != some .removed)).map (fun c =>
    (match d with | .uplink => c.uplink | .downlink => c.downlink).maxRequested.getD 0)).sum

theorem serviceBandwidth_removed (d : Direction) (c : MediaComponent)
    (l : List MediaComponent) (h : c.flowStatus = some .removed) :
    serviceBandwidth d (c :: l) = serviceBandwidth d l := by
  simp [serviceBandwidth, h]

/-- The sources of the PCC or QoS rule decision. -/
inductive DecisionSource where
  | afSession | gxBearer | gxxBearer | subscription | preconfigured
  deriving DecidableEq, Repr

/-- The decision uses some of the five sources. -/
@[req "REQ-29214-4.3.2-011" "REQ-29214-4.3.2-012" "REQ-29214-4.3.2-013"
  "REQ-29214-4.3.2-014"]
def decisionSources (haveAf haveGx haveGxx : Bool) (haveSpr haveConfig : Bool) :
    List DecisionSource :=
  (if haveAf then [.afSession] else []) ++ (if haveGx then [.gxBearer] else []) ++
    (if haveGxx then [.gxxBearer] else []) ++ (if haveSpr then [.subscription] else []) ++
    (if haveConfig then [.preconfigured] else [])

@[req "REQ-29214-4.3.2-015" "REQ-29214-4.3.2-016"]
theorem decisionSources_all :
    decisionSources true true true true true =
      [.afSession, .gxBearer, .gxxBearer, .subscription, .preconfigured] := rfl

/-- Subscription information may give the highest QoS class and bit rate of a service, for
session based and other services. -/
structure ServiceSubscription where
  maxQosClass : Option Nat := none
  maxBitRate : Option Nat := none
  sessionBased : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-29214-4.3.2-007" "REQ-29214-4.3.2-008" "REQ-29214-4.3.2-009"]
def subscriptionLimit (s : ServiceSubscription) (bitrate : Nat) : Nat :=
  match s.maxBitRate with
  | some m => min m bitrate
  | none => bitrate

theorem subscriptionLimit_le (s : ServiceSubscription) (b : Nat) : subscriptionLimit s b ≤ b := by
  unfold subscriptionLimit
  split
  · exact Nat.min_le_right _ _
  · exact Nat.le_refl _

/-- Temporary failure to provide the service: a retry interval tells the AF when to try
again. -/
@[req "REQ-29214-4.3.2-004" "REQ-29214-4.3.2-005" "REQ-29214-4.3.2-006"]
def retryIntervalOf (ctx : PcrfContext) : Option Nat :=
  if ctx.congested then ctx.retryInterval else none

/-! ## Modification of session information (clause 4.4.2) -/

/-- The information which the PCRF keeps for an Rx session. -/
structure ServiceStore where
  components : List MediaComponent := []
  deriving DecidableEq, Repr

/-- Sub-components of the same flow number are updated, new ones added. -/
def mergeSubs (old new : List SubComponent) : List SubComponent :=
  old.map (fun s => match new.find? (·.flowNumber == s.flowNumber) with
    | some n => s.update n
    | none => s) ++
  new.filter (fun n => !old.any (·.flowNumber == n.flowNumber))

/-- A component keeps the values which an update omits. -/
def MediaComponent.update (old new : MediaComponent) : MediaComponent :=
  { new with
    number := old.number
    mediaType := new.mediaType <|> old.mediaType
    flowStatus := new.flowStatus <|> old.flowStatus
    reservationPriority := new.reservationPriority <|> old.reservationPriority
    subs := mergeSubs old.subs new.subs
    sharingKeyUl := new.sharingKeyUl <|> old.sharingKeyUl
    sharingKeyDl := new.sharingKeyDl <|> old.sharingKeyDl
    contentVersion := new.contentVersion <|> old.contentVersion
    prioritySharing := new.prioritySharing <|> old.prioritySharing }

/-- The store after an accepted modification: known components are updated, new ones added,
removed flows purged. -/
@[req "REQ-29214-4.4.2-054"]
def ServiceStore.apply (s : ServiceStore) (cs : List MediaComponent) : ServiceStore :=
  { components :=
      (s.components.map (fun (o : MediaComponent) =>
        match cs.find? (fun (c : MediaComponent) => c.number == o.number) with
        | some n => o.update n
        | none => o) ++
       cs.filter (fun (n : MediaComponent) =>
        !s.components.any (fun (c : MediaComponent) => c.number == n.number))).map purge }

theorem ServiceStore.apply_nothing (s : ServiceStore) :
    (s.apply []).components = s.components.map purge := by
  simp [ServiceStore.apply]

/-- The PCRF's answer to a modification; a modification of a session which the PCRF no longer
has (for example after a PCRF failure) is rejected. -/
@[req "REQ-29214-4.4.2-047" "REQ-29214-4.4.2-048" "REQ-29214-4.4.2-049"
  "REQ-29214-4.4.2-065"]
def modify (ctx : PcrfContext) (store : Option ServiceStore) (r : AaRequest) :
    Result × Option ServiceStore :=
  match store with
  | none => (.unknownSessionId, none)
  | some s =>
    match authorize ctx r with
    | .success => (.success, some (s.apply r.components))
    | e => (e, some s)

theorem modify_unknown (ctx : PcrfContext) (r : AaRequest) :
    modify ctx none r = (.unknownSessionId, none) := rfl

/-- A rejected modification leaves the stored information unchanged. -/
theorem modify_rejected_keeps (ctx : PcrfContext) (s : ServiceStore) (r : AaRequest)
    (h : authorize ctx r ≠ .success) : (modify ctx (some s) r).2 = some s := by
  unfold modify
  cases ha : authorize ctx r <;> simp_all

/-- The updated service information may require PCC rules to be created, changed or removed. -/
@[req "REQ-29214-4.4.2-055" "REQ-29214-4.4.2-057"]
def modificationRuleChanges (before after : ServiceStore) : List Nat × List Nat :=
  let numbers (s : ServiceStore) := s.components.map (·.number)
  ((numbers after).filter (fun n => !(numbers before).contains n),
   (numbers before).filter (fun n => !(numbers after).contains n))

theorem modificationRuleChanges_same (s : ServiceStore) :
    modificationRuleChanges s s = ([], []) := by
  simp [modificationRuleChanges, List.filter_eq_nil_iff]

/-- Modification is made by a new AAR, one at a time (see the AF session machine); the
information of the request replaces what the AF gave before. -/
@[req "REQ-29214-4.4.2-001" "REQ-29214-4.4.2-011"]
def updateRequest (r : AaRequest) (components : List MediaComponent) : AaRequest :=
  { r with requestType := some .updateRequest, components }

/-- The initial request may be marked `INITIAL_REQUEST`. -/
@[req "REQ-29214-4.4.1-063"]
def initialRequest (r : AaRequest) : AaRequest := { r with requestType := some .initialRequest }

theorem updateRequest_type (r : AaRequest) (c : List MediaComponent) :
    (updateRequest r c).requestType = some .updateRequest := rfl

/-- The same final or preliminary distinction applies to modifications. -/
@[req "REQ-29214-4.4.2-003" "REQ-29214-4.4.2-004" "REQ-29214-4.4.2-005"
  "REQ-29214-4.4.2-006"]
def modifyActions (negotiated gprs netloc : Bool) : List ProvisioningAction :=
  pcrfActions (afServiceInfoStatus negotiated) gprs netloc

@[req "REQ-29214-4.4.2-007" "REQ-29214-4.4.2-008" "REQ-29214-4.4.2-010"]
theorem modify_preliminary (g n : Bool) :
    ProvisioningAction.earlyAuthorizationCheck ∈ modifyActions false g n ∧
      ProvisioningAction.authorizeAndProvision ∉ modifyActions false g n ∧
      (n = true → ProvisioningAction.configureAccessReport ∈ modifyActions false g n) := by
  cases g <;> cases n <;> decide

/-- Priority identifiers of a modified session. -/
@[req "REQ-29214-4.4.2-017" "REQ-29214-4.4.2-019" "REQ-29214-4.4.2-021"
  "REQ-29214-4.4.2-031"]
def modifyPrioritized (r : AaRequest) : Bool := r.isPrioritized

@[req "REQ-29214-4.4.2-018" "REQ-29214-4.4.2-020" "REQ-29214-4.4.2-022"
  "REQ-29214-4.4.2-032"]
def modifyPriorityActions (operatorAllows : Bool) (r : AaRequest) : List String :=
  priorityActions operatorAllows r

/-- QoS hints and FLUS streams may be added at modification. -/
@[req "REQ-29214-4.4.2-023" "REQ-29214-4.4.2-024" "REQ-29214-4.4.2-025"]
def modifyQosHint (c : MediaComponent) (latency loss : Option Nat) (flus : Option String) :
    MediaComponent :=
  withQosHint c latency loss flus

/-- The AF may change the sharing keys of a component. -/
@[req "REQ-29214-4.4.2-029" "REQ-29214-4.4.2-030"]
def withSharingKeys (c : MediaComponent) (ul dl : Option Nat) : MediaComponent :=
  { c with sharingKeyUl := ul, sharingKeyDl := dl }

@[req "REQ-29214-4.4.1-024" "REQ-29214-4.4.2-056" "REQ-29214-4.4.1-074"]
theorem withSharingKeys_share (c d : MediaComponent) (k : Nat) :
    mayShare (withSharingKeys c (some k) none) (withSharingKeys d (some k) none) .uplink =
      true := by
  simp [mayShare, withSharingKeys]

/-- The sponsored data of a modification: enabling names sponsor and provider, disabling only
says so. -/
@[req "REQ-29214-4.4.2-033" "REQ-29214-4.4.2-034" "REQ-29214-4.4.2-035"
  "REQ-29214-4.4.2-036"]
def modifySponsoring (r : AaRequest) (enable : Bool) (provider sponsor : String)
    (thresholdOctets : Option Nat) : AaRequest :=
  if enable then
    let d : SponsoredData :=
      { sponsorId := some sponsor, applicationServiceProvider := some provider,
        action := some .enable, grantedOctets := thresholdOctets }
    { r with sponsored := some d }
  else
    let d : SponsoredData := { action := some .disable }
    { r with sponsored := some d }

theorem modifySponsoring_wellFormed (r : AaRequest) (e : Bool) (p s : String) (t : Option Nat)
    (d : SponsoredData) (h : (modifySponsoring r e p s t).sponsored = some d) :
    d.wellFormed = true := by
  cases e <;>
  · simp [modifySponsoring] at h
    subst h
    simp [SponsoredData.wellFormed]

/-- The checks of the sponsored data and their outcomes are those of the initial request. -/
@[req "REQ-29214-4.4.2-037" "REQ-29214-4.4.2-038" "REQ-29214-4.4.2-039"
  "REQ-29214-4.4.2-040"]
def modifySponsorCheck (ctx : PcrfContext) (d : SponsoredData) : Option RxError :=
  sponsorCheck ctx d

@[req "REQ-29214-4.4.2-041" "REQ-29214-4.4.2-042"]
theorem modifySponsorCheck_validated (ctx : PcrfContext) (d : SponsoredData)
    (hv : ctx.validateSponsorProfile = true) (h : modifySponsorCheck ctx d = none) :
    profileAllows ctx.sponsorProfiles d = true :=
  sponsorCheck_validated ctx d hv h

/-- IMS service and party information may be added at modification. -/
@[req "REQ-29214-4.4.2-043" "REQ-29214-4.4.2-044" "REQ-29214-4.4.2-045"
  "REQ-29214-4.4.2-046"]
def modifyImsContent (r : AaRequest) (appId contentId : Option String)
    (ty : Option ImsContentType) (callee : Option String) : AaRequest :=
  { r with afAppId := appId, imsContentIdentifier := contentId, imsContentType := ty
           calleeInformation := callee }

/-- IMS content and party information of an initial request. -/
@[req "REQ-29214-4.4.1-069" "REQ-29214-4.4.1-070" "REQ-29214-4.4.1-071"]
def withImsContent (r : AaRequest) (ty : ImsContentType) (contentId calling callee : String) :
    AaRequest :=
  { r with imsContentType := some ty, imsContentIdentifier := some contentId,
           callingParty := some calling, calleeInformation := some callee }

/-- The access network information which the answer of a modification carries, the same
rules as for the initial answer. -/
@[req "REQ-29214-4.4.2-059" "REQ-29214-4.4.2-060" "REQ-29214-4.4.2-061"
  "REQ-29214-4.4.2-062"]
theorem modifyAnswer_access (ctx : PcrfContext) (k : AccessKnowledge)
    (h1 : k.requestedAnGw = true) (h2 : k.requestedPlmn = true) (h3 : k.requestedIpCan = true) :
    (buildAnswer ctx k .success).anGwAddress = k.anGwAddress ∧
      (buildAnswer ctx k .success).plmn = k.plmn ∧
      (buildAnswer ctx k .success).ipCanType = k.ipCanType ∧
      (buildAnswer ctx k .success).ratType = k.ratType := by
  simp [buildAnswer, h1, h2, h3, Result.successful]

/-- The acknowledgement goes out before, or in parallel with, the provisioning of the rules;
only identifiers which were not given before are repeated. -/
@[req "REQ-29214-4.4.2-058" "REQ-29214-4.4.1-076"]
def newIdentifiers (alreadyGiven known : List String) : List String :=
  known.filter (fun i => !alreadyGiven.contains i)

theorem newIdentifiers_fresh (g k : List String) (i : String) (h : i ∈ newIdentifiers g k) :
    i ∈ k ∧ i ∉ g := by
  simp only [newIdentifiers, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  exact h

/-- Flows whose resources could not be allocated, reported when the AF subscribed: the PCC
rules could not be installed or modified. -/
@[req "REQ-29214-4.4.1-083" "REQ-29214-4.4.2-066" "REQ-29214-4.4.6.8-003"]
def allocationFailureFlows (subscribed : List SpecificAction) (failed : List Nat)
    (versions : List Nat) (component : Nat) : Option (SpecificAction × Flows) :=
  if subscribed.contains .failedResourcesAllocation && !failed.isEmpty then
    some (.failedResourcesAllocation,
      resourceFlows (!versions.isEmpty) component failed versions true false)
  else none

theorem allocationFailure_needs_subscription (f v : List Nat) (c : Nat) :
    allocationFailureFlows [] f v c = none := rfl

/-- A failed modification may carry the status of the service information. -/
@[req "REQ-29214-4.4.2-067" "REQ-29214-4.4.6.8-004"]
theorem allocationFailure_status (s : List SpecificAction) (f v : List Nat) (c : Nat)
    (a : SpecificAction) (fl : Flows) (h : allocationFailureFlows s f v c = some (a, fl)) :
    fl.status = some .inactive := by
  unfold allocationFailureFlows at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp [resourceFlows, componentStatus]
  · cases h

end FiveGLean.TS29214
