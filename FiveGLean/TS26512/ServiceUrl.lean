/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS26512.Endpoints

/-!
# TS 26.512 clauses 4.7, 4.8 and 12: the Media Session Handler and the 3GPP Service URL

The processing of a 3GPP Service URL (which host to contact, which Dynamic Policy to instantiate,
which Media Entry Point to play), the choice of Policy Template, and the parameters of clause 12.4.

Clause 4.8.3.3 has the Media Session Handler select an entry point when `media-entry-point` is
omitted, while clause 12.4 says that an application that omits it together with the filtering
parameters only wants media session handling (AMB-2651202); `launch` follows clause 4.8.3.3.
-/

namespace FiveGLean.TS26512

/-! ## The 3GPP Service URL (clause 12.4) -/

/-- Content delivery protocols of the `delivery-protocol` parameter. -/
inductive DeliveryProtocol where
  | http11 | http2 | http3
  deriving DecidableEq, Repr

/-- An `af-host-address`: a host name and an optional port. -/
structure HostAddress where
  host : String
  port : Option Nat := none
  deriving DecidableEq, Repr

/-- The query parameters of the Service URL for 5G Media Streaming. -/
structure ServiceUrl where
  secure : Bool := true
  serviceId : String
  /-- May occur several times: alternative host endpoint addresses. -/
  afHosts : List HostAddress := []
  accessToken : Option String := none
  serviceOperationPoint : Option String := none
  contentId : Option String := none
  estimatedVolume : Option Nat := none
  mediaEntryPoint : Option String := none
  deliveryProtocols : List DeliveryProtocol := []
  multipath : Bool := false
  reportingMode : List String := []
  contentTypes : List String := []
  profiles : List String := []
  /-- Parameters that clause 12.4 does not define. -/
  unknown : List (String × String) := []
  deriving Repr

/-- The content identifier field of in-band client data, such as the CMCD `cid` key. -/
@[req "REQ-26512-12.4-005"]
def cmcdCid (u : ServiceUrl) : Option (String × String) := u.contentId.map (fun c => ("cid", c))

/-- Any of the several host addresses may be used. -/
@[req "REQ-26512-12.4-001" "REQ-26512-12.4-002"]
def usableHosts (u : ServiceUrl) : List HostAddress := u.afHosts

theorem usableHosts_all (u : ServiceUrl) (a : HostAddress) (h : a ∈ u.afHosts) :
    a ∈ usableHosts u := h

/-- The consumption reports take the content identifier of the URL. -/
@[req "REQ-26512-12.4-004"]
def mediaConsumedContent (u : ServiceUrl) : Option String := u.contentId

/-- Whether `media-entry-point` excludes the filtering parameters, and at most one reporting mode
is requested. -/
@[req "REQ-26512-12.4-010" "REQ-26512-12.4-012"]
def ServiceUrl.wellFormed (u : ServiceUrl) : Bool :=
  u.reportingMode.length ≤ 1 &&
    (u.mediaEntryPoint.isNone || (u.contentTypes.isEmpty && u.profiles.isEmpty))

theorem several_types_allowed (t₁ t₂ : String) (s : String) :
    ({ serviceId := s, contentTypes := [t₁, t₂] } : ServiceUrl).wellFormed = true := rfl

/-- A profile is a URI: it has a scheme followed by `:`. -/
@[req "REQ-26512-12.4-011"]
def isUri (s : String) : Bool :=
  match s.toList.span (fun c => c != ':') with
  | ([], _) => false
  | (_, []) => false
  | (c :: _, _) => c.isAlpha

#guard isUri "urn:mpeg:dash:profile:isoff-live:2011"
#guard !isUri "no-scheme"

/-- The URL an application passes when it launches playback itself. -/
@[req "REQ-26512-12.4-015"]
def selfLaunchUrl (u : ServiceUrl) : ServiceUrl :=
  { u with mediaEntryPoint := none, contentTypes := [], profiles := [] }

theorem selfLaunch_wellFormed (u : ServiceUrl) (h : u.reportingMode.length ≤ 1) :
    (selfLaunchUrl u).wellFormed = true := by
  simp [selfLaunchUrl, ServiceUrl.wellFormed, h]

/-- The most preferred delivery protocol that the handler supports. Given a multipath preference,
a supported protocol that can use multipath is taken first if the handler knows one. -/
@[req "REQ-26512-12.4-006" "REQ-26512-12.4-013"]
def chooseProtocol (supported multipathCapable : List DeliveryProtocol) (u : ServiceUrl) :
    Option DeliveryProtocol :=
  if u.multipath then
    (u.deliveryProtocols.find? (fun p => supported.contains p && multipathCapable.contains p)).or
      (u.deliveryProtocols.find? supported.contains)
  else u.deliveryProtocols.find? supported.contains

theorem chooseProtocol_supported (s m : List DeliveryProtocol) (u : ServiceUrl)
    (p : DeliveryProtocol) (h : chooseProtocol s m u = some p) : p ∈ s := by
  unfold chooseProtocol at h
  split at h
  · rcases Option.or_eq_some_iff.1 h with h | ⟨_, h⟩
    · have := List.find?_some h
      simp at this
      exact this.1
    · simpa using List.find?_some h
  · simpa using List.find?_some h

/-- With a multipath preference the handler may open multipath connections; without it the choice
is its own. -/
@[req "REQ-26512-12.4-007" "REQ-26512-12.4-008" "REQ-26512-12.4-014"]
def mayUseMultipath (u : ServiceUrl) (handlerChoice capable : Bool) : Bool :=
  capable && (u.multipath || handlerChoice)

theorem multipath_needs_capability (u : ServiceUrl) (c : Bool) :
    mayUseMultipath u c false = false := rfl

/-- The reporting mode of the URL overrides the one in the Media Entry Point. -/
@[req "REQ-26512-12.4-009"]
def reportingModeOf (u : ServiceUrl) (entryPointMode : Option String) : Option String :=
  u.reportingMode.head?.or entryPointMode

theorem url_mode_wins (u : ServiceUrl) (m : String) (rest : List String) (e : Option String)
    (h : u.reportingMode = m :: rest) : reportingModeOf u e = some m := by
  simp [reportingModeOf, h]

/-! ## Reaching the 5GMS AF (clauses 4.8.3.1 and 4.8.3.2) -/

/-- The Media Session Handler handles `launch.3gppservices.org/ms` Service URLs. -/
@[req "REQ-26512-4.8.3.1-001"]
def handlesUrl (host : String) (firstPathElement : String) : Bool :=
  host == "launch.3gppservices.org" && firstPathElement == "ms"

#guard handlesUrl "launch.3gppservices.org" "ms"

/-- Being invoked through such a URL starts a media delivery session (TS 26.510 5.4.2.2). -/
@[req "REQ-26512-4.8.3.1-002"]
def onInvocation (host path : String) (sessions : List String) (newId : String) : List String :=
  if handlesUrl host path then newId :: sessions else sessions

theorem invocation_starts_session (s : List String) (i : String) :
    i ∈ onInvocation "launch.3gppservices.org" "ms" s i := by
  simp [onInvocation, handlesUrl]

/-- The port of a host address: 443 for HTTPS and 80 for HTTP when omitted. -/
@[req "REQ-26512-4.8.3.2-003"]
def portOf (secure : Bool) (a : HostAddress) : Nat :=
  a.port.getD (if secure then 443 else 80)

/-- The host addresses at reference point M5: those of the URL, or the default name. -/
@[req "REQ-26512-4.8.3.2-002" "REQ-26512-4.8.3.2-005"]
def m5Hosts (u : ServiceUrl) : List HostAddress :=
  if u.afHosts.isEmpty then [⟨"ms.af.3gppservices.org", none⟩] else u.afHosts

theorem m5Hosts_default (u : ServiceUrl) (h : u.afHosts = []) :
    m5Hosts u = [⟨"ms.af.3gppservices.org", none⟩] ∧
      portOf true ⟨"ms.af.3gppservices.org", none⟩ = 443 ∧
      portOf false ⟨"ms.af.3gppservices.org", none⟩ = 80 := by
  simp [m5Hosts, h, portOf]

theorem m5Hosts_nonempty (u : ServiceUrl) : m5Hosts u ≠ [] := by
  unfold m5Hosts
  split
  · simp
  · simpa using ‹¬u.afHosts.isEmpty = true›

/-- The request URL of the Service Access Information: scheme, chosen host, port and the suffix of
the Service URL (TS 26.510 clause 9.2.2). -/
@[req "REQ-26512-4.8.3.2-001"]
def m5RequestUrl (secure : Bool) (a : HostAddress) (suffix : String) : String :=
  (if secure then "https://" else "http://") ++ a.host ++ ":" ++ toString (portOf secure a) ++
    suffix

/-- After `failures` unanswered retries the handler moves on to the next address. -/
@[req "REQ-26512-4.8.3.2-004"]
def hostAfter (u : ServiceUrl) (failures : Nat) : Option HostAddress :=
  (m5Hosts u)[failures % (m5Hosts u).length]?

theorem hostAfter_isSome (u : ServiceUrl) (n : Nat) : (hostAfter u n).isSome := by
  have h : 0 < (m5Hosts u).length := List.length_pos_iff.2 (m5Hosts_nonempty u)
  simp [hostAfter, Nat.mod_lt n h]

/-- The same with the several IP addresses that a host name resolves to. -/
@[req "REQ-26512-4.8.3.2-006"]
def ipAfter (addresses : List String) (failures : Nat) : Option String :=
  addresses[failures % addresses.length]?

theorem ipAfter_rotates (a b : String) : ipAfter [a, b] 1 = some b := rfl

/-! ## Choice of Policy Template (clause 4.7.3) -/

/-- A Policy Template binding of the Service Access Information. -/
structure Binding where
  externalReference : String
  l4sPreference : Bool := false
  qosMonitoringPreference : Bool := false
  /-- Upcoming Background Data Transfer windows. -/
  bdtWindows : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- What the Media Player can do. -/
structure PlayerCapabilities where
  /-- An L4S-capable transport stack is present and in use. -/
  l4sStackInUse : Bool := false
  /-- The configuration and settings API declares `CAPABILITY_L4S`. -/
  declaresL4S : Bool := false
  consumesQosMonitoring : Bool := false
  deriving Repr

/-- The handler detects L4S from the player or from its declared capability. -/
@[req "REQ-26512-4.7.3-004"]
def l4sDetected (c : PlayerCapabilities) : Bool := c.l4sStackInUse || c.declaresL4S

/-- A Dynamic Policy request. -/
structure PolicyRequest where
  externalReference : String
  l4sRequired : Bool
  qosMonitoringRequired : Bool
  deriving DecidableEq, Repr

/-- Instantiation of a template (TS 26.510 clause 5.3.3): each flag is set only if the template
prefers it and the player can use it. -/
@[req "REQ-26512-4.7.3-001" "REQ-26512-4.7.3-003" "REQ-26512-4.7.3-005"]
def policyRequest (c : PlayerCapabilities) (b : Binding) : PolicyRequest :=
  ⟨b.externalReference, b.l4sPreference && l4sDetected c,
    b.qosMonitoringPreference && c.consumesQosMonitoring⟩

theorem l4s_only_if_detected (c : PlayerCapabilities) (b : Binding)
    (h : (policyRequest c b).l4sRequired = true) : l4sDetected c = true := by
  simp [policyRequest] at h
  exact h.2

theorem qos_only_if_capable (c : PlayerCapabilities) (b : Binding)
    (h : (policyRequest c b).qosMonitoringRequired = true) : c.consumesQosMonitoring = true := by
  simp [policyRequest] at h
  exact h.2

/-- The handler interrogates the player and only selects a template that prefers QoS monitoring
when the player consumes its results. -/
@[req "REQ-26512-4.7.3-002" "REQ-26512-4.7.3-006"]
def selectBinding (c : PlayerCapabilities) (bs : List Binding) : Option Binding :=
  bs.find? (fun b => !b.qosMonitoringPreference || c.consumesQosMonitoring)

theorem select_respects_capability (c : PlayerCapabilities) (bs : List Binding) (b : Binding)
    (h : selectBinding c bs = some b) (hq : b.qosMonitoringPreference = true) :
    c.consumesQosMonitoring = true := by
  have := List.find?_some h
  simpa [hq] using this

/-! ## Processing the Service URL (clause 4.8.3.3) -/

/-- A Media Entry Point of the Service Access Information. -/
structure EntryPointInfo where
  url : String
  contentType : String
  profiles : List String := []
  deriving Repr

/-- The parts of the Service Access Information used at launch. -/
structure LaunchInfo where
  bindings : List Binding := []
  entryPoints : List EntryPointInfo := []
  deriving Repr

/-- The first entry point that the application's type and profile preferences accept and the
handler can play. -/
def selectEntryPoint (playable : String → Bool) (u : ServiceUrl) (eps : List EntryPointInfo) :
    Option EntryPointInfo :=
  eps.find? (fun e => playable e.contentType &&
    (u.contentTypes.isEmpty || u.contentTypes.contains e.contentType) &&
    (u.profiles.isEmpty || u.profiles.any e.profiles.contains))

/-- The outcome of processing: a Dynamic Policy to instantiate, a Media Entry Point to play, and
the status returned to the application. -/
structure Launch where
  policy : Option PolicyRequest := none
  play : Option String := none
  status : Nat
  deriving Repr

/-- The binding named by the service operation point. -/
@[req "REQ-26512-4.8.3.3-005" "REQ-26512-4.8.3.3-008"]
def bindingFor (info : LaunchInfo) (sop : String) : Option Binding :=
  info.bindings.find? (fun b => b.externalReference == sop)

/-- The Media Entry Point to play: the one of the URL, else one selected from the information. -/
@[req "REQ-26512-4.8.3.3-003" "REQ-26512-4.8.3.3-004"]
def entryUrl (playable : String → Bool) (u : ServiceUrl) (info : LaunchInfo) : Option String :=
  match u.mediaEntryPoint with
  | some e => some e
  | none => (selectEntryPoint playable u info.entryPoints).map (·.url)

theorem url_entry_wins (p : String → Bool) (u : ServiceUrl) (i : LaunchInfo) (e : String)
    (h : u.mediaEntryPoint = some e) : entryUrl p u i = some e := by
  simp [entryUrl, h]

/-- Processing of the URL once the whole Service Access Information is held: unknown parameters
are ignored; a Dynamic Policy is instantiated before any Media Stream Handler; without a matching
binding, or without a Background Data Transfer window when a volume is given, nothing plays. -/
@[req "REQ-26512-4.8.3.3-001" "REQ-26512-4.8.3.3-002" "REQ-26512-4.8.3.3-006"
  "REQ-26512-4.8.3.3-009"]
def launch (playable : String → Bool) (caps : PlayerCapabilities) (info : LaunchInfo)
    (u : ServiceUrl) : Launch :=
  if u.estimatedVolume.isSome && u.serviceOperationPoint.isNone then { status := 400 }
  else match u.serviceOperationPoint with
    | none =>
      match entryUrl playable u info with
      | some e => { play := some e, status := 200 }
      | none => { status := 404 }
    | some sop =>
      match bindingFor info sop with
      | none => { status := 404 }
      | some b =>
        if u.estimatedVolume.isSome && b.bdtWindows.isEmpty then { status := 404 }
        else { policy := some (policyRequest caps b), play := entryUrl playable u info,
               status := 200 }

/-- An `estimated-volume` requires a `service-operation-point`. -/
@[req "REQ-26512-4.8.3.3-007"]
theorem volume_requires_operationPoint (p : String → Bool) (c : PlayerCapabilities)
    (i : LaunchInfo) (u : ServiceUrl) (hv : u.estimatedVolume.isSome = true)
    (hs : u.serviceOperationPoint = none) : (launch p c i u).status = 400 := by
  simp [launch, hv, hs]

theorem no_binding_no_handler (p : String → Bool) (c : PlayerCapabilities) (i : LaunchInfo)
    (u : ServiceUrl) (sop : String) (hs : u.serviceOperationPoint = some sop)
    (hb : bindingFor i sop = none) : (launch p c i u).play = none := by
  unfold launch
  split
  · rfl
  simp [hs, hb]

/-- A handler is only started after the Dynamic Policy of a given operation point. -/
theorem handler_after_policy (p : String → Bool) (c : PlayerCapabilities) (i : LaunchInfo)
    (u : ServiceUrl) (sop e : String) (hs : u.serviceOperationPoint = some sop)
    (hp : (launch p c i u).play = some e) : (launch p c i u).policy.isSome = true := by
  unfold launch at hp ⊢
  split
  · rename_i h
    simp [h] at hp
  rename_i h
  simp only [hs] at hp ⊢
  cases hb : bindingFor i sop with
  | none => simp [hb] at hp
  | some b =>
    simp only [hb] at hp ⊢
    split
    · rename_i hw
      simp [hw] at hp
    · rfl

/-- The handler answers the requesting application with a status that reflects the outcome. -/
@[req "REQ-26512-4.8.3.4-001"]
def respond (l : Launch) : Nat := l.status

theorem no_effect_on_error (p : String → Bool) (c : PlayerCapabilities)
    (i : LaunchInfo) (u : ServiceUrl) (h : respond (launch p c i u) ≠ 200) :
    (launch p c i u).play = none ∧ (launch p c i u).policy = none := by
  unfold respond launch at *
  split
  · exact ⟨rfl, rfl⟩
  rename_i hv
  simp only [hv] at h
  cases hs : u.serviceOperationPoint with
  | none =>
    simp only [hs] at h ⊢
    cases he : entryUrl p u i with
    | none => exact ⟨rfl, rfl⟩
    | some e => simp [he] at h
  | some sop =>
    simp only [hs] at h ⊢
    cases hb : bindingFor i sop with
    | none => exact ⟨rfl, rfl⟩
    | some b =>
      simp only [hb] at h ⊢
      split
      · exact ⟨rfl, rfl⟩
      · rename_i hw
        simp [hw] at h

/-! ## Procedures deferred to TS 26.510 (clauses 4.7.4 to 4.8.2 and 12.2) -/

/-- The procedures of the Media Session Handler defined in TS 26.510. -/
inductive HandlerProcedure where
  | consumptionReporting | metricsReporting | networkAssistance | activeSessionConsumption
  deriving DecidableEq, Repr

@[req "REQ-26512-4.7.4-001" "REQ-26512-4.7.5-001" "REQ-26512-4.7.6-001"
  "REQ-26512-4.8.2-001"]
def handlerClause : HandlerProcedure → String
  | .consumptionReporting => "5.3.6"
  | .metricsReporting => "5.3.5"
  | .networkAssistance => "5.3.4"
  | .activeSessionConsumption => "5.4.6"

/-- With the Media Presentation Description URL the handler may start talking to the AF at M5d. -/
@[req "REQ-26512-12.2.1-001"]
def mayContactAf (mpdUrl : Option String) : Bool := mpdUrl.isSome

/-! ## Metrics listed in a Client Metrics Reporting Configuration (clause 4.7.5) -/

/-- The families of metrics. -/
inductive MetricFamily where
  | threeGpp | cmcd | virtualReality | embms
  deriving DecidableEq, Repr

/-- The type of downlink service. -/
inductive Service where
  | progressiveDownload | dash | other
  deriving DecidableEq, Repr

/-- The families that may be listed: 3GPP metrics for progressive download and DASH, CMCD for
DASH, virtual reality and eMBMS metrics where applicable. -/
@[req "REQ-26512-4.7.5-002" "REQ-26512-4.7.5-003" "REQ-26512-4.7.5-004"
  "REQ-26512-4.7.5-005"]
def listable : Service → List MetricFamily
  | .progressiveDownload => [.threeGpp, .virtualReality, .embms]
  | .dash => [.threeGpp, .cmcd, .virtualReality, .embms]
  | .other => [.virtualReality, .embms]

theorem cmcd_only_dash (s : Service) (h : MetricFamily.cmcd ∈ listable s) : s = .dash := by
  cases s <;> simp [listable] at h <;> rfl

end FiveGLean.TS26512
