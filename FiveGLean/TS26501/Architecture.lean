/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 26.501 clauses 4.0 to 4.3: the 5G Media Streaming architecture

The features of the 5GMS System, the functions and reference points of the downlink and uplink
architectures, the exposure rule for functions in external Data Networks and the media delivery
session identifier.
-/

namespace FiveGLean.TS26501

/-! ## Functions, data networks and reference points (clauses 4.1 to 4.3) -/

/-- The direction of media streaming. -/
inductive Direction where
  | downlink | uplink
  deriving DecidableEq, Repr

/-- Where a function is deployed. -/
inductive Deployment where
  | trustedDn | externalDn
  deriving DecidableEq, Repr

/-- How an AF reaches the 5G Core functions. -/
inductive CoreAccess where
  | direct | viaNef
  deriving DecidableEq, Repr

/-- An AF in a trusted DN may talk to the core directly; one in an external DN only through the
NEF at N33. -/
@[req "REQ-26501-4.1.1-002" "REQ-26501-4.1.1-003" "REQ-26501-4.2.1-002" "REQ-26501-4.2.1-003"]
def coreAccess : Deployment → CoreAccess
  | .trustedDn => .direct
  | .externalDn => .viaNef

@[req "REQ-26501-4.3.1-001" "REQ-26501-4.3.1-002" "REQ-26501-4.2.1-014" "REQ-26501-4.3.1-008"]
theorem external_only_via_nef (d : Deployment) (h : coreAccess d = .direct) : d = .trustedDn := by
  cases d
  · rfl
  · cases h

/-- The logical functions of the architecture. -/
inductive Function where
  | applicationProvider | af | as | mediaSessionHandler | mediaStreamHandler | awareApplication
  deriving DecidableEq, Repr

/-- The reference points between these functions. -/
inductive ReferencePoint where
  | m1 | m2 | m3 | m4 | m5 | m6 | m7 | m8 | m11
  deriving DecidableEq, Repr

/-- The two ends of each reference point. -/
def ReferencePoint.ends : ReferencePoint → Function × Function
  | .m1 => (.applicationProvider, .af)
  | .m2 => (.applicationProvider, .as)
  | .m3 => (.af, .as)
  | .m4 => (.mediaStreamHandler, .as)
  | .m5 => (.mediaSessionHandler, .af)
  | .m6 => (.awareApplication, .mediaSessionHandler)
  | .m7 => (.awareApplication, .mediaStreamHandler)
  | .m8 => (.applicationProvider, .awareApplication)
  | .m11 => (.mediaSessionHandler, .mediaStreamHandler)

/-- The functions inside the 5GMS Client. -/
def Function.inClient : Function → Bool
  | .mediaSessionHandler | .mediaStreamHandler => true
  | _ => false

/-- A self-contained UE need not expose the client APIs towards the application. -/
@[req "REQ-26501-4.2.1-005" "REQ-26501-4.3.1-004"]
def exposedApis (selfContained : Bool) : List ReferencePoint :=
  if selfContained then [] else [.m6, .m7]

/-- The 5GMS Client is a logical function: its subfunctions may be placed anywhere in the UE, so
only the reference points connect them. -/
@[req "REQ-26501-4.1.1-001" "REQ-26501-4.2.1-001" "REQ-26501-4.3.1-003" "REQ-26501-4.2.1-004"]
def clientPoints : List ReferencePoint := [.m4, .m5, .m6, .m7, .m11]

theorem client_points_reach_client (p : ReferencePoint) (h : p ∈ clientPoints) :
    p.ends.1.inClient = true ∨ p.ends.2.inClient = true := by
  cases p <;> simp_all [clientPoints, ReferencePoint.ends, Function.inClient]

/-- The architecture may be applied to an EPS, outside the scope of the specification. -/
inductive CoreNetwork where
  | fiveGs | eps
  deriving DecidableEq, Repr

@[req "REQ-26501-4.1.1-004"]
def specifiedOn : CoreNetwork → Bool
  | .fiveGs => true
  | .eps => false

/-! ## Generalized media delivery (clause 4.1.2) -/

/-- The generalized functions shared with Real-Time media Communication (TS 26.506). -/
inductive MediaFunction where
  | mediaAf | mediaAs | sessionHandler | accessFunction | awareApp
  deriving DecidableEq, Repr

/-- Their 5GMS instantiations. -/
@[req "REQ-26501-4.1.2.1-001" "REQ-26501-4.1.2.3-001" "REQ-26501-4.1.2.3-002"
  "REQ-26501-4.1.2.3-003"]
def MediaFunction.instantiate : MediaFunction → Function
  | .mediaAf => .af
  | .mediaAs => .as
  | .sessionHandler => .mediaSessionHandler
  | .accessFunction => .mediaStreamHandler
  | .awareApp => .awareApplication

/-- The generalized UE entities sit where the 5GMS ones do. -/
@[req "REQ-26501-4.1.2.3-004" "REQ-26501-4.1.2.3-005" "REQ-26501-4.1.2.3-007"]
theorem ue_entities :
    MediaFunction.sessionHandler.instantiate.inClient = true ∧
    MediaFunction.accessFunction.instantiate.inClient = true ∧
    MediaFunction.awareApp.instantiate.inClient = false := ⟨rfl, rfl, rfl⟩

/-- The media access function may be subdivided. -/
@[req "REQ-26501-4.1.2.3-006"]
inductive AccessSubfunction where
  | deliveryProtocols | codecs | mediaTypes | metadata

/-! ## Media delivery session identification (clause 4.1.3) -/

/-- The reference point through which a media streaming session is initiated. -/
inductive Initiation where
  /-- The application invokes the Media Session Handler at M6. -/
  | sessionHandlerApi
  /-- A UE application requests a 3GPP Service URL at M6. -/
  | serviceUrl
  /-- The application invokes the Media Stream Handler at M7. -/
  | streamHandlerApi
  deriving DecidableEq, Repr

/-- The Media Session Handler assigns every identifier from a counter. -/
structure IdState where
  next : Nat := 0
  sessions : List (Nat × Initiation) := []
  deriving Repr

/-- Starting a session: the handler assigns the next identifier, whatever initiates it. -/
@[req "REQ-26501-4.1.3-001" "REQ-26501-4.1.3-005"]
def startSession (s : IdState) (how : Initiation) : IdState × Nat :=
  (⟨s.next + 1, (s.next, how) :: s.sessions⟩, s.next)

/-- All sessions of a state have distinct identifiers below the counter. -/
def IdState.ok (s : IdState) : Prop :=
  (s.sessions.map (·.1)).Nodup ∧ ∀ p ∈ s.sessions, p.1 < s.next

theorem empty_ok : ({} : IdState).ok := by
  simp [IdState.ok]

/-- The identifier differs from that of every other session. -/
@[req "REQ-26501-4.1.3-002"]
theorem startSession_fresh (s : IdState) (h : s.ok) (how : Initiation) :
    (startSession s how).1.ok ∧ ∀ p ∈ s.sessions, p.1 ≠ (startSession s how).2 := by
  obtain ⟨hn, hb⟩ := h
  have fresh : ∀ p ∈ s.sessions, p.1 ≠ s.next := fun p hp => Nat.ne_of_lt (hb p hp)
  refine ⟨⟨?_, ?_⟩, fresh⟩
  · simp only [startSession, List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, hn⟩
    obtain ⟨p, hp, he⟩ := List.mem_map.1 hmem
    exact fresh p hp he
  · intro p hp
    simp only [startSession, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hb p hp)

/-- The interactions at M5 and M4 carry the identifier for logging and audit. -/
structure Interaction where
  point : ReferencePoint
  sessionId : Nat
  deriving Repr

@[req "REQ-26501-4.1.3-003" "REQ-26501-4.1.3-004"]
def interaction (p : ReferencePoint) (sessionId : Nat) : Interaction := ⟨p, sessionId⟩

/-- Whom the Media Session Handler tells the identifier to. -/
inductive Recipient where
  | streamHandler | awareApplication | ueApplication
  deriving DecidableEq, Repr

/-- Passing the identifier: to the Media Stream Handler at initialisation, and back to the
application that initiated the session at M6, if technically feasible for a UE application. -/
@[req "REQ-26501-4.1.3-006" "REQ-26501-4.1.3-007" "REQ-26501-4.1.3-008" "REQ-26501-4.1.3-009"]
def recipients (how : Initiation) (feasible : Bool) : List Recipient :=
  match how with
  | .sessionHandlerApi => [.streamHandler, .awareApplication]
  | .serviceUrl => .streamHandler :: (if feasible then [.ueApplication] else [])
  | .streamHandlerApi => [.streamHandler]

/-- A session started at M7 also gets an identifier from the handler, invoked at M11. -/
@[req "REQ-26501-4.1.3-010"]
theorem stream_handler_gets_id (how : Initiation) (f : Bool) :
    .streamHandler ∈ recipients how f := by
  cases how <;> simp [recipients]

/-! ## UE functions (clauses 4.2.1, 4.2.2, 4.3.1 and 4.3.2) -/

/-- What the Media Session Handler does, and how it may be launched. -/
@[req "REQ-26501-4.2.1-006" "REQ-26501-4.2.1-007" "REQ-26501-4.2.1-008" "REQ-26501-4.3.1-006"]
def sessionHandlerFunctions (d : Direction) (exposesApis : Bool) : List String :=
  ["communicate with the AF", "3GPP Service URL launch", "QoE metrics reporting"] ++
    (if d = .downlink then ["consumption reporting"] else []) ++
    (if exposesApis then ["APIs to the application"] else [])

/-- The uplink handler reports QoE metrics and no consumption. -/
@[req "REQ-26501-4.3.1-005"]
theorem uplink_no_consumption (a : Bool) :
    "consumption reporting" ∉ sessionHandlerFunctions .uplink a := by
  cases a <;> decide

/-- The functions of the Media Player: streaming or download for later, handling of the Media
Player Entries and their configuration, and optional DRM and service location features. -/
@[req "REQ-26501-4.2.1-009" "REQ-26501-4.2.1-010" "REQ-26501-4.2.1-011"]
structure PlayerFunctions where
  streaming : Bool := true
  download : Bool := true
  entryHandling : Bool := true
  drm : Bool := false
  serviceLocationSwitching : Bool := false
  steering : Bool := false
  parallelLocations : Bool := false

/-- The UE and the application may have subfunctions of their own; the application may use a
subset of the client's functions, duplicate them, and act on user input or remote control. -/
structure ApplicationProfile where
  ownFunctions : List String := []
  usedClientFunctions : List String := []
  remoteControl : Bool := false

@[req "REQ-26501-4.2.2-001" "REQ-26501-4.2.2-002" "REQ-26501-4.2.2-003" "REQ-26501-4.2.2-004"]
def ApplicationProfile.valid (p : ApplicationProfile) (client : List String) : Bool :=
  p.usedClientFunctions.all client.contains

@[req "REQ-26501-4.3.2-001" "REQ-26501-4.3.2-002" "REQ-26501-4.3.2-003"]
theorem subset_is_valid (client own : List String) (rc : Bool) :
    ({ ownFunctions := own, usedClientFunctions := client, remoteControl := rc } :
      ApplicationProfile).valid client = true := by
  simp [ApplicationProfile.valid]

/-- The two ways of Network Assistance that a client may support. -/
inductive AssistanceMethod where
  | afBased | anbr
  deriving DecidableEq, Repr

/-- Network Assistance is supported by the AF or by ANBR-based RAN signalling; interaction with
the AF is optional. -/
@[req "REQ-26501-4.2.2-007" "REQ-26501-4.2.2-008" "REQ-26501-4.3.2-004"]
def assistanceMethods (withAf : Bool) : List AssistanceMethod :=
  if withAf then [.afBased, .anbr] else [.anbr]

/-- The template is selected from what the stream handler reports about the media. -/
@[req "REQ-26501-4.2.2-005" "REQ-26501-4.3.2-005"]
def selectTemplate (suits : String → Bool) (templates : List String) : Option String :=
  templates.find? suits

/-- QoS parameters are monitored when the template configures monitoring and the client enables
it: exactly those listed. -/
@[req "REQ-26501-4.2.2-006" "REQ-26501-4.3.2-006"]
def monitoredParameters (templateConfig : Option (List String)) (enable : Bool) : List String :=
  if enable then templateConfig.getD [] else []

/-! ## Network side functions (clauses 4.2.1 and 4.3.1) -/

/-- The 5GMS AS may be realised by several hosts, such as a CDN; the Application Provider may
also host content outside the 5GMS System, reached at M13d. -/
@[req "REQ-26501-4.2.1-012" "REQ-26501-4.2.1-013" "REQ-26501-4.3.1-007"]
structure ContentOrigin where
  hosts : List String
  insideSystem : Bool := true

/-- An origin server hosts content at service locations, each of which may belong to an affinity
group. -/
@[req "REQ-26501-4.2.1-017"]
structure ServiceLocation where
  baseUrl : String
  affinityGroup : Option String := none
  deriving DecidableEq, Repr

/-- The AF may handle client data submitted by the AS at M3d and may be reached through a 3GPP
Service URL; several AFs may each expose some APIs. -/
@[req "REQ-26501-4.2.1-015" "REQ-26501-4.2.1-016" "REQ-26501-4.3.1-010"]
def afApis (handlesClientData : Bool) : List ReferencePoint :=
  [.m1, .m5] ++ (if handlesClientData then [.m3] else [])

/-- Several AFs may be deployed, each exposing some of the APIs: the AF to use is one that
exposes the wanted reference point. -/
@[req "REQ-26501-4.3.1-009"]
def afExposing (afs : List (String × List ReferencePoint)) (p : ReferencePoint) :
    Option String :=
  (afs.find? (fun a => a.2.contains p)).map (·.1)

/-! ## Features (clause 4.0) -/

/-- Delivery of content: live, or on demand with delivery outside real time and storage. -/
@[req "REQ-26501-4.0.1-001" "REQ-26501-4.0.1-002"]
inductive Timing where
  | live | onDemand | download
  deriving DecidableEq, Repr

/-- A Media Entry Point is an MPD, or another presentation description. -/
@[req "REQ-26501-4.0.1-003"]
inductive EntryFormat where
  | mpd | hlsPlaylist | supplement
  deriving DecidableEq, Repr

/-- A session may deliver several items, each with its own entry point. -/
@[req "REQ-26501-4.0.1-004"]
structure StreamingSession where
  items : List (String × EntryFormat)
  deriving Repr

/-- Provisioning Sessions of different systems may share an external service identifier, so that
one UE application works in all of them. -/
@[req "REQ-26501-4.0.1-005"]
def findByExternalId (sessions : List (String × String)) (external : String) : Option String :=
  (sessions.find? (·.1 == external)).map (·.2)

theorem same_id_any_system (e p₁ p₂ : String) :
    findByExternalId [(e, p₁)] e = some p₁ ∧ findByExternalId [(e, p₂)] e = some p₂ := by
  simp [findByExternalId]

/-- The options of content hosting. -/
@[req "REQ-26501-4.0.2-001" "REQ-26501-4.0.2-002" "REQ-26501-4.0.2-003" "REQ-26501-4.0.4-002"]
structure HostingOptions where
  cacheSeconds : Option Nat := none
  preparationTemplate : Option String := none
  serverCertificate : Option String := none

/-- Client data may be reported in band, as the media player is configured through an API. -/
@[req "REQ-26501-4.0.2-004" "REQ-26501-4.0.2-005" "REQ-26501-4.0.2-006"]
def inBandData (configured : Option (List String)) (data : List (String × String)) :
    List (String × String) :=
  match configured with
  | none => []
  | some keys => data.filter (fun p => keys.contains p.1)

/-- Publishing may also secure, cache and manipulate the uplinked content. -/
@[req "REQ-26501-4.0.3-001" "REQ-26501-4.0.3-002" "REQ-26501-4.0.3-003" "REQ-26501-4.0.4-003"]
structure PublishingOptions where
  serverCertificate : Option String := none
  cacheSeconds : Option Nat := none
  preparationTemplate : Option String := none

/-- The operations of content preparation. -/
@[req "REQ-26501-4.0.4-001"]
inductive Preparation where
  | encoding | transcoding | packaging | encryption | drm
  deriving DecidableEq, Repr

/-- Consumption and AF-based QoE reports may be exposed as events to subscribers. -/
@[req "REQ-26501-4.0.8-001" "REQ-26501-4.0.9-001"]
def exposedEvents {α : Type} (subscribed : Bool) (reports : List α) : List α :=
  if subscribed then reports else []

end FiveGLean.TS26501
