/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.229 clauses 8 to 10: SIP compression, IP-CAN and P-CSCF discovery, media control

SigComp at the UE and the P-CSCF, the access procedures of the UE (address and P-CSCF
acquisition, restoration, forked responses) and the media control methods of the AS, MRFC
and MRB.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## SigComp (clause 8) -/

/-- The two SIP entities that compress SIP. -/
inductive CompressionSide where
  | ue
  | pcscf
  deriving DecidableEq, Repr

/-- The access classes of the P-Access-Network-Info of the registration that matter for
compression. -/
inductive AccessClass where
  | legacy
  | eutranOrNr
  | other
  deriving DecidableEq, Repr

/-- What an entity supporting SigComp implements. -/
structure SigCompSupport where
  stateMemory : Nat
  sipDictionary : Bool
  nack : Bool := false
  presenceDictionary : Bool := false
  deriving DecidableEq, Repr

/-- The P-CSCF always, and the UE on the listed accesses, supports SigComp with at least
4096 bytes of state memory and the SIP dictionary; NACK and the presence dictionary are
optional. -/
@[req "REQ-24229-8.1.1-001" "REQ-24229-8.1.1-002"
  "REQ-24229-8.1.1-003"]
def sigCompRequired (side : CompressionSide) (access : AccessClass) : Bool :=
  side == .pcscf || access != .other

@[req "REQ-24229-8.1.1-004" "REQ-24229-8.1.1-005"
  "REQ-24229-8.1.1-010"]
def conforming (s : SigCompSupport) : Bool := 4096 ≤ s.stateMemory && s.sipDictionary

@[req "REQ-24229-8.2.1-001" "REQ-24229-8.2.1-002"
  "REQ-24229-8.2.1-003"]
theorem pcscf_always_requires (a : AccessClass) : sigCompRequired .pcscf a = true := rfl

@[req "REQ-24229-8.2.1-004" "REQ-24229-8.2.1-005"
  "REQ-24229-8.2.1-010"]
theorem conforming_memory (s : SigCompSupport) (h : conforming s = true) :
    4096 ≤ s.stateMemory ∧ s.sipDictionary = true := by
  simpa [conforming] using h

/-- The state of the compartment of one UE. -/
structure Compartment where
  secured : Bool := false
  created : Bool := false
  deriving DecidableEq, Repr

inductive CompartmentEvent where
  | securityEstablished
  | create
  | deregister
  deriving DecidableEq, Repr

/-- The compartment is only created once security exists and ends with the deregistration. -/
@[req "REQ-24229-8.1.1-006" "REQ-24229-8.1.1-007"
  "REQ-24229-8.1.1-008"]
def compartmentStep (c : Compartment) : CompartmentEvent → Compartment
  | .securityEstablished => { c with secured := true }
  | .create => if c.secured then { c with created := true } else c
  | .deregister => {}

@[req "REQ-24229-8.2.1-006" "REQ-24229-8.2.1-007"
  "REQ-24229-8.2.1-008"]
theorem compartment_needs_security (es : List CompartmentEvent) :
    (es.foldl compartmentStep {}).created = true →
      (es.foldl compartmentStep {}).secured = true := by
  suffices H : ∀ c : Compartment, (c.created = true → c.secured = true) →
      (es.foldl compartmentStep c).created = true →
      (es.foldl compartmentStep c).secured = true by
    exact H {} (by simp)
  induction es with
  | nil => exact fun c h => h
  | cons e es ih =>
    intro c h
    refine ih (compartmentStep c e) ?_
    cases e
    · simp [compartmentStep]
    · simp only [compartmentStep]; split <;> simp_all
    · simp [compartmentStep]

/-- State creations and announcements only for messages of a security association. -/
@[req "REQ-24229-8.1.1-009" "REQ-24229-8.2.1-009"]
def acceptsState (receivedInSa : Bool) : Bool := receivedInSa

/-- The first message is already compressed with the dictionary. -/
@[req "REQ-24229-8.1.1-011" "REQ-24229-8.1.1-012"
  "REQ-24229-8.2.1-011" "REQ-24229-8.2.1-012"]
def firstMessageDictionary (enabled : Bool) (presenceRole : Bool) : List String :=
  if enabled then "sip" :: (if presenceRole then ["presence"] else []) else []

/-- Towards the P-CSCF the UE compresses on the legacy accesses and not on E-UTRAN or NR. -/
@[req "REQ-24229-8.1.2-001" "REQ-24229-8.1.2-002"
  "REQ-24229-8.1.2-003"]
def ueCompresses : AccessClass → Option Bool
  | .legacy => some true
  | .eutranOrNr => some false
  | .other => none

/-- The UE decompresses what the P-CSCF compresses. -/
@[req "REQ-24229-8.1.3-001"]
def ueDecompresses (supports compressed : Bool) : Bool := supports && compressed

/-- Towards a UE that asks for it (RFC 3486) on a listed access, the P-CSCF compresses. -/
@[req "REQ-24229-8.2.2-001"]
def pcscfCompresses (ueWilling : Bool) : AccessClass → Bool
  | .other => false
  | _ => ueWilling

@[req "REQ-24229-8.2.3-001"]
def pcscfDecompresses (compressed : Bool) : Bool := compressed

/-! ## IP-CAN and P-CSCF discovery (clause 9.2) -/

/-- The ways to get P-CSCF addresses, freely chosen. -/
inductive PcscfDiscovery where
  | dhcpNames
  | dhcpAddresses
  | ipCanProcedure
  | preconfigured
  deriving DecidableEq, Repr

/-- What the UE has done before it talks to the IM CN subsystem. -/
structure UeAccess where
  connected : Bool := false
  address : Option String := none
  pcscfs : List String := []
  registered : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24229-9.2.1-001" "REQ-24229-9.2.1-002"
  "REQ-24229-9.2.1-003" "REQ-24229-9.2.1-005"]
def readyForIms (a : UeAccess) : Bool := a.connected && a.address.isSome && !a.pcscfs.isEmpty

/-- The IP address does not change while the UE is registered. -/
@[req "REQ-24229-9.2.1-004"]
def reassignAddress (a : UeAccess) (new : String) : UeAccess :=
  if a.registered then a else { a with address := some new }

theorem registered_keeps_address (a : UeAccess) (n : String) (h : a.registered = true) :
    (reassignAddress a n).address = a.address := by simp [reassignAddress, h]

/-- An address obtained otherwise is followed by a DHCP request of the configuration. -/
@[req "REQ-24229-9.2.1-006" "REQ-24229-9.2.1-007"]
def needsDhcpConfiguration (addressViaDhcp : Bool) : Bool := !addressViaDhcp

@[req "REQ-24229-9.2.1-008" "REQ-24229-9.2.1-009"
  "REQ-24229-9.2.1-010" "REQ-24229-9.2.1-011"]
def discoveryMethods : List PcscfDiscovery :=
  [.dhcpNames, .dhcpAddresses, .ipCanProcedure, .preconfigured]

/-- A DNS server address may also be requested. -/
@[req "REQ-24229-9.2.1-012"]
def requestsDns (wanted : Bool) : Bool := wanted

/-- On a handover keeping the IP address of an already bound contact, the P-CSCF addresses
are kept. -/
@[req "REQ-24229-9.2.1-013"]
def pcscfsAfterHandover (sameAddress bound : Bool) (old new : List String) : List String :=
  if sameAddress && bound then old else new

/-- P-CSCF monitoring for restoration: keep-alives or the IP-CAN procedure. -/
inductive Monitoring where
  | keepAlive
  | ipCanProcedure
  deriving DecidableEq, Repr

@[req "REQ-24229-9.2.2A-001" "REQ-24229-9.2.2A-002"
  "REQ-24229-9.2.2A-003"]
def restorationMonitoring (supported ipCanDetects : Bool) : List Monitoring :=
  if !supported then []
  else if ipCanDetects then [.keepAlive, .ipCanProcedure] else [.keepAlive]

/-- The early dialogs of a forked INVITE with their reserved resources. -/
abbrev Forks := List (Nat × Nat)

/-- A further provisional response reserves more resources only if needed. -/
@[req "REQ-24229-9.2.3-001" "REQ-24229-9.2.3-002"
  "REQ-24229-9.2.3-003"]
def additionalResources (reserved needed : Nat) : Nat := needed - reserved

/-- A 199 releases the resources of its early dialog. -/
@[req "REQ-24229-9.2.3-004"]
def release199 (dialog : Nat) (forks : Forks) : Forks := forks.filter (·.1 != dialog)

/-- The first 200 (OK) keeps only the resources of its dialog. -/
@[req "REQ-24229-9.2.3-005"]
def releaseOnOk (dialog : Nat) (forks : Forks) : Forks := forks.filter (·.1 == dialog)

theorem releaseOnOk_only (d : Nat) (f : Forks) : ∀ x ∈ releaseOnOk d f, x.1 = d := by
  intro x hx
  simpa using (List.mem_filter.mp hx).2

/-! ## Media control (clause 10) -/

/-- The methods by which an AS controls an MRFC. -/
inductive MediaControlMethod where
  | announcement4240
  | conference4240
  | voiceXml5552
  | controlChannel6230
  | ivr6231
  | conferencing6505
  | thirdParty4117
  deriving DecidableEq, Repr

/-- The media functions of the MRFC. -/
inductive MediaFunction where
  | announcements
  | voiceDialogs
  | interactiveVoice
  | adHocConference
  | transcoding
  | floorControl
  | sessionMessaging
  deriving DecidableEq, Repr

/-- The methods an AS or MRFC supporting a function chooses from. -/
def methodsFor : MediaFunction → List MediaControlMethod
  | .announcements => [.announcement4240, .voiceXml5552, .ivr6231]
  | .voiceDialogs => [.voiceXml5552]
  | .interactiveVoice => [.ivr6231, .controlChannel6230]
  | .adHocConference => [.conference4240, .conferencing6505]
  | .transcoding => [.conference4240, .conferencing6505, .thirdParty4117]
  | .floorControl => [.controlChannel6230]
  | .sessionMessaging => [.controlChannel6230]

/-- Which role an entity takes on the control channel. -/
inductive ControlRole where
  | client
  | server
  deriving DecidableEq, Repr

/-- The roles of media control: the AS is the client, the MRFC the server. -/
inductive MediaEntity where
  | applicationServer
  | mrfc
  deriving DecidableEq, Repr

@[req "REQ-24229-10.2.2.4-003" "REQ-24229-10.2.3.3-005"
  "REQ-24229-10.2.4.3-003"]
def controlRole : MediaEntity → ControlRole
  | .applicationServer => .client
  | .mrfc => .server

@[req "REQ-24229-10.3.2.4-004" "REQ-24229-10.3.3.3-006"
  "REQ-24229-10.3.4.3-003"]
theorem mrfc_is_server : controlRole .mrfc = .server := rfl

/-- A supporting entity implements one or more of the listed methods. -/
def supportsFunction (f : MediaFunction) (supported : List MediaControlMethod) : Bool :=
  (methodsFor f).any supported.contains

/-- Security and codec rules of TS 33.210 and the access specific specifications win. -/
@[req "REQ-24229-10.1-001" "REQ-24229-10.1-002"]
def precedence (access referenced : Option String) : Option String := access.or referenced

/-- An AS asking for charging or authorisation, or delegating scripts, uses the RFC 6230
control channel, as does the MRFC. -/
@[req "REQ-24229-10.2.1-001" "REQ-24229-10.2.1-002"
  "REQ-24229-10.2.1-003"]
def needsControlChannel (charging delegatedScripts : Bool) : Bool :=
  charging || delegatedScripts

@[req "REQ-24229-10.3.1-001" "REQ-24229-10.3.1-002"
  "REQ-24229-10.3.1-003"]
def mrfcNeedsControlChannel (charging delegatedScripts : Bool) : Bool :=
  needsControlChannel charging delegatedScripts

/-- The media server resource consumer interface of RFC 6917 is optional, in-line or query
mode. -/
@[req "REQ-24229-10.2.1-004" "REQ-24229-10.3.1-004"]
def mrbModes : List String := ["in-line", "query"]

/-! ### The lists of methods

Each of the AS and the MRFC that supports a function supports one of the listed methods. -/

@[req "REQ-24229-10.2.2.1-001" "REQ-24229-10.2.2.1-002"]
theorem support_needs_listed_method (f : MediaFunction) (l : List MediaControlMethod)
    (h : supportsFunction f l = true) : ∃ m ∈ methodsFor f, m ∈ l := by
  simpa [supportsFunction] using h

@[req "REQ-24229-10.2.2.1-003" "REQ-24229-10.2.2.1-004" "REQ-24229-10.2.2.1-005"]
theorem announcement_list :
    methodsFor .announcements = [.announcement4240, .voiceXml5552, .ivr6231] := rfl

/-- The MRFC chooses from the same list. -/
@[req "REQ-24229-10.3.2.1-001" "REQ-24229-10.3.2.1-002" "REQ-24229-10.3.2.1-003"]
theorem announcement_any_method (m : MediaControlMethod)
    (h : m ∈ methodsFor .announcements) : supportsFunction .announcements [m] = true := by
  simpa [supportsFunction] using h

@[req "REQ-24229-10.3.2.1-004" "REQ-24229-10.3.2.1-005"]
theorem announcement_other_methods :
    supportsFunction .announcements [.voiceXml5552] = true ∧
      supportsFunction .announcements [.ivr6231] = true ∧
      supportsFunction .announcements [] = false := ⟨rfl, rfl, rfl⟩

/-- Commands travel over Mr' or through the S-CSCF over ISC and Mr. -/
inductive CommandPath where
  | mrPrime
  | iscMr
  deriving DecidableEq, Repr

def commandPaths : List CommandPath := [.mrPrime, .iscMr]

/-- Prompts and scripts are provided over the Cr interface by the AS and fetched by the
MRFC. -/
@[req "REQ-24229-10.2.2.2-001" "REQ-24229-10.2.2.2-002"
  "REQ-24229-10.2.2.3-001" "REQ-24229-10.2.2.3-002"]
def promptInterface (direct : Bool) : String := if direct then "Cr" else "Cr via S-CSCF"

/-- Data is returned over Cr, over ISC or over Mr'. -/
@[req "REQ-24229-10.2.2.3-003" "REQ-24229-10.3.2.3-003"]
def dataReturnPaths : List String := ["Cr", "ISC", "Mr'"]

@[req "REQ-24229-10.3.2.2-001" "REQ-24229-10.3.2.2-002"
  "REQ-24229-10.3.2.3-001" "REQ-24229-10.3.2.3-002"]
def mrfcFetchesPrompt (voicexmlParameter : Option String) (fallback : String) : String :=
  voicexmlParameter.getD fallback

@[req "REQ-24229-10.2.2.4-001" "REQ-24229-10.2.2.4-002"
  "REQ-24229-10.3.2.4-001" "REQ-24229-10.3.2.4-002"]
theorem interactive_voice_uses_channel :
    supportsFunction .interactiveVoice [.controlChannel6230] = true ∧
    supportsFunction .interactiveVoice [.ivr6231] = true := ⟨rfl, rfl⟩

@[req "REQ-24229-10.3.2.4-003" "REQ-24229-10.3.3.3-005"
  "REQ-24229-10.3.4.3-002"]
def responsesInterface : String := "Cr"

@[req "REQ-24229-10.2.3.1-001" "REQ-24229-10.2.3.1-002"
  "REQ-24229-10.2.3.1-003" "REQ-24229-10.2.3.1-004"]
theorem conference_methods :
    methodsFor .adHocConference = [.conference4240, .conferencing6505] := rfl

@[req "REQ-24229-10.3.3.1-001" "REQ-24229-10.3.3.1-002"
  "REQ-24229-10.3.3.1-003" "REQ-24229-10.3.3.1-004"]
theorem conference_needs_listed (l : List MediaControlMethod)
    (h : supportsFunction .adHocConference l = true) :
    .conference4240 ∈ l ∨ .conferencing6505 ∈ l := by
  simpa [supportsFunction, methodsFor] using h

@[req "REQ-24229-10.2.3.2-001" "REQ-24229-10.3.3.2-001"]
def basicConferenceMethod : MediaControlMethod := .conference4240

/-- Floor control and session mode messaging conferences use the control channel, and the
MRFC may support the simulcast multiparty procedures of TS 26.114 annex S. -/
@[req "REQ-24229-10.2.3.3-001" "REQ-24229-10.2.3.3-002"
  "REQ-24229-10.2.3.3-003" "REQ-24229-10.2.3.3-004"]
theorem floor_and_messaging :
    methodsFor .floorControl = [.controlChannel6230] ∧
    methodsFor .sessionMessaging = [.controlChannel6230] := ⟨rfl, rfl⟩

@[req "REQ-24229-10.3.3.3-001" "REQ-24229-10.3.3.3-002"
  "REQ-24229-10.3.3.3-003" "REQ-24229-10.3.3.3-004"]
def mrfcMixing (simulcast : Bool) : List MediaControlMethod × Bool :=
  ([.conferencing6505, .controlChannel6230], simulcast)

/-- The transcoding methods of each entity: only the MRFC lists third party call control. -/
def transcodingMethods : MediaEntity → List MediaControlMethod
  | .applicationServer => [.conference4240, .conferencing6505]
  | .mrfc => [.conference4240, .conferencing6505, .thirdParty4117]

@[req "REQ-24229-10.2.4.1-001" "REQ-24229-10.2.4.1-002"
  "REQ-24229-10.2.4.1-003" "REQ-24229-10.2.4.1-004"]
theorem transcoding_methods_as :
    transcodingMethods .applicationServer = [.conference4240, .conferencing6505] := rfl

@[req "REQ-24229-10.3.4.1-001" "REQ-24229-10.3.4.1-002"
  "REQ-24229-10.3.4.1-003" "REQ-24229-10.3.4.1-004"]
theorem transcoding_methods_mrfc :
    transcodingMethods .applicationServer <+: transcodingMethods .mrfc ∧
      transcodingMethods .mrfc = methodsFor .transcoding := ⟨⟨[.thirdParty4117], rfl⟩, rfl⟩

@[req "REQ-24229-10.3.4.1-005" "REQ-24229-10.3.4.1-006"]
theorem transcoding_third_party :
    .thirdParty4117 ∈ transcodingMethods .mrfc ∧
      .thirdParty4117 ∉ transcodingMethods .applicationServer := by decide

@[req "REQ-24229-10.2.4.2-001" "REQ-24229-10.3.4.2-001"]
def basicTranscodingMethod : MediaControlMethod := .conference4240

@[req "REQ-24229-10.2.4.3-001" "REQ-24229-10.2.4.3-002"
  "REQ-24229-10.3.4.3-001"]
def transcodingChannel : List MediaControlMethod := [.conferencing6505, .controlChannel6230]

/-- The MRB supports the in-line unaware interface and may support the publish and consumer
interfaces of RFC 6917. -/
inductive MrbInterface where
  | inlineUnaware
  | publish
  | consumer
  deriving DecidableEq, Repr

@[req "REQ-24229-10.4-001" "REQ-24229-10.4-002"]
def mrbRequired : List MrbInterface := [.inlineUnaware]

@[req "REQ-24229-10.4-003" "REQ-24229-10.4-004"
  "REQ-24229-10.4-005"]
def mrbOptional : List MrbInterface := [.publish, .consumer]

end FiveGLean.TS24229
