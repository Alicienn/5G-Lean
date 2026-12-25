/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AnnexMtoS
import FiveGLean.TS33501.SbaAuthz
import FiveGLean.TS33501.SbaTls

/-!
# TS 33.501 annexes T to Z: edge computing, user consent, multicast and
broadcast, network data analytics, MSGin5G and AUN3 devices

The central result on consent is that once it is revoked an enforcement point
refuses further processing and the processing functions halt. AKMA (TS 33.535)
and the unicast ProSe security (TS 33.503) are not modelled here.
-/

namespace FiveGLean.TS33501

/-! ## Edge computing (annex T) -/

/-- How the L-PSA UPF exposes network information to a local AF. -/
inductive LocalExposure where
  | viaLocalNef
  | direct
  deriving DecidableEq, Repr

/-- The functions the network information passes through. -/
inductive ExposureNode where
  | lpsaUpf
  | localNef
  | localAf
  deriving DecidableEq, Repr

/-- Case 1: the L-PSA UPF exposes to the local AF through a local NEF. Case 2: directly. -/
@[req "REQ-33501-T.2-001" "REQ-33501-T.2-002"]
def localExposurePath : LocalExposure → List ExposureNode
  | .viaLocalNef => [.lpsaUpf, .localNef, .localAf]
  | .direct => [.lpsaUpf, .localAf]

/-- What the request of a local AF must pass: through a local NEF, the security of clause
12, that is mutual authentication with certificates and authorization by token; annex T
mandates nothing for the direct case. -/
@[req "REQ-33501-T.2-003"]
def localExposureAccepted (nefAllowed afAllowed : List String) (nef af : PeerCheck)
    (tokenValid : Bool) : LocalExposure → Bool
  | .viaLocalNef => nefServes (nefAfAuthentication nefAllowed afAllowed nef af) tokenValid
  | .direct => true

/-- The mechanisms on the interface to the local AF. -/
def localExposureProtection : LocalExposure → List Mechanism
  | .viaLocalNef => mandatory .nefAf
  | .direct => []

/-- DNS over TLS between the UE and the EASDF, or the V-EASDF when roaming: the
connection is authenticated and encrypted. -/
@[req "REQ-33501-T.3-001" "REQ-33501-T.4-001"]
theorem eas_discovery_over_tls :
    mandatory .ueEasdf = [.tls] ∧ Mechanism.tls.gives = .full := ⟨rfl, rfl⟩

/-- Whether the UE uses a DNS connection to the EASDF (or V-EASDF): it is DNS over TLS,
which encrypts, and the certificate of the server is valid and names the EASDF the UE has
the security information of. -/
def easDnsUsable (m : Mechanism) (server : PeerCheck) (easdf : String) : Bool :=
  (mandatory .ueEasdf).contains m && server.chainValid && server.certificateIdentity == easdf

/-- A DNS connection the UE uses is authenticated and encrypted. -/
theorem eas_dns_authenticated_and_encrypted (m : Mechanism) (server : PeerCheck)
    (easdf : String) (h : easDnsUsable m server easdf = true) :
    server.chainValid = true ∧ server.certificateIdentity = easdf ∧
      m.gives.confidentiality = true := by
  simp only [easDnsUsable, mandatory, Bool.and_eq_true, List.contains_eq_mem, List.mem_singleton,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨rfl, hc⟩, hi⟩ := h
  exact ⟨hc, hi, rfl⟩

/-- The UE sends a DNS query to the EASDF, or to the V-EASDF when roaming, only over a
connection that is authenticated and encrypted. -/
@[req "REQ-33501-T.3-002" "REQ-33501-T.4-002"]
def ueSendDnsQuery (m : Mechanism) (server : PeerCheck) (easdf : String)
    (query : List UInt8) : Option (Mechanism × List UInt8) :=
  let authenticated := server.chainValid && server.certificateIdentity == easdf
  let encrypted := m.gives.confidentiality
  if authenticated && encrypted then some (m, query) else none

/-- Properties of a protocol proposed for N6 delay measurement. -/
structure MeasurementProtocol where
  authentication : Bool
  integrity : Bool
  antiReplay : Bool
  confidentiality : Bool
  disclosedVulnerability : Bool
  blockedByOperator : Bool
  deriving DecidableEq, Repr

/-- Whether a protocol follows the recommendations of annex T (all of them are "should"),
`sensitive` when sensitive information is exchanged. -/
@[req "REQ-33501-T.5-004"]
def measurementUsable (p : MeasurementProtocol) (sensitive : Bool) : Bool :=
  p.authentication && p.integrity && p.antiReplay && (!sensitive || p.confidentiality) &&
    !p.disclosedVulnerability && !p.blockedByOperator

@[req "REQ-33501-T.5-006" "REQ-33501-T.5-007"]
theorem usable_measurement_protected (p : MeasurementProtocol) (s : Bool)
    (h : measurementUsable p s = true) :
    (s = true → p.confidentiality = true) ∧
      (p.authentication = true ∧ p.integrity = true ∧ p.antiReplay = true) ∧
      (p.disclosedVulnerability = false ∧ p.blockedByOperator = false) := by
  simp only [measurementUsable, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨ha, hi⟩, hr⟩, hc⟩, hv⟩, hb⟩ := h
  refine ⟨fun hs => ?_, ⟨ha, hi, hr⟩, hv, hb⟩
  rcases hc with hc | hc
  · simp [hs] at hc
  · exact hc

/-- A protocol that does not protect confidentiality is not used when sensitive information is
exchanged. -/
@[req "REQ-33501-T.5-005"]
theorem sensitive_measurement_needs_confidentiality (protocol : MeasurementProtocol)
    (usable : measurementUsable protocol (sensitive := true) = true) :
    protocol.confidentiality = true :=
  (usable_measurement_protected protocol true usable).1 rfl

/-! ## User consent (annex V) -/

/-- A user consent parameter: bound to the subscriber (SUPI or GPSI) and the
purpose of processing, granted or not, from the time it was given. -/
structure Consent where
  subscriber : String
  purpose : String
  granted : Bool
  since : Nat
  revokedAt : Option Nat := none
  deriving DecidableEq, Repr

/-- Consent is effective from the time it was given until it is revoked. -/
@[req "REQ-33501-V.2-006"]
def effective (now : Nat) (c : Consent) : Bool :=
  c.granted && c.since ≤ now && (c.revokedAt.map fun r => decide (now < r)).getD true

@[req "REQ-33501-V.3-005"]
theorem granted_effective_until_revoked (now : Nat) (c : Consent) (hg : c.granted = true)
    (hs : c.since ≤ now) (hr : c.revokedAt = none) : effective now c = true := by
  simp [effective, hg, hs, hr]

theorem revoked_not_effective (now t : Nat) (c : Consent) (h : c.revokedAt = some t)
    (ht : t ≤ now) : effective now c = false := by
  simp [effective, h, Nat.not_lt.mpr ht]

/-- The subscription data of the UDM/UDR. -/
structure UdmConsentData where
  consents : List Consent
  deriving DecidableEq, Repr

/-- An enforcement point retrieves the parameters of a subscriber from the
UDM. -/
@[req "REQ-33501-V.3-001"]
def udmRetrieveConsent (udm : UdmConsentData) (subscriber : String) : List Consent :=
  udm.consents.filter fun c => c.subscriber == subscriber

/-- A consent parameter is stored in the subscription data. -/
def udmStoreConsent (udm : UdmConsentData) (c : Consent) : UdmConsentData :=
  ⟨c :: udm.consents⟩

/-- What is stored as subscription data of the UDM/UDR is retrieved for its subscriber. -/
@[req "REQ-33501-V.2-002"]
theorem stored_consent_retrieved (udm : UdmConsentData) (c : Consent) :
    c ∈ udmRetrieveConsent (udmStoreConsent udm c) c.subscriber := by
  simp [udmRetrieveConsent, udmStoreConsent]

/-- Processing for a purpose is accepted only with an effective consent. -/
def mayProcess (now : Nat) (stored : List Consent) (subscriber purpose : String) : Bool :=
  stored.any fun c => c.subscriber == subscriber && c.purpose == purpose && effective now c

@[req "REQ-33501-V.3-002" "REQ-33501-V.2-003" "REQ-33501-V.2-004" "REQ-33501-V.2-005"]
theorem processing_needs_grant (now : Nat) (l : List Consent) (s p : String)
    (h : mayProcess now l s p = true) :
    ∃ c ∈ l, c.subscriber = s ∧ c.purpose = p ∧ c.granted = true := by
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
  simp only [effective, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨c, hc, h.1.1, h.1.2, h.2.1.1⟩

/-- The enforcement point determines the purpose first: the one implied by the
service request, else the one it asks for; without a purpose it denies. -/
@[req "REQ-33501-V.3-003" "REQ-33501-V.3-004"]
def enforceConsent (now : Nat) (udm : UdmConsentData) (subscriber : String)
    (implicitPurpose : Option String) (askPurpose : Unit → Option String) : Bool :=
  match implicitPurpose.or (askPurpose ()) with
  | some p => mayProcess now (udmRetrieveConsent udm subscriber) subscriber p
  | none => false

theorem unknown_purpose_refused (now : Nat) (u : UdmConsentData) (s : String) :
    enforceConsent now u s none (fun _ => none) = false := rfl

/-- A later revocation never postpones an earlier one, so consent cannot become
effective again. -/
def revokeConsent (t : Nat) (subscriber purpose : String) (stored : List Consent) : List Consent :=
  stored.map fun c =>
    if c.subscriber == subscriber && c.purpose == purpose then
      { c with revokedAt := some (match c.revokedAt with | some r => min r t | none => t) }
    else c

@[req "REQ-33501-V.4-003"]
theorem revocation_stops_processing (t now : Nat) (s p : String) (l : List Consent)
    (h : t ≤ now) : mayProcess now (revokeConsent t s p l) s p = false := by
  simp only [mayProcess, revokeConsent, List.any_map, List.any_eq_false, Function.comp]
  intro c _
  by_cases hc : (c.subscriber == s && c.purpose == p) = true
  · rw [ite_eq_left hc]
    cases c.revokedAt <;> simp [effective] <;> omega
  · rw [ite_eq_right hc]
    simp only [Bool.and_eq_true] at hc ⊢
    exact fun hh => hc hh.1

/-- The NFs that subscribe to the UDM for changes: the enforcement point and
each consumer NF that the enforcement point does not track and inform. -/
@[req "REQ-33501-V.4-001" "REQ-33501-V.4-002"]
def udmChangeSubscribers (enforcementPoint : String) (consumers tracked : List String) :
    List String :=
  enforcementPoint :: consumers.filter fun c => !tracked.contains c

/-- On revocation the enforcement point informs the consumer NFs it tracks. -/
@[req "REQ-33501-V.4-004"]
def informedByEnforcement (consumers tracked : List String) : List String :=
  consumers.filter tracked.contains

theorem every_consumer_learns (e : String) (consumers tracked : List String) (c : String)
    (h : c ∈ consumers) :
    c ∈ udmChangeSubscribers e consumers tracked ∨ c ∈ informedByEnforcement consumers tracked := by
  cases ht : tracked.contains c
  · left
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, by simp_all⟩)
  · right
    exact List.mem_filter.mpr ⟨h, ht⟩

/-- What a local policy or a legal constraint asks to do with the data. -/
inductive DataDisposition where
  | delete
  | quarantine
  | retain
  deriving DecidableEq, Repr

/-- An item of data processing: subscriber and purpose. -/
abbrev ProcessingKey := String × String

/-- What a processing NF does and holds. -/
structure ConsentProcessor where
  processing : List ProcessingKey
  collecting : List ProcessingKey
  data : List (ProcessingKey × DataDisposition)
  deriving DecidableEq, Repr

/-- On notification of a revocation the NF halts processing and collection, and
handles the data as local policy says. -/
@[req "REQ-33501-V.4-005"]
def haltOnRevocation (policy : DataDisposition) (k : ProcessingKey) (x : ConsentProcessor) :
    ConsentProcessor :=
  { processing := x.processing.filter (· != k)
    collecting := x.collecting.filter (· != k)
    data := match policy with
      | .delete => x.data.filter (·.1 != k)
      | d => x.data.map fun e => if e.1 == k then (e.1, d) else e }

/-- On revocation the data of the revoked consent is deleted, or kept marked as quarantined or
as temporarily retained, as the local policy says. -/
@[req "REQ-33501-V.4-006"]
theorem revoked_data_is_deleted_quarantined_or_retained (key : ProcessingKey)
    (processor : ConsentProcessor) :
    (haltOnRevocation .delete key processor).data = processor.data.filter (·.1 != key) ∧
      (haltOnRevocation .quarantine key processor).data =
        processor.data.map (fun item => if item.1 == key then (item.1, .quarantine) else item) ∧
      (haltOnRevocation .retain key processor).data =
        processor.data.map (fun item => if item.1 == key then (item.1, .retain) else item) :=
  ⟨rfl, rfl, rfl⟩

theorem revocation_halts (p : DataDisposition) (k : ProcessingKey) (x : ConsentProcessor) :
    k ∉ (haltOnRevocation p k x).processing ∧ k ∉ (haltOnRevocation p k x).collecting := by
  simp [haltOnRevocation]

/-! ## Multicast and broadcast services (annex W) -/

/-- UP security on the air interface for MBS data: off with the 5GC shared
delivery method, to avoid redundant protection. -/
def mbsUuSecurity (sharedDelivery : Bool) (activation : UpActivation) : UpActivation :=
  if sharedDelivery then ⟨false, false⟩ else activation

/-- With the 5GC shared delivery method neither integrity nor confidentiality protection is
activated between the UE and the RAN. -/
@[req "REQ-33501-W.4.1.1-001"]
theorem shared_mbs_delivery_deactivates_air_interface_security (activation : UpActivation) :
    mbsUuSecurity (sharedDelivery := true) activation =
      { integrity := false, confidentiality := false } := rfl

/-- The multicast session security context. -/
structure MbsContext where
  sessionId : Nat
  mskId : Nat
  msk : Octets
  mtkId : Nat
  mtk : Octets
  deriving DecidableEq, Repr

inductive MbsMessage where
  | mskToMbSmf (session mskId : Nat) (msk : Octets)
  | mskToMbstf (session mskId : Nat) (msk : Octets) (lifetime : Option Nat)
  | mtkMulticast (mtkId : Nat) (protectedMtk : Octets)
  | mtkToMbsf (session mtkId : Nat) (mtk : Octets)
  | sessionUpdate (session : Nat)
  | keyUpdateRequest (session : Nat)
  deriving DecidableEq, Repr

/-- If protection applies, at session creation the MBSF generates the MSK and
its key ID, takes the MTK of the MBSTF, and distributes the MSK to the MB-SMF
and, possibly with its lifetime, to the MBSTF. -/
@[req "REQ-33501-W.4.1.2-001" "REQ-33501-W.4.1.2-003" "REQ-33501-W.4.1.2-007"]
def mbsfCreate (protect : Bool) (session mskId : Nat) (msk : Octets) (lifetime : Option Nat)
    (mtkOfMbstf : Octets) : Option (MbsContext × List MbsMessage) :=
  if protect then
    some (⟨session, mskId, msk, 1, mtkOfMbstf⟩,
      [.mskToMbSmf session mskId msk, .mskToMbstf session mskId msk lifetime])
  else none

/-- A new MTK is multicast only protected under the MSK (TS 33.246) and is
given to the MBSF. -/
@[req "REQ-33501-W.4.1.2-005" "REQ-33501-W.4.1.2-006" "REQ-33501-W.4.1.2-017"]
def mbstfNewMtk (protect : Octets → Octets → Octets) (c : MbsContext) (mtk : Octets) :
    MbsContext × List MbsMessage :=
  ({ c with mtkId := c.mtkId + 1, mtk },
    [.mtkMulticast (c.mtkId + 1) (protect c.msk mtk), .mtkToMbsf c.sessionId (c.mtkId + 1) mtk])

/-- The MBSTF generates a new MTK when the security policy of the MBS session calls for
one; otherwise it keeps the current one. -/
@[req "REQ-33501-W.4.1.2-004"]
def mbstfRenewOnPolicy (policyCallsForNewMtk : Bool) (protect : Octets → Octets → Octets)
    (c : MbsContext) (mtk : Octets) : MbsContext × List MbsMessage :=
  if policyCallsForNewMtk then mbstfNewMtk protect c mtk else (c, [])

theorem mtk_id_increases (p : Octets → Octets → Octets) (c : MbsContext) (m : Octets) :
    c.mtkId < (mbstfNewMtk p c m).1.mtkId := by simp [mbstfNewMtk]

/-- The context received from the MB-SMF, for an authorized UE. -/
def smfModificationContext (fromMbSmf : Option MbsContext) (ueAuthorized : Bool) :
    Option MbsContext :=
  fromMbSmf.filter fun _ => ueAuthorized

/-- The PDU Session Modification Command, whose N1 SM container goes to the UE. -/
structure MbsModificationCommand where
  securityContext : Option MbsContext
  deriving DecidableEq, Repr

/-- The SMF provides the security context it received from the MB-SMF in the N1 SM
container of the PDU Session Modification Command, if the UE is authorized to use the
multicast service. -/
def smfModificationCommand (fromMbSmf : Option MbsContext) (ueAuthorized : Bool) :
    MbsModificationCommand :=
  ⟨smfModificationContext fromMbSmf ueAuthorized⟩

/-- The command carries the security context when it was received from the MB-SMF and the
UE is authorized to use the multicast service, and none otherwise. -/
@[req "REQ-33501-W.4.1.2-008"]
theorem smf_provides_mbs_context_to_authorized_ue (context : MbsContext) :
    (smfModificationCommand (fromMbSmf := some context)
        (ueAuthorized := true)).securityContext = some context ∧
      (smfModificationCommand (fromMbSmf := some context)
        (ueAuthorized := false)).securityContext = none ∧
      ∀ ueAuthorized, (smfModificationCommand (fromMbSmf := none)
        ueAuthorized).securityContext = none := ⟨rfl, rfl, fun _ => rfl⟩

/-- The UE takes a new MTK from an MTK message it can open and sends nothing
back, whether it can open it or not. -/
@[req "REQ-33501-W.4.1.2-018"]
def ueOnMtk (opens : Octets → Octets → Option Octets) (c : MbsContext) :
    MbsMessage → MbsContext × Option MbsMessage
  | .mtkMulticast i w =>
    match opens c.msk w with
    | some mtk => ({ c with mtkId := i, mtk }, none)
    | none => (c, none)
  | _ => (c, none)

theorem ue_never_replies (o : Octets → Octets → Option Octets) (c : MbsContext)
    (m : MbsMessage) : (ueOnMtk o c m).2 = none := by
  cases m <;> simp only [ueOnMtk]
  split <;> rfl

/-- The UE processes protected MBS traffic with the MTK of its security context. -/
def ueMbsTraffic (unprotect : Octets → Octets → Option Octets) (c : MbsContext)
    (data : Octets) : Option Octets :=
  unprotect c.mtk data

/-- The UE processes the traffic with the MTK of the received context until an MTK update
that it can open arrives over the user plane, and with the new MTK from then on. -/
@[req "REQ-33501-W.4.1.2-009"]
theorem ue_mtk_until_update (opens unprotect : Octets → Octets → Option Octets)
    (c : MbsContext) (m : MbsMessage) (data : Octets) :
    ueMbsTraffic unprotect (ueOnMtk opens c m).1 data =
      match m with
      | .mtkMulticast _ w => unprotect ((opens c.msk w).getD c.mtk) data
      | _ => unprotect c.mtk data := by
  cases m <;> simp only [ueOnMtk, ueMbsTraffic]
  split <;> simp [*]

/-- The MB-SMF may trigger an MSK update on request of the application server or
on local policy, for example the end of the key lifetime. -/
@[req "REQ-33501-W.4.1.2-010"]
def mskUpdateDue (asRequest : Bool) (now : Nat) (expiry : Option Nat) : Bool :=
  asRequest || (expiry.map fun e => decide (e ≤ now)).getD false

/-- The new MSK goes with the session ID and its key ID to the MB-SMF, which
triggers the session update, and to the MBSTF. -/
@[req "REQ-33501-W.4.1.2-011" "REQ-33501-W.4.1.2-012"]
def mbsfUpdateMsk (c : MbsContext) (msk : Octets) (lifetime : Option Nat) :
    MbsContext × List MbsMessage :=
  ({ c with mskId := c.mskId + 1, msk },
    [.mskToMbSmf c.sessionId (c.mskId + 1) msk, .sessionUpdate c.sessionId,
      .mskToMbstf c.sessionId (c.mskId + 1) msk lifetime])

/-- What the MBSF sends the MB-SMF when the MB-SMF asks for the key of a session. -/
def mbsfOnMbSmfMskRequest (context : MbsContext) : MbsMessage :=
  .mskToMbSmf context.sessionId context.mskId context.msk

/-- The MBSF gives the MB-SMF the MSK when the MB-SMF asks for it, and sends it a new MSK when
one is generated. -/
@[req "REQ-33501-W.4.1.2-002"]
theorem mbsf_distributes_msk_to_mbsmf_on_pull_and_push (context : MbsContext) (newMsk : Octets)
    (lifetime : Option Nat) :
    mbsfOnMbSmfMskRequest context =
        .mskToMbSmf context.sessionId context.mskId context.msk ∧
      .mskToMbSmf context.sessionId (context.mskId + 1) newMsk ∈
        (mbsfUpdateMsk context newMsk lifetime).2 := by
  simp [mbsfOnMbSmfMskRequest, mbsfUpdateMsk]

/-- An MBSTF without a valid MSK may request one; the request names the MBS
session. -/
@[req "REQ-33501-W.4.1.2-013"]
def mbstfKeyRequest (session : Nat) (now : Nat) (msk : Option (Option Nat)) : Option MbsMessage :=
  match msk with
  | some none => none
  | some (some expiry) => if now < expiry then none else some (.keyUpdateRequest session)
  | none => some (.keyUpdateRequest session)

/-- The MBSF or MB-SMF may trigger an MTK update on a change of the
authorization information or on local policy. -/
@[req "REQ-33501-W.4.1.2-014"]
def mtkUpdateDue (authorizationChanged : Bool) (now : Nat) (expiry : Option Nat) : Bool :=
  authorizationChanged || (expiry.map fun e => decide (e ≤ now)).getD false

/-- The MTK update the MBSF or MB-SMF may trigger to the MBSTF, on a change of the
authorization information or on local policy: the key update request names the MBS
session. -/
@[req "REQ-33501-W.4.1.2-015" "REQ-33501-W.4.1.2-016"]
def mtkUpdateRequest (session : Nat) (authorizationChanged : Bool) (now : Nat)
    (expiry : Option Nat) : Option MbsMessage :=
  if mtkUpdateDue authorizationChanged now expiry then some (.keyUpdateRequest session)
  else none

/-- The user identity the AAnF gives the MBSSF. -/
inductive MbsUserId where
  | impi (value : String)
  | gpsi (value : String)
  deriving DecidableEq, Repr

structure MbsAuthorizationRequest where
  userId : MbsUserId
  services : List String
  deriving DecidableEq, Repr

/-- The MBSSF authorizes on its local configuration if there is one, else it
asks the UDM with the user identity and the service identifiers. -/
@[req "REQ-33501-W.4.1.3-001" "REQ-33501-W.4.1.3-002" "REQ-33501-W.4.1.3-003"]
def mbssfAuthorize (localConfig : Option (MbsUserId → String → Bool))
    (askUdm : MbsAuthorizationRequest → Bool) (userFromAanf : MbsUserId)
    (services : List String) : Bool :=
  match localConfig with
  | some allowed => services.all (allowed userFromAanf)
  | none => askUdm ⟨userFromAanf, services⟩

structure MbsProtectionDescription where
  controlPlane : Bool
  userPlane : Bool
  gba : Bool
  akma : Bool
  deriving DecidableEq, Repr

/-- The service protection description of the Service Announcement. It may indicate the
procedures the network supports, control plane or user plane, or leave that out. -/
@[req "REQ-33501-W.4.2-002"]
def mbsProtectionDescription (indicate netControlPlane netUserPlane netGba netAkma : Bool) :
    MbsProtectionDescription :=
  if indicate then
    ⟨netControlPlane, netUserPlane, netUserPlane && netGba, netUserPlane && netAkma⟩
  else ⟨false, false, false, false⟩

/-- When the description indicates the user plane procedure, it also says which of GBA and
AKMA the network supports. -/
@[req "REQ-33501-W.4.2-003"]
theorem user_plane_description_names_gba_akma (i cp up gba akma : Bool)
    (h : (mbsProtectionDescription i cp up gba akma).userPlane = true) :
    (mbsProtectionDescription i cp up gba akma).gba = gba ∧
      (mbsProtectionDescription i cp up gba akma).akma = akma := by
  cases i <;> simp_all [mbsProtectionDescription]

/-! ## Network automation (annex X) -/

/-- The token request of an NF service consumer for the services of the DCCF. -/
@[req "REQ-33501-X.1-001"]
def dccfTokenRequest (consumerId consumerType service : String) : TokenRequest :=
  { consumerId, consumerType, scope := [service], producerType := "DCCF" }

/-- When the certificate matches the request and the consumer is authorized, the NRF
generates the access token for the DCCF's services, with the consumer as subject. -/
@[req "REQ-33501-X.1-002"]
theorem dccf_token_generated (nrf : String) (now l : Nat) (authorized : TokenRequest → Bool)
    (cert : NfCertificate) (i t s : String)
    (hc : matchesCertificate cert (dccfTokenRequest i t s) = true)
    (ha : authorized (dccfTokenRequest i t s) = true) :
    ∃ tok, nrfGrant nrf now l authorized cert (dccfTokenRequest i t s) = some tok ∧
      tok.subject = i ∧ tok.audienceType = "DCCF" := by
  unfold nrfGrant
  rw [hc, ha]
  exact ⟨_, rfl, rfl, rfl⟩

theorem dccf_token_after_check (nrf : String) (now l : Nat) (authorized : TokenRequest → Bool)
    (cert : NfCertificate) (i t s : String) (tok : AccessToken)
    (h : nrfGrant nrf now l authorized cert (dccfTokenRequest i t s) = some tok) :
    authorized (dccfTokenRequest i t s) = true ∧ tok.audienceType = "DCCF" ∧ tok.subject = i := by
  obtain ⟨ha, rfl⟩ := nrfGrant_some nrf now l authorized cert _ tok h
  exact ⟨ha, rfl, rfl⟩

/-- The request to the DCCF carries the token and a CCA of the consumer. -/
structure DccfRequest where
  request : AuthorizedRequest
  cca : Cca

@[req "REQ-33501-X.1-003"]
def consumerDccfRequest (sign : CertRef → CcaClaims → List UInt8) (certificate : CertRef)
    (nfInstance : String) (now lifetime : Nat) (audience : List String)
    (token : SignedToken) : DccfRequest :=
  ⟨⟨token, true⟩, makeCca sign certificate nfInstance now lifetime audience⟩

/-- The NRF checks that the consumer and the DCCF may both access the producers
and that the DCCF may ask on behalf of the consumer. -/
@[req "REQ-33501-X.1-005"]
def nrfAuthorizeProxy (producers : List NfProfile) (policy : TokenRequest → Bool)
    (mayActFor : String → String → Bool) (consumer dccf : TokenRequest) : Bool :=
  nrfAuthorize producers policy consumer && nrfAuthorize producers policy dccf &&
    mayActFor dccf.consumerId consumer.consumerId

/-- The token request an NF sends to the NRF for a service of the analytics function,
whether to request analytics or to provide analytics data to it. -/
def analyticsTokenRequest (consumerId consumerType service : String) : TokenRequest :=
  { consumerId, consumerType, scope := [service], producerType := "NWDAF" }

/-- What an NF does with a service of an analytics function. -/
inductive AnalyticsUse where
  | requestAnalytics
  | provideAnalyticsData
  deriving DecidableEq, Repr

/-- An NF requests analytics, or provides analytics data, only with an access token that it
obtained from the NRF. -/
@[req "REQ-33501-X.1-015"]
def nfAnalyticsExchange (nrfAccessToken : TokenRequest → Option AccessToken)
    (consumerId consumerType service : String) (use : AnalyticsUse) :
    Option (AnalyticsUse × AccessToken) :=
  let obtained := nrfAccessToken (analyticsTokenRequest consumerId consumerType service)
  match use with
  | .requestAnalytics => obtained.map fun token => (.requestAnalytics, token)
  | .provideAnalyticsData => obtained.map fun token => (.provideAnalyticsData, token)

/-- A request is executed only with a token whose protection by the NRF verifies. -/
theorem analytics_needs_token (p : TokenProtector) (e : VerifyEnv) (r : AuthorizedRequest)
    (h : serveRequest p e r = .executed) : p.verify r.token.claims r.token.value = true := by
  unfold serveRequest at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have := valid_implies_check _ _ hc.2 .integrity
    simpa [checkResult] using this
  · simp at h

/-- To whom the NF service producer sends the data it was asked for. -/
inductive DataRecipient where
  | dccf
  | mfaf
  deriving DecidableEq, Repr

/-- After it has executed the request, the producer gives the data to the DCCF, or to the
MFAF when notifications go through the messaging framework. -/
def producerDelivers (answer : ServiceAnswer) (viaMfaf : Bool) (data : Octets) :
    Option (DataRecipient × Octets) :=
  match answer with
  | .executed => some (if viaMfaf then .mfaf else .dccf, data)
  | .oauthError => none

/-- The requested data goes to the DCCF. -/
@[req "REQ-33501-X.1-007"]
theorem producer_delivers_to_dccf (data : Octets) :
    producerDelivers .executed false data = some (.dccf, data) := rfl

/-- With notifications through the messaging framework, the requested data goes to the
MFAF. -/
@[req "REQ-33501-X.1-009"]
theorem producer_delivers_to_mfaf (data : Octets) :
    producerDelivers .executed true data = some (.mfaf, data) := rfl

/-- The configuration message the DCCF sends to the MFAF. -/
structure MfafConfigure where
  accessTokenDccf : SignedToken

@[req "REQ-33501-X.1-008"]
def dccfMfafConfigure (accessTokenDccf : SignedToken) : MfafConfigure := ⟨accessTokenDccf⟩

/-- Data through the messaging framework, and the interfaces of the MFAF, are
protected by the mechanism of the service based architecture. -/
theorem mfaf_protected_as_sba : mandatory .mfaf = [.tls] ∧ Mechanism.tls.gives = .full :=
  ⟨rfl, rfl⟩

/-- The messaging framework uses TLS, the mechanism of the service based architecture, which
gives integrity, confidentiality and replay protection. -/
@[req "REQ-33501-X.1-010" "REQ-33501-X.1-011"]
theorem messaging_framework_is_integrity_confidentiality_and_replay_protected :
    mandatory .mfaf = [.tls] ∧
      Mechanism.tls.gives =
        { integrity := true, confidentiality := true, antiReplay := true } :=
  ⟨rfl, rfl⟩

/-- When the vPLMN and hPLMN are under the same regulation the NWDAF is the
enforcement point for user consent. -/
@[req "REQ-33501-X.7-002"]
def nwdafAnalyses (sameRegulation otherEnforcement : Bool) (now : Nat) (udm : UdmConsentData)
    (subscriber purpose : String) : Bool :=
  if sameRegulation then enforceConsent now udm subscriber (some purpose) (fun _ => none)
  else otherEnforcement

theorem nwdaf_enforces (now : Nat) (u : UdmConsentData) (s p : String) (o : Bool)
    (h : nwdafAnalyses true o now u s p = true) :
    mayProcess now (udmRetrieveConsent u s) s p = true := by
  simpa [nwdafAnalyses, enforceConsent] using h

/-- An ML model consumer on whose behalf a request is made. -/
structure MlModelConsumer where
  nfInstanceId : String
  vendorId : String
  deriving DecidableEq, Repr

/-- The analytics related parameters of token requests and claims. -/
structure AnalyticsScope where
  analyticsIds : List Nat := []
  vflIndicator : Option String := none
  afId : Option String := none
  onBehalfOf : Option MlModelConsumer := none
  deriving DecidableEq, Repr

structure AnalyticsTokenRequest where
  base : TokenRequest
  scope : AnalyticsScope

structure AnalyticsToken where
  base : AccessToken
  scope : AnalyticsScope

/-- The NRF of the producer checks, besides the usual authorization, that each
requested Analytics ID may be obtained by the consumer PLMN; the token may
contain them. -/
@[req "REQ-33501-X.8.1-001" "REQ-33501-X.8.2.2-001" "REQ-33501-X.8.2.2-002"
  "REQ-33501-X.8.2.2-003"]
def analyticsGrant (nrf : String) (now lifetime : Nat) (authorized : TokenRequest → Bool)
    (allowed : Option String → Nat → Bool) (cert : NfCertificate) (q : AnalyticsTokenRequest) :
    Option AnalyticsToken :=
  if q.scope.analyticsIds.all (allowed q.base.consumerPlmn) then
    (nrfGrant nrf now lifetime authorized cert q.base).map fun t => ⟨t, q.scope⟩
  else none

/-- The claims hold the requested parameters, all of them allowed. -/
@[req "REQ-33501-X.9-001" "REQ-33501-X.9-002"]
theorem analytics_claims (n : String) (now l : Nat) (a : TokenRequest → Bool)
    (al : Option String → Nat → Bool) (c : NfCertificate) (q : AnalyticsTokenRequest)
    (t : AnalyticsToken) (h : analyticsGrant n now l a al c q = some t) :
    t.scope = q.scope ∧ ∀ i ∈ t.scope.analyticsIds, al q.base.consumerPlmn i = true := by
  unfold analyticsGrant at h
  split at h
  · rename_i ha
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl, List.all_eq_true.mp ha⟩
  · simp at h

/-- The token carries the VFL interoperability indicator, the Analytics IDs and the AF ID of
the request. -/
@[req "REQ-33501-X.12.2.2-004"]
theorem token_claims_carry_indicator_analytics_id_and_af_id (nrf : String) (now lifetime : Nat)
    (authorized : TokenRequest → Bool) (allowed : Option String → Nat → Bool)
    (certificate : NfCertificate) (request : AnalyticsTokenRequest) (token : AnalyticsToken)
    (granted : analyticsGrant nrf now lifetime authorized allowed certificate request =
      some token) :
    token.scope.vflIndicator = request.scope.vflIndicator ∧
      token.scope.analyticsIds = request.scope.analyticsIds ∧
      token.scope.afId = request.scope.afId := by
  rw [(analytics_claims _ _ _ _ _ _ _ _ granted).1]
  exact ⟨rfl, rfl, rfl⟩

/-- The operator's handling of analytics for a consumer PLMN. -/
inductive RoamingHandling where
  | asIs
  | anonymize
  | restrict
  | desensitize
  deriving DecidableEq, Repr

/-- The roaming entry NWDAF producer: the analytics allowed per PLMN are
pre-configured, and so is their handling. -/
structure RoamingNwdafp where
  allowed : List (String × Nat)
  handling : String → Nat → RoamingHandling

/-- The NWDAFp verifies the token, the visited PLMN ID and that the analytics is
exposed to that PLMN, and applies its security policy for the PLMN. -/
@[req "REQ-33501-X.8.2.1-001" "REQ-33501-X.8.2.1-003" "REQ-33501-X.8.2.1-004"]
def roamingNwdafServe (p : RoamingNwdafp) (env : VerifyEnv) (visitedPlmn : String)
    (t : AnalyticsToken) (analyticsId : Nat) : Option RoamingHandling :=
  if tokenValid env t.base && t.base.consumerPlmn == some visitedPlmn &&
      p.allowed.contains (visitedPlmn, analyticsId) then
    some (p.handling visitedPlmn analyticsId)
  else none

/-- The answer of the NWDAFp: with token based authorization the NWDAFc needs an access
token of this PLMN; without it the pre-configured policies alone decide. -/
def roamingNwdafAnswer (p : RoamingNwdafp) (env : VerifyEnv) (visitedPlmn : String)
    (tokenBased : Bool) (token : Option AnalyticsToken) (analyticsId : Nat) :
    Option RoamingHandling :=
  if tokenBased then token.bind (roamingNwdafServe p env visitedPlmn · analyticsId)
  else if p.allowed.contains (visitedPlmn, analyticsId) then
    some (p.handling visitedPlmn analyticsId)
  else none

/-- With token based authorization the service is consumed only with an acquired token;
without it an allowed request is served with no token. -/
theorem roaming_token_when_token_based (p : RoamingNwdafp) (env : VerifyEnv) (v : String)
    (i : Nat) :
    roamingNwdafAnswer p env v true none i = none ∧
      ((v, i) ∈ p.allowed →
        roamingNwdafAnswer p env v false none i = some (p.handling v i)) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [roamingNwdafAnswer, h]

/-- With token based authorization the NWDAFc is served only when it has acquired an access
token, one that verifies at the producer PLMN and names the PLMN of the NWDAFc. -/
@[req "REQ-33501-X.8.2.1-002"]
theorem nwdafc_needs_acquired_token (p : RoamingNwdafp) (env : VerifyEnv) (v : String)
    (i : Nat) :
    roamingNwdafAnswer p env v (tokenBased := true) (token := none) i = none ∧
      ∀ (acquired : AnalyticsToken) (r : RoamingHandling),
        roamingNwdafAnswer p env v (tokenBased := true) (token := some acquired) i = some r →
          tokenValid env acquired.base = true ∧ acquired.base.consumerPlmn = some v := by
  refine ⟨rfl, fun t r h => ?_⟩
  change roamingNwdafServe p env v t i = some r at h
  unfold roamingNwdafServe at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1.1, hc.1.2⟩
  · simp at h

@[req "REQ-33501-X.8.2.2-004"]
theorem roaming_served_by_policy (p : RoamingNwdafp) (e : VerifyEnv) (v : String)
    (t : AnalyticsToken) (i : Nat) (r : RoamingHandling)
    (h : roamingNwdafServe p e v t i = some r) :
    r = p.handling v i ∧ t.base.consumerPlmn = some v ∧ (v, i) ∈ p.allowed := by
  unfold roamingNwdafServe at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hc
    exact ⟨(Option.some.inj h).symm, hc.1.2, hc.2⟩
  · simp at h

/-- A request for ML models on behalf of another consumer names it in the token
request. -/
def mlModelTokenRequest (q : TokenRequest) (other : Option MlModelConsumer) :
    AnalyticsTokenRequest :=
  ⟨q, { onBehalfOf := other }⟩

/-- A token request made on behalf of another ML model consumer names its NF instance ID and
its Vendor ID. -/
@[req "REQ-33501-X.10-001"]
theorem model_token_request_names_instance_and_vendor_of_consumer (request : TokenRequest)
    (nfInstanceId vendorId : String) :
    (mlModelTokenRequest request
        (other := some { nfInstanceId := nfInstanceId, vendorId := vendorId })).scope.onBehalfOf =
      some { nfInstanceId := nfInstanceId, vendorId := vendorId } := rfl

/-- The Nnwdaf_MLModelProvision request. -/
structure MlProvisionRequest where
  token : AnalyticsToken
  onBehalfOf : Option (MlModelConsumer × Cca)

/-- The Nnwdaf_MLModelProvision request of a consumer that asks on behalf of another one
also carries the NF instance ID and Vendor ID of that consumer, and its CCA. -/
def mlProvisionOnBehalf (token : AnalyticsToken) (consumer : MlModelConsumer)
    (consumerCca : Cca) : MlProvisionRequest :=
  ⟨token, some (consumer, consumerCca)⟩

/-- The request made on behalf of another consumer contains the NF instance ID, the Vendor
ID and the CCA of that ML model consumer. -/
@[req "REQ-33501-X.10-002"]
theorem ml_provision_names_other_consumer (token : AnalyticsToken)
    (nfInstanceId vendorId : String) (cca : Cca) :
    (mlProvisionOnBehalf token { nfInstanceId := nfInstanceId, vendorId := vendorId }
        cca).onBehalfOf.map (fun other => (other.1.nfInstanceId, other.1.vendorId, other.2)) =
      some (nfInstanceId, vendorId, cca) := rfl

/-- The NF profiles of MTLF and LMF relevant to model retrieval. -/
structure PositioningRegistry where
  /-- ML model interoperability IDs the NWDAF containing MTLF registered for
  LMF based AI/ML positioning -/
  mtlfInteropIds : List String
  /-- the Vendor ID each LMF registered -/
  lmfVendors : List (String × String)

/-- An LMF retrieves a model with the token mechanism of model sharing and when
its registered Vendor ID is among the interoperability IDs of the MTLF. -/
@[req "REQ-33501-X.11.3-001"]
def lmfModelAccess (reg : PositioningRegistry) (p : TokenProtector) (e : VerifyEnv)
    (lmf : String) (r : AuthorizedRequest) : Bool :=
  serveRequest p e r == .executed &&
    (reg.lmfVendors.lookup lmf).any reg.mtlfInteropIds.contains

/-- The registration of the NWDAF containing MTLF: its ML model interoperability IDs for
LMF based AI/ML positioning, if it supports model training for it. -/
@[req "REQ-33501-X.11.3-002"]
def nrfRegisterMtlf (reg : PositioningRegistry) (supportsLmfPositioning : Bool)
    (interopIds : List String) : PositioningRegistry :=
  if supportsLmfPositioning then { reg with mtlfInteropIds := interopIds } else reg

/-- The registration of an LMF at the NRF, with its Vendor ID. -/
def nrfRegisterLmf (reg : PositioningRegistry) (lmf vendorId : String) :
    PositioningRegistry :=
  { reg with lmfVendors := (lmf, vendorId) :: reg.lmfVendors }

/-- After its registration the NRF holds the Vendor ID of the LMF. -/
@[req "REQ-33501-X.11.3-003"]
theorem lmf_registered_with_vendor (reg : PositioningRegistry) (lmf vendorId : String) :
    (nrfRegisterLmf reg lmf vendorId).lmfVendors.lookup lmf = some vendorId := by
  simp [nrfRegisterLmf]

/-- The VFL client. -/
inductive VflClient where
  | externalAf (afId : String)
  | internalAf (id : String)
  | nwdaf (id : String)
  deriving DecidableEq, Repr

/-- The parameters of the VFL server's token request, hence of the claims: the
AF ID only for an external AF. -/
def vflScope (c : VflClient) (analyticsId : Nat) (indicator : Option String) : AnalyticsScope :=
  { analyticsIds := [analyticsId], vflIndicator := indicator,
    afId := match c with | .externalAf a => some a | _ => none }

theorem vflScope_af (c : VflClient) (i : Nat) (ind : Option String) :
    (∀ a, c = .externalAf a → (vflScope c i ind).afId = some a) ∧
      ((∀ a, c ≠ .externalAf a) → (vflScope c i ind).afId = none) := by
  cases c <;> simp [vflScope]

/-- For an external AF as VFL client the parameters claimed are the VFL interoperability
indicator, the Analytics ID and the AF ID. -/
@[req "REQ-33501-X.12.2.1-001"]
theorem external_af_client_claims_indicator_analytics_id_and_af_id (afId : String)
    (analyticsId : Nat) (interoperabilityIndicator : Option String) :
    vflScope (.externalAf afId) analyticsId interoperabilityIndicator =
      { analyticsIds := [analyticsId], vflIndicator := interoperabilityIndicator,
        afId := some afId } := rfl

/-- For an NWDAF or an internal AF as VFL client they are the VFL interoperability indicator
and the Analytics ID. -/
@[req "REQ-33501-X.12.2.1-002"]
theorem nwdaf_or_internal_af_client_claims_indicator_and_analytics_id (clientId : String)
    (analyticsId : Nat) (interoperabilityIndicator : Option String) :
    vflScope (.nwdaf clientId) analyticsId interoperabilityIndicator =
        { analyticsIds := [analyticsId], vflIndicator := interoperabilityIndicator,
          afId := none } ∧
      vflScope (.internalAf clientId) analyticsId interoperabilityIndicator =
        { analyticsIds := [analyticsId], vflIndicator := interoperabilityIndicator,
          afId := none } :=
  ⟨rfl, rfl⟩

inductive VflTarget where
  | nef
  | client (id : String)
  deriving DecidableEq, Repr

structure VflServiceRequest where
  target : VflTarget
  analyticsId : Nat
  indicator : Option String
  token : AnalyticsToken

/-- The VFL server sends the service request, with the analytics ID, the
optional indicator and the token, to the NEF for an external AF and to the
client otherwise. -/
@[req "REQ-33501-X.12.2.1-003" "REQ-33501-X.12.2.1-004"]
def vflServerRequest (c : VflClient) (analyticsId : Nat) (indicator : Option String)
    (token : AnalyticsToken) : VflServiceRequest :=
  ⟨match c with | .externalAf _ => .nef | .internalAf i => .client i | .nwdaf i => .client i,
    analyticsId, indicator, token⟩

/-- The VFL service request an external AF acting as VFL server sends towards the NEF. -/
structure VflAfRequest where
  target : VflTarget
  analyticsId : Nat
  indicator : Option String
  deriving DecidableEq, Repr

@[req "REQ-33501-X.12.2.2-002"]
def vflAfServiceRequest (analyticsId : Nat) (indicator : Option String) : VflAfRequest :=
  ⟨.nef, analyticsId, indicator⟩

/-- The parameters the NEF adds to its Nnrf_AccessToken_Get request when the AF is the VFL
server: the analytics ID, the AF ID and, optionally, the interoperability indicator. -/
@[req "REQ-33501-X.12.2.2-003"]
def vflNefTokenScope (afId : String) (r : VflAfRequest) : AnalyticsScope :=
  { analyticsIds := [r.analyticsId], vflIndicator := r.indicator, afId := some afId }

/-- A VFL message the NEF relays. -/
structure VflExternalMessage where
  analyticsId : Nat
  indicator : Option String
  afId : Option String
  nfInstanceId : Option String
  deriving DecidableEq, Repr

/-- The NF instance ID does not leave the operator domain through the NEF. -/
@[req "REQ-33501-X.12.3-001"]
def nefToExternal (m : VflExternalMessage) : VflExternalMessage := { m with nfInstanceId := none }

/-- The NEF-AF interface follows clause 12; VFL participants inside the domain
follow the service based architecture of clause 13.1. -/
def vflProtection (externalAf : Bool) (otherwiseSecured : Bool) : List Mechanism :=
  if externalAf then mandatory .nefAf else if useTlsInPlmn otherwiseSecured then [.tls] else []

/-! ## MSGin5G (annex Y) -/

/-- A channel of the VFL process. With an external AF, the NEF and the AF authenticate each
other with certificates (clause 12.2) before TLS (clause 12.3); between participants inside
the domain, the protection of clause 13.1 applies. -/
def vflChannel (externalAf otherwiseSecured : Bool) (nefAllowed afAllowed : List String)
    (nef af : PeerCheck) : Option (List Mechanism) :=
  if externalAf && !nefAfAuthentication nefAllowed afAllowed nef af then none
  else some (vflProtection externalAf otherwiseSecured)

/-- With an external AF the NEF and the AF authenticate each other and then use TLS; among
participants TLS protects the traffic unless the network is secured by other means. -/
@[req "REQ-33501-X.12.4-001"]
theorem vfl_uses_current_sba_mechanisms (otherwiseSecured : Bool)
    (nefAllowed afAllowed : List String) (nef af : PeerCheck) :
    vflChannel (externalAf := true) otherwiseSecured nefAllowed afAllowed nef af =
        (if nefAfAuthentication nefAllowed afAllowed nef af then some [.tls] else none) ∧
      vflChannel (externalAf := false) (otherwiseSecured := false) nefAllowed afAllowed nef
        af = some [.tls] := by
  cases h : nefAfAuthentication nefAllowed afAllowed nef af <;>
    simp [vflChannel, vflProtection, mandatory, useTlsInPlmn, h]

/-- A message on MSGin5G-2, -4, -7 or -8 is sent only over TLS, unless network security is
provided by other means; `protection` is what protects the transport. -/
@[req "REQ-33501-Y.3-005"]
def msgin5gSend (interface : Nat) (otherwiseSecured : Bool) (protection : Option Mechanism)
    (data : List UInt8) : Option (Option Mechanism × List UInt8) :=
  if [2, 4, 7, 8].contains interface && !otherwiseSecured && protection != some .tls then none
  else some (protection, data)

/-- The MSGin5G-3 interface: inside the operator domain the protection of the
service based interfaces, outside it that of the NEF-AF interface. -/
@[req "REQ-33501-Y.3-003" "REQ-33501-Y.3-004" "REQ-33501-Y.4-001"]
def msgin5gAsProtection (asInsideDomain : Bool) : List Mechanism :=
  if asInsideDomain then [.tls] else mandatory .nefAf

theorem msgin5g_as_uses_tls (b : Bool) : .tls ∈ msgin5gAsProtection b := by
  cases b <;> simp [msgin5gAsProtection, mandatory]

/-- Direct communication between a message gateway and the MSGin5G server: the
authentication of the transport layer protection, else implicit; token based
authorization is not deployed without transport layer protection. -/
def msgin5gGatewayDeployment (tokenBased transportProtection : Bool) : Option PeerAuth :=
  if validDeployment tokenBased transportProtection then some (directAuth transportProtection)
  else none

/-- In direct communication the message gateway and the MSGin5G server authenticate by the
transport layer protection or implicitly. -/
@[req "REQ-33501-Y.5-001"]
theorem gateway_authentication_is_transport_layer_or_implicit
    (tokenBased transportProtection : Bool) (method : PeerAuth)
    (deployed : msgin5gGatewayDeployment tokenBased transportProtection = some method) :
    method = .transportLayer ∨ method = .implicit := by
  cases tokenBased <;> cases transportProtection <;>
    simp_all [msgin5gGatewayDeployment, validDeployment, directAuth]

/-- With protection at the transport layer its authentication is used. -/
@[req "REQ-33501-Y.5-002"]
theorem gateway_uses_transport_layer_authentication_when_protected (tokenBased : Bool) :
    msgin5gGatewayDeployment tokenBased (transportProtection := true) =
      some .transportLayer := by
  cases tokenBased <;> rfl

/-- Without protection at the transport layer the authentication may be implicit. -/
@[req "REQ-33501-Y.5-003"]
theorem gateway_authentication_is_implicit_without_transport_protection :
    msgin5gGatewayDeployment (tokenBased := false) (transportProtection := false) =
      some .implicit := rfl

/-- Token based authorization is not deployed without protection at the transport layer. -/
@[req "REQ-33501-Y.5-004"]
theorem gateway_token_authorization_needs_transport_protection :
    msgin5gGatewayDeployment (tokenBased := true) (transportProtection := false) = none := rfl

/-! ## AUN3 devices (annex Z) -/

/-- The SUPI of an AUN3 device as far as method selection reads it. -/
structure Aun3Supi where
  username : Option String
  realm : String
  deriving DecidableEq, Repr

/-- The UDM selects on the SUPI and the AUN3 device indicator; with an anonymous
or omitted username, on the realm and the indicator (or local policy, inside
`byRealm`). -/
@[req "REQ-33501-Z.2-002"]
def aun3Select (bySupi : Aun3Supi → Bool → SnpnMethod) (byRealm : String → Bool → SnpnMethod)
    (supi : Aun3Supi) (aun3Indicator : Bool) : SnpnMethod :=
  match supi.username with
  | some u => if u == "anonymous" then byRealm supi.realm aun3Indicator
      else bySupi supi aun3Indicator
  | none => byRealm supi.realm aun3Indicator

/-- On the Get request the UDM first has the SIDF map the SUCI to the SUPI, then selects the
method from that SUPI and the AUN3 device indicator. -/
@[req "REQ-33501-Z.2-001"]
def udmAun3Select (sidf : String → Option Aun3Supi) (bySupi : Aun3Supi → Bool → SnpnMethod)
    (byRealm : String → Bool → SnpnMethod) (suci : String) (aun3Indicator : Bool) :
    Option (Aun3Supi × SnpnMethod) :=
  (sidf suci).map fun supi => (supi, aun3Select bySupi byRealm supi aun3Indicator)

/-- For an AUN3 device behind a 5G-RG, the UDM has the SIDF map the SUCI to the SUPI and, on the
AUN3 device indicator, selects EAP-AKA' for that SUPI. -/
@[req "REQ-33501-7.2.1-132"]
def udmAun3SelectBehindRg (sidf : String → Option Aun3Supi) (suci : String)
    (aun3Indicator : Bool) : Option (Aun3Supi × SnpnMethod) :=
  if aun3Indicator then (sidf suci).map fun supi => (supi, .eapAkaPrime) else none

/-- The Nudm_UEAuthentication_Get Response for an AUN3 device. -/
inductive Aun3Response where
  | akaPrime (supi : Aun3Supi) (av : AvPrime) (mskIndicator : Bool)
  | otherMethod (supi : Aun3Supi) (method : SnpnMethod) (mskIndicator : Bool)

/-- With EAP-AKA' the AV is generated with the access network identity as KDF
input and returned with the SUPI; else the SUPI and the selected method; the MSK
indicator follows the AUN3 subscription data. -/
@[req "REQ-33501-Z.2-003" "REQ-33501-Z.2-004" "REQ-33501-7.2.1-134"]
def udmAun3Get (method : SnpnMethod) (arpf : Aun3Supi → NswoArpfAv) (accessNetworkId : String)
    (lacksKeyHierarchy : Bool) (supi : Aun3Supi) : Option Aun3Response :=
  if method = .eapAkaPrime then
    let v := arpf supi
    (udmAvPrime v.rand v.autn v.xres v.ck v.ik (FiveGLean.Crypto.Kdf.utf8 accessNetworkId)).map
      fun av => .akaPrime supi av lacksKeyHierarchy
  else some (.otherMethod supi method lacksKeyHierarchy)

/-- The AUN3 subscription data of the UDM as far as the Get response reads it. -/
structure Aun3SubscriptionData where
  mskIndicator : Bool
  deriving DecidableEq, Repr

/-- According to the AUN3 subscription data the UDM also sends the MSK indicator to the
AUSF, in the Get response. -/
@[req "REQ-33501-Z.2-005"]
def udmAun3GetForSubscription (subscription : Aun3SubscriptionData) (method : SnpnMethod)
    (arpf : Aun3Supi → NswoArpfAv) (accessNetworkId : String) (supi : Aun3Supi) :
    Option Aun3Response :=
  let mskIndicator := subscription.mskIndicator
  udmAun3Get method arpf accessNetworkId mskIndicator supi

/-- For a device with the 5G key hierarchy and EAP-AKA', the response carries the vector
RAND, AUTN, XRES, CK', IK' built from that of the ARPF, and the SUPI. -/
@[req "REQ-33501-7.2.1-150"]
theorem udm_hierarchy_response (arpf : Aun3Supi → NswoArpfAv) (accessNetworkId : String)
    (supi : Aun3Supi) :
    udmAun3Get .eapAkaPrime arpf accessNetworkId false supi =
      (udmAvPrime (arpf supi).rand (arpf supi).autn (arpf supi).xres (arpf supi).ck
        (arpf supi).ik (FiveGLean.Crypto.Kdf.utf8 accessNetworkId)).map
          fun av => .akaPrime supi av false := by
  simp [udmAun3Get]

end FiveGLean.TS33501
