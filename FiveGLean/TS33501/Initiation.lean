/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Aka

/-!
# TS 33.501 clause 6.1.2: initiation of authentication and selection of the method

The SEAF asks the AUSF, the AUSF checks that the serving network may use the
serving network name, the UDM de-conceals a SUCI (SIDF) and picks the method.
Operator policy (authorization, de-concealment, method choice) is a parameter.
-/

namespace FiveGLean.TS33501

/-- The authentication methods both the UE and the serving network support. -/
inductive AuthMethod where
  | eapAkaPrime
  | fiveGAka
  deriving DecidableEq, Repr

/-- The subscriber identifier in the request: a SUCI or a SUPI. -/
inductive SubscriberId where
  | suci (concealed : Octets)
  | supi (supi : Octets)
  deriving DecidableEq, Repr

/-- The SEAF initiates authentication whenever its policy asks for it, during
any procedure that establishes a signalling connection. -/
structure SeafTrigger where
  signallingConnectionEstablishment : Bool
  policyWantsAuthentication : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-6.1.2-001"]
def seafMayInitiate (t : SeafTrigger) : Option Bool :=
  if t.signallingConnectionEstablishment then some t.policyWantsAuthentication else none

/-- The mobile identity of the Registration Request. -/
inductive RegistrationIdentity where
  | guti (value : Octets)
  | suci (value : Octets)
  deriving DecidableEq, Repr

/-- The Registration Request of the UE, reduced to the identity it carries. -/
structure RegistrationRequest where
  identity : RegistrationIdentity
  deriving DecidableEq, Repr

/-- The UE puts its valid 5G-GUTI in the Registration Request, and else a SUCI. -/
@[req "REQ-33501-6.1.2-002"]
def ueRegistrationRequest (validGuti : Option Octets) (suci : Octets) : RegistrationRequest :=
  { identity := match validGuti with
      | some g => .guti g
      | none => .suci suci }

/-- The Nausf_UEAuthentication_Authenticate Request, with the optional Disaster
Roaming service indication. -/
structure AuthRequest where
  subscriber : SubscriberId
  servingNetworkName : String
  disasterRoaming : Bool := false
  /-- 3gpp-Sbi-Originating-Network-Id, if sent. -/
  originatingNetwork : Option String := none
  deriving DecidableEq, Repr

/-- What the SEAF holds for a UE under its valid 5G-GUTI. `kseaf` is there once the UE has
been authenticated, so that authenticating it again is a re-authentication. -/
structure SeafUeContext where
  supi : Octets
  kseaf : Option Octets
  deriving DecidableEq, Repr

/-- The SEAF builds the request with the serving network name, with the SUPI when it
re-authenticates a UE that has a valid 5G-GUTI and else with the SUCI the UE sent; it may
add the Disaster Roaming service indication. `gutiContext` is what the SEAF finds under the
5G-GUTI of the UE, `none` without a valid one. -/
@[req "REQ-33501-6.1.2-008" "REQ-33501-6.1.2-009" "REQ-33501-6.1.2-010" "REQ-33501-6.1.2-011"]
def seafRequest (gutiContext : Option SeafUeContext) (suci : Octets) (snId : String)
    (disaster : Bool := false) : AuthRequest :=
  { subscriber := match gutiContext with
      | some ⟨supi, some _⟩ => .supi supi
      | _ => .suci suci,
    servingNetworkName := seafServingNetworkName snId,
    disasterRoaming := disaster }

@[req "REQ-33501-6.1.2-006" "REQ-33501-6.1.2-007"]
theorem seafRequest_reauth_has_supi (s kseaf suci : Octets) (n : String) :
    (seafRequest (some ⟨s, some kseaf⟩) suci n).subscriber = .supi s := rfl

/-- The request identifies the subscriber by the SUCI the UE sent or by the SUPI of the
context found under its 5G-GUTI. -/
@[req "REQ-33501-6.1.2-004"]
theorem request_contains_suci_or_supi (c : Option SeafUeContext) (suci : Octets)
    (snId : String) (d : Bool) :
    (seafRequest c suci snId d).subscriber = .suci suci ∨
      ∃ x, c = some x ∧ (seafRequest c suci snId d).subscriber = .supi x.supi := by
  match c with
  | none => exact Or.inl rfl
  | some ⟨_, none⟩ => exact Or.inl rfl
  | some ⟨_, some _⟩ => exact Or.inr ⟨_, rfl, rfl⟩

/-- Whenever the SEAF wishes to initiate an authentication, it sends the request to the
AUSF. -/
def seafInitiate (wishes : Bool) (request : AuthRequest) : Option AuthRequest :=
  if wishes then some request else none

@[req "REQ-33501-6.1.2-003"]
theorem seaf_sends_when_it_wishes (request : AuthRequest) :
    seafInitiate true request = some request ∧ seafInitiate false request = none :=
  ⟨rfl, rfl⟩

/-- The AUSF's local rules on who may use which serving network name. -/
structure AusfPolicy where
  /-- The network identified by the originating header is entitled to the name. -/
  entitledByHeader : String → String → Bool
  /-- Fallback authorization when there is no header, based on the name. -/
  entitledByName : String → Bool
  /-- Local configuration: Disaster Roaming requests may be forwarded to the UDM. -/
  disasterRoamingAllowed : Bool

/-- The AUSF checks the entitlement, by the originating network header when
present, else by the name in the request. -/
@[req "REQ-33501-6.1.2-012" "REQ-33501-6.1.2-013"]
def ausfAuthorizes (p : AusfPolicy) (r : AuthRequest) : Bool :=
  match r.originatingNetwork with
  | some o => p.entitledByHeader o r.servingNetworkName
  | none => p.entitledByName r.servingNetworkName

inductive AusfReply where
  | servingNetworkNotAuthorized
  /-- A Disaster Roaming request the local configuration does not allow; the clause gives
  no cause value for this answer. -/
  | disasterRoamingRefused
  | proceed (storedSnName : String)
  deriving DecidableEq, Repr

/-- The AUSF stores the name temporarily, or refuses it; a Disaster Roaming request goes on to
the UDM only if the local configuration allows it. -/
@[req "REQ-33501-6.1.2-015"]
def ausfAdmit (p : AusfPolicy) (r : AuthRequest) : AusfReply :=
  if !ausfAuthorizes p r then .servingNetworkNotAuthorized
  else if r.disasterRoaming && !p.disasterRoamingAllowed then .disasterRoamingRefused
  else .proceed r.servingNetworkName

/-- The Nudm_UEAuthentication_Get Request: SUCI or SUPI, the serving network name and, if the
SEAF sent it, the Disaster Roaming service indication. -/
structure UdmGetRequest where
  subscriber : SubscriberId
  servingNetworkName : String
  disasterRoaming : Bool
  deriving DecidableEq, Repr

/-- The AUSF sends the request to the UDM only when it admits the request of the SEAF: a
Disaster Roaming request goes on only if the local configuration, checked by `ausfAdmit`,
allows it. -/
def ausfUdmRequest (p : AusfPolicy) (r : AuthRequest) : Option UdmGetRequest :=
  match ausfAdmit p r with
  | .proceed name => some ⟨r.subscriber, name, r.disasterRoaming⟩
  | _ => none

/-- For an authorized Disaster Roaming request the AUSF checks its local configuration and,
only if that allows it, sends the Nudm_UEAuthentication_Get Request to the UDM. -/
@[req "REQ-33501-6.1.2-016"]
theorem disaster_request_follows_local_configuration (p : AusfPolicy) (r : AuthRequest)
    (h : ausfAuthorizes p r = true) (hd : r.disasterRoaming = true) :
    ausfUdmRequest p r =
      if p.disasterRoamingAllowed then
        some { subscriber := r.subscriber, servingNetworkName := r.servingNetworkName,
               disasterRoaming := true }
      else none := by
  cases ha : p.disasterRoamingAllowed <;> simp [ausfUdmRequest, ausfAdmit, h, hd, ha]

theorem unauthorized_never_proceeds (p : AusfPolicy) (r : AuthRequest)
    (h : ausfAuthorizes p r = false) : ausfAdmit p r = .servingNetworkNotAuthorized := by
  simp [ausfAdmit, h]

/-- A request that proceeds is authorized, and if it is a Disaster Roaming request the local
configuration allows it. -/
theorem proceed_checked (p : AusfPolicy) (r : AuthRequest) (n : String)
    (h : ausfAdmit p r = .proceed n) :
    ausfAuthorizes p r = true ∧ (r.disasterRoaming = true → p.disasterRoamingAllowed = true) := by
  unfold ausfAdmit at h
  by_cases h1 : ausfAuthorizes p r = true
  · refine ⟨h1, ?_⟩
    intro hd
    by_cases h2 : p.disasterRoamingAllowed = true
    · exact h2
    · simp [h1, hd, h2] at h
  · simp [h1] at h

/-- Home network configuration at the UDM. -/
structure UdmConfig where
  /-- SIDF: the SUPI of a SUCI, if de-concealment succeeds. -/
  deconceal : Octets → Option Octets
  method : Octets → AuthMethod
  disasterRoamingAllowed : Bool

/-- What the UDM decides for a Nudm_UEAuthentication_Get request: it first
de-conceals a SUCI, then selects the method from the SUPI. A Disaster Roaming
request is served only if local configuration allows it. -/
@[req "REQ-33501-6.1.2-017" "REQ-33501-6.1.2-018" "REQ-33501-6.1.2-019" "REQ-33501-6.1.2-020"]
def udmSelect (c : UdmConfig) (r : AuthRequest) : Option (Octets × AuthMethod) :=
  if r.disasterRoaming && !c.disasterRoamingAllowed then none
  else
    let supi := match r.subscriber with
      | .suci s => c.deconceal s
      | .supi s => some s
    supi.map fun s => (s, c.method s)

/-- A SUCI that does not de-conceal yields no authentication. -/
theorem no_method_without_supi (c : UdmConfig) (r : AuthRequest) (s : Octets)
    (h : r.subscriber = .suci s) (hn : c.deconceal s = none) : udmSelect c r = none := by
  simp [udmSelect, h, hn]

/-- The network goes on only for a serving network it authorizes for the name in
the request, and the anchor key derivation is specific to that name: a UE that
shares the key knows the network was authorized. -/
@[req "REQ-33501-5.1.2-005"]
theorem served_only_by_authorized_network (p : AusfPolicy) (r : AuthRequest) (n : String)
    (h : ausfAdmit p r = .proceed n) :
    ausfAuthorizes p r = true ∧
      ∀ b, FiveGLean.Crypto.Kdf.inputString [0x6C] [FiveGLean.Crypto.Kdf.utf8 b] =
        FiveGLean.Crypto.Kdf.inputString [0x6C] [FiveGLean.Crypto.Kdf.utf8 n] →
        b = r.servingNetworkName := by
  refine ⟨(proceed_checked p r n h).1, fun b hb => ?_⟩
  have hn : n = r.servingNetworkName := by
    unfold ausfAdmit at h
    split at h
    · simp at h
    split at h
    · simp at h
    exact (AusfReply.proceed.inj h).symm
  rw [← hn]
  exact kseaf_input_binds_name b n hb

/-- Authentication with a SUCI: without a 5G-GUTI mapped SUPI, the request
carries the SUCI the UE sent. -/
@[req "REQ-33501-5.5.3-001" "REQ-33501-5.6-002" "REQ-33501-6.1.2-005"]
theorem suci_starts_authentication (suci : Octets) (snId : String) :
    (seafRequest none suci snId).subscriber = .suci suci := rfl

end FiveGLean.TS33501
