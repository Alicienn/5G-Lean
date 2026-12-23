/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Aka

/-!
# TS 33.501 clauses 6.0 and 6.1.2: core network selection, initiation of
authentication and selection of the method

The SEAF asks the AUSF, the AUSF checks that the serving network may use the
serving network name, the UDM de-conceals a SUCI (SIDF) and picks the method.
Operator policy (authorization, de-concealment, method choice) is a parameter.
-/

namespace FiveGLean.TS33501

/-- The core network the UE selects. -/
inductive CoreNetwork where
  | epc
  | fiveGc
  deriving DecidableEq, Repr

/-- The security specification that governs the procedures. -/
inductive SecuritySpec where
  | ts33401
  | ts33501
  deriving DecidableEq, Repr

/-- The UE and an ng-eNB connected to both cores use TS 33.401 towards EPC and
this document towards 5GC. -/
@[req "REQ-33501-6.0-001" "REQ-33501-6.0-002" "REQ-33501-6.0-003" "REQ-33501-6.0-004"]
def securitySpecFor : CoreNetwork → SecuritySpec
  | .epc => .ts33401
  | .fiveGc => .ts33501

/-- The authentication methods both the UE and the serving network support. -/
inductive AuthMethod where
  | eapAkaPrime
  | fiveGAka
  deriving DecidableEq, Repr

def mandatoryMethods : List AuthMethod := [.eapAkaPrime, .fiveGAka]

/-- Whatever method the home network selects, the UE and the serving network support it. -/
@[req "REQ-33501-6.1.1.1-002"]
theorem every_method_supported (m : AuthMethod) : m ∈ mandatoryMethods := by
  cases m <;> simp [mandatoryMethods]

/-- The subscriber identifier in the request: a SUCI or a SUPI. -/
@[req "REQ-33501-6.1.2-005" "REQ-33501-6.1.2-006"]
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
def seafMayInitiate (t : SeafTrigger) : Bool :=
  t.signallingConnectionEstablishment && t.policyWantsAuthentication

/-- The identity the UE puts in the Registration Request. -/
@[req "REQ-33501-6.1.2-002"]
def ueRegistrationIdentity (validGuti : Option Octets) (suci : Octets) :
    Sum Octets Octets :=
  match validGuti with
  | some g => .inl g
  | none => .inr suci

/-- The Nausf_UEAuthentication_Authenticate Request, with the optional Disaster
Roaming service indication. -/
@[req "REQ-33501-6.1.2-010" "REQ-33501-6.1.2-011"]
structure AuthRequest where
  subscriber : SubscriberId
  servingNetworkName : String
  disasterRoaming : Bool := false
  /-- 3gpp-Sbi-Originating-Network-Id, if sent. -/
  originatingNetwork : Option String := none
  deriving DecidableEq, Repr

/-- The SEAF builds the request with the SUPI when it holds a valid 5G-GUTI for a
re-authentication, else with the SUCI the UE sent. -/
@[req "REQ-33501-6.1.2-004" "REQ-33501-6.1.2-007" "REQ-33501-6.1.2-008" "REQ-33501-6.1.2-009"]
def seafRequest (gutiSupi : Option Octets) (suci : Octets) (snId : String)
    (disaster : Bool := false) : AuthRequest :=
  { subscriber := match gutiSupi with
      | some s => .supi s
      | none => .suci suci,
    servingNetworkName := seafServingNetworkName snId,
    disasterRoaming := disaster }

theorem seafRequest_reauth_has_supi (s suci : Octets) (n : String) :
    (seafRequest (some s) suci n).subscriber = .supi s := rfl

/-- When its policy asks for authentication during a procedure that establishes a
signalling connection, the SEAF sends the request to the AUSF. -/
def seafInitiate (t : SeafTrigger) (request : AuthRequest) : Option AuthRequest :=
  if seafMayInitiate t then some request else none

@[req "REQ-33501-6.1.2-003"]
theorem seaf_sends_when_it_wishes (request : AuthRequest) :
    seafInitiate ⟨true, true⟩ request = some request :=
  rfl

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
@[req "REQ-33501-6.1.2-014" "REQ-33501-6.1.2-015" "REQ-33501-6.1.2-016"]
def ausfAdmit (p : AusfPolicy) (r : AuthRequest) : AusfReply :=
  if !ausfAuthorizes p r then .servingNetworkNotAuthorized
  else if r.disasterRoaming && !p.disasterRoamingAllowed then .disasterRoamingRefused
  else .proceed r.servingNetworkName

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
@[req "REQ-33501-5.5.3-001" "REQ-33501-5.6-002"]
theorem suci_starts_authentication (suci : Octets) (snId : String) :
    (seafRequest none suci snId).subscriber = .suci suci := rfl

end FiveGLean.TS33501
