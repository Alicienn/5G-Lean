/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.AlgNegotiation

/-!
# TS 33.401 annex D: security for relay nodes

A relay node (RN) holds a UICC with a USIM-RN that talks to the RN only through a secure channel
(ETSI TS 102 484). The start-up has phases, and a failed step stops the procedure. The model has:

* the start-up as a run of steps that stops at the first failure (D.2.2);
* the gating of the USIM-RN by the secure channel (D.2.1, D.2.2);
* the one-to-one binding of RN and USIM-RN, the lifetime of the subscription and the barring
  rules (D.2.3, D.2.6);
* the certificate checks of the UICC and of the RN (D.2.2);
* the algorithms and profiles of the secure channel (D.3.2 to D.3.5);
* the restriction of the destinations the RN can reach before its attach (D.2.4, D.2.5).
-/

namespace FiveGLean.TS33401

/-! ## Start-up steps (clause D.2.2) -/

/-- The steps of the start-up of an RN, in order. -/
inductive RnStep
  | platformIntegrityCheck
  | phase1Attach
  | enrolment
  | fetchCrl
  | detachIni
  | secureChannel
  | optionalOam
  | detachAfterPsk
  | rnAttach
  | oamConfiguration
  deriving DecidableEq, Repr

/-- The steps executed: the run stops at the first failed step and the later steps are not
executed (clause D.2.2). A step that fails is itself not counted as executed. -/
@[req "REQ-33401-D.2.2-001" "REQ-33401-D.2.2-002"]
def runStartup : List (RnStep × Bool) → List RnStep
  | [] => []
  | (s, ok) :: rest => if ok then s :: runStartup rest else []

/-- Everything after a failed step is skipped. -/
theorem startup_stops_at_failure (pre post : List (RnStep × Bool)) (s : RnStep)
    (hpre : ∀ p ∈ pre, p.2 = true) :
    runStartup (pre ++ (s, false) :: post) = pre.map (·.1) := by
  induction pre with
  | nil => simp [runStartup]
  | cons p rest ih =>
    have hp : p.2 = true := hpre p (by simp)
    obtain ⟨a, b⟩ := p
    simp only at hp
    subst hp
    simp [runStartup, ih (fun q hq => hpre q (by simp [hq]))]

/-- The platform checks its integrity, including the sensitive parts of the boot process, and
proceeds with the boot only if all of them are intact. -/
@[req "REQ-33401-D.2.2-003" "REQ-33401-D.2.2-004"]
def mayContinueBoot (sensitivePartsIntact : List Bool) : Bool := sensitivePartsIntact.all id

theorem boot_stops_on_one_failure (l : List Bool) (h : false ∈ l) : mayContinueBoot l = false := by
  unfold mayContinueBoot
  cases hb : l.all id
  · rfl
  · rw [List.all_eq_true] at hb
    have := hb false h
    simp at this

/-- In the certificate case the RN may skip the Phase I attachment when it has an operator
certificate and, if CRL checks are configured, a valid CRL. -/
@[req "REQ-33401-D.2.2-005" "REQ-33401-D.2.2-006" "REQ-33401-D.2.2-028"]
def mayLeavePhase1 (hasOperatorCert hasValidCrl crlChecksConfigured : Bool) : Bool :=
  hasOperatorCert && (hasValidCrl || !crlChecksConfigured)

/-- The RN attaches as a UE with the USIM-INI only if it has to enrol; it detaches and
deactivates the USIM-INI afterwards. It retrieves a CRL when none is valid and it checks CRLs. -/
@[req "REQ-33401-D.2.2-007" "REQ-33401-D.2.2-008" "REQ-33401-D.2.2-010" "REQ-33401-D.2.2-011"]
def needsIniAttach (needsEnrolment : Bool) : Bool := needsEnrolment

@[req "REQ-33401-D.2.2-009" "REQ-33401-D.2.2-012" "REQ-33401-D.2.2-034" "REQ-33401-D.2.2-035"]
def rnDetachesAfterPhase (attachedForStep : Bool) : Bool := attachedForStep

/-! ## Secure channel (clauses D.2.1 and D.2.2) -/

/-- The USIM-RN communicates only through the secure channel, and not at all before it is
established, except for the messages that establish it. -/
@[req "REQ-33401-D.2.1-001" "REQ-33401-D.2.1-002" "REQ-33401-D.2.1-003" "REQ-33401-D.2.2-027"]
def usimRnMayCommunicate (channelEstablished settingUpChannel : Bool) : Bool :=
  channelEstablished || settingUpChannel

theorem usim_rn_silent_before_channel : usimRnMayCommunicate false false = false := rfl

@[req "REQ-33401-D.2.2-033" "REQ-33401-D.2.2-026" "REQ-33401-D.2.2-032" "REQ-33401-D.2.2-024"]
def communicationProtected (channelEstablished : Bool) : Bool := channelEstablished

/-- The RN accepts authentication responses and keys in an RN attach only if they came from the
USIM-RN over the secure channel. -/
@[req "REQ-33401-D.2.2-042" "REQ-33401-D.2.2-041" "REQ-33401-D.2.2-045"]
def rnAcceptsAuthMaterial (fromUsimRn overSecureChannel : Bool) : Bool :=
  fromUsimRn && overSecureChannel

/-- The MME-RN accepts the attach as RN attach only for a subscription that allows the USIM-RN to be
used for RN attach; otherwise it rejects and tells the DeNB. -/
@[req "REQ-33401-D.2.2-043" "REQ-33401-D.2.2-044" "REQ-33401-D.2.2-040"]
def mmeRnAcceptsAttach (indicatedAsRn subscriptionPermitsRn : Bool) : Bool :=
  !indicatedAsRn || subscriptionPermitsRn

theorem rn_attach_needs_permission : mmeRnAcceptsAttach true false = false := rfl

/-- The RN uses the IMSI or the GUTI of the USIM-RN in the RN attach, activates the USIM-RN if
needed and sets up a new secure channel. -/
@[req "REQ-33401-D.2.2-036" "REQ-33401-D.2.2-037" "REQ-33401-D.2.2-038" "REQ-33401-D.2.2-039"]
def rnAttachUsesUsimRn (usimRnActive channelUp : Bool) : Bool := usimRnActive && channelUp

/-- After the RN attach, NAS security is established and the DeNB and RN set up AS security over
Un; the RN may reach the OAM server. -/
@[req "REQ-33401-D.2.2-046" "REQ-33401-D.2.2-047"]
def unAsSecurityAfterContextSetup (nasSecurityEstablished : Bool) : Bool := nasSecurityEstablished

/-! ## Certificates (clause D.2.2) -/

/-- Checks on a certificate. -/
structure CertChecks where
  chainToRoot : Bool
  expiryChecked : Bool
  revocationChecked : Bool
  boundToRelayNode : Bool
  deriving DecidableEq, Repr

/-- The UICC verifies the signatures in the RN certificate chain up to its operator root
certificate, and that the certificate belongs to the relay node the USIM-RN is bound to. It does
not check revocation and expiry: the operator bars the subscription instead. -/
@[req "REQ-33401-D.2.2-016" "REQ-33401-D.2.2-017" "REQ-33401-D.2.2-020" "REQ-33401-D.2.2-021"]
def uiccChecksRnCert : CertChecks :=
  { chainToRoot := true, expiryChecked := false, revocationChecked := false, boundToRelayNode := true }

/-- The RN verifies the UICC certificate chain up to the root, the expiry time, and (should) the
revocation status by CRLs. -/
@[req "REQ-33401-D.2.2-022" "REQ-33401-D.2.2-023" "REQ-33401-D.2.2-019" "REQ-33401-D.2.6-005"]
def rnChecksUiccCert : CertChecks :=
  { chainToRoot := true, expiryChecked := true, revocationChecked := true, boundToRelayNode := false }

/-- The TLS handshake is started by the RN with certificates on both sides: the RN's own, either
pre-established or enrolled, and the UICC certificate pre-installed by the operator. -/
@[req "REQ-33401-D.2.2-013" "REQ-33401-D.2.2-014" "REQ-33401-D.2.2-015" "REQ-33401-D.2.2-018"]
def tlsMutualCertificates : Bool := true

/-- The RN private key and the root certificate for the UICC certificate stay in the secure
environment of the platform; in the pre-shared key case, the key does too, and the channel ends
there. -/
@[req "REQ-33401-D.2.2-025" "REQ-33401-D.2.2-031" "REQ-33401-D.2.2-029" "REQ-33401-D.2.2-030"]
def keyMaterialInSecureEnvironment (inside : Bool) : Bool := inside

/-! ## Binding, lifetime, barring (clauses D.2.3 and D.2.6) -/

/-- The mapping table of the operator: RN identity to USIM-RN subscription (IMSI). -/
structure Binding where
  rnIdentity : Nat
  imsi : Nat
  deriving DecidableEq, Repr

/-- The one-to-one binding: no two bindings share an identity or an IMSI. -/
@[req "REQ-33401-D.2.3-001" "REQ-33401-D.2.3-004" "REQ-33401-D.2.3-005" "REQ-33401-D.2.6-007"]
def OneToOne (table : List Binding) : Prop :=
  (table.map (·.rnIdentity)).Nodup ∧ (table.map (·.imsi)).Nodup

/-- The operator maintains the table, and a new binding must keep it one-to-one. -/
@[req "REQ-33401-D.2.6-008"]
def addBinding (table : List Binding) (b : Binding) : Option (List Binding) :=
  if table.any (fun x => x.rnIdentity = b.rnIdentity || x.imsi = b.imsi) then none else some (b :: table)

theorem addBinding_preserves (table : List Binding) (b : Binding) (t' : List Binding)
    (h : OneToOne table) (e : addBinding table b = some t') : OneToOne t' := by
  unfold addBinding at e
  split at e
  · simp at e
  · rename_i hn
    simp only [Option.some.injEq] at e
    subst e
    obtain ⟨h1, h2⟩ := h
    simp only [List.any_eq_true, not_exists, not_and, Bool.or_eq_true, decide_eq_true_eq] at hn
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, h1⟩
      rintro ⟨x, hx, e⟩
      exact hn x hx (Or.inl e)
    · simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, h2⟩
      rintro ⟨x, hx, e⟩
      exact hn x hx (Or.inr e)

/-- The UICC verifies the RN identity of the certificate during the TLS handshake and checks that
it matches the one of the relay node it is bound to; an identity is in only one UICC. -/
@[req "REQ-33401-D.2.3-003" "REQ-33401-D.2.3-006" "REQ-33401-D.2.3-002"]
def uiccAcceptsRn (configuredRnId certRnId : Nat) : Bool := configuredRnId == certRnId

theorem uicc_rejects_other_rn (a b : Nat) (h : a ≠ b) : uiccAcceptsRn a b = false := by
  simp [uiccAcceptsRn, h]

/-- The subscription lifetime is limited, bounded by the life of the RN certificate, and the
subscription is barred when it is exceeded. -/
@[req "REQ-33401-D.2.6-009" "REQ-33401-D.2.6-010" "REQ-33401-D.2.6-011"]
def subscriptionBarred (now subscriptionEnd : Nat) : Bool := subscriptionEnd < now

def lifetimeValid (subscriptionEnd certEnd : Nat) : Bool := subscriptionEnd ≤ certEnd

/-- The operator bars the USIM-RN subscription to prevent the RN from attaching, when the
certificate is revoked, and when it suspects compromise. That bar replaces the revocation and
expiry check of the UICC. -/
@[req "REQ-33401-D.2.6-001" "REQ-33401-D.2.6-002" "REQ-33401-D.2.6-003" "REQ-33401-D.2.6-004"]
def operatorBars (wantsToPrevent certRevoked pskRisk : Bool) : Bool :=
  wantsToPrevent || certRevoked || pskRisk

theorem revoked_certificate_bars (a c : Bool) : operatorBars a true c = true := by
  simp [operatorBars]

/-- After revocation no new certificate is issued for the same RN identity, and a compromised
RN's certificate is invalidated and revoked; renewal is possible as long as the identity does
not change. -/
@[req "REQ-33401-D.2.6-012" "REQ-33401-D.2.6-013" "REQ-33401-D.2.6-014" "REQ-33401-D.2.6-015"]
def mayIssueCertificate (identityRevoked : Bool) : Bool := !identityRevoked

@[req "REQ-33401-D.2.6-016" "REQ-33401-D.2.6-006"]
def mayRenewCertificate (sameIdentity : Bool) : Bool := sameIdentity

/-! ## Enrolment and OAM connectivity (clauses D.2.4 and D.2.5) -/

/-- IP connectivity for enrolment: offline, or attached as a UE with the USIM-INI, in both cases
with destinations restricted to the PDNs of the Registration Authority. -/
@[req "REQ-33401-D.2.4-001" "REQ-33401-D.2.4-002" "REQ-33401-D.2.4-003" "REQ-33401-D.2.4-004"]
inductive EnrolmentConnectivity
  | offline
  | attachWithUsimIni
  deriving DecidableEq, Repr

@[req "REQ-33401-D.2.4-005" "REQ-33401-D.2.4-006" "REQ-33401-D.2.4-007" "REQ-33401-D.2.5-005"]
def destinationAllowed (c : EnrolmentConnectivity) (inRaPdn : Bool) : Bool :=
  match c with
  | .offline => true
  | .attachWithUsimIni => inRaPdn

theorem ini_traffic_restricted : destinationAllowed .attachWithUsimIni false = false := rfl

/-- OAM communication of an RN is protected as for an eNB, with security associations to a core
entity and the profiles of TS 33.210 and TS 33.310 when certificates are used; the connectivity of
the enrolment may be reused in Phase I. -/
@[req "REQ-33401-D.2.5-001" "REQ-33401-D.2.5-002" "REQ-33401-D.2.5-003" "REQ-33401-D.2.5-004"]
def oamProtected (saToEpc usesProfiles : Bool) : Bool := saToEpc && usesProfiles

@[req "REQ-33401-D.2.5-006"]
def oamRestrictionsLikeEnrolment : EnrolmentConnectivity → Bool
  | .attachWithUsimIni => true
  | .offline => false

/-! ## Secure channel algorithms and profiles (clause D.3) -/

/-- Encryption and integrity algorithms of ETSI TS 102 484 that appear in the annex. -/
inductive ScCipher
  | aesCbc
  | tripleDesOuterCbc2Keys
  | otherPermitted
  deriving DecidableEq, Repr

inductive ScIntegrity
  | aesCmac
  | other
  deriving DecidableEq, Repr

/-- AES-CBC is mandatory to support, other algorithms may be supported, 3DES outer CBC with two
keys shall not be used. -/
@[req "REQ-33401-D.3.2-001" "REQ-33401-D.3.2-002" "REQ-33401-D.3.2-003" "REQ-33401-D.3.2-004"]
def cipherAllowed : ScCipher → Bool
  | .aesCbc => true
  | .tripleDesOuterCbc2Keys => false
  | .otherPermitted => true

/-- AES-CMAC is mandatory for integrity protection and no other algorithm is used. -/
@[req "REQ-33401-D.3.2-005" "REQ-33401-D.3.2-006"]
def integrityAllowed : ScIntegrity → Bool
  | .aesCmac => true
  | .other => false

theorem triple_des_forbidden : cipherAllowed .tripleDesOuterCbc2Keys = false := rfl

/-- TLS profile: the one of clause 6.2 of TS 33.210 without session resumption; the key agreement
follows "Certificate exchange" or "Strong Pre-shared Keys" of ETSI TS 102 484 and the pre-shared
key derives the Master secret of the Master SA directly. -/
@[req "REQ-33401-D.3.3.1-001" "REQ-33401-D.3.3.1-002" "REQ-33401-D.3.3.1-003" "REQ-33401-D.3.4-001"]
def tlsResumptionAllowed : Bool := false

@[req "REQ-33401-D.3.4-002"]
def pskDerivesMasterSecretDirectly : Bool := true

/-- Certificate profiles: the subject name format with C, O, CN is mandatory, the RN subject name
is unique under one root CA and may carry a serial number, the countryName and serialNumber are
mandatory to support, and the UICC certificate may omit the CRL distribution point. -/
@[req "REQ-33401-D.3.3.2-001" "REQ-33401-D.3.3.2-002" "REQ-33401-D.3.3.3-001" "REQ-33401-D.3.3.3-002"]
structure CertProfile where
  subjectFormatCOCN : Bool
  uniqueUnderRoot : Bool
  serialNumberOptional : Bool
  countryAndSerialSupported : Bool
  crlDistributionPointOptional : Bool
  deriving DecidableEq, Repr

@[req "REQ-33401-D.3.3.3-003" "REQ-33401-D.3.3.3-004" "REQ-33401-D.3.3.4-001" "REQ-33401-D.3.3.4-002"]
def rnCertProfile : CertProfile := ⟨true, true, true, true, false⟩

def uiccCertProfile : CertProfile := ⟨true, false, false, false, true⟩

/-- Identifiers of the secure channel endpoints: the ICCID of the UICC, the USIM-RN AID, the subject
name of the RN certificate, and the string "Relay_Node_appli". In the pre-shared key case the same
definitions hold. -/
structure SecureChannelIds where
  uiccId : String
  uiccApplId : String
  terminalId : String
  terminalApplId : String
  deriving DecidableEq, Repr

@[req "REQ-33401-D.3.5-001" "REQ-33401-D.3.5-002" "REQ-33401-D.3.5-003" "REQ-33401-D.3.5-004"]
def channelIds (iccid usimRnAid rnCertSubject : String) : SecureChannelIds :=
  { uiccId := iccid, uiccApplId := usimRnAid, terminalId := rnCertSubject,
    terminalApplId := "Relay_Node_appli" }

@[req "REQ-33401-D.3.5-005"]
theorem terminal_appli_id (a b c : String) : (channelIds a b c).terminalApplId = "Relay_Node_appli" :=
  rfl

end FiveGLean.TS33401
