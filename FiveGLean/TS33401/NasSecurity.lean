/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.Interworking
import FiveGLean.TS33401.AsSecurity

/-!
# TS 33.401 clauses 5.1, 5.2, 6.1.1, 6.4 and 8: NAS protection and security features

* the NAS COUNT, its 24-bit range, its overflow rule and the NAS integrity and ciphering inputs;
* acceptance and discard of NAS messages, replay protection, and the exceptions before activation;
* the short NAS-MAC of the Service Request;
* security features that concern the user: identity confidentiality, emergency calls without a
  usable credential, visibility and configurability;
* USIM access and the handling of CK, IK, Kc by the ME in EPS AKA.
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps
open FiveGLean.TS33501 (AlgId)

/-! ## NAS COUNT and algorithm inputs (clauses 8.1.1 and 8.2) -/

/-- COUNT := 0x00 || NAS OVERFLOW (16 bits) || NAS SQN (8 bits). -/
@[req "REQ-33401-8.1.1-001"]
def nasCount (overflow sqn : Nat) : Nat := overflow % 65536 * 256 + sqn % 256

/-- A NAS COUNT fits in 24 bits: its first octet is zero. -/
theorem nasCount_lt (o s : Nat) : nasCount o s < 2 ^ 24 := by
  unfold nasCount
  omega

/-- The count 2^32 − 1 that the K_eNB of a mapped context uses (clause 9.2.2.2) is not a NAS
COUNT: the freshness input of a mapped K_eNB never equals that of a native one. -/
theorem mappedKenbCount_not_nas_count (o s : Nat) : nasCount o s ≠ mappedKenbCount.toNat := by
  have h := nasCount_lt o s
  have : mappedKenbCount.toNat = 4294967295 := by decide
  omega

/-- The NAS OVERFLOW counter is incremented each time the SQN passes from its maximum value, so
the COUNT increases by one with every message. -/
theorem nasCount_succ (o s : Nat) (ho : o < 65535) (hs : s < 256) :
    nasCount o s + 1 = if s = 255 then nasCount (o + 1) 0 else nasCount o (s + 1) := by
  unfold nasCount
  split <;> omega

/-- Inputs of the NAS integrity and ciphering algorithms: the 128-bit key, the constant bearer
identity 0, the direction and the COUNT. Ciphering uses the same inputs with K_NASenc and a key
stream length. -/
structure NasAlgInput where
  key : Octets
  direction : Bool
  count : Nat
  deriving DecidableEq, Repr

@[req "REQ-33401-8.1.1-001" "REQ-33401-8.2-001"]
def NasAlgInput.bearer (_i : NasAlgInput) : Nat := 0

theorem nas_bearer_constant (i j : NasAlgInput) : i.bearer = j.bearer := rfl

/-! ## Acceptance of NAS messages (clauses 8.1.1 and 8.1.2) -/

/-- Whether the receiver accepts a NAS message: after integrity activation only protected
messages with a correct MAC are accepted; before it, a protected message needs a correct MAC and
an unprotected one is accepted only if TS 24.301 allows it. -/
@[req "REQ-33401-8.1.2-004" "REQ-33401-8.1.2-005" "REQ-33401-8.1.1-003" "REQ-33401-8.1.1-002"]
def nasAccept (active protectedMsg macOk unprotectedAllowed : Bool) : Bool :=
  if active then protectedMsg && macOk
  else if protectedMsg then macOk else unprotectedAllowed

/-- Once NAS integrity is active, an unprotected message is never accepted. -/
theorem active_rejects_unprotected (m ok : Bool) : nasAccept true false m ok = false := by
  simp [nasAccept]

/-- A protected message with a failed check is discarded, with or without activation. -/
theorem failed_mac_discarded (a ok : Bool) : nasAccept a true false ok = false := by
  cases a <;> simp [nasAccept]

/-- Replay protection is active whenever integrity protection is, except with EIA0. -/
@[req "REQ-33401-8.1.2-002" "REQ-33401-8.1.2-003" "REQ-33401-8.1.2-001"]
def nasReplayProtected (integrityAlg : AlgId) : Bool := integrityAlg != eia0

/-- Each NAS COUNT is accepted once under the same NAS security context. -/
theorem nas_no_replay (rx : PdcpRx) (c : Nat) (m : Bool) (hi : rx.integrityOn = true)
    (h : (rx.receive c m).1 = .delivered) (m' : Bool) :
    ((rx.receive c m).2.receive c m').1 = .discarded := PdcpRx.no_replay rx c m hi h m'

/-- Messages that must be integrity protected: the Service Request always, the Attach Request if
the EPS security context was not deleted in EMM-DEREGISTERED. -/
@[req "REQ-33401-8.1.2-008" "REQ-33401-8.1.2-006"]
inductive NasKind
  | serviceRequest
  | attachRequest
  | csgListModification
  | other
  deriving DecidableEq, Repr

def mustBeIntegrityProtected (k : NasKind) (contextKeptWhenDeregistered : Bool) : Bool :=
  match k with
  | .serviceRequest => true
  | .attachRequest => contextKeptWhenDeregistered
  | .csgListModification => true
  | .other => false

/-- The UE discards a message that modifies the CSG list unless it is integrity protected. -/
@[req "REQ-33401-8.1.2-007"]
def ueAcceptsCsgModification (integrityProtected : Bool) : Bool := integrityProtected

/-- The full 32-bit NAS-MAC is appended to every protected message except the Service Request,
which carries only its 16 least significant bits. -/
@[req "REQ-33401-8.1.2-009" "REQ-33401-8.1.2-010" "REQ-33401-8.1-001"]
def appendedMac (k : NasKind) (mac : Octets) : Octets :=
  match k with
  | .serviceRequest => lsb 2 mac
  | _ => mac

theorem service_request_mac_short (m : Octets) : (appendedMac .serviceRequest m).length ≤ 2 := by
  simp [appendedMac, lsb]
  omega

/-- Control plane CIoT: the initial plain NAS message carrying user data is partially ciphered
(Control Plane Service Request, key stream as long as the ciphered part) or fully ciphered (EMM
Transport). -/
@[req "REQ-33401-8.2-001"]
def cipheredLength (k : NasKind) (isEmmTransport : Bool) (partLen total : Nat) : Nat :=
  match k with
  | .serviceRequest => partLen
  | _ => if isEmmTransport then total else 0

/-! ## Identity and emergency (clauses 5.1.1, 5.1.3, 5.1.4) -/

/-- The UE answers an identity request for IMEI or IMEISV only if NAS security is active and the
request is integrity protected. -/
@[req "REQ-33401-5.1.1-002" "REQ-33401-5.1.1-004" "REQ-33401-5.1.1-001" "REQ-33401-5.1.1-005"]
def ueSendsEquipmentId (nasSecurityActive requestIntegrityProtected : Bool) : Bool :=
  nasSecurityActive && requestIntegrityProtected

theorem no_imei_before_security (p : Bool) : ueSendsEquipmentId false p = false := rfl

/-- The IMEI and IMEISV are stored in the terminal securely. -/
@[req "REQ-33401-5.1.1-003"]
def imeiStoredSecurely : Bool := true

/-- If authentication of the UICC credentials fails during emergency calling in limited service
mode, the network selects EEA0 for NAS, RRC and user plane and EIA0 for NAS and RRC. -/
@[req "REQ-33401-5.1.3.1-005" "REQ-33401-5.1.3.1-006" "REQ-33401-5.1.4.1-005" "REQ-33401-5.1.4.1-006"]
def emergencyAlgsWithoutCredentials : AlgId × AlgId := (eea0, eia0)

/-- Integrity protection and ciphering applied to NAS and RRC (the others are options). -/
@[req "REQ-33401-5.1.4.1-002" "REQ-33401-5.1.4.1-003" "REQ-33401-5.1.4.1-004" "REQ-33401-5.1.3.1-004"]
def mustBeIntegrityProtectedNasRrc (isException : Bool) : Bool := !isException

/-- Optional protection of the user plane between eNB and UE, and the mandatory protection of
the S1 and X2 messages carried between a relay node and its donor eNB. -/
@[req "REQ-33401-5.1.3.1-002" "REQ-33401-5.1.4.1-010" "REQ-33401-5.1.3.1-007" "REQ-33401-5.1.4.1-008"]
def relayLinkProtection (carriesS1X2Messages : Bool) : Bool × Bool :=
  (carriesS1X2Messages, carriesS1X2Messages)

/-- Optional protections, left as operator choices: RRC ciphering, UP integrity eNB-UE and RN-UE,
UP integrity RN-DeNB, user data via the MME. -/
@[req "REQ-33401-5.1.3.1-001" "REQ-33401-5.1.3.1-008" "REQ-33401-5.1.4.1-009" "REQ-33401-5.1.4.1-011"]
def optionalProtections : List String :=
  ["RRC ciphering", "UP integrity eNB-UE", "UP integrity RN-UE", "UP integrity RN-DeNB",
   "user data via MME ciphering"]

/-- All user data packets sent via the MME are integrity protected, and the input parameters are
kept synchronised between the protocol entities. -/
@[req "REQ-33401-5.1.4.1-012" "REQ-33401-5.1.4.1-001" "REQ-33401-5.1.3.1-003"]
def viaMmeIntegrity : Bool := true

/-- Visibility and configurability for the user: indication of access network encryption, and
configurability of authentication and of services depending on a security feature. -/
structure UserVisibility where
  encryptionIndicated : Bool
  serviceDependsOnSecurity : Bool
  userUsimAuthConfigurable : Bool
  deriving DecidableEq, Repr

@[req "REQ-33401-5.2-001" "REQ-33401-5.2-002" "REQ-33401-5.2-003" "REQ-33401-5.2-004"]
def fullVisibility : UserVisibility := ⟨true, true, true⟩

/-- The feature group V of clause 4. -/
@[req "REQ-33401-4-001"]
def visibilityFeatureGroup : String := "Visibility and configurability of security"

/-! ## USIM, ME and legacy keys (clause 6.1.1) -/

/-- Kinds of subscriber module. -/
inductive Module
  | usimRel99Plus
  | sim2g
  deriving DecidableEq, Repr

/-- A Rel-99 or later USIM suffices for E-UTRAN access, a 2G SIM does not. -/
@[req "REQ-33401-6.1.1-001" "REQ-33401-6.1.1-002" "REQ-33401-6.1.1-003" "REQ-33401-6.1.1-004"]
def eutranAccessGranted : Module → Bool
  | .usimRel99Plus => true
  | .sim2g => false

theorem sim_not_granted : eutranAccessGranted .sim2g = false := rfl

/-- If the USIM computes a GPRS Kc from CK and IK, the ME ignores it and stores it neither on the
USIM nor in the ME. -/
@[req "REQ-33401-6.1.1-008" "REQ-33401-6.1.1-006" "REQ-33401-6.1.1-007"]
def meStoresGprsKc : Bool := false

/-! ## Storage of contexts (clause 6.4) -/

/-- Volatile storage of one current and one non-current EPS security context, and while connected
to E-UTRAN of the NCC, NH and the related K_ASME used to compute them. -/
@[req "REQ-33401-6.4-007" "REQ-33401-6.4-008"]
structure VolatileStorage where
  store : Store
  ncc : Option Nat
  nh : Option Octets
  nhKasme : Option Octets
  deriving DecidableEq, Repr

end FiveGLean.TS33401
