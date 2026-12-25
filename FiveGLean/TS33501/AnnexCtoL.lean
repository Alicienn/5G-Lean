/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Services
import FiveGLean.TS33501.AsUpSecurity
import FiveGLean.TS33501.SchemeData
import FiveGLean.TS33401.Interworking

/-!
# TS 33.501 annexes C, D, F, J, K and L: subscriber identity concealment,
null algorithms, EAP identities, SRVCC, 5G LAN and time sensitive communication

The ECIES profiles of Annex C are in `FiveGLean.Crypto.Ecies` and the SUCI
computation in `SuciCompute.lean`.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-! ## Null ciphering and integrity (annex D)

NEA0 and the NIA0 output are in `FiveGLean.Crypto.Zuc`. -/

/-- NIA0 is used on no data radio bearer, and on a signalling radio bearer only
for unauthenticated emergency sessions. -/
def nia0Allowed (dataBearer unauthenticatedEmergency : Bool) : Bool :=
  !dataBearer && unauthenticatedEmergency

theorem nia0_never_on_drb (e : Bool) : nia0Allowed true e = false := rfl

/-- The integrity algorithm that protects a radio bearer: the selected one, except that NIA0
(identity 0) protects nothing where it is not allowed. -/
def bearerIntegrityAlgorithm (selected : Nat) (dataBearer unauthenticatedEmergency : Bool) :
    Option Nat :=
  if selected == 0 && !nia0Allowed dataBearer unauthenticatedEmergency then none
  else some selected

/-- NIA0 protects a signalling radio bearer only in an unauthenticated emergency session. -/
@[req "REQ-33501-D.1-007"]
theorem nia0_on_signalling_bearer_only_in_unauthenticated_emergency
    (unauthenticatedEmergency : Bool)
    (used : bearerIntegrityAlgorithm (selected := 0) (dataBearer := false)
      unauthenticatedEmergency = some 0) :
    unauthenticatedEmergency = true := by
  cases unauthenticatedEmergency <;> simp_all [bearerIntegrityAlgorithm, nia0Allowed]

/-- NIA0 protects no data radio bearer. -/
@[req "REQ-33501-D.1-008"]
theorem nia0_protects_no_data_bearer (unauthenticatedEmergency : Bool) :
    bearerIntegrityAlgorithm (selected := 0) (dataBearer := true) unauthenticatedEmergency =
      none := by
  cases unauthenticatedEmergency <;> rfl

@[req "REQ-33501-D.3.1.1-001" "REQ-33501-D.2.1.1-001"]
def directionBit (downlink : Bool) : Nat := if downlink then 1 else 0

/-! ## EAP identities (annex F) -/

/-- The EAP requests for an identity a UE can still receive. -/
inductive EapIdentityRequest where
  /-- EAP-Request/Identity. -/
  | identity
  /-- EAP-Request/AKA-Identity with AT_PERMANENT_REQ. -/
  | akaPermanent
  /-- EAP-Request/AKA-Identity with AT_FULLAUTH_REQ. -/
  | akaFullAuth
  /-- EAP-Request/AKA-Identity with AT_ANY_ID_REQ. -/
  | akaAny
  deriving DecidableEq, Repr

/-- The responses of the UE. -/
inductive EapIdentityAnswer where
  /-- EAP-Response/Identity. -/
  | identity (id : List Char)
  /-- EAP-Response/AKA-Identity with AT_IDENTITY. -/
  | akaIdentity (atIdentity : List Char)
  /-- EAP-Response/AKA-Client-Error. -/
  | clientError (errorCode : String)
  deriving DecidableEq, Repr

/-- A client error ends the authentication exchange. -/
def EapIdentityAnswer.terminates : EapIdentityAnswer → Bool
  | .clientError _ => true
  | _ => false

/-- The 5G UE answers identity requests as in Table F.2-1. It holds no permanent identity to
give: `suci` is the SUCI of the Registration Request and `fastReauthId` a fast
re-authentication identity when the UE supports that. -/
@[req "REQ-33501-F.2-002" "REQ-33501-F.2-003"]
def ueOnEapIdentityRequest (suci : List Char) (fastReauthId : Option (List Char)) :
    EapIdentityRequest → EapIdentityAnswer
  | .identity => .identity suci
  | .akaPermanent => .clientError "unable to process packet"
  | .akaFullAuth => .akaIdentity suci
  | .akaAny => .akaIdentity (fastReauthId.getD suci)

/-- A request for the permanent identity gets a client error with the code "unable to
process packet", and the authentication exchange terminates. -/
@[req "REQ-33501-F.2-004"]
theorem permanent_identity_request_terminates (suci : List Char)
    (fastReauthId : Option (List Char)) :
    ueOnEapIdentityRequest suci fastReauthId .akaPermanent =
        .clientError "unable to process packet" ∧
      (ueOnEapIdentityRequest suci fastReauthId .akaPermanent).terminates = true :=
  ⟨rfl, rfl⟩

/-- The identity of the SUPI in the key derivation: the IMSI digits, or the NAI
of a network specific identifier, GLI or GCI. -/
def identityOfSupi : FiveGLean.TS23003.Subscriber.Supi → List Char
  | .imsi i => i.toChars
  | .nsi n => n.toChars
  | .gli n => n.toChars
  | .gci n => n.toChars

/-- The identity is set for key derivation when `AT_KDF_INPUT` has the prefix
"5G:", `AT_KDF` is 1 and this is not a fast re-authentication. -/
@[req "REQ-33501-F.3-001"]
def keyDerivationIdentity (kdfInput : String) (atKdf : Nat) (fastReauth : Bool)
    (supi : FiveGLean.TS23003.Subscriber.Supi) : Option (List Char) :=
  if kdfInput.startsWith "5G:" && atKdf == 1 && !fastReauth then some (identityOfSupi supi)
  else none

@[req "REQ-33501-F.3-002" "REQ-33501-F.3-003" "REQ-33501-F.3-004" "REQ-33501-F.3-005"]
theorem identity_by_supi_type (i : FiveGLean.TS23003.Subscriber.Imsi)
    (n : FiveGLean.TS23003.Subscriber.Nai) :
    identityOfSupi (.imsi i) = i.toChars ∧ identityOfSupi (.nsi n) = n.toChars ∧
      identityOfSupi (.gli n) = n.toChars ∧ identityOfSupi (.gci n) = n.toChars :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## SRVCC from 5G to UTRAN (annex J) -/

/-- After an SRVCC session from 5G to UTRAN has ended, the UE accesses 5G only
after a successful (re)authentication in 5GS. -/
def mayAccess5g (afterSrvcc reauthenticatedSince : Bool) : Bool :=
  !afterSrvcc || reauthenticatedSince

/-- What happens to an access request of a UE to 5G. -/
inductive Access5gOutcome where
  | accessAllowed
  | authenticationRequired
  deriving DecidableEq, Repr

def access5gRequest (afterSrvcc reauthenticatedSince : Bool) : Access5gOutcome :=
  if mayAccess5g afterSrvcc reauthenticatedSince then .accessAllowed
  else .authenticationRequired

/-- After an SRVCC session to UTRAN, a UE that has not re-authenticated in 5GS since then does
not get access to 5G. -/
@[req "REQ-33501-J.1.1-002"]
theorem no_5g_access_after_srvcc_without_reauthentication :
    access5gRequest (afterSrvcc := true) (reauthenticatedSince := false) =
        .authenticationRequired ∧
      access5gRequest (afterSrvcc := true) (reauthenticatedSince := true) = .accessAllowed :=
  ⟨rfl, rfl⟩

/-- What the AMF sends to the MME_SRVCC in the Forward Relocation Request. -/
structure SrvccRequest where
  kasme : Octets
  eksi : Nat
  capability : Octets
  deriving DecidableEq, Repr

/-- The AMF derives K_ASME_SRVCC from K_AMF and the current downlink NAS COUNT
(A.21), assigns ngKSI to eKSI and sends both with the UE security capability. -/
@[req "REQ-33501-J.1.2-001"]
def amfSrvcc (kamfKey : Octets) (downlink ngKsi : Nat) (capability : Octets) : SrvccRequest :=
  ⟨kasmeSrvcc kamfKey (natBE 4 downlink), ngKsi, capability⟩

/-- The AMF assigns ngKSI to eKSI and transfers it with the new K_ASME_SRVCC and the UE
security capability to the MME_SRVCC. -/
@[req "REQ-33501-J.1.2-002"]
theorem forward_relocation_carries_eksi_key_and_capability (kamfKey : Octets)
    (downlink ngKsi : Nat) (ueSecurityCapability : Octets) :
    amfSrvcc kamfKey downlink ngKsi ueSecurityCapability =
      { kasme := kasmeSrvcc kamfKey (natBE 4 downlink), eksi := ngKsi,
        capability := ueSecurityCapability } := rfl

/-- The request carries the derived key. -/
theorem srvcc_sends_derived_key (k : Octets) (n i : Nat) (c : Octets) :
    (amfSrvcc k n i c).kasme = kasmeSrvcc k (natBE 4 n) := rfl

/-- K_AMF does not leave the AMF: what the AMF sends towards the MSC depends on K_AMF
only through K_ASME_SRVCC, so two values of K_AMF with the same derived key give the
same message. -/
@[req "REQ-33501-J.1.1-003"]
theorem srvcc_request_reveals_only_derived_key (k1 k2 : Octets) (n i : Nat) (c : Octets)
    (h : kasmeSrvcc k1 (natBE 4 n) = kasmeSrvcc k2 (natBE 4 n)) :
    amfSrvcc k1 n i c = amfSrvcc k2 n i c := by
  simp [amfSrvcc, h]

/-- The 4 least significant bits of the COUNT in the handover command. -/
structure SrvccHoCommand where
  countLsb : Nat
  deriving DecidableEq, Repr

/-- The HO command of the AMF to the gNB. -/
def amfSrvccHoCommand (downlink : Nat) : SrvccHoCommand := ⟨downlink % 16⟩

/-- The HO command of the gNB to the UE takes the bits received from the AMF. -/
def gnbSrvccHoCommand (fromAmf : SrvccHoCommand) : SrvccHoCommand := ⟨fromAmf.countLsb⟩

@[req "REQ-33501-J.1.2-005"]
theorem ue_receives_count_bits (downlink : Nat) :
    (gnbSrvccHoCommand (amfSrvccHoCommand downlink)).countLsb = downlink % 16 := rfl

/-- What the AMF produces for one SRVCC handover: the request to the MME_SRVCC, the HO
command to the gNB and its downlink NAS COUNT afterwards. -/
structure SrvccAmfStep where
  request : SrvccRequest
  hoCommand : SrvccHoCommand
  downlink : Nat
  deriving DecidableEq, Repr

/-- The AMF derives the key with its current downlink COUNT, increases the COUNT by one
and puts the low bits of the COUNT it used in the HO command. -/
def amfSrvccStep (kamfKey : Octets) (downlink ngKsi : Nat) (capability : Octets) :
    SrvccAmfStep :=
  ⟨amfSrvcc kamfKey downlink ngKsi capability, amfSrvccHoCommand downlink, downlink + 1⟩

/-- The 4 bits in the HO command are those of the COUNT that K_ASME_SRVCC was derived
with, not those of the increased COUNT. -/
@[req "REQ-33501-J.1.2-004"]
theorem srvcc_ho_command_bits_match_key (k : Octets) (d i : Nat) (c : Octets) :
    (amfSrvccStep k d i c).request.kasme = kasmeSrvcc k (natBE 4 d) ∧
      (amfSrvccStep k d i c).hoCommand.countLsb = d % 16 ∧
      (amfSrvccStep k d i c).downlink = d + 1 := ⟨rfl, rfl, rfl⟩

/-- The UE estimates the downlink COUNT from the 4 low bits in the handover command:
the first value above its stored COUNT with those bits. -/
def ueSrvccEstimate (stored lsb : Nat) : Nat :=
  if stored < stored - stored % 16 + lsb then stored - stored % 16 + lsb
  else stored - stored % 16 + lsb + 16

/-- The UE derives K_ASME_SRVCC from K_AMF and the COUNT estimated from the 4
bits. -/
@[req "REQ-33501-J.1.2-006"]
def ueSrvcc (kamfKey : Octets) (stored lsb ngKsi : Nat) : Nat × Octets :=
  (ngKsi, kasmeSrvcc kamfKey (natBE 4 (ueSrvccEstimate stored lsb)))

/-- The 4 bits are enough while the AMF's COUNT is ahead of the UE's stored one by 1 to 16. -/
theorem ueSrvccEstimate_correct (s d : Nat) (h1 : s < d) (h2 : d ≤ s + 16) :
    ueSrvccEstimate s (d % 16) = d := by
  unfold ueSrvccEstimate
  split <;> omega

/-- UE and AMF derive the same K_ASME_SRVCC inside that window. -/
theorem srvcc_agreement (k c : Octets) (s d i : Nat) (h1 : s < d) (h2 : d ≤ s + 16) :
    (ueSrvcc k s (amfSrvccHoCommand d).countLsb i).2 = (amfSrvcc k d i c).kasme := by
  simp [ueSrvcc, amfSrvcc, amfSrvccHoCommand, ueSrvccEstimate_correct s d h1 h2]

/-- Outside that window the UE estimates another COUNT: the estimate never exceeds
the stored COUNT by more than 16. -/
theorem srvcc_wrong_outside_window (s : Nat) :
    ueSrvccEstimate s ((s + 17) % 16) ≠ s + 17 := by
  unfold ueSrvccEstimate
  split <;> omega

/-- The MME_SRVCC derives CK_SRVCC and IK_SRVCC from the key it received with a
downlink NAS COUNT of zero, and identifies them by the eKSI it received. -/
def mmeSrvccPsKeys (r : SrvccRequest) : Nat × Octets × Octets :=
  (r.eksi, FiveGLean.TS33401.srvccKeys r.kasme 0)

/-- On the MME_SRVCC the downlink NAS COUNT that enters the derivation of CK_SRVCC and
IK_SRVCC has the value zero. -/
@[req "REQ-33501-J.1.2-003"]
def mmeSrvccCkIk (r : SrvccRequest) : Nat × Octets × Octets :=
  let downlinkNasCount : UInt32 := 0
  (r.eksi, FiveGLean.TS33401.srvccKeys r.kasme downlinkNasCount)

/-- The UE derives CK_SRVCC and IK_SRVCC from its K_ASME_SRVCC with a downlink NAS COUNT
of zero, and identifies them by eKSI = ngKSI. -/
def ueSrvccPsKeys (kamfKey : Octets) (stored lsb ngKsi : Nat) : Nat × Octets × Octets :=
  let k := ueSrvcc kamfKey stored lsb ngKsi
  (k.1, FiveGLean.TS33401.srvccKeys k.2 0)

/-- In the UE the downlink NAS COUNT that enters the derivation of CK_SRVCC and IK_SRVCC
from K_ASME_SRVCC has the value zero. -/
@[req "REQ-33501-J.1.2-007"]
def ueSrvccCkIk (kamfKey : Octets) (stored lsb ngKsi : Nat) : Nat × Octets × Octets :=
  let (eksi, kasmeFromKamf) := ueSrvcc kamfKey stored lsb ngKsi
  let downlinkNasCount : UInt32 := 0
  (eksi, FiveGLean.TS33401.srvccKeys kasmeFromKamf downlinkNasCount)

/-- The UE identifies CK_SRVCC and IK_SRVCC as the MME_SRVCC does: same identifier and
same keys on both sides. -/
@[req "REQ-33501-J.1.2-008"]
theorem srvcc_ps_keys_identified (k c : Octets) (s d i : Nat) (h1 : s < d) (h2 : d ≤ s + 16) :
    ueSrvccPsKeys k s (amfSrvccHoCommand d).countLsb i = mmeSrvccPsKeys (amfSrvcc k d i c) := by
  simp [ueSrvccPsKeys, mmeSrvccPsKeys, ueSrvcc, amfSrvcc, amfSrvccHoCommand,
    ueSrvccEstimate_correct s d h1 h2]

/-! ## 5G LAN and time sensitive communication (annexes K and L) -/

/-- One UP security policy for all PDU sessions of a LAN group. -/
@[req "REQ-33501-K.3-001"]
def uniformGroupPolicy {α : Type} [BEq α] (policies : List α) : Bool :=
  policies.all fun p => policies.head? == some p

/-- Integrity and ciphering both required. -/
def tscUpPolicy : UpPolicy := ⟨.required, .required⟩

/-- The UP security enforcement information for data from the gNB to a UE: "required"
when the UE is a 5GS TSC enabled UE, else the policy that applies otherwise. -/
def upPolicyTowards (tscEnabledUe : Bool) (otherwise : UpPolicy) : UpPolicy :=
  if tscEnabledUe then tscUpPolicy else otherwise

/-- Towards a 5GS TSC enabled UE the UP security enforcement information says "required"
for integrity protection and for ciphering, whatever applies to other UEs. -/
@[req "REQ-33501-L.3-002"]
theorem tsc_enabled_ue_policy_required (otherwise : UpPolicy) :
    upPolicyTowards (tscEnabledUe := true) otherwise =
      { integrity := .required, confidentiality := .required } := rfl

/-- TSC user data, (g)PTP included, is protected by the UP security of clause
6.6: every accepted session of such a UE has both UP keys, derived from K_gNB for the
selected algorithms. -/
@[req "REQ-33501-L.3-001"]
theorem tsc_data_protected (kgnb : Octets) (algs : ChosenAlgs) (p : UpPolicy)
    (c : UpCapability) (i j : Bool) (a : UpActivation)
    (h : admitSession (upPolicyTowards true p) c i j = some a) :
    (upKeys kgnb a algs).kUpInt = some (FiveGLean.Crypto.Kdf.algKey kgnb .upInt
        (UInt8.ofNat algs.integrity.val) 128) ∧
      (upKeys kgnb a algs).kUpEnc = some (FiveGLean.Crypto.Kdf.algKey kgnb .upEnc
        (UInt8.ofNat algs.ciphering.val) 128) := by
  have x := required_is_on _ c i j a h
  have hi : a.integrity = true := x.1 rfl
  have hc : a.confidentiality = true := x.2 rfl
  simp [upKeys, hi, hc]

end FiveGLean.TS33501
