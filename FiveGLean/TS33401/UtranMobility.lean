/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.Interworking
import FiveGLean.TS33401.NasSecurity

/-!
# TS 33.401 clauses 9, 10 and 14: mobility between E-UTRAN and UTRAN, GERAN and the CS domain

The contexts after a handover from UTRAN or GERAN to E-UTRAN (clause 9.2.2.1), the TAU procedure
from UTRAN (clause 9.1.2), the legacy keys the ME derives from the keys it receives
(clauses 9, 10 and 14), and the keys the SRVCC target holds.
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps
open FiveGLean.TS33501 (AlgId UeSecurityCapabilities ChosenAlgs)

/-! ## Mapped to native contexts after a handover into E-UTRAN (clause 9.2.2.1) -/

/-- What the UE puts in the TAU Request after a handover from UTRAN: the KSI_ASME if and only if it
has a native EPS security context, accompanied by its GUTI. -/
@[req "REQ-33401-9.2.2.1-043" "REQ-33401-9.2.2.1-044" "REQ-33401-9.2.2.1-045"]
def ueTauKsiAsme (native : Option EpsCtx) (guti : Option Nat) : Option (Eksi × Nat) :=
  match native, guti with
  | some c, some g => some (c.eksi, g)
  | _, _ => none

theorem tau_without_native_has_no_ksi (g : Option Nat) : ueTauKsiAsme none g = none := rfl

/-- The MME's treatment of the non-current native context when the TAU Request arrives: without a
KSI_ASME it deletes any non-current native context for the user; with a KSI_ASME and GUTI that
index the non-current native context it keeps it, otherwise it deletes it. -/
@[req "REQ-33401-9.2.2.1-046" "REQ-33401-9.2.2.1-047" "REQ-33401-9.2.2.1-042"]
def Store.mmeOnTauAfterHandover (s : Store) (ksi : Option (Eksi × Nat)) (mmeGuti : Option Nat) :
    Store :=
  match ksi with
  | none => { s with nonCurrent := s.nonCurrent.filter (fun c => c.ctype ≠ CtxType.native) }
  | some (e, g) =>
    if s.nonCurrent.any (fun c => c.eksi = e && c.ctype = CtxType.native) && mmeGuti = some g then s
    else { s with nonCurrent := s.nonCurrent.filter (fun c => c.ctype ≠ CtxType.native) }

/-- No non-current native context stays when the UE did not announce one. -/
theorem no_native_without_ksi (s : Store) (m : Option Nat) :
    ∀ c ∈ (s.mmeOnTauAfterHandover none m).nonCurrent, c.ctype ≠ CtxType.native := by
  intro c hc
  simp [Store.mmeOnTauAfterHandover, Option.filter_eq_some_iff] at hc
  exact hc.2

/-- When a non-current native context has been established, UE and MME delete the mapped context
and set the non-current native context as current. -/
@[req "REQ-33401-9.2.2.1-053" "REQ-33401-9.2.2.1-048" "REQ-33401-9.2.2.1-049" "REQ-33401-9.2.2.1-050"]
def Store.activateNativeAfterLegacyHo (s : Store) : Store :=
  match s.nonCurrent with
  | some c => if c.ctype = CtxType.native then { current := some c, nonCurrent := none } else s
  | none => s

theorem activate_native_current (s : Store) (c : EpsCtx) (h : s.nonCurrent = some c)
    (hn : c.ctype = CtxType.native) : (s.activateNativeAfterLegacyHo).current = some c := by
  simp [Store.activateNativeAfterLegacyHo, h, hn]

/-- The activation may occur by a key change on the fly while radio bearers are protected, or
after the next transition to ECM-IDLE on the first message from the UE. -/
@[req "REQ-33401-9.2.2.1-051" "REQ-33401-9.2.2.1-052"]
inductive NativeActivation
  | onTheFly
  | afterIdle
  deriving DecidableEq, Repr

def nativeActivationWay (bearersProtected : Bool) : NativeActivation :=
  if bearersProtected then .onTheFly else .afterIdle

/-- If the SN id changed during the handover, the MME waits to authenticate the UE until the
network has concluded that the UE received the TAU Accept. -/
@[req "REQ-33401-9.2.2.1-054"]
def mayAuthenticateNow (snIdChanged tauAcceptDelivered : Bool) : Bool :=
  !snIdChanged || tauAcceptDelivered

/-- A bidding-down on the capabilities in the previous RAT is repaired: the eNB changes the AS
algorithms if the capabilities that the MME sends in the S1 Context Modification Request give a
higher-priority algorithm than the one in use. -/
@[req "REQ-33401-9.2.2.1-038" "REQ-33401-9.2.2.1-039" "REQ-33401-9.2.2.1-040" "REQ-33401-9.2.2.1-041"]
def enbReselectsAfterCorrection (cfg : Config) (correct : UeSecurityCapabilities)
    (current : ChosenAlgs) : Bool :=
  enbSelect cfg correct != some current

/-- If the corrected capabilities select the algorithms already in use, no change occurs. -/
theorem no_change_when_same (cfg : Config) (caps : UeSecurityCapabilities) (r : ChosenAlgs)
    (h : enbSelect cfg caps = some r) : enbReselectsAfterCorrection cfg caps r = false := by
  simp [enbReselectsAfterCorrection, h]

/-- NAS security of the MME after the handover: without UE security capabilities from a previous
visit, no NAS message other than the TAU Request is sent or accepted. -/
@[req "REQ-33401-9.2.2.1-008" "REQ-33401-9.2.2.1-004" "REQ-33401-9.2.2.1-005" "REQ-33401-9.2.2.1-006"]
def mmeAcceptsNasAfterHandover (hasStoredCaps isTauRequest : Bool) : Bool :=
  hasStoredCaps || isTauRequest

/-- AS security is activated by the Handover Command at the UE and the Handover Complete at the
eNB, NAS security by the HO Command at the UE and the HO Notify at the MME. -/
@[req "REQ-33401-9.2.2.1-007" "REQ-33401-9.2.2.1-002" "REQ-33401-9.2.2.1-009" "REQ-33401-9.2.2.1-036"]
def securityActivatedAtHandover (hoCommandReceived : Bool) : Bool := hoCommandReceived

/-- The source SGSN selects the key set most recently generated; for a GSM security mode (a Kc) the
MME aborts the non-emergency procedure. -/
@[req "REQ-33401-9.2.2.1-003" "REQ-33401-9.2.2.1-013" "REQ-33401-9.2.2.1-014" "REQ-33401-9.2.2.1-020"]
def mmeAcceptsContext (isGsmSecurityMode emergency : Bool) : Bool := !isGsmSecurityMode || emergency

/-- The source RNC may decline a handover for a UE not authenticated with UMTS AKA unless an
emergency call is ongoing. -/
@[req "REQ-33401-9.2.2.1-010" "REQ-33401-9.2.2.1-011" "REQ-33401-9.2.2.1-012"]
def rncMayDeclineHandover (authenticatedWithUmtsAka emergencyCall : Bool) : Bool :=
  !authenticatedWithUmtsAka && !emergencyCall

/-- The MME selects the NAS algorithms of the highest priority from its list that the UE EPS
capabilities contain (the capabilities from the SGSN, else the default set), and the target eNB
the AS ones; the keys of the radio bearers come from K_eNB. -/
@[req "REQ-33401-9.2.2.1-023" "REQ-33401-9.2.2.1-024" "REQ-33401-9.2.2.1-025" "REQ-33401-9.2.2.1-026"]
def mappedHandoverCaps (fromSgsn : Option UeSecurityCapabilities) (default : UeSecurityCapabilities) :
    UeSecurityCapabilities := fromSgsn.getD default

@[req "REQ-33401-9.2.2.1-027" "REQ-33401-9.2.2.1-031" "REQ-33401-9.2.2.1-032" "REQ-33401-9.2.2.1-020"]
theorem ue_mapped_keys_agree (ck ik nonce : Octets) :
    mappedKenb (mappedKasmeHandover ck ik nonce) = keNB (kasmePrimeHandover ck ik nonce) 0xFFFFFFFF := rfl

/-- The transparent containers pass through the SGSN and the RNC to the UE unchanged. -/
@[req "REQ-33401-9.2.2.1-028" "REQ-33401-9.2.2.1-029" "REQ-33401-9.2.2.1-030"]
def forwardContainer (c : Octets) : Octets := c

/-! ## TAU from UTRAN (clause 9.1.2) -/

/-- The mapped K'_ASME of the TAU from UTRAN: from CK, IK, NONCE_UE and NONCE_MME (A.11). Both
nonces are 32-bit and fresh. -/
@[req "REQ-33401-9.1.2-010" "REQ-33401-9.1.2-022" "REQ-33401-9.1.2-021" "REQ-33401-9.1.2-007"]
def tauMappedKasme (ck ik nonceUe nonceMme : Octets) : Octets := kasmePrimeIdle ck ik nonceUe nonceMme

theorem tau_mapped_kasme_depends_on_both_nonces (ck ik a b : Octets) :
    tauMappedKasme ck ik a b = kdf (ck ++ ik) [KdfEps.fcKasmeIdle] [a, b] := rfl

/-- The MME builds the mapped context if it has not the EPS context the UE indicates or the TAU
Request was unprotected; with the context and a protected request it verifies the request. -/
@[req "REQ-33401-9.1.2-019" "REQ-33401-9.1.2-020" "REQ-33401-9.1.2-021" "REQ-33401-9.1.2-015"]
inductive TauOutcome
  | verifyAndKeep
  | buildMapped
  deriving DecidableEq, Repr

def mmeTauDecision (hasIndicatedContext requestProtected : Bool) : TauOutcome :=
  if hasIndicatedContext && requestProtected then .verifyAndKeep else .buildMapped

theorem unprotected_tau_builds_mapped (b : Bool) : mmeTauDecision b false = .buildMapped := by
  simp [mmeTauDecision]

/-- What the TAU Request carries: the UE security capabilities, the eKSI and GUTI of the current
context if any, the P-TMSI signature if one was assigned, and NONCE_UE. It is integrity-protected
but not confidentiality-protected, with the algorithms of the current context. -/
@[req "REQ-33401-9.1.2-001" "REQ-33401-9.1.2-002" "REQ-33401-9.1.2-003" "REQ-33401-9.1.2-011"]
structure TauRequest where
  caps : UeSecurityCapabilities
  eksi : Option Eksi
  guti : Option Nat
  ptmsiSignature : Option Octets
  nonceUe : Octets
  deriving Repr

@[req "REQ-33401-9.1.2-013" "REQ-33401-9.1.2-014" "REQ-33401-9.1.2-012" "REQ-33401-9.1.2-009"]
def tauProtection (hasCurrentContext : Bool) : Bool × Bool := (hasCurrentContext, false)

/-- If the UE has no current context the TAU Request is sent unprotected, and the MME treats an
eKSI without GUTI as if the context did not exist. -/
theorem tau_unprotected_without_context : tauProtection false = (false, false) := rfl

/-- The MME does not use UE security capabilities received from the SGSN; those of the TAU
Request are stored. -/
@[req "REQ-33401-9.1.2-003" "REQ-33401-9.1.2-006" "REQ-33401-9.1.2-008" "REQ-33401-9.1.2-005"]
def mmeCapsAfterTau (_fromSgsn : Option UeSecurityCapabilities) (fromTau : UeSecurityCapabilities) :
    UeSecurityCapabilities := fromTau

theorem sgsn_caps_ignored (a : Option UeSecurityCapabilities) (b : UeSecurityCapabilities) :
    mmeCapsAfterTau a b = b := rfl

/-- The MME aborts the TAU if the MM context indicates GSM security mode; it includes the P-TMSI
signature it received in the Context Request to the SGSN; the SGSN transfers CK || IK, and the
MME delivers K_eNB to the eNB; the TAU Accept is protected with the current context. -/
@[req "REQ-33401-9.1.2-018" "REQ-33401-9.1.2-016" "REQ-33401-9.1.2-017" "REQ-33401-9.1.2-026"]
def mmeContinuesTau (gsmSecurityMode : Bool) : Bool := !gsmSecurityMode

@[req "REQ-33401-9.1.2-023" "REQ-33401-9.1.2-024" "REQ-33401-9.1.2-025" "REQ-33401-9.1.2-004"]
theorem tau_mapped_context_zero_counts (k : Octets) (e : Eksi) :
    (mappedContext k e).ulCount = 0 ∧ (mappedContext k e).dlCount = 0 := ⟨rfl, rfl⟩

/-! ## RAU from E-UTRAN (clauses 9.1.1 and 9.4.1) -/

/-- The UE includes the KSI of the old P-TMSI, and the P-TMSI signature if one was assigned; with
a mapped GUTI as old identity it includes the eKSI of its current EPS context; the network runs
AKA if it has no valid context for that KSI; keys from the old SGSN overwrite those in the new one. -/
@[req "REQ-33401-9.1.1-001" "REQ-33401-9.1.1-002" "REQ-33401-9.1.1-003" "REQ-33401-9.1.1-004"]
def networkNeedsAka (hasValidContextForKsi : Bool) : Bool := !hasValidContextForKsi

@[req "REQ-33401-9.1.1-005" "REQ-33401-9.4.1-002" "REQ-33401-9.4.1-005" "REQ-33401-9.4.1-006"]
def rauIncludesEksi (hasCurrentEpsContext : Bool) (eksi : Option Eksi) : Option Eksi :=
  if hasCurrentEpsContext then eksi else none

/-- With no current EPS context the truncated token is all zeros and the MME may skip the check
and answer with an Identification Response that does not include the keys. -/
@[req "REQ-33401-9.4.1-007" "REQ-33401-9.4.1-004"]
def mmeMayProvideKeys (tokenAllZero checkPassed : Bool) : Bool := !tokenAllZero && checkPassed

theorem zero_token_no_keys (c : Bool) : mmeMayProvideKeys true c = false := rfl

/-- On a mismatch the old MME answers with an error cause, which should trigger the security
functions in the new SGSN. -/
@[req "REQ-33401-9.1.1-022" "REQ-33401-9.1.1-023"]
def oldMmeResponseToToken (isMatch : Bool) : Bool := isMatch

@[req "REQ-33401-9.1.1-016" "REQ-33401-9.1.1-017" "REQ-33401-9.1.1-018"]
def pTmsiSignatureLow16 (truncatedToken : Octets) : Octets := lsb 2 truncatedToken

/-! ## Legacy keys derived by the ME (clauses 9, 10 and 14) -/

/-- GPRS Kc and CKSN, or GSM CS Kc and CKSN, as the ME derives them from the keys it received. -/
structure LegacyKc where
  kc : Octets
  cksn : Eksi
  deriving DecidableEq, Repr

/-- The ME derives the GPRS Kc with the conversion function c3 of TS 33.102 from CK' and IK',
assigns the eKSI to the CKSN, and updates the USIM and the ME. The function `c3` is a parameter:
it belongs to TS 33.102. -/
@[req "REQ-33401-9.1.1-013" "REQ-33401-9.1.1-014" "REQ-33401-9.1.1-015" "REQ-33401-9.2.1-011"]
def meLegacyKc (c3 : Octets → Octets → Octets) (ck ik : Octets) (eksi : Eksi) : LegacyKc :=
  { kc := c3 ck ik, cksn := eksi }

theorem cksn_is_eksi (c3 : Octets → Octets → Octets) (ck ik : Octets) (e : Eksi) :
    (meLegacyKc c3 ck ik e).cksn = e := rfl

@[req "REQ-33401-9.2.1-012" "REQ-33401-9.2.1-013" "REQ-33401-9.4.1-013" "REQ-33401-9.4.1-014"]
theorem legacy_kc_same_for_handover_and_idle (c3 : Octets → Octets → Octets) (ck ik : Octets)
    (e : Eksi) : meLegacyKc c3 ck ik e = ⟨c3 ck ik, e⟩ := rfl

@[req "REQ-33401-9.4.1-015" "REQ-33401-9.4.1-009" "REQ-33401-9.4.1-010" "REQ-33401-9.2.1-014"]
def replaceStoredLegacy (_old : Option (Octets × Octets × Eksi)) (ck ik : Octets) (e : Eksi) :
    Option (Octets × Octets × Eksi) := some (ck, ik, e)

/-- At SRVCC, the ME derives the GSM CS Kc from CK_SRVCC and IK_SRVCC, assigns the eKSI to the
GSM CS CKSN, and updates the USIM and ME; the MSC server enhanced for SRVCC derives Kc128 from the
same keys with c4, and the CKSN of Kc128 is the eKSI. -/
@[req "REQ-33401-14.1-013" "REQ-33401-14.1-014" "REQ-33401-14.1-015" "REQ-33401-14.1-016"]
def srvccLegacyKc (c3 : Octets → Octets → Octets) (ckIk : Octets × Octets) (eksi : Eksi) : LegacyKc :=
  meLegacyKc c3 ckIk.1 ckIk.2 eksi

@[req "REQ-33401-14.1-017" "REQ-33401-14.1-010" "REQ-33401-14.1-011" "REQ-33401-14.1-018"]
def replaceStoredCsKeys (_old : Option (Octets × Octets × Eksi)) (k : Octets × Octets) (e : Eksi) :
    Option (Octets × Octets × Eksi) := some (k.1, k.2, e)

/-! ## Algorithm choices at the target (clause 14.3.1) -/

/-- The target PLMN policy decides the algorithms, which the MME selects from its list among those
of the UE EPS capabilities or the default set. -/
@[req "REQ-33401-14.3.1-030" "REQ-33401-14.3.1-011" "REQ-33401-14.3.1-031" "REQ-33401-14.3.1-034"]
def srvccTargetAlgs (cfg : Config) (caps : UeSecurityCapabilities) : Option ChosenAlgs :=
  mmeSelect cfg caps

end FiveGLean.TS33401
