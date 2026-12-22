/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.UtranMobility

/-!
# TS 33.401 clauses 14.2 and 14.3: SRVCC from UTRAN or GERAN to E-UTRAN

In the CS to PS handover the MSC server enhanced for SRVCC derives CK'_PS and IK'_PS from a
NONCE_MSC and the latest CS keys, with a function of TS 33.102 that this specification does not
define (the model takes it as a parameter). The MME sets the K'_ASME of the mapped context to the
concatenation CK'_PS || IK'_PS, with no further derivation, and derives K_eNB and the NAS keys from
it. The model shows that the UE and the MME reach the same mapped context, that a GSM subscriber
is refused, and that the mapped context becomes the current one.
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps
open FiveGLean.TS33501 (UeSecurityCapabilities ChosenAlgs)

/-- A key set of the CS domain: CK, IK and the KSI. -/
structure CsKeySet where
  ck : Octets
  ik : Octets
  ksi : Eksi
  deriving DecidableEq, Repr

/-- The MSC server enhanced for SRVCC selects the key set most recently generated (by a UMTS AKA
run or a mapped context), whether or not UE and MSC have taken it into use. -/
@[req "REQ-33401-14.3.1-002" "REQ-33401-14.3.1-003" "REQ-33401-14.3.1-004" "REQ-33401-14.3.1-001"]
def latestKeySet (sets : List (Nat × CsKeySet)) : Option CsKeySet :=
  (sets.foldl (fun (acc : Option (Nat × CsKeySet)) k =>
      match acc with
      | none => some k
      | some a => if a.1 < k.1 then some k else some a) none).map (·.2)

/-- The MSC derives CK'_PS and IK'_PS from NONCE_MSC and the latest CK_CS and IK_CS with the
function of TS 33.102 B.6 (the parameter `f`), and sets KSI'_PS to the KSI_CS of that key set. -/
@[req "REQ-33401-14.3.1-013" "REQ-33401-14.3.1-014" "REQ-33401-14.3.1-015"]
def mscDerivePs (f : Octets → Octets → Octets × Octets) (nonceMsc : Octets) (k : CsKeySet) :
    Octets × Octets × Eksi :=
  let r := f nonceMsc (k.ck ++ k.ik)
  (r.1, r.2, k.ksi)

/-- GSM subscribers: the MSC derives GPRS Kc' with the function of TS 33.102 B.7 and sends it with
CKSN'_PS; the MME rejects a CS to PS handover request that carries a Kc'. -/
@[req "REQ-33401-14.3.1-016" "REQ-33401-14.3.1-017" "REQ-33401-14.3.1-019" "REQ-33401-14.3.1-020"]
def mmeAcceptsCsToPsRequest (carriesGprsKc : Bool) : Bool := !carriesGprsKc

theorem gsm_subscriber_rejected : mmeAcceptsCsToPsRequest true = false := rfl

/-- UMTS subscribers: CK'_PS, IK'_PS and KSI'_PS go to the target MME in the CS to PS handover
request. -/
@[req "REQ-33401-14.3.1-018" "REQ-33401-14.3.1-005"]
def umtsRequestContent (k : Octets × Octets × Eksi) : Octets × Octets × Eksi := k

/-- The MME builds the mapped context with K'_ASME equal to CK'_PS || IK'_PS and the KSI_SGSN equal to
KSI'_PS, and ignores any CK, IK, Kc, CKSN and KSI from the old SGSN. -/
@[req "REQ-33401-14.3.1-021" "REQ-33401-14.3.1-022" "REQ-33401-14.3.1-023" "REQ-33401-14.3.1-024"]
def srvccMappedContext (ckPs ikPs : Octets) (ksiPs : Eksi) : EpsCtx :=
  mappedContext (ckPs ++ ikPs) ksiPs

theorem srvcc_kasme_is_concatenation (ck ik : Octets) (e : Eksi) :
    (srvccMappedContext ck ik e).kasme = ck ++ ik := rfl

theorem srvcc_context_is_mapped (ck ik : Octets) (e : Eksi) :
    (srvccMappedContext ck ik e).ctype = CtxType.mapped := rfl

/-- For a UMTS subscriber the UE silently discards the NONCE_MME received in the NAS Security
Transparent Container: the K'_ASME it derives depends only on CK'_PS and IK'_PS, as at the MME. -/
@[req "REQ-33401-14.3.1-039" "REQ-33401-14.3.1-040"]
def ueSrvccKasme (ckPs ikPs _nonceMme : Octets) : Octets := ckPs ++ ikPs

theorem ue_kasme_ignores_nonce (ck ik n m : Octets) :
    ueSrvccKasme ck ik n = ueSrvccKasme ck ik m := rfl

theorem ue_and_mme_kasme_agree (ck ik n : Octets) (e : Eksi) :
    ueSrvccKasme ck ik n = (srvccMappedContext ck ik e).kasme := rfl

/-- K'_ASME has the 256 bits the KDF needs as a key when CK'_PS and IK'_PS have 128 bits each. -/
theorem srvcc_kasme_length (ck ik : Octets) (hc : ck.length = 16) (hi : ik.length = 16) :
    (ck ++ ik).length = 32 := by
  simp [hc, hi]

/-- K_eNB of the mapped context and the AS keys the eNB derives from it (A.7). -/
@[req "REQ-33401-14.3.1-025" "REQ-33401-14.3.1-033" "REQ-33401-14.3.1-034" "REQ-33401-14.3.1-035"]
def srvccKenb (ckPs ikPs : Octets) : Octets := mappedKenb (ckPs ++ ikPs)

/-- The counts of the mapped context start at zero and the context becomes the current one, the
native current context becoming the non-current native one; a stored non-current native context is
overwritten in that case. -/
@[req "REQ-33401-14.3.1-042" "REQ-33401-14.3.1-043" "REQ-33401-14.3.1-044" "REQ-33401-14.3.1-045"]
theorem srvcc_handover_in (s : Store) (ck ik : Octets) (e : Eksi) (c : EpsCtx)
    (h : s.current = some c) (hn : c.ctype = CtxType.native) :
    (s.mappedHandoverIn (srvccMappedContext ck ik e)).current = some (srvccMappedContext ck ik e) ∧
    (s.mappedHandoverIn (srvccMappedContext ck ik e)).nonCurrent = some c :=
  ⟨rfl, mappedHandoverIn_keeps_native s _ c h hn⟩

/-- At the end the mapped context is deleted if the native one is kept, as for a handover from
UTRAN. -/
@[req "REQ-33401-14.3.1-047"]
theorem srvcc_mapped_dropped (s : Store) : ∀ c ∈ s.dropMapped.current, c.ctype = CtxType.native :=
  dropMapped_no_mapped s

/-- The MME uses the UE EPS security capabilities it has (from the old SGSN or its own records)
instead of the default set, and processes any authentication vectors from the old SGSN. -/
@[req "REQ-33401-14.3.1-027" "REQ-33401-14.3.1-028" "REQ-33401-14.3.1-029"]
def srvccCaps (known : Option UeSecurityCapabilities) (default : UeSecurityCapabilities) :
    UeSecurityCapabilities := known.getD default

theorem known_caps_not_replaced_by_default (k d : UeSecurityCapabilities) :
    srvccCaps (some k) d = k := rfl

/-- The MME includes KSI_SGSN, NONCE_MME and the selected NAS algorithms in the NAS Security
Transparent Container, and K_eNB with the UE capabilities in the Allocate Resources message; the
transparent containers travel through the MSC server and the RNC or BSC to the UE. -/
@[req "REQ-33401-14.3.1-032" "REQ-33401-14.3.1-036" "REQ-33401-14.3.1-037" "REQ-33401-14.3.1-038"]
def srvccContainer (c : Octets) : Octets := forwardContainer c

/-- NAS and AS security activation points at the UE, eNB and MME; the messages after the
confirmation follow the policy of the target PLMN. -/
@[req "REQ-33401-14.3.1-006" "REQ-33401-14.3.1-007" "REQ-33401-14.3.1-008" "REQ-33401-14.3.1-009"]
def srvccActivated (hoCommandReceived : Bool) : Bool := securityActivatedAtHandover hoCommandReceived

@[req "REQ-33401-14.3.1-010" "REQ-33401-14.3.1-011" "REQ-33401-14.3.1-012" "REQ-33401-14.3.1-046"]
def srvccMmeAccepts (hasStoredCaps isTauRequest : Bool) : Bool :=
  mmeAcceptsNasAfterHandover hasStoredCaps isTauRequest

/-! ## SRVCC for emergency calls (clause 14.2) -/

/-- The kind of EPS emergency session at SRVCC. -/
inductive EmergencySession
  | authenticated  -- complies with clause 15.2.1
  | unauthenticated  -- complies with clause 15.2.2
  deriving DecidableEq, Repr

/-- The security procedure of clause 14.1 applies for an emergency session that complies with 15.2.1
and not for one that complies with 15.2.2: no key derivation is then needed. -/
@[req "REQ-33401-14.2-001" "REQ-33401-14.2-002"]
def srvccKeyDerivationNeeded : EmergencySession → Bool
  | .authenticated => true
  | .unauthenticated => false

theorem unauthenticated_emergency_srvcc_no_keys :
    srvccKeyDerivationNeeded .unauthenticated = false := rfl

end FiveGLean.TS33401
