/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.Offload
import FiveGLean.TS33401.Resume
import FiveGLean.TS33401.UtranMobility

/-!
# TS 33.401: remaining rules that tie the other modules together

The rules of clauses 7.2.7, 7.3.2, 7.4.1, 10 and annexes E and G that restate a procedure of
another module for a specific node.
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps
open FiveGLean.TS33501 (UeSecurityCapabilities ChosenAlgs)

/-! ## NAS in E-UTRAN (clauses 7.2.5 and 7.2.7) -/

/-- The TAU Request in E-UTRAN: the UE protects it with the current EPS security context and its
algorithms, integrity protected but not confidentiality protected, and includes the GUTI and
eKSI of that context. -/
@[req "REQ-33401-7.2.7-001" "REQ-33401-7.2.7-002" "REQ-33401-7.2.7-003" "REQ-33401-7.2.7-004"]
def eutranTauProtection (hasCurrent : Bool) : Bool × Bool := tauProtection hasCurrent

/-- The UE derives the NAS keys with the algorithm identity of the NAS SMC before verifying the
SMC: the key used for the check is the one that belongs to the identity in the command. -/
@[req "REQ-33401-7.2.7-006" "REQ-33401-7.2.5.2.2-006"]
def smcKeyMatches (algInSmc algOfDerivedKey : Nat) : Bool := algInSmc == algOfDerivedKey

theorem smc_key_check_rejects_other_alg (a b : Nat) (h : a ≠ b) : smcKeyMatches a b = false := by
  simp [smcKeyMatches, h]

/-- At attach, when there is no NAS SMC before the AS SMC, K_eNB comes from the NAS COUNT of the
Attach Request; the RRC and UP keys come from that K_eNB. -/
@[req "REQ-33401-7.2.5.2.2-001" "REQ-33401-7.2.5.2.2-003" "REQ-33401-7.2.5.2.2-005"]
def attachKenb (kasme : Octets) (attachRequestCount : UInt32) : Octets := keNB kasme attachRequestCount

/-! ## Handover (clauses 7.2.8) -/

/-- The temporary K_eNB of a key change on the fly, from which the final K_eNB is derived as in a
handover (7.2.8.3 and 7.2.9.2). -/
@[req "REQ-33401-7.2.8.3-004"]
theorem final_kenb_from_temporary (kasme : Octets) (c : UInt32) (pci earfcn : Nat) :
    ueOnTheFlyKenb kasme c pci earfcn = keNBStar (keNB kasme c) pci earfcn := rfl

/-- At S1 handover the source eNB includes the AS algorithms of the source cell in the source to
target container; the target eNB selects the algorithms of its own list. -/
@[req "REQ-33401-7.2.8.4.3-009" "REQ-33401-7.2.8.1.2-001"]
def s1ContainerAlgs (sourceAlgs : ChosenAlgs) : ChosenAlgs := sourceAlgs

/-! ## User plane integrity and RRC (clauses 7.3.2 and 7.4.1) -/

/-- On a handover command that enables UP integrity protection for an E-RAB the UE generates K_UPint
if it has none, or updates it. -/
@[req "REQ-33401-7.3.2-019"]
def ueUpIntKeyAtHandover (indicated hasKey : Bool) : Bool := needsUpIntKey indicated hasKey

/-- RRC integrity protection is provided by PDCP only, and the supervision of failed checks is done
in the ME and in the eNB: both ends run the receiver of `PdcpRx`. -/
@[req "REQ-33401-7.4.1-001" "REQ-33401-7.4.1-004"]
def rrcReceiverBothEnds (me enb : PdcpRx) : Bool := me.integrityOn && enb.integrityOn

/-! ## GERAN (clauses 10.2, 10.3 and 10.5) -/

/-- The target SGSN derives the GPRS Kc from CK' and IK' with c3, assigns the eKSI to the CKSN
associated with Kc128, and selects the ciphering algorithm in GERAN. The UE does the same: SGSN and
UE end with the same pair. -/
@[req "REQ-33401-10.2.1-001" "REQ-33401-10.3.1-001" "REQ-33401-10.3.1-002" "REQ-33401-10.5.1-001"]
def sgsnLegacyKc (c3 : Octets → Octets → Octets) (ck ik : Octets) (eksi : Eksi) : LegacyKc :=
  meLegacyKc c3 ck ik eksi

theorem sgsn_and_ue_legacy_kc_agree (c3 : Octets → Octets → Octets) (ck ik : Octets) (e : Eksi) :
    sgsnLegacyKc c3 ck ik e = meLegacyKc c3 ck ik e := rfl

/-- The SGSN selects the encryption algorithm used in GERAN after handover or mobility. -/
@[req "REQ-33401-10.2.1-002" "REQ-33401-10.3.1-003" "REQ-33401-10.5.1-002"]
def sgsnSelectsGeranAlg (supported allowed : List Nat) : Option Nat :=
  allowed.find? (fun a => decide (a ∈ supported))

/-! ## SeNB and SgNB (annexes E.2 and E.3) -/

/-- An update of S-K_eNB: the SeNB asks the MeNB over X2-C when a PDCP COUNT is about to wrap, or the
MeNB decides alone; the MeNB must update every S-K_eNB when it re-keys K_eNB; the MeNB gives the new SCG
Counter to the UE in an integrity protected RRC message and both recompute the user plane keys. -/
@[req "REQ-33401-E.2.5.1-001" "REQ-33401-E.2.5.1-003" "REQ-33401-E.2.5.2-001" "REQ-33401-E.2.5.2-003"]
def updateSenbKey (s : ScgState) (reKeyKenb : Bool) : Option (Nat × ScgState) :=
  updateSecondary s reKeyKenb

theorem senb_update_fresh {s s' : ScgState} {c : Nat} (hf : s.Fresh) (rk : Bool)
    (h : updateSenbKey s rk = some (c, s')) : s'.Fresh := update_fresh hf rk h

/-- The SeNB requests the update when a COUNT is about to wrap for any DRB. -/
@[req "REQ-33401-E.2.5.1-002" "REQ-33401-E.2.5.2-002" "REQ-33401-E.2.5.2-004" "REQ-33401-E.2.5.2-005"]
def senbRequestsUpdate (counts : List Nat) (limit margin : Nat) : Bool :=
  counts.any (fun c => limit ≤ c + margin)

/-- The UE uses the indicated algorithms for the SCG DRBs. -/
@[req "REQ-33401-E.2.4.3-005"]
def ueUsesIndicatedScgAlgs (_current indicated : ChosenAlgs) : ChosenAlgs := indicated

/-- Counter check with an SeNB: the SeNB sends the expected PDCP COUNTs and bearer identities to the
MeNB, which compares the UE's response to them and may release or report. -/
@[req "REQ-33401-E.2.7-002" "REQ-33401-E.2.7-003"]
def senbCounterCheck (expected reported : List (Nat × Nat)) : List Nat :=
  counterCheckDifferences expected reported

/-- Between UE and gNB (EN-DC) ciphering applies at PDCP, and integrity applies to SRB and DRB at
PDCP when configured. -/
@[req "REQ-33401-E.3.10.1-001" "REQ-33401-E.3.10.1-002"]
def sgnbPdcpProtection (isSrb : Bool) (upIntegrityOn : Bool) : Bool × Bool :=
  (true, isSrb || upIntegrityOn)

theorem srb_always_integrity_protected (u : Bool) : (sgnbPdcpProtection true u).2 = true := by
  simp [sgnbPdcpProtection]

/-- The key S-K_WT of the target WT: derived like the eNB does, from K_eNB and the WT Counter. -/
@[req "REQ-33401-G.2.4.2-001"]
theorem target_wt_key (k : Octets) (c : Nat) : ueDerivesWtKey k c = skWt k c := rfl

end FiveGLean.TS33401
