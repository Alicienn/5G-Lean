/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.AsSecurity
import FiveGLean.TS33401.SecurityContext

/-!
# TS 33.401 clauses 7.1, 7.2.6, 7.2.9 and 7.2.11: GUTI, setup of radio protection, key change on
the fly, and RRC suspend and resume

* the freshness parameter of K_eNB at the transition to ECM-CONNECTED (clause 7.2.6.2);
* local K_eNB refresh and re-keying, who initiates them and when a key change on the fly is
  allowed (clauses 7.2.9.1 and 7.2.9.2), and which NH is used while a context modification is in
  progress;
* RRC suspend and resume (clause 7.2.11): the keys the eNB deletes, the fresh {NH, NCC} pair,
  the Resume ID, the ShortResumeMAC-I and the new K_eNB, also with early data transmission.
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps
open FiveGLean.TS33501 (AlgId)

/-! ## GUTI (clause 7.1) -/

/-- A new GUTI is sent to the UE only after a successful activation of NAS security. -/
@[req "REQ-33401-7.1-002" "REQ-33401-7.1-001" "REQ-33401-7.1-003"]
def mayAssignGuti (nasSecurityActive : Bool) : Bool := nasSecurityActive

theorem no_guti_without_nas_security : mayAssignGuti false = false := rfl

/-! ## Freshness parameter of K_eNB (clauses 7.2.5.2.2 and 7.2.6.2) -/

/-- Where the uplink NAS COUNT used to derive K_eNB comes from: the initial NAS message
(Attach Request, Service Request, EMM transport), or the most recent NAS Security Mode Complete. -/
inductive KenbCountSource
  | initialNasMessage
  | securityModeComplete
  deriving DecidableEq, Repr

/-- The count is that of the NAS Security Mode Complete if there was one after the initial
message, else that of the initial message that moved the UE to ECM-CONNECTED. -/
@[req "REQ-33401-7.2.6.2-013" "REQ-33401-7.2.6.2-015" "REQ-33401-7.2.6.2-014" "REQ-33401-7.2.6.2-002"]
def kenbCountSource (smcAfterInitial : Bool) : KenbCountSource :=
  if smcAfterInitial then .securityModeComplete else .initialNasMessage

/-- A NAS procedure that runs AKA sets both NAS COUNTs of the new K_ASME to the start value. -/
@[req "REQ-33401-7.2.6.2-012" "REQ-33401-7.2.5.2.2-002" "REQ-33401-7.2.5.2.2-004"]
theorem aka_resets_counts (k : Octets) (e : Eksi) :
    ((Store.akaSuccess ⟨none, none⟩ k e).nonCurrent.map (·.ulCount)) = some 0 := rfl

/-- The initial NAS message is integrity protected by the current context if any; otherwise the
UE signals "no key available". -/
@[req "REQ-33401-7.2.6.1-003" "REQ-33401-7.2.6.1-004" "REQ-33401-7.2.6.1-001" "REQ-33401-7.2.6.1-005"]
def initialNasProtection (hasCurrent : Bool) : Bool := hasCurrent

/-- On release of the RRC connection the UE and the eNB delete their AS keys: only the NAS
context remains in ECM-IDLE. -/
@[req "REQ-33401-7.2.6.1-006" "REQ-33401-7.2.6.1-002"]
def asKeysAfterRelease : Option Octets := none

/-! ## Key refresh and re-keying (clause 7.2.9.1) -/

/-- Who starts a change of keys. -/
inductive KeyInitiator
  | enb
  | mme
  deriving DecidableEq, Repr

/-- What changes. -/
inductive KeyChange
  | localKenbRefresh
  | asRekey
  | nasRekey
  deriving DecidableEq, Repr

/-- The eNB initiates a refresh when a PDCP COUNT is about to be re-used with the same Radio
Bearer identity and the same key; the MME initiates re-keying when a different context has to
be activated. -/
@[req "REQ-33401-7.2.9.1-001" "REQ-33401-7.2.9.1-003" "REQ-33401-7.2.9.1-005" "REQ-33401-7.2.9.1-002"]
def initiator : KeyChange → KeyInitiator
  | .localKenbRefresh => .enb
  | .asRekey => .mme
  | .nasRekey => .mme

/-- Re-keying the whole hierarchy goes top down: K_ASME first, then the NAS keys, then K_eNB and
the AS keys. -/
@[req "REQ-33401-7.2.9.1-006" "REQ-33401-7.2.9.1-004" "REQ-33401-7.2.9.1-007"]
def fullRekeyOrder : List String := ["K_ASME", "K_NASenc and K_NASint", "K_eNB", "AS keys"]

/-- A key change on the fly is allowed after a successful AKA that activates a partial native
context, when re-activating a non-current full native context after handover from GERAN or
UTRAN, or to create a new K_eNB from the current K_ASME. In the last case a NAS SMC runs first
to provide a fresh uplink NAS COUNT. -/
@[req "REQ-33401-7.2.9.2-001" "REQ-33401-7.2.9.2-002" "REQ-33401-7.2.9.2-003" "REQ-33401-7.2.9.2-004"]
inductive OnTheFlyCause
  | afterAka
  | reactivateAfterLegacyHandover
  | newKenbFromCurrentKasme
  deriving DecidableEq, Repr

@[req "REQ-33401-7.2.9.2-005" "REQ-33401-7.2.9.2-006"]
def needsNasSmcFirst : OnTheFlyCause → Bool
  | .newKenbFromCurrentKasme => true
  | _ => false

/-- The UE derives a temporary K_eNB from K_ASME and the uplink COUNT of the latest NAS Security
Mode Complete, then K_eNB* from it as in a handover; the eNB uses the K_eNB it got from the MME,
equal to that temporary key, as the basis of its own derivation. -/
@[req "REQ-33401-7.2.9.2-007" "REQ-33401-7.2.9.2-008" "REQ-33401-7.2.9.2-009" "REQ-33401-7.2.9.2-010"]
def ueOnTheFlyKenb (kasme : Octets) (smcUlCount : UInt32) (pci earfcn : Nat) : Octets :=
  keNBStar (keNB kasme smcUlCount) pci earfcn

theorem on_the_fly_agree (kasme : Octets) (c : UInt32) (pci earfcn : Nat) :
    ueOnTheFlyKenb kasme c pci earfcn = keNBStar (keNB kasme c) pci earfcn := rfl

/-- During the context modification both sides use the NH derived from the old K_ASME until the
modification completes (the UE at RRC Reconfiguration Complete, the MME at the UE Context
Modification Response); the new one only afterwards. -/
@[req "REQ-33401-7.2.9.2-013" "REQ-33401-7.2.9.2-014" "REQ-33401-7.2.9.2-012"]
def nhSource (modificationComplete : Bool) (oldNh newNh : Octets) : Octets :=
  if modificationComplete then newNh else oldNh

/-- The eNB deletes any old NH when the modification completes. -/
@[req "REQ-33401-7.2.9.2-015"]
def enbNhAfterModification (complete : Bool) (old : Option Octets) : Option Octets :=
  if complete then none else old

theorem old_nh_deleted (o : Option Octets) : enbNhAfterModification true o = none := rfl

/-- If the AS level re-keying fails the MME runs another NAS security mode procedure before the
next AS re-keying. -/
@[req "REQ-33401-7.2.9.2-011"]
def needsNasSmcAfterFailure (asRekeyFailed : Bool) : Bool := asRekeyFailed

/-- NAS keys: new NAS keys follow every AKA, and the MME activates fresh keys before a NAS COUNT
would wrap around. -/
@[req "REQ-33401-7.2.9.4-001" "REQ-33401-7.2.9.4-002"]
def mustRefreshNasKeys (count : Nat) (limit : Nat) (margin : Nat) : Bool := limit ≤ count + margin

theorem refresh_before_wrap (count limit margin : Nat) (h : count + margin < limit) :
    mustRefreshNasKeys count limit margin = false := by
  simp [mustRefreshNasKeys]
  omega

/-! ## RRC suspend (clause 7.2.11.2) -/

/-- The AS keys held by the eNB for a UE. -/
structure AsKeys where
  kenb : Option Octets
  krrcEnc : Option Octets
  krrcInt : Option Octets
  kupEnc : Option Octets
  deriving DecidableEq, Repr

/-- At suspend with a fresh {NH, NCC} pair the eNB keeps only K_RRCint and deletes the other
keys; without one it keeps all the AS keys. -/
@[req "REQ-33401-7.2.11.2-008" "REQ-33401-7.2.11.2-009" "REQ-33401-7.2.11.2-004"]
def enbSuspendKeys (k : AsKeys) (freshPair : Bool) : AsKeys :=
  if freshPair then { kenb := none, krrcEnc := none, krrcInt := k.krrcInt, kupEnc := none } else k

theorem suspend_fresh_keeps_only_krrcint (k : AsKeys) :
    (enbSuspendKeys k true).kenb = none ∧ (enbSuspendKeys k true).krrcEnc = none ∧
      (enbSuspendKeys k true).kupEnc = none ∧ (enbSuspendKeys k true).krrcInt = k.krrcInt :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- With EDT the eNB includes the fresh NCC and keeps only K_RRCint if it has a fresh unused
pair; otherwise it includes the NCC of the current K_eNB, keeps K_RRCint and K_eNB, and deletes
K_RRCenc and K_UPenc. -/
@[req "REQ-33401-7.2.11.2-011" "REQ-33401-7.2.11.2-012" "REQ-33401-7.2.11.2-013" "REQ-33401-7.2.11.2-014"]
def enbSuspendKeysEdt (k : AsKeys) (freshUnusedPair : Bool) : AsKeys :=
  if freshUnusedPair then { kenb := none, krrcEnc := none, krrcInt := k.krrcInt, kupEnc := none }
  else { k with krrcEnc := none, kupEnc := none }

@[req "REQ-33401-7.2.11.2-015" "REQ-33401-7.2.11.2-016" "REQ-33401-7.2.11.2-017"]
theorem edt_without_pair_keeps_kenb (k : AsKeys) :
    (enbSuspendKeysEdt k false).kenb = k.kenb ∧ (enbSuspendKeysEdt k false).krrcEnc = none ∧
      (enbSuspendKeysEdt k false).kupEnc = none := ⟨rfl, rfl, rfl⟩

/-- At suspend the MME may, by local policy, increase its NCC by one and compute a fresh NH, which
it stores and sends in the UE Context Suspend Response; the eNB then stores the pair. -/
@[req "REQ-33401-7.2.11.2-001" "REQ-33401-7.2.11.2-002" "REQ-33401-7.2.11.2-003"]
def mmeFreshPair (needNewNh : Bool) (nccIdx : Nat) : Nat × Bool :=
  if needNewNh then (nccIdx + 1, true) else (nccIdx, false)

theorem mmeFreshPair_increases (idx : Nat) : (mmeFreshPair true idx).1 = idx + 1 := rfl

/-- The Resume ID assigned to a UE differs between consecutive suspends. -/
@[req "REQ-33401-7.2.11.2-005" "REQ-33401-7.2.11.2-006" "REQ-33401-7.2.11.2-007" "REQ-33401-7.2.11.2-010"]
def assignResumeId (previous : Option Nat) (candidate : Nat) : Option Nat :=
  if previous = some candidate then none else some candidate

theorem assignResumeId_differs (p : Option Nat) (c r : Nat) (h : assignResumeId p c = some r) :
    p ≠ some r := by
  unfold assignResumeId at h
  split at h
  · simp at h
  · rename_i hp
    simp only [Option.some.injEq] at h
    subst h
    exact hp

/-! ## RRC resume (clauses 7.2.11.3 and 7.2.11.4) -/

/-- `VarShortResumeMAC-Input` of TS 36.331 as encoded: the fields of `VarShortMAC-Input`
followed by the resume discriminator (one bit, set to 1), padded with two zero bits to seven
octets. -/
def varShortResumeMacInput (targetCell : BitVec 28) (pci : BitVec 9) (cRnti : BitVec 16) : Octets :=
  FiveGLean.Core.Bytes.beEncode 7
    ((((targetCell.toNat * 2 ^ 9 + pci.toNat) * 2 ^ 16 + cRnti.toNat) * 2 + 1) * 2 ^ 2)

/-- ShortResumeMAC-I: the 16 least significant bits of the integrity algorithm output with
K_RRCint of the source cell, all BEARER and COUNT bits 1, DIRECTION 1, over the source C-RNTI,
the source PCI, the resume constant and the target cell identity (laid out as in
`varShortResumeMacInput`). -/
@[req "REQ-33401-7.2.11.3-002" "REQ-33401-7.2.11.3-003" "REQ-33401-7.2.11.3-004" "REQ-33401-7.2.11.3-008"]
def shortResumeMac (eia : Eia) (krrcInt : Octets) (cRnti : BitVec 16) (pci : BitVec 9)
    (targetCell : BitVec 28) : Octets :=
  lsb 2 (eia krrcInt 0xFFFFFFFF 0x1F true (varShortResumeMacInput targetCell pci cRnti))

/-! The bit layout: cell 1, physical cell 1, C-RNTI 1. -/
#guard varShortMacInput 1 1 1 = [0x00, 0x00, 0x00, 0x10, 0x08, 0x00, 0x08]
#guard varShortResumeMacInput 1 1 1 = [0x00, 0x00, 0x00, 0x10, 0x08, 0x00, 0x0C]

@[req "REQ-33401-7.2.11.3-005" "REQ-33401-7.2.11.3-006" "REQ-33401-7.2.11.3-007" "REQ-33401-7.2.11.3-001"]
theorem shortResumeMac_length (eia : Eia) (k : Octets) (c : BitVec 16) (p : BitVec 9)
    (t : BitVec 28) : (shortResumeMac eia k c p t).length ≤ 2 := by
  simp [shortResumeMac, lsb]
  omega

/-- New K_eNB derived at resume by the source eNB: from the fresh NH if it has a fresh pair
(vertical), else from the current K_eNB (horizontal), with the target PCI and EARFCN-DL, even if
the UE resumes in the same cell. -/
@[req "REQ-33401-7.2.11.3-009" "REQ-33401-7.2.11.3-010" "REQ-33401-7.2.11.4-002" "REQ-33401-7.2.11.4-001"]
def resumeKenb (current : Octets) (freshNh : Option Octets) (pci earfcn : Nat) : Octets :=
  keNBStar (freshNh.getD current) pci earfcn

theorem resume_uses_fresh_nh (cur nh : Octets) (p e : Nat) :
    resumeKenb cur (some nh) p e = keNBStar nh p e := rfl

theorem resume_without_pair_horizontal (cur : Octets) (p e : Nat) :
    resumeKenb cur none p e = keNBStar cur p e := rfl

/-- What the source eNB sends to the target: the new K_eNB, its NCC, the UE EPS security
capabilities and the algorithms of the source cell. The target checks that it supports them and
otherwise sends an error to the UE. -/
@[req "REQ-33401-7.2.11.3-011" "REQ-33401-7.2.11.3-012" "REQ-33401-7.2.11.3-013"]
def targetSupportsAlgs (supported : List AlgId) (used : AlgId) : Bool := decide (used ∈ supported)

/-- Without EDT the UE compares the received NCC with its current one and synchronises NH if they
differ; with EDT it ignores the NCC in the Resume message and keeps its K_eNB, which was derived
before the Resume Request was sent. -/
@[req "REQ-33401-7.2.11.3-015" "REQ-33401-7.2.11.3-024" "REQ-33401-7.2.11.3-014" "REQ-33401-7.2.11.3-016"]
def ueResumeHops (edt : Bool) (currentNcc receivedNcc : Nat) : Nat :=
  if edt then 0 else hopsToSync currentNcc receivedNcc

theorem edt_ignores_ncc (c r : Nat) : ueResumeHops true c r = 0 := rfl

/-- With EDT the UE and the target eNB derive the new K_eNB, then K_RRCint, K_RRCenc and K_UPenc
before the Resume Request is protected; the ShortResumeMAC-I still uses the old K_RRCint. -/
@[req "REQ-33401-7.2.11.3-017" "REQ-33401-7.2.11.3-018" "REQ-33401-7.2.11.3-019" "REQ-33401-7.2.11.3-020"]
def edtProtectionKey (oldKrrcInt newKenbDerivedKeys : Octets) (forMac : Bool) : Octets :=
  if forMac then oldKrrcInt else newKenbDerivedKeys

theorem edt_mac_uses_old_krrcint (a b : Octets) : edtProtectionKey a b true = a := rfl

@[req "REQ-33401-7.2.11.3-021" "REQ-33401-7.2.11.3-022" "REQ-33401-7.2.11.3-023"]
theorem edt_user_data_uses_new_keys (a b : Octets) : edtProtectionKey a b false = b := rfl

/-- If the network rejects the resume with a suspend indication, the UE restarts from the AS
context it had when it was suspended. -/
@[req "REQ-33401-7.2.11.3-025" "REQ-33401-7.2.11.3-026"]
def ueAfterRejectWithSuspend (suspended _current : AsKeys) : AsKeys := suspended

/-- After a successful resume the target eNB runs a path switch and the MME may give a new pair
by its local policy, which can serve the next suspend, resume or X2 handover. -/
@[req "REQ-33401-7.2.11.3-016" "REQ-33401-7.2.11.4-003" "REQ-33401-7.2.11.4-004" "REQ-33401-7.2.11.4-005"]
def mmeFreshPairAtResume (needNewNh : Bool) (nccIdx : Nat) : Nat × Bool :=
  mmeFreshPair needNewNh nccIdx

@[req "REQ-33401-7.2.11.4-006" "REQ-33401-7.2.11.4-007" "REQ-33401-7.2.11.4-008"]
def enbStoresPair (received : Option (Nat × Octets)) (old : Option (Nat × Octets)) :
    Option (Nat × Octets) := received.orElse (fun _ => old)

theorem new_pair_replaces (p : Nat × Octets) (o : Option (Nat × Octets)) :
    enbStoresPair (some p) o = some p := rfl

end FiveGLean.TS33401
