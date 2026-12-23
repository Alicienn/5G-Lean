/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.AlgNegotiation
import FiveGLean.TS33401.Mobility

/-!
# TS 33.401 clauses 7.3, 7.4 and 7.5: user plane and RRC protection, re-establishment, counter check

* replay protection and the discard of messages that fail the integrity check at the PDCP layer;
* the user plane integrity protection policy (required, preferred, not needed) in initial setup,
  X2 and S1 handover, and its verification by the MME at a path switch;
* the mapping of EIA to NIA for user plane integrity (clause 7.3.5);
* RRC connection re-establishment: the token, the prepared K_eNB for each candidate cell, the NCC
  synchronisation and the precedence of the source algorithms (clause 7.4.3);
* re-establishment for the control plane CIoT optimisation (clause 7.4.4);
* the counter check procedure (clause 7.5).
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps
open FiveGLean.TS33501 (AlgId UeSecurityCapabilities ChosenAlgs)

/-! ## Replay protection and failed integrity checks (clauses 7.3.2 and 7.4.1) -/

/-- Result of the reception of one PDCP packet. -/
inductive RxResult
  | delivered
  | discarded
  deriving DecidableEq, Repr

/-- Receiving side of a PDCP entity with respect to one AS security context. -/
structure PdcpRx where
  integrityOn : Bool
  /-- The COUNT values accepted so far. -/
  seen : List Nat
  deriving DecidableEq, Repr

/-- When integrity protection is on, a packet with a faulty or missing MAC-I is discarded, and so
is a packet whose COUNT was already accepted: each COUNT value is accepted once under the same
AS security context. Without integrity protection (EIA0) nothing is checked. -/
@[req "REQ-33401-7.3.2-001" "REQ-33401-7.3.2-002" "REQ-33401-7.3.2-004" "REQ-33401-7.4.1-005"]
def PdcpRx.receive (rx : PdcpRx) (count : Nat) (macOk : Bool) : RxResult × PdcpRx :=
  if rx.integrityOn then
    if macOk = false then (.discarded, rx)
    else if count ∈ rx.seen then (.discarded, rx)
    else (.delivered, { rx with seen := count :: rx.seen })
  else (.delivered, rx)

/-- A packet accepted once is never accepted again. -/
@[req "REQ-33401-7.3.2-002" "REQ-33401-7.4.1-003" "REQ-33401-7.4.1-002"]
theorem PdcpRx.no_replay (rx : PdcpRx) (c : Nat) (m : Bool) (hi : rx.integrityOn = true)
    (h : (rx.receive c m).1 = .delivered) (m' : Bool) :
    ((rx.receive c m).2.receive c m').1 = .discarded := by
  simp only [PdcpRx.receive, hi] at h ⊢
  by_cases hm : m = false
  · simp [hm] at h
  · by_cases hc : c ∈ rx.seen
    · simp [hm, hc] at h
    · simp [hm, hc]

/-- A failed integrity check leaves the state unchanged: the replay window is not moved by a
forged packet. -/
theorem PdcpRx.failed_check_keeps_state (rx : PdcpRx) (c : Nat) (hi : rx.integrityOn = true) :
    rx.receive c false = (.discarded, rx) := by
  simp [PdcpRx.receive, hi]

/-- The accepted COUNTs stay free of duplicates. -/
theorem PdcpRx.nodup_preserved (rx : PdcpRx) (c : Nat) (m : Bool) (h : rx.seen.Nodup) :
    (rx.receive c m).2.seen.Nodup := by
  unfold PdcpRx.receive
  split
  · split
    · exact h
    · split
      · exact h
      · rename_i hc
        exact List.nodup_cons.mpr ⟨hc, h⟩
  · exact h

/-! ## User plane integrity protection policy (clauses 7.3.2 to 7.3.5) -/

/-- The policy for an E-RAB. -/
inductive UpIpPolicy
  | required
  | preferred
  | notNeeded
  deriving DecidableEq, Repr

/-- Outcome at the eNB: `none` means the E-RAB is rejected, `some b` that integrity protection is
(`true`) or is not (`false`) activated for the DRBs of the E-RAB. -/
@[req "REQ-33401-7.3.2-012" "REQ-33401-7.3.2-013" "REQ-33401-7.3.2-014" "REQ-33401-7.3.2-011"]
def upIpDecision (p : UpIpPolicy) (canActivate : Bool) : Option Bool :=
  match p with
  | .required => if canActivate then some true else none
  | .preferred => some canActivate
  | .notNeeded => some false

theorem required_rejected_if_unable : upIpDecision .required false = none := rfl

theorem not_needed_never_active (c : Bool) : upIpDecision .notNeeded c = some false := rfl

theorem preferred_never_rejected (c : Bool) : upIpDecision .preferred c ≠ none := by
  simp [upIpDecision]

/-- The policy in force at the eNB after an initial context setup: the one of the MME if there is
one (provided when the UE announces EIA7), else the locally configured one, which should be
"preferred". The eNB uses a local policy only when the UE announces support of EIA7. -/
@[req "REQ-33401-7.3.2-006" "REQ-33401-7.3.2-008" "REQ-33401-7.3.2-009" "REQ-33401-7.3.2-010"]
def enbPolicy (fromMme : Option UpIpPolicy) (localPolicy : UpIpPolicy) (ueEia7 : Bool) :
    Option UpIpPolicy :=
  match fromMme with
  | some p => some p
  | none => if ueEia7 then some localPolicy else none

/-- The policy applies to all DRBs of the E-RAB. -/
@[req "REQ-33401-7.3.2-007"]
def policyForDrbs (p : UpIpPolicy) (drbs : List Nat) : List (Nat × UpIpPolicy) :=
  drbs.map (fun d => (d, p))

/-- Policy chosen by a target eNB at X2 handover: the source policy, else the local one if the
UE supports EIA7 (clauses 7.3.2-015 and 7.3.2-016). -/
@[req "REQ-33401-7.3.2-015" "REQ-33401-7.3.2-016" "REQ-33401-7.3.2-017" "REQ-33401-7.3.2-018"]
def x2TargetPolicy (fromSource : Option UpIpPolicy) (localPolicy : UpIpPolicy) (ueEia7 : Bool) :
    Option UpIpPolicy :=
  enbPolicy fromSource localPolicy ueEia7

/-- Policy chosen by a target eNB at S1 handover: the MME's one wins over the source eNB's
container copy, which is ignored; with neither, the local one if the UE announces EIA7
(clauses 7.3.2-026 to 7.3.2-032). -/
@[req "REQ-33401-7.3.2-026" "REQ-33401-7.3.2-027" "REQ-33401-7.3.2-028" "REQ-33401-7.3.2-029"]
def s1TargetPolicy (fromMme fromSourceEnb : Option UpIpPolicy) (localPolicy : UpIpPolicy)
    (ueEia7 : Bool) : Option UpIpPolicy :=
  match fromMme with
  | some p => some p
  | none =>
    match fromSourceEnb with
    | some p => some p
    | none => if ueEia7 then some localPolicy else none

/-- A policy received from the MME is never overridden by the one of the source eNB. -/
@[req "REQ-33401-7.3.2-028" "REQ-33401-7.3.2-030" "REQ-33401-7.3.2-031" "REQ-33401-7.3.2-032"]
theorem s1_mme_policy_wins (p : UpIpPolicy) (q : Option UpIpPolicy) (l : UpIpPolicy) (e : Bool) :
    s1TargetPolicy (some p) q l e = some p := rfl

/-- Path switch: the MME compares the policy reported by the target eNB with the one it stores;
on a mismatch it sends its own, and the eNB then adopts it. -/
@[req "REQ-33401-7.3.2-020" "REQ-33401-7.3.2-021" "REQ-33401-7.3.2-022" "REQ-33401-7.3.2-024"]
def mmePathSwitchPolicy (stored reported : UpIpPolicy) : Option UpIpPolicy :=
  if stored = reported then none else some stored

/-- After the path switch the eNB holds the policy of the MME, whatever it had. -/
@[req "REQ-33401-7.3.2-024" "REQ-33401-7.3.2-025" "REQ-33401-7.3.2-023"]
theorem path_switch_policy_restored (stored reported : UpIpPolicy) :
    (match mmePathSwitchPolicy stored reported with
     | some p => p
     | none => reported) = stored := by
  unfold mmePathSwitchPolicy
  by_cases h : stored = reported
  · simp [h]
  · simp [h]

/-- If the activation in force differs from what the policy now demands, an intra-cell handover
changes it. -/
def needsIntraCellHandover (currentActive : Bool) (policy : UpIpPolicy) (canActivate : Bool) :
    Bool :=
  match upIpDecision policy canActivate with
  | some b => currentActive != b
  | none => true

/-- A target eNB cannot admit an E-RAB it cannot serve with the demanded policy: it rejects the
E-RAB and tells the source MME through the target MME. -/
@[req "REQ-33401-7.3.2-031" "REQ-33401-7.3.2-036" "REQ-33401-7.3.2-037" "REQ-33401-7.3.2-034"]
def admitErab (p : UpIpPolicy) (canActivate : Bool) : Bool := (upIpDecision p canActivate).isSome

/-- Without a policy from the SMF+PGW-C, but with EIA7 announced by the UE, the eNB uses its local
policy (inter-system handover from 5G). -/
@[req "REQ-33401-7.3.2-035" "REQ-33401-7.3.2-033" "REQ-33401-7.3.2-003" "REQ-33401-7.3.2-005"]
def fiveGsTargetPolicy (fromSmf : Option UpIpPolicy) (localPolicy : UpIpPolicy) (ueEia7 : Bool) :
    Option UpIpPolicy :=
  enbPolicy fromSmf localPolicy ueEia7

/-- Mapping of the EPS integrity algorithm to the NR one for the user plane (clause 7.3.5): the
four-bit identity is kept for EIA1 to EIA3, and there is no NIA for EIA0. -/
@[req "REQ-33401-7.3.5-001" "REQ-33401-7.3.5-002"]
def epsToNrIntegrity (a : AlgId) : Option AlgId :=
  if 1 ≤ a.val ∧ a.val ≤ 3 then some a else none

theorem epsToNrIntegrity_id (a : AlgId) (h : epsToNrIntegrity a ≠ none) :
    epsToNrIntegrity a = some a := by
  unfold epsToNrIntegrity at *
  split <;> simp_all

theorem epsToNrIntegrity_eia0 : epsToNrIntegrity eia0 = none := by decide

/-- User plane integrity activation per DRB through the RRC Connection Reconfiguration (clause
7.3.4): only after RRC security and UP ciphering are active; the eNB indicates the NR algorithm
and the UE derives K_UPint if it has none. -/
@[req "REQ-33401-7.3.4-001" "REQ-33401-7.3.4-004" "REQ-33401-7.3.4-005" "REQ-33401-7.3.4-006"]
def mayActivateUpIntegrity (rrcSecurityActive upCipheringActive : Bool) : Bool :=
  rrcSecurityActive && upCipheringActive

/-- Whether a key must be generated when the activation arrives. -/
@[req "REQ-33401-7.3.4-007" "REQ-33401-7.3.4-009" "REQ-33401-7.3.4-008" "REQ-33401-7.3.4-010"]
def needsUpIntKey (activated : Bool) (hasKey : Bool) : Bool := activated && !hasKey

/-- A DRB for which integrity protection is not activated carries no MAC-I (clause 7.3.4). -/
@[req "REQ-33401-7.3.4-012" "REQ-33401-7.3.4-011" "REQ-33401-7.3.4-002" "REQ-33401-7.3.4-003"]
def macIPresent (activatedForDrb : Bool) : Bool := activatedForDrb

theorem no_mac_when_not_activated : macIPresent false = false := rfl

/-! ## RRC connection re-establishment (clause 7.4.3) -/

/-- A message authentication function of an integrity algorithm: key, COUNT, bearer (5 bits),
direction, message. -/
abbrev Eia := Octets → UInt32 → UInt8 → Bool → Octets → Octets

/-- `VarShortMAC-Input` of TS 36.331 as encoded: the fields in the order of its ASN.1 definition
(target cell identity on 28 bits, source physical cell identity on 9 bits, source C-RNTI on 16
bits), padded with three zero bits to seven octets. -/
def varShortMacInput (targetCell : BitVec 28) (pci : BitVec 9) (cRnti : BitVec 16) : Octets :=
  FiveGLean.Core.Bytes.beEncode 7
    (((targetCell.toNat * 2 ^ 9 + pci.toNat) * 2 ^ 16 + cRnti.toNat) * 2 ^ 3)

/-- The token: the 16 least significant bits of the integrity algorithm output computed with
K_RRCint of the source cell, all BEARER bits and COUNT bits set to 1, DIRECTION bit set to 1,
over the source C-RNTI, the source PCI and the target cell identity (laid out as in
`varShortMacInput`). -/
@[req "REQ-33401-7.4.3-004" "REQ-33401-7.4.3-005" "REQ-33401-7.4.3-006" "REQ-33401-7.4.3-007"]
def reestToken (eia : Eia) (krrcInt : Octets) (cRnti : BitVec 16) (pci : BitVec 9)
    (targetCell : BitVec 28) : Octets :=
  lsb 2 (eia krrcInt 0xFFFFFFFF 0x1F true (varShortMacInput targetCell pci cRnti))

/-- The token has at most two octets. -/
@[req "REQ-33401-7.4.3-008" "REQ-33401-7.4.3-009"]
theorem reestToken_length (eia : Eia) (k : Octets) (c : BitVec 16) (p : BitVec 9)
    (t : BitVec 28) : (reestToken eia k c p t).length ≤ 2 := by
  simp [reestToken, lsb]
  omega

/-- The target eNB computes the expected token from the source context it was given and accepts
a request whose token equals it. -/
def reestTokenValid (eia : Eia) (krrcInt : Octets) (cRnti : BitVec 16) (pci : BitVec 9)
    (targetCell : BitVec 28) (received : Octets) : Bool :=
  reestToken eia krrcInt cRnti pci targetCell == received

theorem reestToken_valid_self (eia : Eia) (k : Octets) (c : BitVec 16) (p : BitVec 9)
    (t : BitVec 28) :
    reestTokenValid eia k c p t (reestToken eia k c p t) = true := by
  simp [reestTokenValid]

/-- K_eNB* for every candidate cell prepared by the source eNB (horizontal derivation, A.5): the
source eNB derives one per cell of its own eNB (clause 7.4.3-002, 003). -/
@[req "REQ-33401-7.4.3-001" "REQ-33401-7.4.3-002" "REQ-33401-7.4.3-003" "REQ-33401-7.4.3-010"]
def preparedKeys (keNB' : Octets) (cells : List (Nat × Nat)) : List ((Nat × Nat) × Octets) :=
  cells.map (fun c => (c, keNBStar keNB' c.1 c.2))

/-- The UE derives from the cell it selected the key the target eNB holds for that cell. -/
@[req "REQ-33401-7.4.3-011" "REQ-33401-7.4.3-015" "REQ-33401-7.4.3-016" "REQ-33401-7.4.3-012"]
theorem ue_reestablishment_key_prepared (keNB' : Octets) (cells : List (Nat × Nat))
    (c : Nat × Nat) (h : c ∈ cells) : (c, keNBStar keNB' c.1 c.2) ∈ preparedKeys keNB' cells := by
  unfold preparedKeys
  exact List.mem_map.mpr ⟨c, h, rfl⟩

/-- The number of NH derivations the UE performs to align its stored NH with the NCC received in
the RRCConnectionReestablishment (zero if equal). -/
@[req "REQ-33401-7.4.3-013" "REQ-33401-7.4.3-014"]
def hopsToSync (currentNcc receivedNcc : Nat) : Nat := (receivedNcc % 8 + 8 - currentNcc % 8) % 8

theorem hopsToSync_aligns (cur rec : Nat) : (cur + hopsToSync cur rec) % 8 = rec % 8 := by
  unfold hopsToSync
  omega

theorem hopsToSync_zero_iff (cur rec : Nat) : hopsToSync cur rec = 0 ↔ cur % 8 = rec % 8 := by
  unfold hopsToSync
  omega

/-- The AS algorithms of the source eNB take precedence at re-establishment even when they do not
match the target eNB priority list; the target may refresh them later. -/
@[req "REQ-33401-7.4.3-017" "REQ-33401-7.4.3-018" "REQ-33401-7.4.3-019"]
def reestablishmentAlgs (fromSource : ChosenAlgs) (_targetLocal : Option ChosenAlgs) : ChosenAlgs :=
  fromSource

theorem source_algs_take_precedence (s : ChosenAlgs) (t : Option ChosenAlgs) :
    reestablishmentAlgs s t = s := rfl

/-- Messages after re-establishment of the remaining radio bearers are integrity protected and
ciphered (clause 7.4.3). -/
@[req "REQ-33401-7.4.3-020" "REQ-33401-7.4.3-021"]
def reestablishmentCompleteProtected (integrity ciphering : Bool) : Bool := integrity && ciphering

/-! ## Control plane CIoT re-establishment (clause 7.4.4) -/

/-- The MME gives the 16 last bits of the XNAS-MAC already computed; the UE completes the
re-establishment only if they equal its stored value. -/
@[req "REQ-33401-7.4.4-004" "REQ-33401-7.4.4-006" "REQ-33401-7.4.4-007" "REQ-33401-7.4.4-005"]
def ueChecksDlNasMac (received stored : Octets) : Bool := received == stored

/-- DL_NAS_MAC is the last 16 bits of XNAS-MAC. -/
def dlNasMac (xnasMac : Octets) : Octets := lsb 2 xnasMac

theorem ue_accepts_correct_dl_mac (x : Octets) : ueChecksDlNasMac (dlNasMac x) (dlNasMac x) = true := by
  simp [ueChecksDlNasMac]

/-- The UE request carries the S-TMSI, the 5 low bits of the NAS COUNT used for the MAC, and the
UL_NAS_MAC; the target eNB forwards them to the MME. -/
@[req "REQ-33401-7.4.4-001" "REQ-33401-7.4.4-002" "REQ-33401-7.4.4-003"]
def cpReestablishmentRequest (sTmsi : Octets) (nasCount : Nat) (ulNasMac : Octets) :
    Octets × Nat × Octets := (sTmsi, nasCount % 32, ulNasMac)

/-! ## UE capability transfer (clause 7.4.5) -/

/-- Capabilities acquired before AS security was activated are not trusted: the network repeats
the transfer after a successful AS SMC, except for unauthenticated emergency calls and the UEs
using the control plane CIoT optimisation. -/
@[req "REQ-33401-7.4.5-001" "REQ-33401-7.4.5-002" "REQ-33401-7.4.5-003"]
def mustRepeatCapabilityTransfer (acquiredBeforeAsSmc exempt : Bool) : Bool :=
  acquiredBeforeAsSmc && !exempt

/-! ## Counter check (clause 7.5) -/

/-- The UE answers a counter check request with the counts of its radio bearers; the eNB compares
them with its own and reports the bearers whose counts differ. -/
@[req "REQ-33401-7.5-001" "REQ-33401-7.5-002"]
def counterCheckDifferences (enb ue : List (Nat × Nat)) : List Nat :=
  (enb.filter (fun p => !ue.contains p)).map (·.1)

/-- Equal counts give no difference to report. -/
theorem counterCheck_equal_no_difference (l : List (Nat × Nat)) :
    counterCheckDifferences l l = [] := by
  unfold counterCheckDifferences
  simp only [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro p hp
  simp [hp]

end FiveGLean.TS33401
