/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.323 (PDCP): sequence numbers, COUNT, bearers and configuration

In plain words: PDCP numbers every packet of a radio bearer with a 32-bit
counter, COUNT. Only the low bits of COUNT (the sequence number SN, 12 or 18
bits) travel in the header; the high bits (the hyper frame number HFN) are
kept in step by both sides. COUNT feeds the ciphering and integrity
algorithms, so it must never repeat under the same key.

This module holds the arithmetic of COUNT (clause 6.3.5), the reordering
window (clause 7.2), the kinds of radio bearers PDCP distinguishes, and the
configuration that RRC (TS 38.331) gives to a PDCP entity. Configuration is a
plain structure: RRC will fill it.

COUNT values are natural numbers below `2^32` (clause 7.1: "All state
variables are non-negative integers, and take values from 0 to 2^32 - 1").
-/

namespace FiveGLean.TS38323

open FiveGLean.Spec

/-! ## Sequence numbers and COUNT -/

/-- Length of the PDCP SN (table 6.3.2-1): 12 or 18 bits. -/
inductive SnLength where
  | len12
  | len18
  deriving Repr, DecidableEq, Inhabited

/-- Number of bits of the PDCP SN. -/
def SnLength.bits : SnLength → Nat
  | .len12 => 12
  | .len18 => 18

theorem SnLength.bits_pos (n : SnLength) : 0 < n.bits := by cases n <;> decide

theorem SnLength.bits_le (n : SnLength) : n.bits ≤ 18 := by cases n <;> decide

/-- Number of distinct SN values, `2^bits`. -/
def SnLength.modulus (n : SnLength) : Nat := 2 ^ n.bits

/-- Upper bound (exclusive) of COUNT values: `2^32`. -/
def countBound : Nat := 2 ^ 32

/-- SN part of a COUNT value: its `bits` least significant bits (5.2.2.1,
"SN(State Variable)"). -/
@[req "REQ-38323-5.2.2.1-001"]
def snOf (n : SnLength) (count : Nat) : Nat := count % n.modulus

/-- HFN part of a COUNT value: its `32 - bits` most significant bits
(figure 6.3.5-1, "HFN(State Variable)" in 5.2.2.1). -/
@[req "REQ-38323-5.2.2.1-001"]
def hfnOf (n : SnLength) (count : Nat) : Nat := count / n.modulus

/-- The COUNT `[HFN, SN]` (clause 6.3.5: HFN in the most significant bits). -/
@[req "REQ-38323-5.2.2.1-005"]
def mkCount (n : SnLength) (hfn sn : Nat) : Nat := hfn * n.modulus + sn

theorem modulus_pos (n : SnLength) : 0 < n.modulus := Nat.pow_pos (by decide)

theorem snOf_lt (n : SnLength) (c : Nat) : snOf n c < n.modulus := Nat.mod_lt _ (modulus_pos n)

theorem mkCount_hfn_sn (n : SnLength) (c : Nat) : mkCount n (hfnOf n c) (snOf n c) = c := by
  unfold mkCount hfnOf snOf
  rw [Nat.mul_comm]; exact Nat.div_add_mod c n.modulus

theorem snOf_mkCount (n : SnLength) (h s : Nat) (hs : s < n.modulus) : snOf n (mkCount n h s) = s := by
  unfold snOf mkCount
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

theorem hfnOf_mkCount (n : SnLength) (h s : Nat) (hs : s < n.modulus) : hfnOf n (mkCount n h s) = h := by
  unfold hfnOf mkCount
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (modulus_pos n), Nat.div_eq_of_lt hs, Nat.zero_add]

/-- Window_Size (clause 7.2): `2^(SN length - 1)`, half the SN space. -/
@[req "REQ-38323-7.1-003"]
def windowSize (n : SnLength) : Nat := 2 ^ (n.bits - 1)

theorem modulus_eq_two_window (n : SnLength) : n.modulus = 2 * windowSize n := by
  cases n <;> decide

/-! ## Radio bearers -/

/-- The kinds of radio bearers whose PDCP behaviour differs (clauses 4.2.2,
5.x, table 6.3.2-1). `am` is `true` for a bearer mapped on RLC AM. -/
inductive RbKind where
  /-- Uu signalling radio bearer. -/
  | srb
  /-- Uu data radio bearer, UM or AM. -/
  | drb (am : Bool)
  /-- MBS radio bearer, UM or AM. -/
  | mrb (am : Bool)
  /-- Sidelink SRB0 (format 6.2.2.4). -/
  | slSrb0
  /-- Sidelink SRB1, SRB2 or SRB3 of a PC5 unicast link (format 6.2.2.5). -/
  | slSrbUnicast
  /-- Sidelink SRB4 for NR sidelink discovery (format 6.2.2.4). -/
  | slSrb4
  /-- Sidelink DRB of a unicast link, UM or AM (formats 6.2.2.6, 6.2.2.7). -/
  | slDrbUnicast (am : Bool)
  /-- Sidelink DRB for groupcast or broadcast (format 6.2.2.4). -/
  | slDrbGroupcast
  deriving Repr, DecidableEq, Inhabited

namespace RbKind

/-- Bearers that carry user plane data (DRBs, MRBs, sidelink DRBs). -/
def isUserPlane : RbKind → Bool
  | .drb _ | .mrb _ | .slDrbUnicast _ | .slDrbGroupcast => true
  | _ => false

/-- Bearers mapped on RLC AM. -/
def isAm : RbKind → Bool
  | .drb am | .mrb am | .slDrbUnicast am => am
  | _ => false

/-- SRBs, including sidelink SRBs. -/
def isSrb : RbKind → Bool
  | .srb | .slSrb0 | .slSrbUnicast | .slSrb4 => true
  | _ => false

/-- Sidelink bearers (PC5 interface). -/
def isSidelink : RbKind → Bool
  | .slSrb0 | .slSrbUnicast | .slSrb4 | .slDrbUnicast _ | .slDrbGroupcast => true
  | _ => false

/-- MRBs. -/
def isMrb : RbKind → Bool
  | .mrb _ => true
  | _ => false

/-- SN lengths allowed for a bearer kind (table 6.3.2-1 and its NOTE: only
12 bits for SRBs and for sidelink groupcast/broadcast). -/
@[req "REQ-38323-6.3.1-001"]
def snLengthAllowed : RbKind → SnLength → Bool
  | .drb _, _ | .mrb _, _ | .slDrbUnicast _, _ => true
  | _, .len12 => true
  | _, .len18 => false

/-- Ciphering is not applied to MRBs and sidelink SRB4 (5.8), nor to
sidelink SRB0 (5.8: "except for SL-SRB0"), nor to sidelink groupcast or
broadcast DRBs (no security there, format 6.2.2.4 has no MAC-I). -/
@[req "REQ-38323-5.8-002" "REQ-38323-5.8-005"]
def cipheringApplicable : RbKind → Bool
  | .mrb _ | .slSrb4 | .slSrb0 | .slDrbGroupcast => false
  | _ => true

/-- Integrity protection is not applied to MRBs and sidelink SRB4 (5.9),
nor on the formats without MAC-I (sidelink SRB0, groupcast/broadcast). -/
@[req "REQ-38323-5.9-002" "REQ-38323-5.9-005"]
def integrityApplicable : RbKind → Bool
  | .mrb _ | .slSrb4 | .slSrb0 | .slDrbGroupcast => false
  | _ => true

end RbKind

/-! ## Configuration from upper layers -/

/-- Ciphering algorithms (TS 33.501 annex D). -/
inductive CipherAlg where
  | nea0 | nea1 | nea2 | nea3
  deriving Repr, DecidableEq, Inhabited

/-- Integrity algorithms (TS 33.501 annex D). -/
inductive IntegAlg where
  | nia0 | nia1 | nia2 | nia3
  deriving Repr, DecidableEq, Inhabited

/-- Security configuration of one direction of a PDCP entity (5.8, 5.9).
`none` means that the function is not configured or not activated (or
suspended) by upper layers. Keys are `K_RRCenc`/`K_UPenc` and
`K_RRCint`/`K_UPint` (or NRPEK/NRPIK on sidelink). -/
structure SecurityConfig where
  cipher : Option CipherAlg := none
  cipherKey : List UInt8 := []
  integrity : Option IntegAlg := none
  integrityKey : List UInt8 := []
  /-- BEARER input: RB identity - 1 on Uu (5.8, 5.9), LSB 5 bits of the
  LCID on sidelink. -/
  bearer : Nat := 0
<<<<<<< HEAD
=======
  /-- Security is activated and not suspended (5.8, 5.9: "the ciphering
  function is activated/suspended/resumed by upper layers"). Upper layers
  install a configuration with `active` set at the PDU from which protection
  applies: every PDU processed after the input that installs it is protected,
  none before (see AMB-7312). -/
  active : Bool := true
>>>>>>> origin/main
  deriving Repr, DecidableEq, Inhabited

/-- What triggers the discard of the SDUs of a PDU Set (5.3). -/
structure DiscardConfig where
  /-- `discardTimer` in ticks (`none`: not configured, i.e. infinity). -/
  discardTimer : Option Nat := none
  /-- `discardTimerForLowImportance` in ticks. -/
  discardTimerForLowImportance : Option Nat := none
  /-- PSI based SDU discard activated. -/
  psiDiscardActive : Bool := false
  /-- `pdu-SetDiscard`. -/
  pduSetDiscard : Bool := false
  /-- `remainingTimeThresholdRLC-ReTx` (5.17), in ticks. -/
  remainingTimeThresholdReTx : Option Nat := none
  /-- `remainingTimeThresholdRLC-Polling` (5.17), in ticks. -/
  remainingTimeThresholdPolling : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- Lower-layer association and routing configuration (5.2.1, 5.6, 5.11). -/
structure RoutingConfig where
  /-- Number of associated (Uu or PC5) RLC entities. Entity 0 is the primary one. -/
  rlcCount : Nat := 1
  /-- Associated with an SRAP entity (sidelink relay) or the N3C (multi-path). -/
  srapOrN3c : Bool := false
  /-- MP primary path is the indirect path (through SRAP or N3C). -/
  mpPrimaryIndirect : Bool := false
  /-- Index of the split secondary RLC entity, if configured. -/
  splitSecondary : Option Nat := none
  /-- `ul-DataSplitThreshold` in bytes (`none`: infinity). -/
  ulDataSplitThreshold : Option Nat := none
  /-- `pdcp-Duplication` configured. -/
  duplicationConfigured : Bool := false
  /-- The bearer is a DAPS bearer. -/
  daps : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Configuration of a PDCP entity, as given by RRC (TS 38.331
`PDCP-Config`) or by sidelink pre-configuration. -/
structure PdcpConfig where
  kind : RbKind
  /-- `pdcp-SN-SizeUL` (transmitter) / `pdcp-SN-SizeDL` (receiver) or `sl-PDCP-SN-Size`. -/
  snLength : SnLength := .len12
  /-- `t-Reordering` in ticks (`none`: infinity, the timer is never started). -/
  tReordering : Option Nat := none
  outOfOrderDelivery : Bool := false
  statusReportRequired : Bool := false
  snGapReport : Bool := false
  /-- Integrity protection configured for a DRB (always on for SRBs). -/
  integrityProtection : Bool := false
  /-- Length in octets of the SDAP header carried at the start of the PDCP SDU
  (0 when SDAP header is absent); it is never ciphered (5.8). -/
  sdapHeaderLen : Nat := 0
  discard : DiscardConfig := {}
  routing : RoutingConfig := {}
  drbContinueROHC : Bool := false
  drbContinueEHCUL : Bool := false
  drbContinueEHCDL : Bool := false
  drbContinueUDC : Bool := false
  /-- `initialRX-DELIV` configured for an MRB (5.1.2). -/
  initialRxDelivConfigured : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace PdcpConfig

/-- The MAC-I field is present: always for Uu SRBs (6.3.4), for sidelink
SRB1-3 and DRBs only with integrity protection, never for MRBs, SL-SRB0,
SL-SRB4 or groupcast/broadcast DRBs. -/
@[req "REQ-38323-6.3.4-001"]
def macIPresent (c : PdcpConfig) : Bool :=
  match c.kind with
  | .srb => true
  | .slSrbUnicast | .drb _ | .slDrbUnicast _ => c.integrityProtection
  | _ => false

/-- The integrity protection function is applied (5.9: "always applied to PDCP
Data PDUs of SRBs", "applied to sidelink SRB1, SRB2 and SRB3", "applied to ...
DRBs ... for which integrity protection is configured", "not applied to MRBs
and sidelink SRB4"). -/
@[req "REQ-38323-5.9-002" "REQ-38323-5.9-005"]
def integrityOn (c : PdcpConfig) : Bool :=
  match c.kind with
  | .srb | .slSrbUnicast => true
  | .drb _ | .slDrbUnicast _ => c.integrityProtection
  | _ => false

/-- Window_Size of the receiving entity (7.2). -/
def window (c : PdcpConfig) : Nat := windowSize c.snLength

end PdcpConfig

/-- Initial value of TX_NEXT, RX_NEXT, RX_DELIV and RX_REORD (7.1): 0, except
for the cases where the specification lets the initial value come from the
first received PDU or from the stored state of another entity (state variable
continuation, MRBs, sidelink broadcast); those are given by upper layers or
by the UE implementation and are model parameters. -/
@[req "REQ-38323-7.1-001" "REQ-38323-7.1-002" "REQ-38323-7.1-003" "REQ-38323-7.1-004"]
structure InitialValues where
  txNext : Nat := 0
  rxNext : Nat := 0
  rxDeliv : Nat := 0
  rxReord : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- Initial values from the first received Data PDU (7.1): for NR sidelink
broadcast and groupcast and sidelink SRB4 (`n` = sl-PDCP-SN-Size), and for
multicast MRBs whose COUNT is not synchronized and broadcast MRBs (`n` =
PDCP-SN-SizeDL). `x` is the SN of the first received Data PDU. The SN part
of RX_NEXT is (x + 1) mod 2^n and the SN part of RX_DELIV is
(x - 0.5 * 2^(n-1)) mod 2^n; the HFN parts are chosen by the UE
implementation (NOTE 1 to NOTE 3), here through `hfn`, the HFN of the COUNT
the first PDU is taken to have: RX_NEXT = [hfn, x] + 1 and RX_DELIV =
[hfn, x] - Window_Size / 2, so both SN parts are as specified and
RX_DELIV < RX_NEXT. NOTE 1 asks for a positive RX_DELIV: choose `hfn ≥ 1`
(see `firstPduInitialValues_rxDeliv_pos`). -/
@[req "REQ-38323-7.1-004"]
def firstPduInitialValues (n : SnLength) (hfn x : Nat) : InitialValues :=
  { rxNext := mkCount n hfn x + 1
    rxDeliv := mkCount n hfn x - windowSize n / 2 }
-- 0.5 × 2^(n - 1) = Window_Size / 2.

/-- Sidelink broadcast/groupcast and SL-SRB4 (7.1), `n` = sl-PDCP-SN-Size. -/
@[req "REQ-38323-7.1-004"]
def slInitialValues (n : SnLength) (hfn x : Nat) : InitialValues :=
  firstPduInitialValues n hfn x

theorem firstPduInitialValues_lt (n : SnLength) (hfn x : Nat) :
    (firstPduInitialValues n hfn x).rxDeliv < (firstPduInitialValues n hfn x).rxNext := by
  simp only [firstPduInitialValues]; omega

theorem windowSize_half_lt (n : SnLength) : windowSize n / 2 < n.modulus := by
  cases n <;> decide

/-- With an HFN of at least 1, the initial RX_DELIV is positive (7.1 NOTE 1). -/
theorem firstPduInitialValues_rxDeliv_pos (n : SnLength) (hfn x : Nat) (h : 1 ≤ hfn) :
    0 < (firstPduInitialValues n hfn x).rxDeliv := by
  have h1 := windowSize_half_lt n
  have h2 : n.modulus ≤ hfn * n.modulus := Nat.le_mul_of_pos_left _ h
  simp only [firstPduInitialValues, mkCount]; omega

end FiveGLean.TS38323
