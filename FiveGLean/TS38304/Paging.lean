/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.304 clauses 7.1, 7.3.2 and 7.4: paging frame, paging occasion and eDRX

Computable model of the paging frame (PF) and paging occasion (PO)
determination of a UE in RRC_IDLE and RRC_INACTIVE, with the DRX cycle `T`
selection rules and the extended DRX (eDRX) paging time window (PTW)
formulae.

Units: `T`, `N`, `PF_offset` and SFN values are in radio frames (10 ms);
eDRX cycles `TeDRX` used in hyperframe formulae are in hyperframes
(1024 radio frames); PTW length `L` is in seconds (100 radio frames per
second). Every implementation-dependent or signalled quantity (the DRX
values, `Ns`, `N`, the first PDCCH monitoring occasions) is a parameter.

Not modelled: the PDCCH monitoring occasion numbering that depends on
`tdd-UL-DL-ConfigurationCommon` (only the PO starting number is computed),
paging adaptation (it only substitutes other values of `Ns`, `N`,
`PF_offset` for the same formulae) and PEI (clause 7.2).
-/

namespace FiveGLean.TS38304

open FiveGLean.Spec

/-! ## UE_ID -/

/-- 5G-S-TMSI is a 48-bit string; the left-most bit is the most significant
bit of the binary number, which is the interpretation of `BitVec.toNat`. -/
abbrev Tmsi := BitVec 48

/-- Interprets a list of bits, left-most first, as a binary number whose
left-most bit is the most significant bit. -/
@[req "REQ-38304-7.1-004"]
def tmsiOfBits (bits : List Bool) : Nat :=
  bits.foldl (fun acc b => 2 * acc + (if b then 1 else 0)) 0

/-- `UE_ID` of clause 7.1: `5G-S-TMSI mod 4096` when the UE operates in eDRX,
`5G-S-TMSI mod 1024` otherwise, and the default `0` when the UE has no
5G-S-TMSI. -/
@[req "REQ-38304-7.1-003"]
def ueId (tmsi : Option Tmsi) (edrx : Bool) : Nat :=
  match tmsi with
  | none => 0
  | some s => s.toNat % (if edrx then 4096 else 1024)

/-- `UE_ID` used by UE_ID based subgrouping (clause 7.3.2):
`5G-S-TMSI mod 32768` with eDRX, `mod 8192` otherwise. -/
def ueIdSubgroup (tmsi : Option Tmsi) (edrx : Bool) : Nat :=
  match tmsi with
  | none => 0
  | some s => s.toNat % (if edrx then 32768 else 8192)

/-! ## DRX cycle `T` -/

/-- Shortest of an optional configured value and a value that is always
present. -/
def minOpt (o : Option Nat) (d : Nat) : Nat :=
  match o with
  | some x => min x d
  | none => d

/-- `T` without eDRX: the shortest of the UE specific DRX value configured by
RRC (if any), the one configured by upper layers (if any) and the default DRX
value broadcast in system information. -/
@[req "REQ-38304-7.1-002"]
def drxNoEdrx (rrc upper : Option Nat) (dflt : Nat) : Nat :=
  minOpt rrc (minOpt upper dflt)

/-- RRC_IDLE with eDRX configured by upper layers (`TeDRX,CN` given in radio
frames): `T = TeDRX,CN` when it is at most 1024 radio frames; otherwise, during
the CN PTW, the shortest of the upper layer DRX value and the default value.
`none` outside the CN PTW (no PO is monitored there by clause 7.4). -/
@[req "REQ-38304-7.1-002"]
def drxIdleEdrx (teCN : Nat) (inCnPtw : Bool) (upper : Option Nat) (dflt : Nat) :
    Option Nat :=
  if teCN ≤ 1024 then some teCN
  else if inCnPtw then some (minOpt upper dflt) else none

-- see AMB-0009
/-- RRC_INACTIVE with eDRX configured by upper layers (`teCN`, radio frames)
and possibly by RRC (`teRAN`, radio frames, `none` if not configured or not
used). `rrc` and `upper` are the UE specific DRX values. `none` is returned
for the situations where clause 7.1 gives no value (no PO monitored), and for
the combination `teCN ≤ 1024` with `teRAN > 1024`, which the clause does not
cover (see ambiguity notes). -/
@[req "REQ-38304-7.1-002"]
def drxInactiveEdrx (teCN : Nat) (teRAN : Option Nat) (rrc upper : Option Nat)
    (dflt : Nat) (inCnPtw inRanPtw : Bool) : Option Nat :=
  if teCN ≤ 1024 then
    match teRAN with
    | none => some (minOpt rrc teCN)
    | some r => if r ≤ 1024 then some (min r teCN) else none
  else
    match teRAN with
    | none =>
      if inCnPtw then some (minOpt rrc (minOpt upper dflt)) else rrc
    | some r =>
      if r ≤ 1024 then
        if inCnPtw then some (min r (minOpt upper dflt)) else some r
      else
        if inCnPtw && inRanPtw then some (minOpt rrc (minOpt upper dflt))
        else if inCnPtw then some (minOpt upper dflt)
        else if inRanPtw then rrc
        else none

/-! ## N, Ns and PF_offset -/

/-- The `nAndPagingFrameOffset` choice of SIB1 (TS 38.331). Each alternative
carries the `PF_offset` value. -/
inductive NAndOffset where
  | oneT
  | halfT (offset : Nat)
  | quarterT (offset : Nat)
  | oneEighthT (offset : Nat)
  | oneSixteenthT (offset : Nat)
  deriving Repr, DecidableEq

/-- `N`, the number of paging frames in `T`, derived from
`nAndPagingFrameOffset` (TS 38.331: `T`, `T/2`, `T/4`, `T/8`, `T/16`). -/
def NAndOffset.n (c : NAndOffset) (T : Nat) : Nat :=
  match c with
  | .oneT => T
  | .halfT _ => T / 2
  | .quarterT _ => T / 4
  | .oneEighthT _ => T / 8
  | .oneSixteenthT _ => T / 16

/-- `PF_offset` derived from `nAndPagingFrameOffset` (zero for `oneT`). -/
def NAndOffset.pfOffset (c : NAndOffset) : Nat :=
  match c with
  | .oneT => 0
  | .halfT o | .quarterT o | .oneEighthT o | .oneSixteenthT o => o

/-- Parameters of the PF/PO formulae: `T`, `N`, `Ns` and `PF_offset`. -/
structure PagingParams where
  /-- DRX cycle `T` in radio frames. -/
  T : Nat
  /-- Number of paging frames in `T`. -/
  N : Nat
  /-- Number of paging occasions per paging frame. -/
  Ns : Nat
  /-- Offset used for the PF determination. -/
  pfOffset : Nat
  deriving Repr, DecidableEq

/-- Builds the parameters from `T`, `Ns` and `nAndPagingFrameOffset`. -/
def PagingParams.ofSib (T Ns : Nat) (c : NAndOffset) : PagingParams :=
  { T := T, N := c.n T, Ns := Ns, pfOffset := c.pfOffset }

/-! ## PF and PO -/

/-- The right-hand side `(T div N) * (UE_ID mod N)` of the PF equation. -/
def pfTarget (p : PagingParams) (ue : Nat) : Nat :=
  (p.T / p.N) * (ue % p.N)

/-- The PF equation `(SFN + PF_offset) mod T = (T div N) * (UE_ID mod N)`. -/
@[req "REQ-38304-7.1-002"]
def isPagingFrame (p : PagingParams) (ue sfn : Nat) : Bool :=
  (sfn + p.pfOffset) % p.T == pfTarget p ue

/-- `i_s = floor (UE_ID / N) mod Ns`, the index of the PO. -/
@[req "REQ-38304-7.1-002"]
def pagingOccasionIndex (p : PagingParams) (ue : Nat) : Nat :=
  (ue / p.N) % p.Ns

/-- The SFN in `[0, T)` that satisfies the PF equation: the representative of
`pfTarget - PF_offset` modulo `T`. -/
def pfSfnInCycle (p : PagingParams) (ue : Nat) : Nat :=
  (pfTarget p ue + p.T - p.pfOffset % p.T) % p.T

/-- Number of PDCCH monitoring occasions of a PO: `S * X`, where `S` is the
number of actually transmitted SSBs and `X` is
`nrofPDCCH-MonitoringOccasionPerSSB-InPO` (1 if not configured). -/
def poLength (S : Nat) (X : Option Nat) : Nat := S * X.getD 1

-- see AMB-0009
/-- Number of the first PDCCH monitoring occasion of the `(i_s + 1)`-th PO
(occasions are numbered from zero from the first one of the PF). If
`firstPDCCH-MonitoringOccasionOfPO` is present, it is its `(i_s + 1)`-th value
(`none` if the list is too short); otherwise it is `i_s * S * X`. -/
@[req "REQ-38304-7.1-002"]
def poStartMO (first : Option (List Nat)) (S : Nat) (X : Option Nat) (is : Nat) :
    Option Nat :=
  match first with
  | some l => l[is]?
  | none => some (is * poLength S X)

/-- The monitoring occasion numbers of a PO starting at occasion `start`:
`S * X` consecutive occasions. -/
def poOccasions (start S : Nat) (X : Option Nat) : List Nat :=
  (List.range (poLength S X)).map (start + ·)

/-- Index `K` in `1..S` of the transmitted SSB associated with the `j`-th
(from zero) PDCCH monitoring occasion of a PO: the `[x*S + K]`-th occasion
(numbering `x*S + K` as in the clause, with `K ≥ 1`) corresponds to the `K`-th
SSB; with zero-based `j = x*S + K - 1` this is `j mod S + 1`. -/
def ssbOfOccasion (S j : Nat) : Nat := j % S + 1

/-- Inactive state, same `i_s` as in RRC_IDLE when the UE supports
`inactiveStatePO-Determination` and `ranPagingInIdlePO` is broadcast as
`true`; otherwise the `i_s` computed from the RRC_INACTIVE parameters. -/
@[req "REQ-38304-7.1-005"]
def inactiveIsRanPaging (supportsPoDetermination ranPagingInIdlePO : Bool)
    (idleIs inactiveIs : Nat) : Nat :=
  if supportsPoDetermination && ranPagingInIdlePO then idleIs else inactiveIs

/-- RRC_INACTIVE with the upper layer eDRX value `teCN` (radio frames): same
`i_s` as in RRC_IDLE when `teCN ≤ 1024`, or when `teCN > 1024` during the CN
PTW; the RRC_INACTIVE `i_s` outside the CN PTW. -/
@[req "REQ-38304-7.1-006" "REQ-38304-7.1-007" "REQ-38304-7.1-008"]
def inactiveIsEdrx (teCN : Nat) (inCnPtw : Bool) (idleIs inactiveIs : Nat) : Nat :=
  if teCN ≤ 1024 then idleIs
  else if inCnPtw then idleIs else inactiveIs

/-- UE_ID based subgroup ID (clause 7.3.2):
`(floor (UE_ID / (N * Ns)) mod subgroupsNumForUEID) +
(subgroupsNumPerPO - subgroupsNumForUEID)`. -/
def subgroupId (ue N Ns subgroupsNumForUEID subgroupsNumPerPO : Nat) : Nat :=
  (ue / (N * Ns)) % subgroupsNumForUEID + (subgroupsNumPerPO - subgroupsNumForUEID)

/-! ## Theorems on the PF and PO formulae -/

theorem tmsi_toNat_lt (s : Tmsi) : s.toNat < 2 ^ 48 := s.isLt

theorem ueId_lt_1024 (tmsi : Option Tmsi) : ueId tmsi false < 1024 := by
  unfold ueId
  split <;> simp <;> exact Nat.mod_lt _ (by decide)

theorem ueId_lt_4096 (tmsi : Option Tmsi) : ueId tmsi true < 4096 := by
  unfold ueId
  split <;> simp <;> exact Nat.mod_lt _ (by decide)

theorem ueId_none (edrx : Bool) : ueId none edrx = 0 := rfl

/-- The default identity of a UE without 5G-S-TMSI makes `i_s = 0`. -/
theorem pagingOccasionIndex_zero_ue (p : PagingParams) :
    pagingOccasionIndex p 0 = 0 := by
  simp [pagingOccasionIndex]

/-- `i_s < Ns` whenever `Ns > 0`. -/
theorem pagingOccasionIndex_lt (p : PagingParams) (ue : Nat) (h : 0 < p.Ns) :
    pagingOccasionIndex p ue < p.Ns :=
  Nat.mod_lt _ h

/-- The PF condition is periodic in `T`. -/
theorem isPagingFrame_add_T (p : PagingParams) (ue sfn : Nat) :
    isPagingFrame p ue (sfn + p.T) = isPagingFrame p ue sfn := by
  unfold isPagingFrame
  rw [show sfn + p.T + p.pfOffset = (sfn + p.pfOffset) + p.T by omega,
    Nat.add_mod_right]

/-- When `N` divides `T`, `N > 0` and `T > 0`, the target of the PF equation
is below `T`. -/
theorem pfTarget_lt (p : PagingParams) (ue : Nat) (hN : 0 < p.N) (hT : 0 < p.T)
    (hd : p.N ∣ p.T) : pfTarget p ue < p.T := by
  obtain ⟨k, hk⟩ := hd
  have hq : p.T / p.N = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k hN
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  unfold pfTarget
  rw [hq]
  calc k * (ue % p.N) < k * p.N := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hN) hk0
    _ = p.T := by rw [hk, Nat.mul_comm]

/-- The computed SFN of the paging frame lies in `[0, T)` and satisfies the PF
equation. -/
theorem pfSfnInCycle_lt (p : PagingParams) (ue : Nat) (hT : 0 < p.T) :
    pfSfnInCycle p ue < p.T :=
  Nat.mod_lt _ hT

theorem pfSfnInCycle_isPagingFrame (p : PagingParams) (ue : Nat) (hN : 0 < p.N)
    (hT : 0 < p.T) (hd : p.N ∣ p.T) :
    isPagingFrame p ue (pfSfnInCycle p ue) = true := by
  have hlt := pfTarget_lt p ue hN hT hd
  have hs := Nat.div_add_mod p.pfOffset p.T
  have hom : p.pfOffset % p.T < p.T := Nat.mod_lt _ hT
  simp only [isPagingFrame, pfSfnInCycle, beq_iff_eq]
  rw [Nat.mod_add_mod]
  have e : pfTarget p ue + p.T - p.pfOffset % p.T + p.pfOffset
      = pfTarget p ue + p.T * (1 + p.pfOffset / p.T) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [e, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hlt

theorem mod_inj_window (a T d1 d2 : Nat) (h1 : d1 < T) (h2 : d2 < T)
    (h : (a + d1) % T = (a + d2) % T) : d1 = d2 := by
  have e1 := Nat.div_add_mod (a + d1) T
  have e2 := Nat.div_add_mod (a + d2) T
  rcases Nat.lt_trichotomy ((a + d1) / T) ((a + d2) / T) with hq | hq | hq
  · have := Nat.mul_le_mul_left T (show (a + d1) / T + 1 ≤ (a + d2) / T from hq)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · rw [hq] at e1; omega
  · have := Nat.mul_le_mul_left T (show (a + d2) / T + 1 ≤ (a + d1) / T from hq)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega

-- see AMB-0009
/-- Within every window of `T` consecutive SFN, `[start, start + T)`, there is
exactly one paging frame of the UE. -/
theorem exists_unique_pf_in_window (p : PagingParams) (ue start : Nat)
    (hN : 0 < p.N) (hT : 0 < p.T) (hd : p.N ∣ p.T) :
    ∃ d, d < p.T ∧ isPagingFrame p ue (start + d) = true ∧
      ∀ e, e < p.T → isPagingFrame p ue (start + e) = true → e = d := by
  have h0 := pfSfnInCycle_isPagingFrame p ue hN hT hd
  have hs := Nat.div_add_mod start p.T
  have hsm : start % p.T < p.T := Nat.mod_lt _ hT
  have hc := pfSfnInCycle_lt p ue hT
  have hoff := Nat.div_add_mod p.pfOffset p.T
  have hom : p.pfOffset % p.T < p.T := Nat.mod_lt _ hT
  have key : isPagingFrame p ue (start + (pfSfnInCycle p ue + p.T - start % p.T) % p.T)
      = true := by
    have h0' := h0
    simp only [isPagingFrame, beq_iff_eq] at h0' ⊢
    have e : start + (pfSfnInCycle p ue + p.T - start % p.T) + p.pfOffset
        = (pfSfnInCycle p ue + p.pfOffset) + p.T * (1 + start / p.T) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have h3 : (start + (pfSfnInCycle p ue + p.T - start % p.T) % p.T + p.pfOffset) % p.T
        = (start + (pfSfnInCycle p ue + p.T - start % p.T) + p.pfOffset) % p.T := by
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_mod,
        Nat.add_mod start (pfSfnInCycle p ue + p.T - start % p.T + p.pfOffset),
        Nat.add_mod (pfSfnInCycle p ue + p.T - start % p.T) p.pfOffset,
        Nat.add_mod ((pfSfnInCycle p ue + p.T - start % p.T) % p.T) p.pfOffset]
      simp
    rw [h3, e, Nat.add_mul_mod_self_left]
    exact h0'
  refine ⟨_, Nat.mod_lt _ hT, key, ?_⟩
  intro e he hpf
  simp only [isPagingFrame, beq_iff_eq] at hpf key
  apply mod_inj_window (start + p.pfOffset) p.T _ _ he (Nat.mod_lt _ hT)
  rw [show start + p.pfOffset + e = start + e + p.pfOffset by omega, hpf,
    show start + p.pfOffset + (pfSfnInCycle p ue + p.T - start % p.T) % p.T
      = start + (pfSfnInCycle p ue + p.T - start % p.T) % p.T + p.pfOffset by omega, key]

/-! ## Extended DRX (clause 7.4) -/

/-- CN eDRX: the UE operates in eDRX for CN paging if it is configured for it
by upper layers and `eDRX-AllowedIdle` is signalled in SIB1. -/
@[req "REQ-38304-7.4-001"]
def operatesCnEdrx (configuredByUpperLayers edrxAllowedIdle : Bool) : Bool :=
  configuredByUpperLayers && edrxAllowedIdle

/-- RAN eDRX in RRC_INACTIVE: the cycle `TeDRX,RAN` comes from
`ran-ExtendedPagingCycleConfig-r18` when `eDRX-AllowedInactive-r18` is
signalled, else from `ran-ExtendedPagingCycle-r17` when
`eDRX-AllowedInactive-r17` is signalled, else the UE does not operate in eDRX
(`none`). -/
@[req "REQ-38304-7.4-001"]
def ranEdrxCycle (r18 : Option Nat) (allowed18 : Bool) (r17 : Option Nat)
    (allowed17 : Bool) : Option Nat :=
  match r18, r17 with
  | some c, _ => if allowed18 then some c else
      (match r17 with | some c' => if allowed17 then some c' else none | none => none)
  | none, some c' => if allowed17 then some c' else none
  | none, none => none

/-- Hyperframe length in radio frames. -/
def hyperframe : Nat := 1024

/-- The eDRX cycle is "short" (at most 1024 radio frames): the UE monitors POs
as in clause 7.1 with the eDRX cycle, without a PTW. -/
def edrxShort (cycleFrames : Nat) : Bool := cycleFrames ≤ hyperframe

/-- Paging hyperframe: `H-SFN mod TeDRX = UE_ID_H mod TeDRX` (`tH` is the eDRX
cycle in hyperframes, CN or RAN). -/
@[req "REQ-38304-7.4-001"]
def isPagingHyperframe (tH ueIdH hsfn : Nat) : Bool :=
  hsfn % tH == ueIdH % tH

/-- `i_eDRX = floor (UE_ID_H / TeDRX) mod 8`. -/
def iEdrx (tH ueIdH : Nat) : Nat := (ueIdH / tH) % 8

-- see AMB-0010
/-- First radio frame of the PTW: `SFN = 128 * i_eDRX`. -/
@[req "REQ-38304-7.4-001"]
def ptwStart (tH ueIdH : Nat) : Nat := 128 * iEdrx tH ueIdH

-- see AMB-0010
/-- Last radio frame of the PTW:
`SFN = (PTW_start + L * 100 - 1) mod 1024` with `L` in seconds. -/
@[req "REQ-38304-7.4-001"]
def ptwEnd (tH ueIdH lSeconds : Nat) : Nat :=
  (ptwStart tH ueIdH + lSeconds * 100 - 1) % hyperframe

/-- Remainder of the 64-bit polynomial `a` modulo the generator polynomial
`x^32 + x^26 + x^23 + x^22 + x^16 + x^12 + x^11 + x^10 + x^8 + x^7 + x^5 +
x^4 + x^2 + x + 1` of clause 7.4 (bit `i` of `a` is the coefficient of `x^i`). -/
def crcRem (a : Nat) : Nat :=
  let g : Nat := 0x104C11DB7
  (List.range 32).foldl
    (fun acc j => if acc.testBit (63 - j) then acc ^^^ (g <<< (31 - j)) else acc) a

/-- The 32-bit FCS: ones complement of `Y1 xor Y2`, where `Y1` is the
remainder of `x^32 (x^31 + ... + 1)` and `Y2` the remainder of `x^32 * B`
for the 32-bit string `B` (`b31 ... b0` of the 5G-S-TMSI). -/
@[req "REQ-38304-7.4-002"]
def fcs32 (b : Nat) : Nat :=
  let y1 := crcRem (0xFFFFFFFF <<< 32)
  let y2 := crcRem ((b % 2 ^ 32) <<< 32)
  (0xFFFFFFFF ^^^ (y1 ^^^ y2)) % 2 ^ 32

/-- `Hashed_ID`: the FCS over bits `b31 ... b0` of the 5G-S-TMSI. -/
def hashedId (tmsi : Tmsi) : Nat := fcs32 tmsi.toNat

/-- `UE_ID_H`: the 13 most significant bits of the 32-bit Hashed ID. -/
@[req "REQ-38304-7.4-001"]
def ueIdH (tmsi : Tmsi) : Nat := hashedId tmsi / 2 ^ 19

theorem fcs32_lt (b : Nat) : fcs32 b < 2 ^ 32 := by
  unfold fcs32; exact Nat.mod_lt _ (by decide)

theorem ueIdH_lt (tmsi : Tmsi) : ueIdH tmsi < 2 ^ 13 := by
  have h := fcs32_lt tmsi.toNat
  unfold ueIdH hashedId
  omega

theorem ptwStart_lt (tH ueIdH : Nat) : ptwStart tH ueIdH < hyperframe := by
  unfold ptwStart iEdrx hyperframe
  have := Nat.mod_lt (ueIdH / tH) (show 8 > 0 by decide)
  omega

theorem ptwEnd_lt (tH ueIdH l : Nat) : ptwEnd tH ueIdH l < hyperframe :=
  Nat.mod_lt _ (by decide)

/-- `PTW_start` is a multiple of 128 radio frames. -/
theorem ptwStart_mod (tH ueIdH : Nat) : ptwStart tH ueIdH % 128 = 0 := by
  unfold ptwStart; simp

/-- There is a paging hyperframe in every `tH` consecutive hyperframes
(`tH > 0`): the hyperframe condition is periodic in `tH`. -/
theorem isPagingHyperframe_add (tH ueIdH hsfn : Nat) :
    isPagingHyperframe tH ueIdH (hsfn + tH) = isPagingHyperframe tH ueIdH hsfn := by
  unfold isPagingHyperframe; rw [Nat.add_mod_right]

/-! ## Theorems on the DRX cycle selection -/

theorem minOpt_le_default (o : Option Nat) (d : Nat) : minOpt o d ≤ d := by
  unfold minOpt; split <;> omega

theorem minOpt_le_some (x d : Nat) : minOpt (some x) d ≤ x := by
  simp [minOpt]; exact Nat.min_le_left x d

/-- Without eDRX, `T` is never longer than the broadcast default DRX value, nor
than any configured UE specific value. -/
theorem drxNoEdrx_le_default (rrc upper : Option Nat) (d : Nat) :
    drxNoEdrx rrc upper d ≤ d := by
  unfold drxNoEdrx
  have h1 := minOpt_le_default upper d
  have h2 := minOpt_le_default rrc (minOpt upper d)
  omega

theorem drxNoEdrx_le_rrc (x : Nat) (upper : Option Nat) (d : Nat) :
    drxNoEdrx (some x) upper d ≤ x := by
  unfold drxNoEdrx; exact minOpt_le_some _ _

theorem drxNoEdrx_none (d : Nat) : drxNoEdrx none none d = d := rfl

/-! ## Worked examples (N4)

Every expected value is computed by hand from the formulae of clause 7.1. -/

/-- A 5G-S-TMSI with a small numeric value. -/
def tmsiOf (n : Nat) : Tmsi := BitVec.ofNat 48 n

-- UE_ID: 12345 mod 1024 = 12345 - 12 * 1024 = 57 (no eDRX);
-- 12345 mod 4096 = 12345 - 3 * 4096 = 57 as well.
#guard ueId (some (tmsiOf 12345)) false = 57
#guard ueId (some (tmsiOf 12345)) true = 57
-- 0x123456789ABC mod 4096 = 0xABC = 2748; mod 1024 = 0x2BC = 700.
#guard ueId (some (tmsiOf 0x123456789ABC)) true = 2748
#guard ueId (some (tmsiOf 0x123456789ABC)) false = 700
-- No 5G-S-TMSI: default identity 0.
#guard ueId none false = 0 ∧ ueId none true = 0
-- The 48-bit value 2^48 - 1 has UE_ID 1023 (no eDRX) or 4095 (eDRX).
#guard ueId (some (tmsiOf (2 ^ 48 - 1))) false = 1023
#guard ueId (some (tmsiOf (2 ^ 48 - 1))) true = 4095
-- Left-most bit is the most significant: [1,0,0] = 4, [0,0,1] = 1.
#guard tmsiOfBits [true, false, false] = 4
#guard tmsiOfBits [false, false, true] = 1
#guard tmsiOfBits (List.replicate 48 true) = 2 ^ 48 - 1

-- Example 1: T = 128, oneT (N = 128, PF_offset = 0), Ns = 1, UE_ID = 57.
-- (SFN + 0) mod 128 = (128 div 128) * (57 mod 128) = 57, so SFN = 57, 185, ...
-- i_s = floor(57 / 128) mod 1 = 0.
def ex1 : PagingParams := PagingParams.ofSib 128 1 .oneT
#guard ex1.N = 128 ∧ ex1.pfOffset = 0
#guard isPagingFrame ex1 57 57 = true
#guard isPagingFrame ex1 57 185 = true
#guard isPagingFrame ex1 57 58 = false
#guard pfSfnInCycle ex1 57 = 57
#guard pagingOccasionIndex ex1 57 = 0

-- Example 2: T = 256, halfT with offset 1 (N = 128), Ns = 2, UE_ID = 1000.
-- 1000 mod 128 = 1000 - 7 * 128 = 104; (T div N) = 2; target = 208.
-- (SFN + 1) mod 256 = 208 gives SFN = 207 (and 463, ...).
-- i_s = floor(1000 / 128) mod 2 = 7 mod 2 = 1.
def ex2 : PagingParams := PagingParams.ofSib 256 2 (.halfT 1)
#guard ex2.N = 128 ∧ ex2.pfOffset = 1
#guard pfTarget ex2 1000 = 208
#guard isPagingFrame ex2 1000 207 = true
#guard isPagingFrame ex2 1000 463 = true
#guard isPagingFrame ex2 1000 208 = false
#guard pfSfnInCycle ex2 1000 = 207
#guard pagingOccasionIndex ex2 1000 = 1

-- Example 3: T = 32, quarterT with offset 3 (N = 8), Ns = 4, UE_ID = 29.
-- 29 mod 8 = 5, T div N = 4, target = 20; (SFN + 3) mod 32 = 20 gives SFN = 17.
-- i_s = floor(29 / 8) mod 4 = 3.
def ex3 : PagingParams := PagingParams.ofSib 32 4 (.quarterT 3)
#guard ex3.N = 8
#guard isPagingFrame ex3 29 17 = true
#guard pfSfnInCycle ex3 29 = 17
#guard pagingOccasionIndex ex3 29 = 3
-- Offset wrap-around: PF_offset = 3 and target = 0 (UE_ID = 0, no TMSI):
-- (SFN + 3) mod 32 = 0 gives SFN = 29.
#guard pfSfnInCycle ex3 0 = 29
#guard isPagingFrame ex3 0 29 = true

-- Example 4: T = 64, oneSixteenthT with offset 15 (N = 4), Ns = 2, UE_ID = 1023.
-- 1023 mod 4 = 3, T div N = 16, target = 48; (SFN + 15) mod 64 = 48 gives SFN = 33.
-- i_s = floor(1023 / 4) mod 2 = 255 mod 2 = 1.
def ex4 : PagingParams := PagingParams.ofSib 64 2 (.oneSixteenthT 15)
#guard ex4.N = 4
#guard pfSfnInCycle ex4 1023 = 33
#guard isPagingFrame ex4 1023 33 = true
#guard pagingOccasionIndex ex4 1023 = 1
-- The paging frames of a UE in one 1024-frame SFN cycle are T apart.
#guard ((List.range 1024).filter (fun s => isPagingFrame ex4 1023 s)).length = 16
#guard ((List.range 1024).filter (fun s => isPagingFrame ex2 1000 s)) = [207, 463, 719, 975]

-- DRX cycle without eDRX: shortest of RRC value 64, upper layer value 128 and
-- default 256 is 64; with nothing configured the default is used.
#guard drxNoEdrx (some 64) (some 128) 256 = 64
#guard drxNoEdrx none (some 128) 256 = 128
#guard drxNoEdrx none none 256 = 256
#guard drxNoEdrx (some 512) none 256 = 256

-- eDRX in RRC_IDLE: T_eDRX,CN = 512 frames (not longer than 1024): T = 512.
#guard drxIdleEdrx 512 false none 128 = some 512
-- T_eDRX,CN = 2048 frames: during the PTW the shortest of the upper layer
-- value (64) and the default (128); outside the PTW no PO.
#guard drxIdleEdrx 2048 true (some 64) 128 = some 64
#guard drxIdleEdrx 2048 true none 128 = some 128
#guard drxIdleEdrx 2048 false (some 64) 128 = none

-- eDRX in RRC_INACTIVE.
-- both short: min{RAN 256, CN 512} = 256
#guard drxInactiveEdrx 512 (some 256) none none 128 false false = some 256
-- CN short, no RAN: shortest of RRC value (64) and T_eDRX,CN (512) = 64
#guard drxInactiveEdrx 512 none (some 64) none 128 false false = some 64
-- CN long, no RAN: in CN PTW min{RRC 64, upper 32, default 128} = 32,
-- outside the CN PTW the RRC value.
#guard drxInactiveEdrx 2048 none (some 64) (some 32) 128 true false = some 32
#guard drxInactiveEdrx 2048 none (some 64) (some 32) 128 false false = some 64
-- CN long, RAN short (256): in CN PTW min{upper 32, RAN 256, default 128} = 32;
-- outside: T_eDRX,RAN = 256.
#guard drxInactiveEdrx 2048 (some 256) (some 64) (some 32) 128 true false = some 32
#guard drxInactiveEdrx 2048 (some 256) (some 64) (some 32) 128 false false = some 256
-- CN long, RAN long: overlap -> min{RRC 64, upper 32, default 128} = 32;
-- CN only -> min{upper 32, default 128} = 32; RAN only -> RRC 64; neither -> none.
#guard drxInactiveEdrx 2048 (some 2048) (some 64) (some 32) 128 true true = some 32
#guard drxInactiveEdrx 2048 (some 2048) (some 64) none 128 true false = some 128
#guard drxInactiveEdrx 2048 (some 2048) (some 64) (some 32) 128 false true = some 64
#guard drxInactiveEdrx 2048 (some 2048) (some 64) (some 32) 128 false false = none

-- PO start: S = 8 SSBs, X = 2: a PO has 16 monitoring occasions;
-- i_s = 3 starts at occasion 3 * 8 * 2 = 48.
#guard poLength 8 (some 2) = 16
#guard poStartMO none 8 (some 2) 3 = some 48
-- X not configured: X = 1, i_s = 1 starts at 1 * 4 * 1 = 4.
#guard poStartMO none 4 none 1 = some 4
-- With firstPDCCH-MonitoringOccasionOfPO = [0, 5, 10, 20], i_s = 3 gives the
-- 4th value, 20; i_s = 4 has no value.
#guard poStartMO (some [0, 5, 10, 20]) 8 (some 2) 3 = some 20
#guard poStartMO (some [0, 5, 10, 20]) 8 (some 2) 4 = none
#guard poOccasions 48 2 (some 2) = [48, 49, 50, 51]
-- SSB mapping with S = 4: occasions 0..7 map to SSB 1,2,3,4,1,2,3,4.
#guard (List.range 8).map (ssbOfOccasion 4) = [1, 2, 3, 4, 1, 2, 3, 4]

-- i_s in RRC_INACTIVE.
#guard inactiveIsRanPaging true true 2 5 = 2
#guard inactiveIsRanPaging true false 2 5 = 5
#guard inactiveIsRanPaging false true 2 5 = 5
#guard inactiveIsEdrx 1024 false 2 5 = 2
#guard inactiveIsEdrx 2048 true 2 5 = 2
#guard inactiveIsEdrx 2048 false 2 5 = 5

-- eDRX operation.
#guard operatesCnEdrx true true = true
#guard operatesCnEdrx true false = false
#guard ranEdrxCycle (some 2048) true (some 1024) true = some 2048
#guard ranEdrxCycle (some 2048) false (some 1024) true = some 1024
#guard ranEdrxCycle (some 2048) false (some 1024) false = none
#guard ranEdrxCycle none false (some 1024) true = some 1024
#guard ranEdrxCycle none false none true = none

-- PH/PTW. T_eDRX,CN = 4 hyperframes, UE_ID_H = 5000.
-- 5000 mod 4 = 0: PH = H-SFN 0, 4, 8, ...
-- i_eDRX = floor(5000 / 4) mod 8 = 1250 mod 8 = 2, PTW_start = 256;
-- L = 4 s = 400 frames: PTW_end = (256 + 400 - 1) mod 1024 = 655.
#guard isPagingHyperframe 4 5000 8 = true
#guard isPagingHyperframe 4 5000 9 = false
#guard iEdrx 4 5000 = 2
#guard ptwStart 4 5000 = 256
#guard ptwEnd 4 5000 4 = 655
-- UE_ID_H = 28: floor(28 / 4) = 7, 7 mod 8 = 7, PTW_start = 128 * 7 = 896;
-- L = 6 s = 600
-- frames: PTW_end = (896 + 599) mod 1024 = 1495 - 1024 = 471 (wraps).
#guard ptwStart 4 28 = 896
#guard ptwEnd 4 28 6 = 471

-- FCS (32-bit CRC with the generator polynomial of clause 7.4). Expected
-- values were computed with an independent bitwise implementation, validated
-- against the CRC-32/BZIP2 check value 0xFC891918 of "123456789".
#guard fcs32 0 = 0x38FB2284
#guard fcs32 1 = 0x3C3A3F33
#guard fcs32 0x12345678 = 0x207575D4
#guard fcs32 0x9ABCDEF0 = 0xDA2A61E7
#guard fcs32 0xFFFFFFFF = 0xFFFFFFFF
-- UE_ID_H = 13 most significant bits: 0x38FB2284 >> 19 = 1823.
#guard ueIdH (tmsiOf 0) = 1823
#guard ueIdH (tmsiOf 0x123456789ABCDEF0) = 6981
-- Only the 32 low bits of the 5G-S-TMSI (b31..b0) enter the hash.
#guard ueIdH (tmsiOf 0xFFFF12345678) = 1038

-- UE_ID based subgrouping: UE_ID = 9000 mod 8192 = 808, N = 4, Ns = 2,
-- subgroupsNumForUEID = 3, subgroupsNumPerPO = 8:
-- floor(808 / 8) mod 3 = 101 mod 3 = 2, plus (8 - 3) = 5 gives 7.
#guard ueIdSubgroup (some (tmsiOf 9000)) false = 808
#guard subgroupId 808 4 2 3 8 = 7
-- eDRX: 40000 mod 32768 = 7232.
#guard ueIdSubgroup (some (tmsiOf 40000)) true = 7232

end FiveGLean.TS38304
