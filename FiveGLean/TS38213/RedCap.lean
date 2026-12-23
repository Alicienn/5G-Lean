/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 17: reduced capability and half-duplex UEs

Bandwidth limits, timing of eRedCap Msg3 and PUCCH, PUCCH resources without hopping and the
collision rules of a half-duplex UE. Times are in microseconds, symbols absolute indices.
-/

namespace FiveGLean.TS38213.RedCap

/-! ### RedCap (clause 17.1) -/

/-- The DL BWP after RRC connection fits the maximum DL bandwidth of the UE. -/
@[req "REQ-38213-17.1-002"]
def dlBwpFits (bwpRbs maxRbs : Nat) : Bool := decide (bwpRbs ≤ maxRbs)

/-- The initial UL BWP: `initialUplinkBWP-RedCap` when provided, required when the common one
is too wide. -/
@[req "REQ-38213-17.1-003" "REQ-38213-17.1-004"]
def initialUlBwp (common : Nat) (redcap : Option Nat) (maxRbs : Nat) : Option Nat :=
  match redcap with
  | some r => if r ≤ maxRbs then some r else none
  | none => if common ≤ maxRbs then some common else none

theorem initialUlBwp_fits (c m v : Nat) (r : Option Nat) (h : initialUlBwp c r m = some v) :
    v ≤ m := by
  unfold initialUlBwp at h
  cases r with
  | none =>
    simp only at h
    by_cases hc : c ≤ m
    · rw [ite_eq_left hc] at h; injection h with h; omega
    · rw [ite_eq_right hc] at h; cases h
  | some x =>
    simp only at h
    by_cases hx : x ≤ m
    · rw [ite_eq_left hx] at h; injection h with h; omega
    · rw [ite_eq_right hx] at h; cases h

/-- The initial cyclic shift index `r_PUCCH mod N_CS`. -/
@[req "REQ-38213-17.1-014"]
def cyclicShiftIndex (rPucch nCs : Nat) : Nat := rPucch % nCs

/-- The PRB of the PUCCH without frequency hopping, from the lower or the upper edge. -/
@[req "REQ-38213-17.1-015" "REQ-38213-17.1-016" "REQ-38213-17.1-017"]
def pucchPrb (lowerEdge : Bool) (size offset addOffset rPucch nCs : Nat) : Nat :=
  if lowerEdge then offset + addOffset + rPucch / nCs
  else size - offset - addOffset - 1 - rPucch / nCs

/-- From the lower and from the upper edge the PRBs are mirror images. -/
theorem pucchPrb_mirror (size o a r n : Nat) (h : o + a + r / n < size) :
    pucchPrb true size o a r n + pucchPrb false size o a r n = size - 1 := by
  unfold pucchPrb
  generalize r / n = q at h ⊢
  show o + a + q + (size - o - a - 1 - q) = size - 1
  omega

/-- The UE need not monitor a candidate that overlaps a candidate SS/PBCH block of the
`NonCellDefiningSSB` unless it monitors Type0-PDCCH CSS. -/
@[req "REQ-38213-17.1-026" "REQ-38213-17.1-027" "REQ-38213-17.1-028" "REQ-38213-17.1-029"]
def monitoringRequired (type0Css overlapsNcdSsb : Bool) : Bool := type0Css || !overlapsNcdSsb

/-! ### eRedCap (clause 17.1A) -/

/-- The bandwidth a UE without `eRedCapNotReducedBB-BW` handles: 25 PRBs at 15 kHz, 12 at
30 kHz. -/
@[req "REQ-38213-17.1A-002" "REQ-38213-17.1A-006" "REQ-38213-17.1A-007"]
def maxPrbs (mu : Nat) : Option Nat :=
  match mu with
  | 0 => some 25
  | 1 => some 12
  | _ => none

/-- Msg3 needs at least `N_T,1 + N_T,2` plus 1.5 ms (15 kHz) or 1.0 ms (30 kHz). -/
@[req "REQ-38213-17.1A-011"]
def msg3Gap (mu nT1 nT2 : Nat) : Nat := nT1 + nT2 + (if mu = 0 then 1500 else 1000)

/-- A PRACH retransmission is ready `N_T,1` plus 1.75 ms (15 kHz) or 1.25 ms (30 kHz) after the
PDSCH or the window. -/
@[req "REQ-38213-17.1A-012" "REQ-38213-17.1A-013" "REQ-38213-17.1A-014" "REQ-38213-17.1A-015"]
def prachReady (mu nT1 : Nat) : Nat := nT1 + (if mu = 0 then 1750 else 1250)

/-- A PUCCH for successRAR needs `N_T,1` plus 1.5 ms (15 kHz) or 1.0 ms (30 kHz). -/
@[req "REQ-38213-17.1A-016" "REQ-38213-17.1A-017" "REQ-38213-17.1A-018" "REQ-38213-17.1A-019"]
def pucchGap (mu nT1 : Nat) : Nat := nT1 + (if mu = 0 then 1500 else 1000)

theorem pucchGap_lt_msg3Gap (mu nT1 nT2 : Nat) (h : 0 < nT2) :
    pucchGap mu nT1 < msg3Gap mu nT1 nT2 := by
  unfold pucchGap msg3Gap
  split <;> omega

/-! ### Half-duplex UE (clause 17.2) -/

/-- What the UE does when a DL reception and an UL transmission collide. -/
inductive HdChoice | receive | transmit | either
  deriving DecidableEq, Repr

/-- What the dynamically scheduled UL transmission of a collision is. -/
inductive UlKind | prach | puschOrPucch | srs
  deriving DecidableEq, Repr

/-- A dynamic DL reception (PDSCH or CSI-RS) against a dynamic UL transmission on an NTN cell, when
the UE is collision capable: `commonCss` means the first DCI came from a Type0/0A/1/2 CSS set. A
PRACH leaves the choice to the UE whatever the DCI. -/
@[req "REQ-38213-17.2-005" "REQ-38213-17.2-006" "REQ-38213-17.2-007" "REQ-38213-17.2-008"]
def dynamicCollision (ul : UlKind) (commonCss prioritizeUl ulStartsBeforeTproc : Bool) : HdChoice :=
  if ul == .prach || commonCss then .either
  else if prioritizeUl || ulStartsBeforeTproc then .transmit
  else .receive

/-- A PUSCH or PUCCH wins exactly when the DCI is not from a common search space and either the
priority parameter is provided or it starts before `T_proc,2` after the DCI. -/
@[req "REQ-38213-17.2-009" "REQ-38213-17.2-010" "REQ-38213-17.2-011"]
theorem dynamicCollision_transmit (c p s : Bool) :
    dynamicCollision .puschOrPucch c p s = .transmit ↔ c = false ∧ (p || s) = true := by
  cases c <;> cases p <;> cases s <;> decide

/-- An SRS is resolved against a DL reception like a PUSCH or PUCCH. -/
@[req "REQ-38213-17.2-012" "REQ-38213-17.2-013" "REQ-38213-17.2-014"]
theorem dynamicCollision_srs (c p s : Bool) :
    dynamicCollision .srs c p s = dynamicCollision .puschOrPucch c p s := by
  cases c <;> cases p <;> cases s <;> decide

/-- The SRS is transmitted exactly in the cases of the clause. -/
@[req "REQ-38213-17.2-015" "REQ-38213-17.2-016" "REQ-38213-17.2-017"]
theorem dynamicCollision_srs_transmit (c p s : Bool) :
    dynamicCollision .srs c p s = .transmit ↔ c = false ∧ (p || s) = true := by
  rw [dynamicCollision_srs, dynamicCollision_transmit]

/-- A semi-static DL reception against a semi-static UL transmission; `pdcch` tells a PDCCH from a
PDSCH, CSI-RS or PRS. `none`: the clause states no rule, for a PDSCH, CSI-RS or PRS when
`ntn-RedcapPrioritizeUL-Semistatic` is provided (AMB-3862). -/
@[req "REQ-38213-17.2-028" "REQ-38213-17.2-029" "REQ-38213-17.2-030" "REQ-38213-17.2-031"]
def semiStaticCollision (pdcch commonCss prioritizeUl : Bool) : Option HdChoice :=
  if pdcch && commonCss then some .either
  else if prioritizeUl then (if pdcch then some .transmit else none)
  else some .receive

/-- A configured reception is received unless a DCI indicates a transmission in it. -/
@[req "REQ-38213-17.2-019"]
def configuredReceive (dciTransmitsInSet : Bool) : Bool := !dciTransmitsInSet

/-- A configured UL transmission may not be cancelled within `T_proc,2` of the DCI. -/
@[req "REQ-38213-17.2-020" "REQ-38213-17.2-021"]
def cancelUl (firstSymbol pdcchEnd tProc : Nat) : Bool := decide (pdcchEnd + tProc ≤ firstSymbol)

/-- SRS symbols within `T_proc,2` of the DCI stay, the later ones are cancelled. -/
@[req "REQ-38213-17.2-022" "REQ-38213-17.2-023"]
def srsKept (symbols : List Nat) (pdcchEnd tProc : Nat) : List Nat :=
  symbols.filter fun s => !cancelUl s pdcchEnd tProc

/-- The DL reception and the Rx-Tx switching leave a gap of `gap` symbols on both sides of an
SS/PBCH block `[first, last]`. -/
@[req "REQ-38213-17.2-033" "REQ-38213-17.2-034" "REQ-38213-17.2-035"]
def ulClearOfSsb (ulFirst ulLast first last txRx rxTx : Nat) : Bool :=
  decide (ulLast + txRx < first ∨ last + rxTx < ulFirst)

/-- A transmission clear of the block does not overlap it. -/
@[req "REQ-38213-17.2-038"]
theorem ulClearOfSsb_disjoint (uf ul f l t r : Nat) (h : ulClearOfSsb uf ul f l t r = true) : ¬∃ s, uf ≤ s ∧ s ≤ ul ∧ f ≤ s ∧ s ≤ l := by
  unfold ulClearOfSsb at h
  rw [decide_eq_true_eq] at h
  rintro ⟨s, h1, h2, h3, h4⟩
  omega

end FiveGLean.TS38213.RedCap
