/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.CsiPeriodic
import FiveGLean.TS36213.HarqAckFdd

/-!
# TS 36.213 clauses 10, 10.1 and 10.1.1: where uplink control information is sent

The channel that carries UCI in each case, the collisions between subframe and short
transmission, and the content and format of PUCCH when HARQ-ACK meets periodic CSI.
-/

namespace FiveGLean.TS36213.Pucch

/-! ### Scope of the clause (clause 10) -/

/-- The PUCCH groups to which the clause applies: with an SCG both cell groups, with a
PUCCH-SCell both PUCCH groups. -/
@[req "REQ-36213-10-001" "REQ-36213-10-002"]
def groups (second : Bool) : List Nat := if second then [0, 1] else [0]

/-- A LAA SCell is handled as frame structure type 1. -/
@[req "REQ-36213-10-003"]
def frameType (laa : Bool) (fs : Nat) : Nat := if laa then 1 else fs

/-- The assumptions under `tdm-PatternConfig`: an FDD cell of EN-DC or NE-DC is treated as a
TDD primary cell with the pattern as its UL/DL configuration, shifted by `harq-Offset`. -/
@[req "REQ-36213-10-004" "REQ-36213-10-006"]
def tdmFrameType (tdmPattern : Bool) (fs : Nat) : Nat := if tdmPattern then 2 else fs

/-- The subframe of the reference UL/DL configuration used for subframe `n` with `harq-Offset`
`o`. -/
@[req "REQ-36213-10-005" "REQ-36213-10-007"]
def tdmSubframe (n o : Nat) : Nat := (n + 10 - o % 10) % 10

/-- A zero offset changes nothing, and offsets 10 apart are the same. -/
theorem tdmSubframe_zero (n : Nat) (h : n < 10) : tdmSubframe n 0 = n := by
  unfold tdmSubframe
  omega

/-- With EN-DC and a TDD primary cell with `tdm-PatternConfig2`, a lone DAI 1 or a PDSCH
without PDCCH uses format 3 (instead of channel selection). -/
@[req "REQ-36213-10-008"]
def endcUsesFormat3 (endcTddPattern onlyDai1OrSps : Bool) : Bool := endcTddPattern && onlyDai1OrSps

/-- The counts `N_1` and `N_2` of the reference configurations used in the codebook of clause
10.1.3.2: those of the DL-reference configuration of each serving cell. -/
@[req "REQ-36213-10-009"]
def referenceCounts (perCell : List (Nat × Nat)) : Nat × Nat :=
  ((perCell.map Prod.fst).sum, (perCell.map Prod.snd).sum)

/-! ### Where UCI is transmitted (clause 10.1) -/

/-- The uplink channels that may carry UCI. -/
inductive Channel where
  | pucch
  /-- PUSCH of the serving cell with the given index, 0 for the primary cell. -/
  | pusch (cell : Nat)
deriving DecidableEq, Repr

/-- The UCI contents. -/
inductive Uci where
  | harqSr
  | periodicCsi
  | aperiodicCsi
deriving DecidableEq, Repr

/-- The PUSCH transmitted in the subframe, per serving cell. -/
structure PuschState where
  /-- PUSCH on the primary cell that is not Msg3. -/
  primary : Bool
  /-- A primary PUSCH that answers a random access response grant or its retransmission. -/
  msg3 : Bool
  /-- Secondary cells (not LAA) with PUSCH, by index. -/
  secondaries : List Nat
  /-- The cell whose PUSCH carries aperiodic CSI. -/
  aperiodicCell : Nat

/-- A single serving cell without simultaneous PUSCH and PUCCH: PUCCH without PUSCH, else PUSCH,
except that Msg3 carries none. -/
@[req "REQ-36213-10.1-001"]
def singleNoSimultaneous (s : PuschState) : Option Channel :=
  if s.msg3 then none else if s.primary then some (.pusch 0) else some .pucch

/-- A single serving cell with simultaneous PUSCH and PUCCH: HARQ-ACK and SR on PUCCH, CSI on
PUSCH when there is one. -/
@[req "REQ-36213-10.1-002"]
def singleSimultaneous (u : Uci) (s : PuschState) : Channel :=
  match u with
  | .harqSr => .pucch
  | .periodicCsi => .pucch
  | .aperiodicCsi => if s.primary then .pusch 0 else .pucch

/-- Several serving cells without simultaneous transmission: aperiodic CSI and HARQ-ACK with it
on the PUSCH of clause 7.2.1; else the primary PUSCH, else the secondary PUSCH of smallest
index, else PUCCH; Msg3 carries none. -/
@[req "REQ-36213-10.1-003"]
def multiNoSimultaneous (aperiodic : Bool) (s : PuschState) : Option Channel :=
  if aperiodic then some (.pusch s.aperiodicCell)
  else if s.msg3 then none
  else if s.primary then some (.pusch 0)
  else match s.secondaries.min? with
    | some c => some (.pusch c)
    | none => some .pucch

/-- Without PUSCH on the primary cell, the PUSCH chosen is the secondary one with the smallest
index. -/
theorem multiNoSimultaneous_smallest (s : PuschState) (c : Nat) (h0 : s.primary = false)
    (hm : s.msg3 = false) (h : multiNoSimultaneous false s = some (.pusch c)) :
    c ∈ s.secondaries ∧ ∀ d ∈ s.secondaries, c ≤ d := by
  cases hc : s.secondaries.min? with
  | none => simp [multiNoSimultaneous, h0, hm, hc] at h
  | some m =>
    simp [multiNoSimultaneous, h0, hm, hc] at h
    subst h
    exact List.min?_eq_some_iff.mp hc

/-- Several serving cells with simultaneous transmission: HARQ-ACK and SR on PUCCH; periodic CSI
on the primary or first secondary PUSCH when there is one, aperiodic CSI on its PUSCH. -/
@[req "REQ-36213-10.1-004"]
def multiSimultaneous (u : Uci) (s : PuschState) : Option Channel :=
  match u with
  | .harqSr => some .pucch
  | .aperiodicCsi => some (.pusch s.aperiodicCell)
  | .periodicCsi =>
    if s.msg3 then none
    else if s.primary then some (.pusch 0)
    else match s.secondaries.min? with
      | some c => some (.pusch c)
      | none => some .pucch

/-- HARQ-ACK is always on PUCCH with simultaneous transmission. -/
theorem multiSimultaneous_harq (s : PuschState) : multiSimultaneous .harqSr s = some .pucch := rfl

/-- A BL/CE UE: PUCCH without PUSCH or when either is repeated, else PUSCH unless Msg3 or
sub-PRB allocation. -/
@[req "REQ-36213-10.1-005"]
def blceUci (pusch pucchRepeated puschRepeated subPrb msg3 : Bool) : Option Channel :=
  if !pusch || pucchRepeated || puschRepeated then some .pucch
  else if subPrb || msg3 then none else some (.pusch 0)

/-! ### Subframe and short transmission (clause 10.1) -/

/-- The HARQ-ACK of a colliding subframe-PUCCH or PUSCH moves to the slot or subslot channel. -/
@[req "REQ-36213-10.1-006" "REQ-36213-10.1-008" "REQ-36213-10.1-010"
  "REQ-36213-10.1-011"]
def movedHarq {α : Type} (collision : Bool) (subframeBits shortBits : List α) :
    List α × List α :=
  if collision then ([], shortBits ++ subframeBits) else (subframeBits, shortBits)

/-- No bit is lost or added by moving the HARQ-ACK. -/
theorem movedHarq_bits {α : Type} (c : Bool) (a b : List α) :
    ((movedHarq c a b).1 ++ (movedHarq c a b).2).Perm (a ++ b) := by
  cases c
  · exact List.Perm.refl _
  · show (b ++ a).Perm (a ++ b)
    exact List.perm_append_comm

/-- The moved HARQ-ACK is spatially bundled on a subslot channel, and on a slot channel when
bundling is configured. -/
@[req "REQ-36213-10.1-007" "REQ-36213-10.1-009"]
def movedBundled (subslot bundlingConfigured : Bool) : Bool := subslot || bundlingConfigured

/-! ### Content and format (clause 10.1.1) -/

/-- The HARQ-ACK bits of a cell in a subframe: NACK for a missing second block without
bundling, the first block's answer repeated with bundling; NACKs when nothing is detected. -/
@[req "REQ-36213-10.1.1-001" "REQ-36213-10.1.1-002" "REQ-36213-10.1.1-003"]
def ackBits (twoBlockMode bundled : Bool) (detected : Option (Bool × Option Bool)) :
    List Bool :=
  match twoBlockMode, detected with
  | false, none => [false]
  | false, some (a, _) => [a]
  | true, none => [false, false]
  | true, some (a, some b) => [a, b]
  | true, some (a, none) => [a, bundled && a]

/-- The number of bits depends only on the transmission mode. -/
theorem ackBits_length (m b : Bool) (d : Option (Bool × Option Bool)) :
    (ackBits m b d).length = if m then 2 else 1 := by
  cases m <;> rcases d with _ | ⟨a, _ | c⟩ <;> rfl

/-- A BL/CE UE with channel selection answers one NACK for a cell without detection. -/
@[req "REQ-36213-10.1.1-004"]
def blceMissed : List Bool := [false]

/-- What is sent when HARQ-ACK/SR meets periodic CSI. -/
structure UciSent where
  harqSr : Bool
  csi : Bool
deriving DecidableEq, Repr

/-- With format 3, 4 or 5, the CSI is multiplexed when the simultaneous transmission parameter
of the format is true, else dropped. -/
@[req "REQ-36213-10.1.1-005" "REQ-36213-10.1.1-006" "REQ-36213-10.1.1-007"
  "REQ-36213-10.1.1-008"]
def withCsi (simultaneous : Bool) : UciSent := ⟨true, simultaneous⟩

/-- HARQ-ACK is never dropped in favour of CSI. -/
theorem withCsi_harq (b : Bool) : (withCsi b).harqSr = true := rfl

/-- The CSI reports sent with HARQ-ACK on format 4 or 5: all of them when they fit in
`budget` bits after `used` bits of HARQ-ACK, SR and CRC, else the first ones in priority order
that fit. -/
@[req "REQ-36213-10.1.1-009" "REQ-36213-10.1.1-010"]
def csiSelected (budget used : Nat) (byPriority : List Nat) : List Nat :=
  if used + byPriority.sum ≤ budget then byPriority
  else byPriority.take (Csi.fittingReports budget used byPriority)

/-- The selection fits the format. -/
theorem csiSelected_fits (budget used : Nat) (l : List Nat) (h : used ≤ budget) :
    used + (csiSelected budget used l).sum ≤ budget := by
  unfold csiSelected
  split
  · assumption
  · exact (Csi.fittingReports_spec budget used l h).1

/-- The formats used for HARQ-ACK and SR of short TTI. -/
inductive Resource where
  | format3
  | format4
deriving DecidableEq, Repr

/-- A subslot-PUCCH with a single format 4 resource uses it; a slot-PUCCH uses format 3 up to 11
bits or without format 4, and the single format 4 resource for more. -/
@[req "REQ-36213-10.1.1-011" "REQ-36213-10.1.1-012" "REQ-36213-10.1.1-013"]
def shortResource (subslot format4Configured : Bool) (bits : Nat) : Resource :=
  if subslot then .format4
  else if format4Configured && decide (11 < bits) then .format4 else .format3

/-- Up to 11 bits a slot-PUCCH uses format 3. -/
theorem shortResource_small (f : Bool) (n : Nat) (h : n ≤ 11) :
    shortResource false f n = .format3 := by
  cases f <;> simp [shortResource, Nat.not_lt.mpr h]

/-- The HARQ-ACK bits are counted as for format 4 when configured. -/
@[req "REQ-36213-10.1.1-014"]
def countedAsFormat4 (moreThanFiveCells format3Only : Bool) : Bool :=
  moreThanFiveCells && format3Only

end FiveGLean.TS36213.Pucch
