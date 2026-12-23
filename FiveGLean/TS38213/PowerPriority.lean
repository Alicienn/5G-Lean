/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38213.PowerControl

/-!
# TS 38.213 clauses 7.5 and 7.6: power reductions and dual connectivity

* the priority order of simultaneous uplink transmissions and an allocation that follows it:
  the total never exceeds `P_CMAX`, and lower priority transmissions never change the power
  of higher priority ones;
* EN-DC, NE-DC and NR-DC power sharing.

The allocation hands out power greedily in priority order. The specification only requires
the priority order and the limit, so a UE may also drop a transmission instead of reducing
it. Linear powers are non-negative integers; times are symbol indices.
-/

namespace FiveGLean.TS38213.Prio

/-! ### Priority order (clause 7.5) -/

/-- Content of a PUSCH or PUCCH, from highest to lowest priority. -/
inductive Content
  /-- HARQ-ACK, SR, LRR or UEIRI information -/
  | ack
  /-- CSI -/
  | csi
  /-- PUSCH with neither, and the MsgA PUSCH of the PCell -/
  | data
  deriving Repr, DecidableEq

/-- An uplink transmission competing for power. -/
inductive Kind
  | prachCandidate
  | prachPCell
  | pucchPusch (priorityIndex : Nat) (content : Content)
  | srsAperiodic
  | srsOther
  | prachSCell
  deriving Repr, DecidableEq

/-- Rank of the content of a PUCCH or PUSCH (smaller is more important): HARQ-ACK, SR, LRR or
UEIRI, then CSI, then the rest. -/
@[req "REQ-38213-7.5-010" "REQ-38213-7.5-011" "REQ-38213-7.5-012"]
def contentRank : Content → Nat
  | .ack => 0
  | .csi => 1
  | .data => 2

/-- The class of a transmission (smaller is more important). PRACH on a candidate cell and on
the PCell come first, then PUCCH and PUSCH, then SRS and PRACH on other serving cells. -/
@[req "REQ-38213-7.5-006" "REQ-38213-7.5-007" "REQ-38213-7.5-014" "REQ-38213-7.5-015"]
def classRank (prioScellPrach : Bool) : Kind → Nat
  | .prachCandidate => 0
  | .prachPCell => 1
  | .pucchPusch _ _ => 2
  | .srsAperiodic => 3
  | .prachSCell => if prioScellPrach then 3 else 4
  | .srsOther => 4

/-- Among the last classes aperiodic SRS comes before semi-persistent and periodic SRS, and
PRACH on another serving cell is below PUCCH and PUSCH. -/
@[req "REQ-38213-7.5-017"]
theorem srs_prach_order (p : Bool) (a : Nat) (b : Content) :
    classRank p .srsAperiodic < classRank p .srsOther ∧
      classRank p (.pucchPusch a b) < classRank p .prachSCell := by
  cases p <;> simp [classRank]

/-- Aperiodic SRS comes before semi-persistent and periodic SRS; with
`prioSCellPRACH-OverSP-PeriodicSRS` a PRACH on a non-PCell serving cell does too. Without the
parameter the clause lists that PRACH with SRS and gives it no order of its own (AMB-3860). -/
def srsBeforeOther (prio : Bool) : Bool :=
  classRank prio .srsAperiodic < classRank prio .srsOther

theorem srsBeforeOther_true (p : Bool) : srsBeforeOther p = true := by
  cases p <;> rfl

/-- The parameter raises the PRACH of a non-PCell cell above semi-persistent and periodic SRS
and changes nothing else. -/
theorem classRank_prio :
    classRank true .prachSCell < classRank true .srsOther ∧
      classRank false .prachSCell = classRank false .srsOther := by
  decide

/-- Cell and carrier tie-breaks. -/
structure Place where
  primaryCell : Bool := true
  /-- `0`: carrier with PUCCH, `1`: non-supplementary carrier, `2`: other -/
  carrier : Nat := 0
  deriving Repr

/-- The full priority key, compared lexicographically: class, larger priority index, content,
primary cell, carrier. -/
@[req "REQ-38213-7.5-008" "REQ-38213-7.5-018"]
def key (prio : Bool) (k : Kind) (p : Place) : List Nat :=
  let (idx, cnt) := match k with
    | .pucchPusch i c => (100 - i, contentRank c)
    | _ => (0, 0)
  [classRank prio k, idx, cnt, if p.primaryCell then 0 else 1, p.carrier]

/-- Lexicographic comparison of keys: `true` when `a` is at least as important as `b`. -/
def keyLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x < y) || (x == y && keyLe xs ys)

/-- With two UL carriers: the carrier with PUCCH, else the non-supplementary carrier. -/
@[req "REQ-38213-7.5-019" "REQ-38213-7.5-020"]
def carrierRank (hasPucch pucchOnSomeCarrier nonSupplementary : Bool) : Nat :=
  if hasPucch then 0 else if !pucchOnSomeCarrier && nonSupplementary then 1 else 2

/-- Priority index of a PUSCH multiplexing HARQ-ACK with `uci-MuxWithDiffPrio`: the larger of
its own and that of the HARQ-ACK. -/
@[req "REQ-38213-7.5-003"]
def puschPriority (own : Nat) (ackPriorities : List Nat) : Nat := ackPriorities.foldl max own

/-! ### Allocation -/

/-- Gives each transmission, in priority order, what it asks for as long as power remains. -/
@[req "REQ-38213-7.5-001"]
def allocate (pmax : Nat) : List Nat → List Nat
  | [] => []
  | r :: rs => min r pmax :: allocate (pmax - min r pmax) rs

/-- The total allocated power never exceeds the maximum. -/
theorem allocate_sum_le (rs : List Nat) : ∀ pmax, (allocate pmax rs).sum ≤ pmax := by
  induction rs with
  | nil => intro p; simp [allocate]
  | cons r rs ih =>
    intro p
    have h := ih (p - min r p)
    simp only [allocate, List.sum_cons]
    omega

/-- Lower priority transmissions never change the power of higher priority ones. -/
theorem allocate_append (high low : List Nat) :
    ∀ pmax, allocate pmax (high ++ low)
      = allocate pmax high ++ allocate (pmax - (allocate pmax high).sum) low := by
  induction high with
  | nil => intro p; simp [allocate]
  | cons r rs ih =>
    intro p
    simp only [List.cons_append, allocate, List.sum_cons]
    rw [ih, Nat.sub_sub]

/-- Without a shortage every transmission gets what it asks for. -/
theorem allocate_enough (rs : List Nat) : ∀ pmax, rs.sum ≤ pmax → allocate pmax rs = rs := by
  induction rs with
  | nil => intro p _; rfl
  | cons r rs ih =>
    intro p h
    simp only [List.sum_cons] at h
    have h1 : min r p = r := by omega
    simp only [allocate, h1]
    rw [ih _ (by omega)]

/-- The total transmit power of a symbol is the sum of the linear powers of the transmissions
that started in or before it. -/
@[req "REQ-38213-7.5-004" "REQ-38213-7.5-005"]
def symbolPower (txs : List (Nat × Nat × Nat)) (symbol : Nat) : Nat :=
  ((txs.filter fun t => decide (t.1 ≤ symbol) && decide (symbol < t.2.1)).map (·.2.2)).sum

/-! ### EN-DC and NE-DC (clauses 7.6.1 and 7.6.1A) -/

/-- Semi-static sharing is exceeded when the two linear maxima add up to more than the total. -/
@[req "REQ-38213-7.6.1-006"]
def needsSharing (pLte pNr total : Nat) : Bool := decide (total < pLte + pNr)

/-- Reference TDD configuration without dynamic power sharing: no SCG transmission in slots
whose E-UTRA subframe is uplink. -/
@[req "REQ-38213-7.6.1-008" "REQ-38213-7.6.1-009"]
def scgMayTransmit (dynamicSharing tdm2 restrictionCap mcgUplinkSubframe mcgOverlap : Bool) :
    Bool :=
  if !dynamicSharing then !mcgUplinkSubframe
  else if !restrictionCap && tdm2 then !mcgOverlap
  else true

/-- Dynamic power sharing: the SCG power is reduced so that the sum with the MCG power does not
exceed the total. -/
@[req "REQ-38213-7.6.1-013"]
def reducedScg (mcg scg total : Nat) : Nat := if total < mcg + scg then total - mcg else scg

theorem reducedScg_sum_le (m s t : Nat) (h : m ≤ t) : m + reducedScg m s t ≤ t := by
  unfold reducedScg; split <;> omega

/-- The UE need not transmit on the SCG when the reduction in dB would exceed `X_SCALE`; it
must transmit otherwise. -/
@[req "REQ-38213-7.6.1-014" "REQ-38213-7.6.1-015"]
def mayDropScg (mcg scg total : Nat) (xScaleMdb : Int) : Bool :=
  decide (xScaleMdb < tenLog10 scg - tenLog10 (reducedScg mcg scg total))

/-- Without the dynamic power sharing capability a reference TDD configuration is expected. -/
@[req "REQ-38213-7.6.1-016"]
def endcConfigValid (dynamicSharing referenceTdd : Bool) : Bool := dynamicSharing || referenceTdd

/-- NE-DC: the E-UTRA SCG is limited by `P_LTE` in subframes that overlap an uplink or flexible
NR symbol, or without a common TDD configuration. -/
@[req "REQ-38213-7.6.1A-004" "REQ-38213-7.6.1A-006" "REQ-38213-7.6.1A-008"]
def nedcScgLimited (commonTdd overlapsUlOrFlexible : Bool) : Bool :=
  !commonTdd || overlapsUlOrFlexible

/-- NE-DC with dynamic sharing: the NR MCG power is reduced to fit. -/
@[req "REQ-38213-7.6.1A-015"]
def reducedMcg (mcg scg total : Nat) : Nat := reducedScg scg mcg total

theorem reducedMcg_sum_le (m s t : Nat) (h : s ≤ t) : reducedMcg m s t + s ≤ t := by
  unfold reducedMcg reducedScg; split <;> omega

/-! ### NR-DC (clause 7.6.2) -/

inductive PcMode | semiStatic1 | semiStatic2 | dynamic
  deriving Repr, DecidableEq

/-- Semi-static modes expect configurations whose linear maxima fit in the total. -/
@[req "REQ-38213-7.6.2-005"]
def nrdcConfigValid (mode : PcMode) (pMcg pScg total : Nat) : Bool :=
  mode == .dynamic || decide (pMcg + pScg ≤ total)

/-- `semi-static-mode2`: a cell group is limited by its own maximum only if it has a common TDD
configuration and overlaps an uplink, flexible or SBFD symbol of the other group, or without a
common configuration. -/
@[req "REQ-38213-7.6.2-008" "REQ-38213-7.6.2-009" "REQ-38213-7.6.2-010"]
def mode2Limited (commonTdd otherUsesSymbol : Bool) : Bool := !commonTdd || otherUsesSymbol

/-- `semi-static-mode1`: each cell group is always limited by its own maximum. -/
@[req "REQ-38213-7.6.2-006"]
def cellGroupLimit (mode : PcMode) (own total : Nat) (limited : Bool) : Nat :=
  match mode with
  | .semiStatic1 => own
  | .semiStatic2 => if limited then own else total
  | .dynamic => total

/-- Dynamic sharing: the SCG maximum at the first symbol of an SCG occasion, from the MCG
power actually determined there (`none` if the UE determines no MCG transmission). -/
@[req "REQ-38213-7.6.2-019" "REQ-38213-7.6.2-020"]
def dynamicScgMax (pScg total : Nat) (mcgActual : Option Nat) : Nat :=
  match mcgActual with
  | some m => min pScg (total - m)
  | none => total

/-- With MCG transmissions the two cell groups never exceed the total. -/
theorem dynamicScg_sum_le (p t m : Nat) (h : m ≤ t) : m + dynamicScgMax p t (some m) ≤ t := by
  simp only [dynamicScgMax]; omega

/-- `T_offset = max(T_proc,MCG^max, T_proc,SCG^max)`; with the `long` capability value the
processing times also include CSI computation. -/
@[req "REQ-38213-7.6.2-022" "REQ-38213-7.6.2-023" "REQ-38213-7.6.2-024"]
def tOffset (long : Bool) (base csi : List Nat × List Nat) : Nat :=
  let m := if long then (base.1 ++ csi.1) else base.1
  let s := if long then (base.2 ++ csi.2) else base.2
  max (m.foldl max 0) (s.foldl max 0)

/-- Whether the MCG transmission scheduled by a PDCCH counts for the SCG occasion: its last
symbol is at least `T_offset` earlier than the first symbol of the occasion, or it is
configured by higher layers. -/
@[req "REQ-38213-7.6.2-016" "REQ-38213-7.6.2-017"]
def countsForScg (pdcchLast : Option Nat) (scgFirst offset : Nat) (overlaps : Bool) : Bool :=
  overlaps && (match pdcchLast with | some l => decide (l + offset ≤ scgFirst) | none => true)

/-- A UE does not expect an overlapping MCG transmission scheduled later than `T_offset`
before the SCG occasion, nor to have to apply a later TPC command. -/
@[req "REQ-38213-7.6.2-027"]
def lateForScg (pdcchLast scgFirst offset : Nat) : Bool := decide (scgFirst < pdcchLast + offset)

/-- A positive TPC command in DCI format 2_2 or 2_3 received too late is not expected when the
MCG transmission overlaps. -/
@[req "REQ-38213-7.6.2-029"]
def tpcUnexpected (delta : Int) (pdcchLast scgFirst offset : Nat) (overlaps : Bool) : Bool :=
  overlaps && decide (0 < delta) && lateForScg pdcchLast scgFirst offset

theorem countsForScg_not_late (l s o : Nat) (h : countsForScg (some l) s o true = true) :
    lateForScg l s o = false := by
  simp [countsForScg] at h
  simp [lateForScg]; omega

end FiveGLean.TS38213.Prio
