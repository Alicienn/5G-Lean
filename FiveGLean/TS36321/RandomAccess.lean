import FiveGLean.TS36321.Values

/-!
# TS 36.321 clauses 5.1.1 to 5.1.4: Random Access

Initialization, enhanced coverage level, resource and preamble selection,
preamble power and the Random Access Response window. The procedure itself
(response handling, contention resolution, counters) is in `RaProcedure.lean`.

Powers are integers in hundredths of a dB (cdB), so that the repetition term
`10 log10(numRepetitionPerPreambleAttempt)` of 5.1.3, which is not an integer
number of dB, stays exact to the hundredth.
-/

namespace FiveGLean.TS36321

/-! ## Initiation (5.1.1) -/

inductive RaSource where
  | pdcchOrder
  | macSublayer
  | rrc
  deriving DecidableEq, Repr

/-- Random Access on an SCell is initiated only by a PDCCH order; on the SpCell
any of the three sources may initiate it. -/
@[req "REQ-36321-5.1.1-001" "REQ-36321-5.1.1-002"]
def mayInitiateRa (onSCell : Bool) (src : RaSource) : Bool :=
  !onSCell || src == .pdcchOrder

theorem mayInitiateRa_sCell (src : RaSource) : mayInitiateRa true src = true ↔ src = .pdcchOrder := by
  cases src <;> decide

/-- RSRP thresholds of `rsrp-ThresholdsPrachInfoList`, one per enhanced
coverage level above 0, and the UE capability. -/
structure CeThresholds where
  level1 : Option Int
  level2 : Option Int
  level3 : Option Int
  capable2 : Bool
  capable3 : Bool
  deriving Repr

/-- The measured RSRP is below a configured threshold. -/
def belowThr (rsrp : Int) : Option Int → Bool
  | some t => decide (rsrp < t)
  | none => false

/-- Enhanced coverage level: the indicated one, otherwise the one given by the
RSRP thresholds. -/
@[req "REQ-36321-5.1.1-008" "REQ-36321-5.1.1-009" "REQ-36321-5.1.1-010" "REQ-36321-5.1.1-011"]
def ceLevel (indicated : Option (Fin 4)) (c : CeThresholds) (rsrp : Int) : Fin 4 :=
  match indicated with
  | some l => l
  | none =>
    if belowThr rsrp c.level3 && c.capable3 then 3
    else if belowThr rsrp c.level2 && c.capable2 then 2
    else if belowThr rsrp c.level1 then 1
    else 0

/-- Without any threshold met the UE is in enhanced coverage level 0. -/
@[req "REQ-36321-5.1.1-012"]
theorem ceLevel_zero (c : CeThresholds) (rsrp : Int) (h1 : belowThr rsrp c.level1 = false)
    (h2 : belowThr rsrp c.level2 = false) (h3 : belowThr rsrp c.level3 = false) :
    ceLevel none c rsrp = 0 := by
  simp [ceLevel, h1, h2, h3]

theorem belowThr_mono {r r' : Int} (h : r' ≤ r) (t : Option Int) (hb : belowThr r t = true) :
    belowThr r' t = true := by
  cases t with
  | none => exact hb
  | some t =>
    simp only [belowThr, decide_eq_true_eq] at hb ⊢
    omega

/-- A weaker signal never gives a lower enhanced coverage level. -/
theorem ceLevel_antitone (c : CeThresholds) {r r' : Int} (h : r' ≤ r) :
    ceLevel none c r ≤ ceLevel none c r' := by
  have m1 := belowThr_mono h c.level1
  have m2 := belowThr_mono h c.level2
  have m3 := belowThr_mono h c.level3
  simp only [ceLevel]
  cases h3 : belowThr r c.level3 <;> cases h2 : belowThr r c.level2 <;>
    cases h1 : belowThr r c.level1 <;> cases c.capable3 <;> cases c.capable2 <;>
    cases h3' : belowThr r' c.level3 <;> cases h2' : belowThr r' c.level2 <;>
    cases h1' : belowThr r' c.level1 <;> simp_all

/-! ## Preamble groups (5.1.1, 5.1.2) -/

/-- Random Access Preambles of the SpCell. -/
structure PreambleGroups where
  numberOfRa : Nat
  sizeGroupA : Nat
  deriving Repr

def PreambleGroups.groupA (g : PreambleGroups) : List Nat := List.range g.sizeGroupA

def PreambleGroups.groupB (g : PreambleGroups) : List Nat :=
  List.range' g.sizeGroupA (g.numberOfRa - g.sizeGroupA)

/-- Group B exists unless `sizeOfRA-PreamblesGroupA` equals
`numberOfRA-Preambles`. -/
def PreambleGroups.hasGroupB (g : PreambleGroups) : Bool := g.sizeGroupA != g.numberOfRa

theorem PreambleGroups.groups_partition (g : PreambleGroups) (h : g.sizeGroupA ≤ g.numberOfRa) :
    g.groupA ++ g.groupB = List.range g.numberOfRa := by
  unfold PreambleGroups.groupA PreambleGroups.groupB
  rw [List.range_eq_range', List.range_eq_range']
  have := List.range'_append_1 (s := 0) (m := g.sizeGroupA) (n := g.numberOfRa - g.sizeGroupA)
  rw [Nat.zero_add] at this
  rw [this]
  congr 1
  omega

theorem PreambleGroups.groupB_nil_iff (g : PreambleGroups) (h : g.sizeGroupA ≤ g.numberOfRa) :
    g.groupB = [] ↔ g.hasGroupB = false := by
  simp [PreambleGroups.groupB, PreambleGroups.hasGroupB]
  omega

inductive PreambleGroup where
  | a
  | b
  deriving DecidableEq, Repr

/-- Inputs of the choice between groups A and B (SpCell, not yet in enhanced
coverage selection). Powers and pathloss share one unit. -/
structure GroupFacts where
  groupBExists : Bool
  /-- Potential message size: UL data plus MAC header and control elements. -/
  msgSize : Nat
  messageSizeGroupA : Nat
  pathloss : Int
  pcmax : Int
  initialTarget : Int
  deltaMsg3 : Int
  offsetGroupB : Int
  ccch : Bool
  ccchSizeWithHeader : Nat

/-- Events that select group B. -/
@[req "REQ-36321-5.1.2-019" "REQ-36321-5.1.2-020"]
def GroupFacts.wantsB (f : GroupFacts) : Bool :=
  (decide (f.msgSize > f.messageSizeGroupA) &&
      decide (f.pathloss < f.pcmax - f.initialTarget - f.deltaMsg3 - f.offsetGroupB)) ||
    (f.ccch && decide (f.ccchSizeWithHeader > f.messageSizeGroupA))

/-- Group of the preamble: chosen for the first transmission of Msg3, kept for
its retransmissions. -/
@[req "REQ-36321-5.1.2-018" "REQ-36321-5.1.2-021" "REQ-36321-5.1.2-022" "REQ-36321-5.1.2-024"]
def selectPreambleGroup (f : GroupFacts) (msg3First : Option PreambleGroup) : PreambleGroup :=
  match msg3First with
  | some g => g
  | none => if f.groupBExists && f.wantsB then .b else .a

@[req "REQ-36321-5.1.2-023"]
theorem selectPreambleGroup_retx (f : GroupFacts) (g : PreambleGroup) :
    selectPreambleGroup f (some g) = g := rfl

theorem selectPreambleGroup_noB (f : GroupFacts) (h : f.groupBExists = false) :
    selectPreambleGroup f none = .a := by
  simp [selectPreambleGroup, h]

/-- Preambles of the enhanced coverage level: `firstPreamble` to
`lastPreamble`. For EDT they run up to `edt-LastPreamble`, from
`firstPreamble` when the EDT PRACH resources are separate and from
`lastPreamble + 1` when shared. -/
@[req "REQ-36321-5.1.2-012" "REQ-36321-5.1.2-013"]
def cePreambles (first last : Nat) (edt : Option (Nat × Bool)) : List Nat :=
  match edt with
  | none => List.range' first (last + 1 - first)
  | some (edtLast, separate) =>
    if separate then List.range' first (edtLast + 1 - first)
    else List.range' (last + 1) (edtLast - last)

/-- Shared PRACH resources give disjoint EDT and non-EDT preambles. -/
theorem cePreambles_edt_disjoint (first last edtLast p : Nat)
    (h : p ∈ cePreambles first last (some (edtLast, false))) : p ∉ cePreambles first last none := by
  simp [cePreambles] at h ⊢
  omega

/-- NB-IoT: only the single-tone group is chosen by a UE supporting multi-tone
Msg3 when there is no multi-tone group. -/
@[req "REQ-36321-5.1.2-008" "REQ-36321-5.1.2-009" "REQ-36321-5.1.2-016"]
def nbMultiTone (ueMultiTone multiGroupExists wantsMulti : Bool) : Bool :=
  ueMultiTone && multiGroupExists && wantsMulti

theorem nbMultiTone_noGroup (ue w : Bool) : nbMultiTone ue false w = false := by
  simp [nbMultiTone]

/-- Preamble drawn from a group by a uniform random index. -/
@[req "REQ-36321-5.1.2-010" "REQ-36321-5.1.2-025"]
def pickPreamble (group : List Nat) (u : Fin group.length) : Nat := group[u]

theorem pickPreamble_mem (group : List Nat) (u : Fin group.length) :
    pickPreamble group u ∈ group :=
  List.getElem_mem u.isLt

/-- Each allowed preamble corresponds to exactly one random value, so a uniform
draw chooses each with equal probability. -/
@[req "REQ-36321-5.1.2-026"]
theorem pickPreamble_uniform (group : List Nat) (h : group.Nodup) (p : Nat) (hp : p ∈ group) :
    ∃ u, pickPreamble group u = p ∧ ∀ v, pickPreamble group v = p → v = u := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
  refine ⟨⟨i, hi⟩, he, ?_⟩
  intro v hv
  have hv' : group[v.val]'v.isLt = group[i]'hi := by
    rw [he]
    exact hv
  have hne := List.pairwise_iff_getElem.1 h
  refine Fin.ext (show v.val = i from ?_)
  rcases Nat.lt_trichotomy v.val i with hlt | heq | hgt
  · exact absurd hv' (hne v.val i v.isLt hi hlt)
  · exact heq
  · exact absurd hv'.symm (hne i v.val hi v.isLt hgt)

/-- NB-IoT PRACH resource parameters. -/
structure NbPrachResource where
  subcarrierOffset : Nat
  numSubcarriers : Nat
  numCbraStart : Nat
  deriving Repr

/-- Subcarrier for an explicitly signalled `ra-PreambleIndex` in NB-IoT: in the
contention free part when `ra-CFRA-Config` is configured. -/
@[req "REQ-36321-5.1.1-003" "REQ-36321-5.1.2-005" "REQ-36321-5.1.2-006" "REQ-36321-5.1.2-007"]
def nbSignalledSubcarrier (r : NbPrachResource) (cfra : Bool) (index : Nat) : Nat :=
  if cfra then r.subcarrierOffset + r.numCbraStart + index % (r.numSubcarriers - r.numCbraStart)
  else r.subcarrierOffset + index % r.numSubcarriers

/-- The signalled subcarrier lies in the resource, and in its contention free
part when `ra-CFRA-Config` is configured. -/
theorem nbSignalledSubcarrier_range (r : NbPrachResource) (cfra : Bool) (i : Nat)
    (h : r.numCbraStart < r.numSubcarriers) :
    r.subcarrierOffset ≤ nbSignalledSubcarrier r cfra i ∧
      nbSignalledSubcarrier r cfra i < r.subcarrierOffset + r.numSubcarriers ∧
      (cfra = true → r.subcarrierOffset + r.numCbraStart ≤ nbSignalledSubcarrier r cfra i) := by
  unfold nbSignalledSubcarrier
  have h1 := Nat.mod_lt i (Nat.sub_pos_of_lt h)
  have h2 := Nat.mod_lt i (show 0 < r.numSubcarriers by omega)
  cases cfra
  · simp only [Bool.false_eq_true, ite_false]
    exact ⟨by omega, by omega, fun h => by simp at h⟩
  · simp only [ite_true]
    exact ⟨by omega, by omega, fun _ => by omega⟩

/-- Preamble and PRACH mask index of the attempt: the signalled ones when
`ra-PreambleIndex` is signalled and not 0, otherwise the one selected by MAC
with PRACH mask index 0. -/
@[req "REQ-36321-5.1.2-004" "REQ-36321-5.1.2-011" "REQ-36321-5.1.2-027"]
def preambleAndMask (signalled : Option (Nat × Fin 16)) (selected : Nat) : Nat × Fin 16 :=
  match signalled with
  | some (i, m) => if i = 0 then (selected, 0) else (i, m)
  | none => (selected, 0)

/-- Subframes among which a TDD PRACH is chosen with PRACH mask index 0: only
the determined one for a signalled preamble, otherwise also the next two. -/
@[req "REQ-36321-5.1.2-028" "REQ-36321-5.1.2-029" "REQ-36321-5.1.2-030" "REQ-36321-5.1.2-031"]
def tddPrachSubframes (mask : Fin 16) (signalled : Bool) (next : Nat) : List Nat :=
  if mask = 0 ∧ !signalled then [next, next + 1, next + 2] else [next]

theorem tddPrachSubframes_head (m : Fin 16) (s : Bool) (n : Nat) :
    (tddPrachSubframes m s n).head? = some n := by
  unfold tddPrachSubframes
  split <;> rfl

/-- EDT is cancelled when the message exceeds `edt-TBS` or no EDT PRACH resource
is available for the selected enhanced coverage level. -/
@[req "REQ-36321-5.1.2-002" "REQ-36321-5.1.2-003"]
def edtCancelled (msgSize edtTbs : Nat) (resourceAvailable : Bool) : Bool :=
  decide (msgSize > edtTbs) || !resourceAvailable

/-! ## Preamble transmission (5.1.3) -/

/-- `10 log10(rep)` in cdB for a repetition number that is a power of two. -/
def repetitionOffset (rep : Nat) : Int := 301 * (rep.log2 : Int)

theorem repetitionOffset_one : repetitionOffset 1 = 0 := by decide +kernel

/-- Power parameters in cdB. -/
structure PowerParams where
  initial : Int
  deltaPreamble : Int
  step : Int
  /-- `preambleInitialReceivedTargetPowerCE1` and `powerRampingStepCE1`. -/
  ce1 : Option (Int × Int) := none
  deriving Repr

/-- `PREAMBLE_RECEIVED_TARGET_POWER` of a UE that is not in NB-IoT or enhanced
coverage. -/
@[req "REQ-36321-5.1.3-001" "REQ-36321-5.1.3-002"]
def preambleTargetPower (p : PowerParams) (counter : Nat) : Int :=
  p.initial + p.deltaPreamble + ((counter : Int) - 1) * p.step

/-- BL UEs and UEs in enhanced coverage subtract the repetition term. -/
def cePreambleTargetPower (p : PowerParams) (counter rep : Nat) : Int :=
  preambleTargetPower p counter - repetitionOffset rep

theorem preambleTargetPower_first (p : PowerParams) :
    preambleTargetPower p 1 = p.initial + p.deltaPreamble := by
  simp [preambleTargetPower]

/-- Each further attempt adds one ramping step. -/
theorem preambleTargetPower_succ (p : PowerParams) (c : Nat) :
    preambleTargetPower p (c + 1) = preambleTargetPower p c + p.step := by
  unfold preambleTargetPower
  have e : ((c + 1 : Nat) : Int) - 1 = ((c : Int) - 1) + 1 := by omega
  rw [e, Int.add_mul, Int.one_mul]
  omega

/-- NB-IoT preamble and Msg3 target powers. `none` for the preamble power means
the maximum UE output power. `enhanced` is TDD, or FDD with enhanced random
access power control configured. -/
structure NbPower where
  preamble : Option Int
  msg3 : Option Int
  deriving DecidableEq, Repr

def nbPower (p : PowerParams) (level startLevel : Fin 4) (enhanced : Bool)
    (counter ceCounter rep : Nat) : NbPower :=
  if level = 0 then
    { preamble := some (cePreambleTargetPower p counter rep)
      msg3 := if enhanced then some (p.initial + ((ceCounter : Int) - 1) * p.step) else none }
  else if enhanced && decide (startLevel.val ≤ 1) then
    let (init, step) :=
      if level = 1 then p.ce1.getD (p.initial, p.step) else (p.initial, p.step)
    { preamble := some (init + p.deltaPreamble + ((ceCounter : Int) - 1) * step -
        repetitionOffset rep)
      msg3 := some (init + ((ceCounter : Int) - 1) * step) }
  else { preamble := none, msg3 := none }

/-- Outside level 0, a UE that started above level 1 transmits at maximum
power. -/
theorem nbPower_max (p : PowerParams) (l s : Fin 4) (e : Bool) (c cc r : Nat) (hl : l ≠ 0)
    (hs : 1 < s.val) : (nbPower p l s e c cc r).preamble = none := by
  unfold nbPower
  have hd : decide (s.val ≤ 1) = false := decide_eq_false (by omega)
  simp [hl, hd]

/-! ## Random Access Response window and RA-RNTI (5.1.4) -/

/-- Table 5.1.4-1: subframes X between the end of the NB-IoT preamble and the RA
Response window. -/
def nbRarDelay (tdd : Bool) (format : Fin 3) (repetitions : Nat) : Nat :=
  if tdd then 4
  else if format.val < 2 then (if 64 ≤ repetitions then 41 else 4)
  else (if 16 ≤ repetitions then 41 else 4)

theorem nbRarDelay_values (tdd : Bool) (f : Fin 3) (r : Nat) :
    nbRarDelay tdd f r = 4 ∨ nbRarDelay tdd f r = 41 := by
  unfold nbRarDelay
  repeat' split
  all_goals simp

/-- First subframe of the RA Response window, from the subframe that contains
the end of the (last) preamble repetition. `delay` is 3, or X for NB-IoT;
`rtt` is the UE-eNB round trip time in a non-terrestrial network and 0
otherwise. -/
def rarWindowStart (preambleEnd delay rtt : Nat) : Nat := preambleEnd + delay + rtt

/-- The subframe lies in the RA Response window of length
`ra-ResponseWindowSize`. -/
def inRarWindow (start size sf : Nat) : Bool := decide (start ≤ sf) && decide (sf < start + size)

/-- The window never includes the preamble or the three subframes after it. -/
@[req "REQ-36321-5.1.4-001"]
theorem inRarWindow_after (e rtt size sf : Nat)
    (h : inRarWindow (rarWindowStart e 3 rtt) size sf = true) :
    e + 3 ≤ sf ∧ sf < e + 3 + rtt + size := by
  unfold inRarWindow rarWindowStart at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  have := of_decide_eq_true h1
  have := of_decide_eq_true h2
  omega

/-- RA-RNTI of a PRACH with first subframe `tId` and frequency index `fId`. -/
def raRnti (tId fId : Nat) : Nat := 1 + tId + 10 * fId

/-- RA-RNTI for BL UEs and UEs in enhanced coverage, with `Wmax` = 400. -/
def raRntiCe (tId fId sfnId : Nat) : Nat := 1 + tId + 10 * fId + 60 * (sfnId % (400 / 10))

/-- RA-RNTI of an NB-IoT FDD PRACH on UL carrier `carrierId` (0 for the anchor
carrier). -/
def raRntiNb (sfnId carrierId : Nat) : Nat := 1 + sfnId / 4 + 256 * carrierId

/-- RA-RNTI of an NB-IoT TDD PRACH. -/
def raRntiNbTdd (sfnId hsfn : Nat) : Nat := 1 + sfnId / 4 + 256 * (hsfn % 2)

theorem raRnti_inj {t f t' f' : Nat} (ht : t < 10) (ht' : t' < 10)
    (h : raRnti t f = raRnti t' f') : t = t' ∧ f = f' := by
  unfold raRnti at h
  omega

theorem raRntiCe_inj {t f s t' f' s' : Nat} (ht : t < 10) (ht' : t' < 10) (hf : f < 6)
    (hf' : f' < 6) (h : raRntiCe t f s = raRntiCe t' f' s') :
    t = t' ∧ f = f' ∧ s % 40 = s' % 40 := by
  unfold raRntiCe at h
  omega

theorem raRntiNb_inj {s c s' c' : Nat} (hs : s < 1024) (hs' : s' < 1024)
    (h : raRntiNb s c = raRntiNb s' c') : s / 4 = s' / 4 ∧ c = c' := by
  unfold raRntiNb at h
  omega

/-- The RA-RNTIs stay below the reserved RNTI values. -/
theorem raRnti_bounds {t f s : Nat} (ht : t < 10) (hf : f < 6) :
    1 ≤ raRnti t f ∧ raRnti t f ≤ 60 ∧ raRntiCe t f s ≤ 2400 := by
  unfold raRnti raRntiCe
  omega

/-! ## PRACH resource choice, remaining cases (5.1.2, 5.1.4) -/

/-- NB-IoT: a non-anchor carrier with its own RSRP threshold is not considered
when the measured RSRP is below it. -/
@[req "REQ-36321-5.1.2-014"]
def nbCarrierConsidered (threshold : Option Int) (rsrp : Int) : Bool :=
  match threshold with
  | some t => decide (t ≤ rsrp)
  | none => true

structure PrachResource where
  carrier : Nat
  forEdt : Bool
  /-- Relative selection probability. -/
  weight : Nat
  deriving Repr, DecidableEq

/-- The resources that can be drawn: those of the level with a positive
probability; for EDT, those associated with EDT. -/
@[req "REQ-36321-5.1.2-015" "REQ-36321-5.1.2-017"]
def prachCandidates (l : List PrachResource) (edt : Bool) : List PrachResource :=
  l.filter (fun r => decide (0 < r.weight) && (!edt || r.forEdt))

theorem prachCandidates_edt (l : List PrachResource) (r : PrachResource)
    (h : r ∈ prachCandidates l true) : r.forEdt = true := by
  simp [prachCandidates] at h
  exact h.2.2

/-- A PDCCH order with a carrier indication selects the carrier by modulo, and
the resource counts as explicitly signalled. -/
@[req "REQ-36321-5.1.4-027" "REQ-36321-5.1.4-028"]
def orderedCarrier (indication : Nat) (carriers : List Nat) : Option (Nat × Bool) :=
  (carriers[indication % carriers.length]?).map (fun c => (c, true))

theorem orderedCarrier_some (i : Nat) (l : List Nat) (h : l ≠ []) :
    ∃ c ∈ l, orderedCarrier i l = some (c, true) := by
  have hl : 0 < l.length := List.length_pos_iff.2 h
  have hi := Nat.mod_lt i hl
  exact ⟨l[i % l.length], List.getElem_mem hi, by simp [orderedCarrier, hi]⟩

end FiveGLean.TS36321
