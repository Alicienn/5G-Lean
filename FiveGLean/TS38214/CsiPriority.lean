/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import FiveGLean.TS38214.CsiTiming

/-!
# TS 38.214 clauses 5.2.1.6, 5.2.3, 5.2.4 and 5.2.5: CSI priority, collision and omission

* The priority value `Pri_iCSI(y, k, c, s) = 2·N_cells·M_s·y + N_cells·M_s·k + M_s·c + s` of a
  CSI report (clause 5.2.5), with proofs that it is injective on valid reports (a strict total
  order of reports) and lexicographic (`y` dominates `k`, which dominates `c`, which dominates `s`).
* Collision rules of two CSI reports, including the exceptions for `y ∈ {4, 5}` and for LTM
  reports, and the timeline rules of semi-persistent CSI on PUSCH.
* CSI processing units: how many of the requested reports (lowest priority last) the UE must
  update (clause 5.2.1.6).
* Omission of Part 2 CSI (Table 5.2.3-1) and of whole CSI reports on PUCCH.

The priority equation is missing from the converted text (AMB-3801); it is written as in the
published specification.
-/

namespace FiveGLean.TS38214

/-! ### Priority value -/

/-- The kind of a report for the `y` term of the priority value (clause 5.2.5): `y = 0` for
UE-initiated reports in `modeA`, `y = 1` for aperiodic reports on PUSCH, `y = 2` for
UE-initiated `modeB`, `y = 3` for semi-persistent on PUSCH, `y = 4` for semi-persistent on PUCCH and `y = 5`
for periodic on PUCCH. -/
inductive CsiReportKind where
  | ueInitiatedModeA
  | aperiodicOnPusch
  | ueInitiatedModeB
  | semiPersistentOnPusch
  | semiPersistentOnPucch
  | periodicOnPucch
  deriving DecidableEq, Repr

/-- The `y` value. -/
@[req "REQ-38214-5.2.5-003"]
def CsiReportKind.y : CsiReportKind → Nat
  | .ueInitiatedModeA => 0
  | .aperiodicOnPusch => 1
  | .ueInitiatedModeB => 2
  | .semiPersistentOnPusch => 3
  | .semiPersistentOnPucch => 4
  | .periodicOnPucch => 5

/-- The `k` value: 0 for reports carrying L1-RSRP, P-CRI, P-SSBRI, P-L1-RSRP, RS-PAI or L1-SINR,
1 for all other reports. -/
@[req "REQ-38214-5.2.5-004"]
def csiK (carriesBeamQuantity : Bool) : Nat := if carriesBeamQuantity then 0 else 1

/-- `Pri_iCSI(y, k, c, s) = 2·N_cells·M_s·y + N_cells·M_s·k + M_s·c + s` with `nCells` the value of
`maxNrofServingCells` and `ms` the value of `maxNrofCSI-ReportConfigurations` (or of
`maxNrofLTM-CSI-ReportConfigurations` for an LTM report). -/
@[req "REQ-38214-5.2.5-002"]
def csiPri (nCells ms y k c s : Nat) : Nat :=
  2 * nCells * ms * y + nCells * ms * k + ms * c + s

theorem csiPri_factor (nCells ms y k c s : Nat) :
    csiPri nCells ms y k c s = ms * (nCells * (2 * y + k) + c) + s := by
  unfold csiPri; ring

/-- Division with remainder is injective: `m·a + b = m·a' + b'` with `b, b' < m`. -/
theorem divmod_inj (m a b a' b' : Nat) (hb : b < m) (hb' : b' < m)
    (h : m * a + b = m * a' + b') : a = a' ∧ b = b' := by
  have key : ∀ x y : Nat, x < y → m * x + m ≤ m * y := by
    intro x y hxy
    have := Nat.mul_le_mul_left m (show x + 1 ≤ y from hxy)
    rw [Nat.mul_add] at this; omega
  have h1 : a = a' := by
    rcases Nat.lt_trichotomy a a' with hlt | heq | hgt
    · have := key a a' hlt; omega
    · exact heq
    · have := key a' a hgt; omega
  subst h1
  exact ⟨rfl, by omega⟩

/-- If the more significant digit is smaller, the whole value is smaller. -/
theorem lex_lt (m a b a' b' : Nat) (hb : b < m) (ha : a < a') : m * a + b < m * a' + b' := by
  have := Nat.mul_le_mul_left m (show a + 1 ≤ a' from ha)
  rw [Nat.mul_add] at this; omega

/-- The priority value is injective on valid reports: `k ≤ 1`, `c < N_cells`, `s < M_s`. -/
theorem csiPri_injective (nCells ms y k c s y' k' c' s' : Nat) (hk : k < 2) (hk' : k' < 2)
    (hc : c < nCells) (hc' : c' < nCells) (hs : s < ms) (hs' : s' < ms)
    (h : csiPri nCells ms y k c s = csiPri nCells ms y' k' c' s') :
    y = y' ∧ k = k' ∧ c = c' ∧ s = s' := by
  rw [csiPri_factor, csiPri_factor] at h
  obtain ⟨h1, h2⟩ := divmod_inj ms _ _ _ _ hs hs' h
  obtain ⟨h3, h4⟩ := divmod_inj nCells _ _ _ _ hc hc' h1
  refine ⟨by omega, by omega, h4, h2⟩

/-- Two different valid reports have different priority values. -/
theorem csiPri_ne (nCells ms y k c s y' k' c' s' : Nat) (hk : k < 2) (hk' : k' < 2)
    (hc : c < nCells) (hc' : c' < nCells) (hs : s < ms) (hs' : s' < ms)
    (hne : ¬ (y = y' ∧ k = k' ∧ c = c' ∧ s = s')) :
    csiPri nCells ms y k c s ≠ csiPri nCells ms y' k' c' s' := fun h =>
  hne (csiPri_injective nCells ms y k c s y' k' c' s' hk hk' hc hc' hs hs' h)

/-- Total order: two different valid reports are always comparable by priority value. -/
theorem csiPri_total (nCells ms y k c s y' k' c' s' : Nat) (hk : k < 2) (hk' : k' < 2)
    (hc : c < nCells) (hc' : c' < nCells) (hs : s < ms) (hs' : s' < ms)
    (hne : ¬ (y = y' ∧ k = k' ∧ c = c' ∧ s = s')) :
    csiPri nCells ms y k c s < csiPri nCells ms y' k' c' s' ∨
    csiPri nCells ms y' k' c' s' < csiPri nCells ms y k c s :=
  Nat.lt_or_gt_of_ne (csiPri_ne nCells ms y k c s y' k' c' s' hk hk' hc hc' hs hs' hne)

/-- `y` dominates: a report with a smaller `y` has a smaller priority value whatever `k`, `c`, `s`
are. -/
theorem csiPri_lt_of_y (nCells ms y k c s y' k' c' s' : Nat) (hk : k < 2)
    (hc : c < nCells) (hs : s < ms) (hy : y < y') :
    csiPri nCells ms y k c s < csiPri nCells ms y' k' c' s' := by
  rw [csiPri_factor, csiPri_factor]
  apply lex_lt _ _ _ _ _ hs
  have : nCells * (2 * y + k) + nCells ≤ nCells * (2 * y' + k') := by
    have := Nat.mul_le_mul_left nCells (show 2 * y + k + 1 ≤ 2 * y' + k' by omega)
    rw [Nat.mul_add] at this; omega
  omega

/-- For equal `y`, `k` dominates `c` and `s`. -/
theorem csiPri_lt_of_k (nCells ms y k c s k' c' s' : Nat)
    (hc : c < nCells) (hs : s < ms) (hk : k < k') :
    csiPri nCells ms y k c s < csiPri nCells ms y k' c' s' := by
  rw [csiPri_factor, csiPri_factor]
  apply lex_lt _ _ _ _ _ hs
  have : nCells * (2 * y + k) + nCells ≤ nCells * (2 * y + k') := by
    have := Nat.mul_le_mul_left nCells (show 2 * y + k + 1 ≤ 2 * y + k' by omega)
    rw [Nat.mul_add] at this; omega
  omega

/-- For equal `y` and `k`, the serving cell index `c` dominates `s`. -/
theorem csiPri_lt_of_c (nCells ms y k c s c' s' : Nat) (hs : s < ms) (hc : c < c') :
    csiPri nCells ms y k c s < csiPri nCells ms y k c' s' := by
  rw [csiPri_factor, csiPri_factor]
  apply lex_lt _ _ _ _ _ hs
  omega

/-- For otherwise equal parameters a smaller `s` has priority. -/
theorem csiPri_lt_of_s (nCells ms y k c s s' : Nat) (hs : s < s') :
    csiPri nCells ms y k c s < csiPri nCells ms y k c s' := by
  unfold csiPri; omega

/-! ### Reports and collisions -/

/-- A CSI report as seen by the priority rules. -/
structure CsiReport where
  kind : CsiReportKind
  carriesBeamQuantity : Bool
  /-- serving cell index (for an LTM report: the cell where the configuration is configured) -/
  c : Nat
  /-- `reportConfigID` (for an LTM report: `ltm-CSI-ReportConfigId`) -/
  s : Nat
  /-- configured with `ltm-CSI-ReportConfig` -/
  ltm : Bool
  deriving DecidableEq, Repr

/-- Network configured bounds of the priority value. -/
structure PriParams where
  nCells : Nat
  ms : Nat
  msLtm : Nat

/-- The priority value of a report: `c` is its serving cell index, `N_cells` the value of
`maxNrofServingCells`, `s` its `reportConfigID` and `M_s` the value of
`maxNrofCSI-ReportConfigurations`; for an `ltm-CSI-ReportConfig` report `s` is the
`ltm-CSI-ReportConfigId` and `M_s` the value of `maxNrofLTM-CSI-ReportConfigurations`. -/
@[req "REQ-38214-5.2.5-005" "REQ-38214-5.2.5-007" "REQ-38214-5.2.5-008"]
def CsiReport.pri (p : PriParams) (r : CsiReport) : Nat :=
  csiPri p.nCells (if r.ltm then p.msLtm else p.ms) r.kind.y (csiK r.carriesBeamQuantity) r.c r.s

/-- The first report has priority over the second if its priority value is lower. -/
@[req "REQ-38214-5.2.5-009"]
def CsiReport.hasPriorityOver (p : PriParams) (a b : CsiReport) : Bool := a.pri p < b.pri p

/-- Priority is irreflexive and transitive: a strict order. -/
theorem hasPriorityOver_irrefl (p : PriParams) (a : CsiReport) : a.hasPriorityOver p a = false := by
  simp [CsiReport.hasPriorityOver]

theorem hasPriorityOver_trans (p : PriParams) (a b c : CsiReport)
    (h1 : a.hasPriorityOver p b = true) (h2 : b.hasPriorityOver p c = true) :
    a.hasPriorityOver p c = true := by
  simp only [CsiReport.hasPriorityOver, decide_eq_true_eq] at *; omega

/-- A report is valid with respect to the parameters if its indices are within range. -/
def CsiReport.valid (p : PriParams) (r : CsiReport) : Prop :=
  r.c < p.nCells ∧ r.s < (if r.ltm then p.msLtm else p.ms)

theorem CsiReportKind.y_inj (a b : CsiReportKind) (h : a.y = b.y) : a = b := by
  cases a <;> cases b <;> simp_all [CsiReportKind.y]

theorem csiK_lt (b : Bool) : csiK b < 2 := by cases b <;> simp [csiK]

theorem csiK_inj (x y : Bool) (h : csiK x = csiK y) : x = y := by
  cases x <;> cases y <;> simp_all [csiK]

/-- Two different valid reports configured alike (both LTM or both not, hence the same `M_s`) are
always ordered by priority. -/
theorem hasPriorityOver_total (p : PriParams) (a b : CsiReport) (ha : a.valid p) (hb : b.valid p)
    (hl : a.ltm = b.ltm) (hne : a ≠ b) :
    a.hasPriorityOver p b = true ∨ b.hasPriorityOver p a = true := by
  have hne' : ¬ (a.kind.y = b.kind.y ∧ csiK a.carriesBeamQuantity = csiK b.carriesBeamQuantity ∧
      a.c = b.c ∧ a.s = b.s) := by
    rintro ⟨h1, h2, h3, h4⟩
    have hk := CsiReportKind.y_inj _ _ h1
    have hb' := csiK_inj _ _ h2
    apply hne
    cases a; cases b; simp_all
  have h := csiPri_total p.nCells (if a.ltm = true then p.msLtm else p.ms) a.kind.y
    (csiK a.carriesBeamQuantity) a.c a.s b.kind.y (csiK b.carriesBeamQuantity) b.c b.s
    (csiK_lt _) (csiK_lt _) ha.1
    hb.1 ha.2 (by rw [hl]; exact hb.2) hne'
  have eb : b.pri p = csiPri p.nCells (if a.ltm = true then p.msLtm else p.ms) b.kind.y
      (csiK b.carriesBeamQuantity) b.c b.s := by
    unfold CsiReport.pri; rw [hl]
  have ea : a.pri p = csiPri p.nCells (if a.ltm = true then p.msLtm else p.ms) a.kind.y
      (csiK a.carriesBeamQuantity) a.c a.s := rfl
  simp only [CsiReport.hasPriorityOver, decide_eq_true_eq, ea, eb]
  exact h

/-- Time occupancy: the two channels overlap in at least one OFDM symbol (`[start, end)`) and are on
the same carrier. -/
@[req "REQ-38214-5.2.5-010"]
def csiCollide (sameCarrier : Bool) (start1 end1 start2 end2 : Nat) : Bool :=
  sameCarrier && decide (start1 < end2) && decide (start2 < end1) && decide (start1 < end1) &&
    decide (start2 < end2)

/-- Collision is symmetric. -/
theorem csiCollide_symm (c : Bool) (a b d e : Nat) :
    csiCollide c a b d e = csiCollide c d e a b := by
  simp only [csiCollide]
  cases c <;> by_cases h1 : a < e <;> by_cases h2 : d < b <;> by_cases h3 : a < b <;>
    by_cases h4 : d < e <;> simp [h1, h2, h3, h4]

/-- The outcome of two colliding CSI reports. -/
inductive CollisionOutcome where
  /-- The first report is not sent. -/
  | dropFirst
  /-- The second report is not sent. -/
  | dropSecond
  /-- Same `y`, or `y ∈ {4, 5}` for the two reports: multiplexed or one is dropped according to
  clause 9.2.5.2 of TS 38.213 (and clauses 5.2.3 and 5.2.4). -/
  | multiplexOrDrop38213
  deriving DecidableEq, Repr

/-- Rules for two colliding CSI reports. An LTM report has priority over every report configured with
`CSI-ReportConfig` irrespective of the priority value. Otherwise, if the `y` values differ (except
for the pair 4 and 5), the report with the higher priority value is not sent; in all other cases the
reports are multiplexed or one is dropped per TS 38.213. -/
@[req "REQ-38214-5.2.5-012" "REQ-38214-5.2.5-013" "REQ-38214-5.2.5-014" "REQ-38214-5.2.5-015"]
def collisionOutcome (p : PriParams) (a b : CsiReport) : CollisionOutcome :=
  if a.ltm && !b.ltm then .dropSecond
  else if b.ltm && !a.ltm then .dropFirst
  else if a.kind.y ≠ b.kind.y ∧ ¬ ((a.kind.y = 4 ∧ b.kind.y = 5) ∨ (a.kind.y = 5 ∧ b.kind.y = 4)) then
    (if a.pri p < b.pri p then .dropSecond else .dropFirst)
  else .multiplexOrDrop38213

/-- An LTM report beats a report of `CSI-ReportConfig`. -/
theorem ltm_beats_csi (p : PriParams) (a b : CsiReport) (ha : a.ltm = true) (hb : b.ltm = false) :
    collisionOutcome p a b = .dropSecond := by
  simp [collisionOutcome, ha, hb]

/-- Semi-persistent on PUCCH versus periodic on PUCCH (`y = 4` and `y = 5`) is never decided by
the priority value but by clause 9.2.5.2 of TS 38.213. -/
theorem pucch_sp_periodic_deferred (p : PriParams) (a b : CsiReport) (hl : a.ltm = b.ltm)
    (ha : a.kind = .semiPersistentOnPucch) (hb : b.kind = .periodicOnPucch) :
    collisionOutcome p a b = .multiplexOrDrop38213 := by
  simp [collisionOutcome, hl, ha, hb, CsiReportKind.y]

/-- For non-LTM reports with different `y` (not the pair 4/5) the report with the smaller `y` is
sent and the other one is not. -/
theorem collision_by_y (p : PriParams) (a b : CsiReport) (hl : a.ltm = false) (hl' : b.ltm = false)
    (ha : a.valid p) (hy : a.kind.y < b.kind.y)
    (hp : ¬ (a.kind.y = 4 ∧ b.kind.y = 5)) :
    collisionOutcome p a b = .dropSecond := by
  have h : a.pri p < b.pri p := by
    simp only [CsiReport.pri, hl, hl']
    exact csiPri_lt_of_y _ _ _ _ _ _ _ _ _ _ (csiK_lt _) ha.1 (by simpa [hl] using ha.2) hy
  simp [collisionOutcome, hl, hl', Nat.ne_of_lt hy, h]
  constructor <;> intro h1 h2 <;> omega

/-! ### Timeline rules of semi-persistent CSI on PUSCH -/

/-- Outcome of the overlap of a semi-persistent CSI report on PUSCH with PUSCH data. -/
inductive SpCsiOverlap where
  | csiNotTransmitted
  | errorCase
  deriving DecidableEq, Repr

/-- A semi-persistent CSI report that overlaps PUSCH data in time on the same carrier is not
transmitted when the earliest symbol of these channels is at least `N_2 + d_{2,1}` symbols after
the last symbol of the DCI scheduling the PUSCH (`d_{2,1}` the maximum of the two PUSCHs);
otherwise it is an error case. `none`: the rule does not apply. -/
@[req "REQ-38214-5.2.5-016" "REQ-38214-5.2.5-017"]
def spCsiPuschOverlap (overlapsInTime sameCarrier : Bool)
    (earliestStart dciLastSymbol n2 d21Csi d21Data : Nat) : Option SpCsiOverlap :=
  if overlapsInTime && sameCarrier then
    some (if dciLastSymbol + 1 + n2 + max d21Csi d21Data ≤ earliestStart then .csiNotTransmitted
      else .errorCase)
  else none

/-- Whether the first and the second PUSCH are transmitted: a first one with semi-persistent CSI
or a UE-initiated `modeB` report gives way to a second one with UL-SCH that overlaps it in time
on the same carrier. -/
@[req "REQ-38214-5.2.5-018"]
def firstPuschTransmitted (firstHasSpOrModeBCsi secondHasUlsch overlapsInTime
    sameCarrier : Bool) : Bool × Bool :=
  (!(firstHasSpOrModeBCsi && secondHasUlsch && overlapsInTime && sameCarrier), true)

/-- When a DCI format triggered one of two overlapping PUSCHs, the UE expects the timing
conditions of overlapping PUSCH transmissions to be met. -/
@[req "REQ-38214-5.2.5-019"]
def overlapTimingExpected (overlapsInTime firstByDci secondByDci timingMet : Bool) : Bool :=
  !(overlapsInTime && (firstByDci || secondByDci)) || timingMet

theorem firstPuschTransmitted_dropped :
    firstPuschTransmitted true true true true = (false, true) := by decide

/-! ### CSI processing units -/

/-- Largest `m ≤ fuel` such that the first `m` reports (sorted by priority) need at most `budget`
processing units. -/
def cpuAux (budget : Nat) (needs : List Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => if (needs.take (m + 1)).sum ≤ budget then m + 1 else cpuAux budget needs m

/-- The number of requested reports the UE must update: `needs` are the `O_CPU` values of the reports
sorted by increasing priority value (highest priority first), `nCpu` the number of supported
simultaneous calculations and `occupied` the number of CPUs already occupied; the UE is not required
to update the remaining, lowest priority reports. -/
@[req "REQ-38214-5.2.1.6-005" "REQ-38214-5.2.1.6-006"]
def cpuUpdated (nCpu occupied : Nat) (needs : List Nat) : Nat :=
  cpuAux (nCpu - occupied) needs needs.length

theorem cpuAux_le (budget : Nat) (needs : List Nat) (m : Nat) : cpuAux budget needs m ≤ m := by
  induction m with
  | zero => simp [cpuAux]
  | succ m ih => unfold cpuAux; split <;> omega

theorem cpuAux_fits (budget : Nat) (needs : List Nat) (m : Nat) :
    (needs.take (cpuAux budget needs m)).sum ≤ budget := by
  induction m with
  | zero => simp [cpuAux]
  | succ m ih =>
    unfold cpuAux
    split
    · assumption
    · exact ih

theorem cpuAux_max (budget : Nat) (needs : List Nat) (m j : Nat) (h1 : cpuAux budget needs m < j)
    (h2 : j ≤ m) : ¬ (needs.take j).sum ≤ budget := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hf : (needs.take (m + 1)).sum ≤ budget
    · have e : cpuAux budget needs (m + 1) = m + 1 := by simp [cpuAux, hf]
      omega
    · have e : cpuAux budget needs (m + 1) = cpuAux budget needs m := by simp [cpuAux, hf]
      rw [e] at h1
      by_cases hj : j = m + 1
      · subst hj; exact hf
      · exact ih h1 (by omega)

/-- The updated reports fit into the unoccupied CPUs. -/
theorem cpuUpdated_fits (nCpu occupied : Nat) (needs : List Nat) :
    ((needs.take (cpuUpdated nCpu occupied needs)).sum ≤ nCpu - occupied) :=
  cpuAux_fits _ _ _

/-- No larger prefix of the priority-ordered reports fits: `M` is the largest value. -/
theorem cpuUpdated_max (nCpu occupied : Nat) (needs : List Nat) (j : Nat)
    (h1 : cpuUpdated nCpu occupied needs < j) (h2 : j ≤ needs.length) :
    ¬ (needs.take j).sum ≤ nCpu - occupied :=
  cpuAux_max _ _ _ _ h1 h2

theorem cpuUpdated_le (nCpu occupied : Nat) (needs : List Nat) :
    cpuUpdated nCpu occupied needs ≤ needs.length := cpuAux_le _ _ _

/-- Reports ordered by increasing priority value: the order in which processing units are granted
and omission priorities (`CSI report n` is the `n`-th smallest value) are assigned. -/
def sortByPriority (p : PriParams) (rs : List CsiReport) : List CsiReport :=
  rs.mergeSort (fun a b => decide (a.pri p ≤ b.pri p))

/-- The sorted list is a permutation of the reports. -/
theorem sortByPriority_perm (p : PriParams) (rs : List CsiReport) :
    (sortByPriority p rs).Perm rs := List.mergeSort_perm _ _

/-- The sorted list is ordered by priority value. -/
theorem sortByPriority_sorted (p : PriParams) (rs : List CsiReport) :
    (sortByPriority p rs).Pairwise (fun a b => a.pri p ≤ b.pri p) := by
  unfold sortByPriority
  have := List.pairwise_mergeSort (le := fun a b : CsiReport => decide (a.pri p ≤ b.pri p))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) rs
  simpa using this

/-! ### Omission of Part 2 CSI and of CSI on PUCCH -/

/-- Part 2 CSI group of a report (Table 5.2.3-1). -/
inductive Part2Group where
  | group0 | group1 | group2
  deriving DecidableEq, Repr

/-- Priority level of Group `g` CSI of CSI report `n` (`n = 1, …, N_Rep`, ordered by
priority value) in Table 5.2.3-1: priority 0 for the Group 0 CSI of all reports, `2n − 1` for
Group 1 and `2n` for Group 2 of report `n`. -/
@[req "REQ-38214-5.2.3-051"]
def part2Level (n : Nat) : Part2Group → Nat
  | .group0 => 0
  | .group1 => 2 * n - 1
  | .group2 => 2 * n

/-- Within a report Group 1 comes before Group 2, and Group 2 of report `n` before Group 1 of report
`n + 1`; Group 0 comes first. -/
theorem part2Level_order (n : Nat) (hn : 1 ≤ n) :
    part2Level n .group0 < part2Level n .group1 ∧ part2Level n .group1 < part2Level n .group2 ∧
      part2Level n .group2 < part2Level (n + 1) .group1 := by
  simp [part2Level]; omega

/-- Different (report, group) pairs with `n ≥ 1` and non-zero groups never share a level. -/
theorem part2Level_injective (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) (g h : Part2Group)
    (hg : g ≠ .group0) (hh : h ≠ .group0) (e : part2Level n g = part2Level m h) :
    n = m ∧ g = h := by
  cases g <;> cases h <;> simp_all [part2Level] <;> omega

/-- Number of priority levels kept when omitting Part 2 CSI level by level, lowest priority first,
until the payload (`levels`: the bits of priority level 0, 1, 2, …) satisfies the code rate
condition `fits` on the total number of bits. -/
def keptLevels (fits : Nat → Bool) (levels : List Nat) : Nat :=
  cqiSelectAux (fun m => fits (levels.take m).sum) levels.length

/-- Never more levels than exist are kept. -/
theorem keptLevels_le (fits : Nat → Bool) (levels : List Nat) : keptLevels fits levels ≤ levels.length :=
  cqiSelectAux_le _ _

/-- If anything is kept, the kept levels satisfy the condition. -/
theorem keptLevels_fits (fits : Nat → Bool) (levels : List Nat) (h : 0 < keptLevels fits levels) :
    fits (levels.take (keptLevels fits levels)).sum = true :=
  cqiSelectAux_ok _ _ h

/-- Levels are only omitted when needed: keeping any larger number of levels violates the condition. -/
theorem keptLevels_max (fits : Nat → Bool) (levels : List Nat) (j : Nat)
    (h1 : keptLevels fits levels < j) (h2 : j ≤ levels.length) :
    fits (levels.take j).sum = false := cqiSelectAux_max _ _ j h1 h2

/-- If the whole payload already fits nothing is omitted. -/
theorem keptLevels_all (fits : Nat → Bool) (levels : List Nat) (hfit : fits levels.sum = true)
    (hpos : 0 < levels.length) : keptLevels fits levels = levels.length := by
  unfold keptLevels
  have e : cqiSelectAux (fun m => fits (levels.take m).sum) levels.length = levels.length := by
    obtain ⟨n, hn⟩ : ∃ n, levels.length = n + 1 := ⟨levels.length - 1, by omega⟩
    rw [hn]
    simp [cqiSelectAux, ← hn, hfit]
  exact e

/-- A UE is not expected to report CSI with more than 115 UCI and CRC bits on PUCCH format 4. -/
@[req "REQ-38214-5.2.4-026"]
def pucchFormat4CsiAllowed (uciBits crcBits : Nat) : Bool := uciBits + crcBits ≤ 115

/-- When all CSI reports on a PUCCH consist of one part, whole reports are omitted, the lowest
priority first (highest `Pri` value), until the code rate is at most `maxCodeRate = rNum / rDen`.
`codedBits` is the number of bits of a set of reports and `resourceBits` what the PUCCH
carries. -/
@[req "REQ-38214-5.2.4-027" "REQ-38214-5.2.4-028" "REQ-38214-5.2.4-029"]
def keptOnePartReports (p : PriParams) (allOnePart : Bool) (codedBits : List CsiReport → Nat)
    (resourceBits rNum rDen : Nat) (reports : List CsiReport) : List CsiReport :=
  if allOnePart then
    let ordered := sortByPriority p reports
    ordered.take (cqiSelectAux
      (fun m => decide (codedBits (ordered.take m) * rDen ≤ resourceBits * rNum)) ordered.length)
  else reports

/-- With two parts on PUCCH, Part 2 is omitted in the priority order of Table 5.2.3-1, lowest
first, until its code rate is at most `maxCodeRate = rNum / rDen`. `levels` has the bits of
priority 0, 1, 2, … and `resourceBits` what is left for Part 2. -/
@[req "REQ-38214-5.2.4-030" "REQ-38214-5.2.4-031" "REQ-38214-5.2.4-033"]
def keptPart2Levels (anyTwoParts : Bool) (resourceBits rNum rDen : Nat)
    (levels : List Nat) : List Nat :=
  if anyTwoParts then
    levels.take (keptLevels (fun bits => decide (bits * rDen ≤ resourceBits * rNum)) levels)
  else levels

/-! ### Contents of the two parts of Type I CSI -/

/-- Fields of a CSI report. -/
inductive CsiField where
  | ri | cri | cqiFirstCodeword | cqiSecondCodeword | pmi | li
  deriving DecidableEq, Repr

/-- Type I CSI on PUSCH or PUCCH (sub-band): Part 1 holds RI, CRI, and the CQI of the first codeword
(each if reported); Part 2 holds PMI, LI (each if reported) and the CQI of the second codeword (if
reported) when RI is larger than 4. -/
@[req "REQ-38214-5.2.3-019" "REQ-38214-5.2.3-020" "REQ-38214-5.2.4-013" "REQ-38214-5.2.4-014"]
def typeIParts (riRep criRep cqiRep pmiRep liRep : Bool) (ri : Nat) : List CsiField × List CsiField :=
  ((if riRep then [CsiField.ri] else []) ++ (if criRep then [.cri] else []) ++
      (if cqiRep then [.cqiFirstCodeword] else []),
   (if pmiRep then [CsiField.pmi] else []) ++ (if liRep then [.li] else []) ++
      (if cqiRep && decide (4 < ri) then [.cqiSecondCodeword] else []))

/-- The second-codeword CQI is in Part 2 exactly when the rank exceeds 4. -/
theorem typeIParts_second_cqi (a b c d e : Bool) (ri : Nat) :
    (CsiField.cqiSecondCodeword ∈ (typeIParts a b c d e ri).2) ↔ (c = true ∧ 4 < ri) := by
  simp only [typeIParts, List.mem_append]
  cases c <;> cases d <;> cases e <;> simp

end FiveGLean.TS38214
