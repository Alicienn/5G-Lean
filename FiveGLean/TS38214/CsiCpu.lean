/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38214.CsiPriority
import FiveGLean.TS38214.CsiTypeII

/-!
# TS 38.214 clause 5.2.1.6: CSI processing units and active CSI-RS counting

* Which capability parameter gives the number of CSI processing units (CPUs).
* `O_CPU`, the number of CPUs occupied by each kind of CSI report.
* The OFDM symbols during which a report occupies its CPUs.
* The second and third CPU pools of predicted CSI reports.
* The duration in which an NZP CSI-RS resource is active and how often it is counted.

Symbols are numbered consecutively (`Int`), so that occupation windows may cross slot boundaries.
-/

namespace FiveGLean.TS38214.CsiCpu

/-! ### Capability parameters -/

/-- The capability parameter that applies, per component carrier or across all of them. -/
inductive CpuCapability where
  | reportsPerCC
  | subReportsPerCC
  | reportsAllCC
  | subReportsAllCC
  deriving DecidableEq, Repr

/-- The per-carrier parameter: the sub-report one if at least one report setting of the carrier
has a sub-configuration. -/
@[req "REQ-38214-5.2.1.6-002"]
def perCcCapability (ccHasSubConfig : Bool) : CpuCapability :=
  if ccHasSubConfig then .subReportsPerCC else .reportsPerCC

/-- The across-carriers parameter: the sub-report one if a report setting with a
sub-configuration is configured in any carrier. -/
@[req "REQ-38214-5.2.1.6-003"]
def allCcCapability (ccs : List Bool) : CpuCapability :=
  if ccs.any id then .subReportsAllCC else .reportsAllCC

/-- `N_CPU` of carrier `cc` and across all carriers, from the values the UE indicates for each
parameter; `ccs` says which carriers have a report setting with a sub-configuration. -/
@[req "REQ-38214-5.2.1.6-001"]
def supportedCalculations (indicated : CpuCapability → Nat) (ccs : List Bool) (cc : Nat) :
    Nat × Nat :=
  (indicated (perCcCapability (ccs.getD cc false)), indicated (allCcCapability ccs))

theorem allCc_sub_iff (ccs : List Bool) :
    allCcCapability ccs = .subReportsAllCC ↔ ∃ c ∈ ccs, perCcCapability c = .subReportsPerCC := by
  unfold allCcCapability perCcCapability
  by_cases h : ccs.any id = true
  · rw [ite_eq_left h]
    obtain ⟨c, hc, hid⟩ := List.any_eq_true.mp h
    exact ⟨fun _ => ⟨c, hc, ite_eq_left hid⟩, fun _ => rfl⟩
  · rw [ite_eq_right h]
    constructor
    · intro e; cases e
    · rintro ⟨c, hc, e⟩
      cases c
      · cases e
      · exact absurd (List.any_eq_true.mpr ⟨true, hc, rfl⟩) h

/-! ### Number of occupied CPUs -/

/-- `⌈a / b⌉`. -/
def cdiv (a b : Nat) : Nat := (a + b - 1) / b

/-- Time-domain behaviour of the CSI report. -/
inductive Periodicity where
  | periodic
  | aperiodicOrSp
  deriving DecidableEq, Repr

/-- The conditions of the fast aperiodic CSI computation, which occupies all CPUs. -/
structure FastCsi where
  /-- `max{μ_PDCCH, μ_CSI-RS, μ_UL}`. -/
  muMax : Nat
  /-- Aperiodically triggered without transport block or HARQ-ACK on the PUSCH. -/
  noTbNoHarq : Bool
  /-- Occupied CPUs `L` at the time of triggering. -/
  occupied : Nat
  /-- A single CSI with wideband frequency granularity. -/
  singleWideband : Bool
  /-- Number of CSI-RS ports of the single resource (without CRI report). -/
  ports : Nat
  singleResource : Bool
  /-- `codebookType = 'typeI-SinglePanel'` or `reportQuantity = 'cri-RI-CQI'`. -/
  typeIOrCqi : Bool
  deriving DecidableEq, Repr

/-- All the conditions for `O_CPU = N_CPU`. -/
def FastCsi.holds (f : FastCsi) : Bool :=
  decide (f.muMax ≤ 3) && f.noTbNoHarq && f.occupied == 0 && f.singleWideband &&
    decide (f.ports ≤ 4) && f.singleResource && f.typeIOrCqi

/-- The reports that occupy one CPU. -/
inductive OneCpu where
  /-- `ltm-CSI-ReportConfig`. -/
  | ltm
  | criRsrp | ssbIndexRsrp | criSinr | ssbIndexSinr
  | criRsrpIndex | ssbIndexRsrpIndex | criSinrIndex | ssbIndexSinrIndex
  | cliSrsRsrp | cliRssi | rsPai | noneBm | noneCsi
  /-- `'none'` with a CSI-RS resource set without `trs-Info`. -/
  | noneWithoutTrs
  /-- `eventTypeUE-Initiated` is configured. -/
  | ueInitiated
  deriving DecidableEq, Repr

/-- Sub-configurations: the sum of `K_s^i` over all `L_R` configured ones for periodic
reporting, and over the `N_R` indicated ones, `1 ≤ N_R ≤ L_R`, for aperiodic and
semi-persistent reporting. `ks` lists `K_s^i` per configured sub-configuration, and the indicated
ones are distinct configured ones. -/
@[req "REQ-38214-5.2.1.6-025" "REQ-38214-5.2.1.6-026"]
def subConfigCpu (periodicity : Periodicity) (ks indicated : List Nat) : Option Nat :=
  match periodicity with
  | .periodic => if ks = [] then none else some ks.sum
  | .aperiodicOrSp =>
    if 1 ≤ indicated.length ∧ indicated.Nodup ∧ indicated.all (decide <| · < ks.length) then
      some (indicated.map fun i => ks.getD i 0).sum
    else none

/-- `typeII-CJT-r18` and its port selection: `⌈X · N_TRP⌉` with `X ∈ {1, 1.5, 2}` (given in
halves) and `1 < N_TRP ≤ 4`. -/
@[req "REQ-38214-5.2.1.6-027"]
def cjtType2Cpu (x2 nTrp : Nat) : Option Nat :=
  if (x2 = 2 ∨ x2 = 3 ∨ x2 = 4) ∧ 1 < nTrp ∧ nTrp ≤ 4 then some (cdiv (x2 * nTrp) 2) else none

/-- `O_CPU` of a Type II Doppler report with a periodic or semi-persistent resource: 4 for
`N4 = 1`, otherwise `max(Y2 · N4, 4)`. -/
@[req "REQ-38214-5.2.1.6-030" "REQ-38214-5.2.1.6-036"]
def dopplerPeriodicCpu (y2 n4 : Nat) : Nat := if n4 = 1 then 4 else max (y2 * n4) 4

/-- `typeII-Doppler-r19` with aperiodic resource groups: 8 for `K_DOPP = 12`; below it
`min(Y1 · K_DOPP · ⌈P/32⌉, 8)` for capability 1 and `Y1 · K_DOPP` for capability 2. -/
@[req "REQ-38214-5.2.1.6-034" "REQ-38214-5.2.1.6-035"]
def dopplerR19AperiodicCpu (capability y1 kDopp p : Nat) : Option Nat :=
  if (p = 48 ∨ p = 64 ∨ p = 128) ∧ (capability = 1 ∨ capability = 2) ∧
      1 ≤ y1 ∧ y1 ≤ 3 ∧ kDopp ≤ 12 then
    some (if kDopp = 12 then 8
      else if capability = 1 then min (y1 * kDopp * cdiv p 32) 8 else y1 * kDopp)
  else none

/-- `typeI-SinglePanel-r19` with `L` sub-configurations: `L` for periodic reporting, and the
number `N` of indicated ones, `1 ≤ N ≤ L`, otherwise. -/
@[req "REQ-38214-5.2.1.6-038" "REQ-38214-5.2.1.6-039"]
def typeIr19Cpu (periodicity : Periodicity) (l n : Nat) : Option Nat :=
  match periodicity with
  | .periodic => if 1 ≤ l then some l else none
  | .aperiodicOrSp => if 1 ≤ n ∧ n ≤ l then some n else none

/-- The kinds of CSI report with their parameters for `O_CPU`. -/
inductive Report where
  /-- `reportQuantity = 'none'` with `trs-Info`. -/
  | trsNone
  /-- A report that occupies one CPU. -/
  | oneCpu (reason : OneCpu)
  /-- `csi-PAI-r19` with the capability value `X`. -/
  | csiPai (x : Nat)
  /-- `tdcp` with `Y` delays and capability value `X`. -/
  | tdcp (y x : Nat)
  /-- A `cri-RI-…` report meeting the fast computation conditions. -/
  | fast (f : FastCsi)
  /-- Two resource groups with `N` resource pairs. -/
  | resourcePairs (x n m : Nat)
  /-- Sub-configurations: `Ks` of each configured one, and the indices of the indicated ones. -/
  | subConfigs (periodicity : Periodicity) (ks indicated : List Nat)
  /-- `typeII-CJT-r18` with `N_TRP` resources; `X` is given in halves (2, 3 or 4). -/
  | cjtType2 (x2 nTrp : Nat)
  /-- `typeII-Doppler-r18`, aperiodic resource set with `K` resources. -/
  | dopplerAperiodic (y1 k : Nat)
  /-- `typeII-Doppler-r18`, periodic or semi-persistent single resource. -/
  | dopplerPeriodic (y2 n4 : Nat)
  /-- The Release 19 codebooks with 48, 64 or 128 ports. -/
  | largePorts (p capability : Nat)
  /-- `typeII-Doppler-r19`, aperiodic resource groups. -/
  | dopplerR19Aperiodic (capability y1 kDopp p : Nat)
  /-- `typeII-Doppler-r19`, periodic or semi-persistent. -/
  | dopplerR19Periodic (y2 n4 : Nat)
  /-- `typeI-SinglePanel-r19` with `L` sub-configurations, `N` of them indicated. -/
  | typeIr19SubConfigs (periodicity : Periodicity) (l n : Nat)
  /-- `cjtc-Dd`, `cjtc-F` or `cjtc-P` with `N_TRP` resources. -/
  | cjtcSingle (nTrp x : Nat)
  /-- `cjtc-Dd-F` with `N_TRP` resource sets. -/
  | cjtcDdF (nTrp x : Nat)
  /-- Any other case: `Ks` CSI-RS resources. -/
  | other (ks : Nat)
  deriving DecidableEq, Repr

/-- `O_CPU` of the report, `none` for parameters outside the specified ranges.
`nCpu` is the number of CPUs `N_CPU`. -/
@[req "REQ-38214-5.2.1.6-017" "REQ-38214-5.2.1.6-018" "REQ-38214-5.2.1.6-019"
  "REQ-38214-5.2.1.6-020"]
def oCpu (nCpu : Nat) : Report → Option Nat
  | .trsNone => some 0
  | .oneCpu _ => some 1
  | .csiPai x => some x
  | .tdcp y x => if x = 1 ∨ x = 2 then some ((y + 1) * x) else none
  | .fast f => if f.holds then some nCpu else none
  | .resourcePairs x n m => some (x * n + m)
  | .subConfigs per ks indicated => subConfigCpu per ks indicated
  | .cjtType2 x2 nTrp => cjtType2Cpu x2 nTrp
  | .dopplerAperiodic y1 k =>
      if 1 ≤ y1 ∧ y1 ≤ 3 ∧ k ≤ 12 then some (if k = 12 then 8 else y1 * k) else none
  | .dopplerPeriodic y2 n4 =>
      if 1 ≤ y2 ∧ y2 ≤ 3 then some (dopplerPeriodicCpu y2 n4) else none
  | .largePorts p cap =>
      if (p = 48 ∨ p = 64 ∨ p = 128) ∧ (cap = 1 ∨ cap = 2) then
        some (if cap = 1 then cdiv p 32 else 1)
      else none
  | .dopplerR19Aperiodic cap y1 k p => dopplerR19AperiodicCpu cap y1 k p
  | .dopplerR19Periodic y2 n4 =>
      if 1 ≤ y2 ∧ y2 ≤ 3 then some (dopplerPeriodicCpu y2 n4) else none
  | .typeIr19SubConfigs per l n => typeIr19Cpu per l n
  | .cjtcSingle nTrp x => if 1 ≤ x then some (nTrp * x) else none
  | .cjtcDdF nTrp x => if 1 ≤ x then some (2 * nTrp * x) else none
  | .other ks => some ks

/-- Fast computation occupies every CPU. -/
@[req "REQ-38214-5.2.1.6-022"]
theorem oCpu_fast (nCpu : Nat) (f : FastCsi) (h : f.holds = true) :
    oCpu nCpu (.fast f) = some nCpu := by
  simp [oCpu, h]

/-- With two resource groups, `O_CPU` is `X · N + M`, at least the `M` single resources. -/
@[req "REQ-38214-5.2.1.6-023"]
theorem oCpu_resourcePairs (nCpu x n m : Nat) :
    oCpu nCpu (.resourcePairs x n m) = some (x * n + m) := rfl

/-- With sub-configurations, `O_CPU` adds the resources of the sub-configurations. -/
theorem oCpu_subConfigs (nCpu k : Nat) (ks : List Nat) :
    oCpu nCpu (.subConfigs .periodic (k :: ks) []) = some (k + ks.sum) := by
  simp [oCpu, subConfigCpu]

/-- A CJT Type II report occupies between `N_TRP` and `2 · N_TRP` CPUs. -/
theorem oCpu_cjtType2_bounds (nCpu x2 nTrp o : Nat) (h : oCpu nCpu (.cjtType2 x2 nTrp) = some o) :
    nTrp ≤ o ∧ o ≤ 2 * nTrp := by
  simp only [oCpu, cjtType2Cpu] at h
  split at h
  · rename_i hc
    obtain ⟨hx, _, _⟩ := hc
    cases h
    unfold cdiv
    rcases hx with rfl | rfl | rfl <;> omega
  · cases h

/-- Doppler reports with a periodic resource occupy at least 4 CPUs. -/
theorem four_le_dopplerPeriodicCpu (y2 n4 : Nat) : 4 ≤ dopplerPeriodicCpu y2 n4 := by
  unfold dopplerPeriodicCpu
  split <;> omega

/-- With `K = 12` resources an aperiodic Doppler report occupies 8 CPUs, else `Y1 · K`. -/
@[req "REQ-38214-5.2.1.6-029"]
theorem oCpu_dopplerAperiodic (nCpu y1 k : Nat) (h1 : 1 ≤ y1) (h3 : y1 ≤ 3) (hk : k < 12) :
    oCpu nCpu (.dopplerAperiodic y1 12) = some 8 ∧
      oCpu nCpu (.dopplerAperiodic y1 k) = some (y1 * k) := by
  have hk' : k ≤ 12 := by omega
  have hne : k ≠ 12 := by omega
  simp [oCpu, h1, h3, hk', hne]

/-- Large-port codebooks: capability 1 occupies `⌈P/32⌉` CPUs (2 or 4), capability 2 one. -/
@[req "REQ-38214-5.2.1.6-031"]
theorem oCpu_largePorts (nCpu : Nat) :
    [48, 64, 128].map (fun p => (oCpu nCpu (.largePorts p 1), oCpu nCpu (.largePorts p 2))) =
      [(some 2, some 1), (some 2, some 1), (some 4, some 1)] := by
  simp [oCpu, cdiv]

/-- Capability 1 never exceeds 8 CPUs for a Release 19 aperiodic Doppler report. -/
theorem oCpu_dopplerR19_cap1_le (nCpu y1 k p o : Nat)
    (h : oCpu nCpu (.dopplerR19Aperiodic 1 y1 k p) = some o) : o ≤ 8 := by
  simp only [oCpu, dopplerR19AperiodicCpu] at h
  split at h
  · simp only [Option.some.injEq] at h
    split at h
    · omega
    · rw [ite_true] at h
      omega
  · cases h

/-- Capability 2 gives `Y1 · K_DOPP` below 12 groups. -/
theorem oCpu_dopplerR19_cap2 (nCpu y1 k : Nat) (h1 : 1 ≤ y1) (h3 : y1 ≤ 3) (hk : k < 12) :
    oCpu nCpu (.dopplerR19Aperiodic 2 y1 k 64) = some (y1 * k) := by
  have hk' : k ≤ 12 := by omega
  have hne : k ≠ 12 := by omega
  simp [oCpu, dopplerR19AperiodicCpu, h1, h3, hk', hne]

/-- With `typeI-SinglePanel-r19` sub-configurations, indicated reports never occupy more than
periodic ones. -/
theorem oCpu_typeIr19_le (nCpu l n a b : Nat)
    (ha : oCpu nCpu (.typeIr19SubConfigs .aperiodicOrSp l n) = some a)
    (hb : oCpu nCpu (.typeIr19SubConfigs .periodic l n) = some b) : a ≤ b := by
  simp only [oCpu, typeIr19Cpu] at ha hb
  split at ha
  · rename_i hc
    rw [ite_eq_left (Nat.le_trans hc.1 hc.2)] at hb
    cases ha; cases hb; exact hc.2
  · cases ha

/-- CJT calibration reports: `N_TRP · X`, doubled for the joint delay and frequency report; other
reports occupy one CPU per resource. -/
@[req "REQ-38214-5.2.1.6-040" "REQ-38214-5.2.1.6-041" "REQ-38214-5.2.1.6-042"]
theorem oCpu_cjtc (nCpu nTrp x ks : Nat) (hx : 1 ≤ x) :
    oCpu nCpu (.cjtcDdF nTrp x) = some (2 * (nTrp * x)) ∧
      oCpu nCpu (.cjtcSingle nTrp x) = some (nTrp * x) ∧ oCpu nCpu (.other ks) = some ks := by
  simp [oCpu, hx, Nat.mul_assoc]

/-! ### Predicted CSI and the second and third CPU pools -/

/-- The additional CPU pool a predicted report uses: `x = 2` when only a second value is
indicated; 2 or 3 (by capability) when both are. -/
@[req "REQ-38214-5.2.1.6-012" "REQ-38214-5.2.1.6-013"]
def extraPool (second third : Bool) (preferThird : Bool) : Option Nat :=
  if !second then none else if third && preferThird then some 3 else some 2

theorem extraPool_range (s t p : Bool) (x : Nat) (h : extraPool s t p = some x) :
    x = 2 ∨ x = 3 := by
  revert h
  cases s <;> cases t <;> cases p <;> simp [extraPool] <;> omega

/-- The capability values for a predicted report: `(O_CPU,1, O_CPU,x)`, from `X` without and
from `Y` with `nrofTimeInstance`; the latter does not apply to inference prediction. -/
@[req "REQ-38214-5.2.1.6-043" "REQ-38214-5.2.1.6-044" "REQ-38214-5.2.1.6-045"
  "REQ-38214-5.2.1.6-046"]
def predictionCpu (inference timeInstances : Bool) (xs ys : Nat × Nat) : Nat × Nat :=
  if inference || !timeInstances then xs else ys

/-- The `O_CPU` values in the procedure of the first pool: `O_CPU,1` for a predicted report,
`O_CPU` for another one; each report is `(predicted, O_CPU, O_CPU,1)`. -/
@[req "REQ-38214-5.2.1.6-007"]
def firstPoolNeeds (reports : List (Bool × Nat × Nat)) : List Nat :=
  reports.map fun r => if r.1 then r.2.2 else r.2.1

/-- A predicted report is updated if it fits in the first pool (`index < M`) or in the extra pool
(`index < M_x`); otherwise neither of its CPU sets is occupied. -/
@[req "REQ-38214-5.2.1.6-010" "REQ-38214-5.2.1.6-011"]
def updatedByPools (nCpu1 l1 nCpux lx : Nat) (needs1 needsx : List Nat) (i : Nat) : Bool :=
  decide (i < cpuUpdated nCpu1 l1 needs1) || decide (i < cpuUpdated nCpux lx needsx)

/-- The CPUs `(O_CPU,1, O_CPU,x)` that predicted report `i` occupies: none when it is counted
neither within `M` nor within `M_x`. -/
@[req "REQ-38214-5.2.1.6-014"]
def predictedOccupation (nCpu1 l1 nCpux lx : Nat) (needs1 needsx : List Nat) (i : Nat) :
    Nat × Nat :=
  if updatedByPools nCpu1 l1 nCpux lx needs1 needsx i then (needs1.getD i 0, needsx.getD i 0)
  else (0, 0)

/-- A report that is in neither prefix is not updated. -/
theorem not_updated_of_ge (n1 l1 nx lx i : Nat) (a b : List Nat)
    (h1 : cpuUpdated n1 l1 a ≤ i) (h2 : cpuUpdated nx lx b ≤ i) :
    updatedByPools n1 l1 nx lx a b i = false := by
  unfold updatedByPools
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

/-- An aperiodic trigger state may not contain more report settings than `N_CPU`. -/
@[req "REQ-38214-5.2.1.6-015"]
def triggerStateAllowed (nCpu nSettings : Nat) : Bool := decide (nSettings ≤ nCpu)

/-! ### Symbols occupied -/

/-- A window of symbols, both ends included. -/
structure Window where
  first : Int
  last : Int
  deriving DecidableEq, Repr

/-- The later of two PDCCH candidates linked by `searchSpaceLinkingId` ends the reception. -/
@[req "REQ-38214-5.2.1.6-050" "REQ-38214-5.2.1.6-052"]
def pdcchEnd (end1 : Int) (linked : Option Int) : Int :=
  match linked with
  | some end2 => max end1 end2
  | none => end1

theorem le_pdcchEnd (e : Int) (l : Option Int) : e ≤ pdcchEnd e l := by
  cases l with
  | none => exact le_refl e
  | some x => exact le_max_left e x

/-- The latest occasion (first symbol) no later than the CSI reference resource. -/
def latestOccasion (occasions : List Int) (ref : Int) : Option Int :=
  (occasions.filter (fun t => decide (t ≤ ref))).max?

/-- The `K`-th latest occasion no later than the reference resource; `sorted` lists the
occasions from the latest to the earliest. -/
def kthLatestOccasion (sorted : List Int) (ref : Int) (k : Nat) : Option Int :=
  if k = 0 then none else (sorted.filter (fun t => decide (t ≤ ref)))[k - 1]?

/-- Periodic and semi-persistent reports: from the first symbol of the earliest among the latest
occasions of each resource (up to the reference resource) until the end of the PUSCH or PUCCH. -/
@[req "REQ-38214-5.2.1.6-047" "REQ-38214-5.2.1.6-048"]
def periodicWindow (resources : List (List Int)) (ref carrierLast : Int) : Option Window :=
  (resources.filterMap (fun r => latestOccasion r ref)).min?.map (fun s => ⟨s, carrierLast⟩)

/-- Aperiodic reports and the initial semi-persistent report on PUSCH: from the first symbol
after the PDCCH until the last symbol of the PUSCH. -/
@[req "REQ-38214-5.2.1.6-049" "REQ-38214-5.2.1.6-051"]
def triggeredWindow (pdcchLast puschLast : Int) : Window := ⟨pdcchLast + 1, puschLast⟩

/-- Semi-persistent Type II Doppler report on PUSCH: from the `K_P`-th latest consecutive
occasion, `K_P ∈ {1, 2, 4}`. -/
@[req "REQ-38214-5.2.1.6-053"]
def dopplerSpWindow (sorted : List Int) (ref : Int) (kp : Nat) (puschLast : Int) :
    Option Window :=
  if kp = 1 ∨ kp = 2 ∨ kp = 4 then
    (kthLatestOccasion sorted ref kp).map (fun s => ⟨s, puschLast⟩)
  else none

/-- A CSI-PAI report on PUSCH: from the latest occasion of the linked report up to the linked
report's reference resource. -/
@[req "REQ-38214-5.2.1.6-054"]
def paiWindow (linkedOccasions : List Int) (linkedRef puschLast : Int) : Option Window :=
  (latestOccasion linkedOccasions linkedRef).map (fun s => ⟨s, puschLast⟩)

/-- A CSI-RS or SSB occasion, as first and last symbol. -/
structure Occasion where
  first : Int
  last : Int
  deriving DecidableEq, Repr

/-- `reportQuantity = 'none'` without `trs-Info`, semi-persistent; also `'none-bm-r19'`: from the
earliest occasion of each transmission until `Z3'` symbols after the latest one. -/
@[req "REQ-38214-5.2.1.6-055" "REQ-38214-5.2.1.6-056" "REQ-38214-5.2.1.6-061"
  "REQ-38214-5.2.1.6-062"]
def occasionWindow (transmission : List Occasion) (z3' : Nat) : Option Window := do
  let s ← (transmission.map Occasion.first).min?
  let e ← (transmission.map Occasion.last).max?
  pure ⟨s, e + z3'⟩

/-- `reportQuantity = 'none-csi-r19'`: each occasion is its own window. -/
@[req "REQ-38214-5.2.1.6-058" "REQ-38214-5.2.1.6-059"]
def noneCsiWindow (o : Occasion) (z3' : Nat) : Window := ⟨o.first, o.last + z3'⟩

/-- `reportQuantity = 'none'` without `trs-Info`, aperiodic: from the first symbol after the
PDCCH until the later of `Z3` symbols after it and `Z3'` symbols after the last resource. -/
@[req "REQ-38214-5.2.1.6-055" "REQ-38214-5.2.1.6-057"]
def aperiodicNoneWindow (pdcchLast : Int) (z3 z3' : Nat) (rsLast : Int) : Window :=
  ⟨pdcchLast + 1, max (pdcchLast + 1 + z3) (rsLast + z3')⟩

theorem aperiodicNone_wellformed (p : Int) (z3 z3' : Nat) (r : Int) :
    (aperiodicNoneWindow p z3 z3' r).first ≤ (aperiodicNoneWindow p z3 z3' r).last := by
  refine le_trans ?_ (le_max_left _ _)
  simp only [aperiodicNoneWindow]
  omega

/-- A UE-initiated report occupies its CPU as long as its configuration exists. -/
@[req "REQ-38214-5.2.1.6-064"]
def eventTriggeredWindow (configured released : Int) : Window := ⟨configured, released⟩

/-! ### Active CSI-RS resources -/

/-- The active CSI-RS resources and ports may not exceed the reported capability. -/
@[req "REQ-38214-5.2.1.6-065"]
def activeWithinCapability (resources ports maxResources maxPorts : Nat) : Bool :=
  decide (resources ≤ maxResources) && decide (ports ≤ maxPorts)

/-- Aperiodic CSI-RS: active from the end of the PDCCH (the later linked candidate) until the
end of the PUSCH with the report; for CSI-PAI linked reports, the PUSCH of the linked report. -/
@[req "REQ-38214-5.2.1.6-066" "REQ-38214-5.2.1.6-067" "REQ-38214-5.2.1.6-068"
  "REQ-38214-5.2.1.6-079"]
def aperiodicActive (pdcch : Int) (linked : Option Int) (ownPusch : Int)
    (paiLinkedPusch : Option Int) : Window :=
  ⟨pdcchEnd pdcch linked, paiLinkedPusch.getD ownPusch⟩

/-- Semi-persistent: from the application of the activation to that of the deactivation;
periodic: from configuration to release. -/
@[req "REQ-38214-5.2.1.6-069" "REQ-38214-5.2.1.6-070"]
def configuredActive (applied ended : Int) : Window := ⟨applied, ended⟩

/-- LTM candidate-cell CSI-RS: active from configuration (periodic) or activation
(semi-persistent) until the earliest of the cell switch command and the release or
deactivation; nothing before the switch command for a UE that can only measure after it. -/
@[req "REQ-38214-5.2.1.6-085" "REQ-38214-5.2.1.6-086" "REQ-38214-5.2.1.6-087"
  "REQ-38214-5.2.1.6-088"]
def ltmActive (measuresBeforeSwitch : Bool) (start switchApplied : Int) (release : Option Int) :
    Option Window :=
  if measuresBeforeSwitch then
    some ⟨start, match release with | some r => min switchApplied r | none => switchApplied⟩
  else none

theorem ltmActive_le_switch (start sw : Int) (rel : Option Int) (w : Window)
    (h : ltmActive true start sw rel = some w) : w.last ≤ sw := by
  cases rel with
  | none =>
    simp only [ltmActive, ite_true, Option.some.injEq] at h
    subst h
    exact le_refl _
  | some r =>
    simp only [ltmActive, ite_true, Option.some.injEq] at h
    subst h
    exact min_le_left _ _

/-- A counted number of resources and ports. -/
structure Counted where
  resources : Nat
  ports : Nat
  deriving DecidableEq, Repr

/-- A resource referred `n` times by settings without sub-configurations: once with the
simultaneous counting capability for periodic and semi-persistent resources, else `n` times. -/
@[req "REQ-38214-5.2.1.6-071" "REQ-38214-5.2.1.6-072" "REQ-38214-5.2.1.6-073"]
def countReferred (simultaneous perOrSp : Bool) (n p : Nat) : Counted :=
  if simultaneous && perOrSp then ⟨1, p⟩ else ⟨n, n * p⟩

theorem countReferred_le (s q : Bool) (n p : Nat) (hn : 1 ≤ n) :
    (countReferred s q n p).resources ≤ n := by
  unfold countReferred
  split
  · exact hn
  · exact le_refl _

/-- With two resource groups a resource used `X` times is counted `X` times. -/
@[req "REQ-38214-5.2.1.6-074"]
def countPairs (x p : Nat) : Counted := ⟨x, x * p⟩

/-- Resource referred by sub-configuration settings: with the NES counting capability
(periodic or semi-persistent) once with `P` ports; otherwise `M` times with
`max(Σ P_s, P)` ports. -/
@[req "REQ-38214-5.2.1.6-075" "REQ-38214-5.2.1.6-076" "REQ-38214-5.2.1.6-077"]
def countSubConfig (nesCounting perOrSp : Bool) (p : Nat) (ps : List Nat) : Counted :=
  if nesCounting && perOrSp then ⟨1, p⟩ else ⟨ps.length, max ps.sum p⟩

theorem countSubConfig_ports_ge (c s : Bool) (p : Nat) (ps : List Nat) :
    p ≤ (countSubConfig c s p ps).ports := by
  unfold countSubConfig
  split
  · exact le_refl p
  · exact le_max_right _ _

/-- Periodic or semi-persistent resource of a Type II Doppler report: counted `K_P` times. -/
@[req "REQ-38214-5.2.1.6-078"]
def countDoppler (kp p : Nat) : Counted := ⟨kp, kp * p⟩

/-- The `K` resources of a large-port Release 19 set are counted as one. -/
@[req "REQ-38214-5.2.1.6-080"]
def countLargePorts (totalPorts : Nat) : Counted := ⟨1, totalPorts⟩

/-- Release 19 Doppler: aperiodic groups count as `K_DOPP`; periodic or semi-persistent sets as
`K_P` resources with `K_P · P` ports. -/
@[req "REQ-38214-5.2.1.6-081" "REQ-38214-5.2.1.6-082"]
def countDopplerR19 (periodicity : Periodicity) (kDopp kp p : Nat) : Counted :=
  match periodicity with
  | .aperiodicOrSp => ⟨kDopp, p⟩
  | .periodic => ⟨kp, kp * p⟩

/-- `typeI-SinglePanel-r19` with sub-configurations referring to the set: `M` resources and
`max(Σ P_s, P)` ports. -/
@[req "REQ-38214-5.2.1.6-083"]
def countTypeIr19 (p : Nat) (ps : List Nat) : Counted := ⟨ps.length, max ps.sum p⟩

/-- The sum over several resources, to be compared with the capability. -/
def total (cs : List Counted) : Counted :=
  ⟨(cs.map Counted.resources).sum, (cs.map Counted.ports).sum⟩

/-! ### Tests -/

example : oCpu 8 (.tdcp 3 2) = some 8 := by decide
example : oCpu 8 (.cjtType2 3 3) = some 5 := by decide
example : oCpu 8 (.dopplerR19Aperiodic 1 3 5 128) = some 8 := by decide
example : oCpu 8 (.dopplerPeriodic 2 4) = some 8 := by decide
example : periodicWindow [[0, 14, 28], [2, 16, 30]] 20 100 = some ⟨14, 100⟩ := by decide
example : dopplerSpWindow [40, 30, 20, 10] 35 2 90 = some ⟨20, 90⟩ := by decide
example : countSubConfig false true 8 [4, 8] = ⟨2, 12⟩ := by decide

end FiveGLean.TS38214.CsiCpu
