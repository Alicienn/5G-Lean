/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.CsiTables
import FiveGLean.TS38214.CsiReportRules

/-!
# TS 38.214 clauses 5.2.1.4 and 5.2.3: CSI reporting configurations

* Time domain behaviour of reports and CSI-RS and the combinations of Table 5.2.1.4-1.
* Dependencies between CSI quantities (LI | CQI | PMI | RI | CRI) as a strict total order.
* CRI reporting rule, report quantities and the wideband / sub-band granularity rule.
* Slot of periodic and semi-persistent reports and the choice of the slot offset list.
* Sub-band sizes (Table 5.2.1.4-2) and the sub-band partition of a bandwidth part.
* Choice of the PUSCH that carries an aperiodic report (clause 5.2.3).

The slot equations of clause 5.2.1.4 are missing from the converted text (AMB-3801); they
are written as `(N_slot^{frame,μ} · n_f + n_s − T_offset) mod T_CSI = 0` and, for
semi-persistent reports on PUSCH, with the frame and slot of the activating PUSCH instead of
`T_offset`.
-/

namespace FiveGLean.TS38214

/-! ### Time domain behaviour -/

/-- The time domain behaviour of a CSI report (`reportConfigType`). -/
inductive ReportConfigType where
  | aperiodic
  | semiPersistentOnPucch
  | semiPersistentOnPusch
  | periodic
  deriving DecidableEq, Repr

/-- The time domain behaviour of CSI-RS resources (`resourceType`). -/
@[req "REQ-38214-5.2.1.2-003"]
inductive CsiRsResType where
  | periodic
  | semiPersistent
  | aperiodic
  deriving DecidableEq, Repr

/-- How a CSI report is triggered or activated (cells of Table 5.2.1.4-1). -/
inductive CsiTrigger where
  /-- No dynamic triggering or activation (periodic report). -/
  | none
  /-- Activation command, clause 6.1.3.16 of TS 38.321 (report on PUCCH). -/
  | macActivation
  /-- Triggering on DCI (report on PUSCH). -/
  | dci
  deriving DecidableEq, Repr

/-- Table 5.2.1.4-1: the way a report of a given type is triggered for a given CSI-RS
configuration, or `none` when the combination is not supported. -/
@[req "REQ-38214-5.2.1.4-008" "REQ-38214-5.2.1.4-016" "REQ-38214-5.2.1.4-017" "REQ-38214-5.2.1.4-018"]
def csiTriggering : CsiRsResType → ReportConfigType → Option CsiTrigger
  | .periodic, .periodic => some .none
  | .periodic, .semiPersistentOnPucch => some .macActivation
  | .periodic, .semiPersistentOnPusch => some .dci
  | .periodic, .aperiodic => some .dci
  | .semiPersistent, .periodic => none
  | .semiPersistent, .semiPersistentOnPucch => some .macActivation
  | .semiPersistent, .semiPersistentOnPusch => some .dci
  | .semiPersistent, .aperiodic => some .dci
  | .aperiodic, .periodic => none
  | .aperiodic, .semiPersistentOnPucch => none
  | .aperiodic, .semiPersistentOnPusch => none
  | .aperiodic, .aperiodic => some .dci

/-- A combination of report type and CSI-RS configuration is supported. -/
def csiSupported (r : CsiRsResType) (t : ReportConfigType) : Bool := (csiTriggering r t).isSome

/-- Aperiodic CSI-RS can only be combined with aperiodic reports. -/
theorem aperiodic_csirs_only_aperiodic (t : ReportConfigType) :
    csiSupported .aperiodic t = true → t = .aperiodic := by
  cases t <;> simp [csiSupported, csiTriggering]

/-- Periodic reports need periodic CSI-RS. -/
theorem periodic_report_only_periodic_csirs (r : CsiRsResType) :
    csiSupported r .periodic = true → r = .periodic := by
  cases r <;> simp [csiSupported, csiTriggering]

/-- Every semi-persistent report type works with periodic and semi-persistent CSI-RS. -/
theorem sp_report_supported (r : CsiRsResType) (h : r ≠ .aperiodic) :
    csiSupported r .semiPersistentOnPucch = true ∧ csiSupported r .semiPersistentOnPusch = true := by
  cases r <;> simp_all [csiSupported, csiTriggering]

/-- Reporting rule when both the NZP CSI-RS and the CSI-IM resources are configured: semi-persistent
reporting requires both to be periodic or semi-persistent, aperiodic reporting accepts all three
time domain behaviours, periodic reporting needs periodic resources (Table 5.2.1.4-1). `nzp` and `im` are the resource types of the two resources. -/
@[req "REQ-38214-5.2.1.4-070" "REQ-38214-5.2.1.4-071"]
def reportWhenResources (t : ReportConfigType) (nzp im : CsiRsResType) : Bool :=
  match t with
  | .semiPersistentOnPucch | .semiPersistentOnPusch =>
    nzp != .aperiodic && im != .aperiodic
  | .aperiodic => true
  | .periodic => nzp == .periodic && im == .periodic

/-! ### Dependencies between CSI quantities -/

/-- CSI quantities with mutual dependencies. -/
inductive CsiQuantity where
  | cri | ri | pmi | cqi | li
  deriving DecidableEq, Repr

/-- Position in the dependency chain: CRI first, LI last. -/
def CsiQuantity.pos : CsiQuantity → Nat
  | .cri => 0 | .ri => 1 | .pmi => 2 | .cqi => 3 | .li => 4

/-- `a` is calculated conditioned on the reported `b`. -/
@[req "REQ-38214-5.2.1.4-002" "REQ-38214-5.2.1.4-003" "REQ-38214-5.2.1.4-004" "REQ-38214-5.2.1.4-005"]
def CsiQuantity.dependsOn (a b : CsiQuantity) : Bool := b.pos < a.pos

/-- The dependency relation is irreflexive. -/
theorem dependsOn_irrefl (a : CsiQuantity) : a.dependsOn a = false := by
  cases a <;> decide

/-- The dependency relation is transitive. -/
theorem dependsOn_trans (a b c : CsiQuantity) (h1 : a.dependsOn b = true)
    (h2 : b.dependsOn c = true) : a.dependsOn c = true := by
  simp only [CsiQuantity.dependsOn, decide_eq_true_eq] at *
  omega

/-- Any two different quantities are ordered by the dependency relation. -/
theorem dependsOn_total (a b : CsiQuantity) (h : a ≠ b) :
    a.dependsOn b = true ∨ b.dependsOn a = true := by
  have : a.pos ≠ b.pos := by
    intro e; apply h; cases a <;> cases b <;> simp_all [CsiQuantity.pos]
  simp only [CsiQuantity.dependsOn, decide_eq_true_eq]
  omega

/-- The listed dependencies of the spec hold: LI on CQI, PMI, RI, CRI; CQI on PMI, RI, CRI; PMI on
RI, CRI; RI on CRI. -/
theorem dependsOn_spec :
    CsiQuantity.li.dependsOn .cqi && CsiQuantity.li.dependsOn .pmi && CsiQuantity.li.dependsOn .ri &&
    CsiQuantity.li.dependsOn .cri && CsiQuantity.cqi.dependsOn .pmi && CsiQuantity.cqi.dependsOn .ri &&
    CsiQuantity.cqi.dependsOn .cri && CsiQuantity.pmi.dependsOn .ri && CsiQuantity.pmi.dependsOn .cri &&
    CsiQuantity.ri.dependsOn .cri = true := by decide

/-- The values of `repetition` of an NZP CSI-RS resource set. -/
inductive Repetition where
  | setOn
  | setOff
  deriving DecidableEq, Repr

/-- A CRI is reported for a CSI-RS resource set for channel measurement if `repetition` is `off`;
with `repetition` `on` no CRI is reported. -/
@[req "REQ-38214-5.2.1.4-019" "REQ-38214-5.2.1.4-020"]
def criReported : Repetition → Bool
  | .setOff => true
  | .setOn => false

/-- Codebook types for which CRI reporting is possible. -/
inductive CodebookTypeCri where
  | typeISinglePanel | typeIMultiPanel | typeIIr16 | other
  deriving DecidableEq, Repr

/-- CRI reporting with a configured `codebookType` is supported only when `valueOfM` is not
configured and the type is `typeI-SinglePanel` or `typeI-MultiPanel`, or when `valueOfM` is
configured and the type is `typeI-SinglePanel` or `typeII-r16`. -/
@[req "REQ-38214-5.2.1.4-021"]
def criSupportedWithCodebook (valueOfMConfigured : Bool) : CodebookTypeCri → Bool
  | .typeISinglePanel => true
  | .typeIMultiPanel => !valueOfMConfigured
  | .typeIIr16 => valueOfMConfigured
  | .other => false

/-! ### Report quantity and frequency granularity -/

/-- The values of `reportQuantity` that appear in the wideband granularity rule. -/
inductive ReportQuantity where
  | criRiPmiCqi | criRiLiPmiCqi | criRiI1 | criRiCqi | criRiI1Cqi
  | criRsrp | ssbIndexRsrp | criSinr | ssbIndexSinr
  | criRsrpIndex | ssbIndexRsrpIndex | criSinrIndex | ssbIndexSinrIndex
  | pCri | pCriRsrp | pSsbIndex | pSsbIndexRsrp | rsPai | csiPai
  | tdcp | cjtcDd | cjtcF | cjtcDdF | cjtcP
  | cliSrsRsrp | cliRssi | none
  deriving DecidableEq, Repr

/-- Whether the CQI (or PMI) is reported per sub-band. -/
inductive FormatIndicator where
  | wideband | subband
  deriving DecidableEq, Repr

/-- The inputs of the wideband granularity rule of clause 5.2.1.4. -/
structure GranularityCfg where
  quantity : ReportQuantity
  cqiFormat : FormatIndicator
  pmiFormat : FormatIndicator
  /-- The configured `codebookType`, if any. -/
  codebook : Option CsiReportRules.Codebook
  /-- The parameter `M` of the Release 17 and later port selection codebooks. -/
  m : Nat
  /-- `subbandSizeCJTC` is `wideband`. -/
  cjtcWideband : Bool

/-- Wideband granularity of the report quantities based on CQI/PMI formats: `cri-RI-PMI-CQI`,
`cri-RI-LI-PMI-CQI`, `cri-RI-i1`, `cri-RI-CQI` and `cri-RI-i1-CQI`. -/
@[req "REQ-38214-5.2.1.4-057" "REQ-38214-5.2.1.4-058"
  "REQ-38214-5.2.1.4-059" "REQ-38214-5.2.1.4-060"]
def GranularityCfg.isWidebandCqiPmi (c : GranularityCfg) : Bool :=
  match c.quantity with
  | .criRiPmiCqi =>
    (c.cqiFormat == .wideband && c.pmiFormat == .wideband) ||
      (c.codebook.any (fun cb => [CsiReportRules.Codebook.typeIIPortSelectionR17,
          .typeIICjtPortSelectionR18, .typeIIDopplerPortSelectionR18, .valueOfNr19].contains cb) &&
        c.m == 1 && c.cqiFormat == .wideband)
  | .criRiLiPmiCqi => c.cqiFormat == .wideband && c.pmiFormat == .wideband
  | .criRiI1 => true
  | .criRiCqi | .criRiI1Cqi => c.cqiFormat == .wideband
  | _ => false

/-- Wideband granularity of the beam management report quantities (RSRP, SINR and index
reports). -/
@[req "REQ-38214-5.2.1.4-061"]
def GranularityCfg.isWidebandBeam (c : GranularityCfg) : Bool :=
  match c.quantity with
  | .criRsrp | .ssbIndexRsrp | .criSinr | .ssbIndexSinr | .criRsrpIndex | .ssbIndexRsrpIndex
  | .criSinrIndex | .ssbIndexSinrIndex | .pCri | .pCriRsrp | .pSsbIndex | .pSsbIndexRsrp
  | .rsPai | .csiPai => true
  | _ => false

/-- Wideband granularity of the `tdcp`, `cjtc-*` and CLI report quantities. -/
@[req "REQ-38214-5.2.1.4-062" "REQ-38214-5.2.1.4-063"
  "REQ-38214-5.2.1.4-064" "REQ-38214-5.2.1.4-065"]
def GranularityCfg.isWidebandOther (c : GranularityCfg) : Bool :=
  match c.quantity with
  | .tdcp | .cjtcDd | .cjtcF | .cjtcDdF => true
  | .cjtcP => c.cjtcWideband
  | .cliSrsRsrp | .cliRssi => true
  | _ => false

/-- A CSI Reporting Setting has wideband frequency granularity exactly in the cases listed in
clause 5.2.1.4; otherwise it has sub-band granularity. -/
@[req "REQ-38214-5.2.1.4-056" "REQ-38214-5.2.1.4-066"]
def GranularityCfg.isWideband (c : GranularityCfg) : Bool :=
  c.isWidebandCqiPmi || c.isWidebandBeam || c.isWidebandOther

/-- Sub-band frequency granularity is the complement of wideband granularity. -/
def GranularityCfg.isSubband (c : GranularityCfg) : Bool := !c.isWideband

/-- A setting for a bandwidth part with fewer than 24 PRBs is expected to have wideband
granularity and, if a codebook type applies, `typeI-SinglePanel`. -/
@[req "REQ-38214-5.2.1.4-068"]
def bwpGranularityExpected (nPrb : Nat) (c : GranularityCfg)
    (codebookOtherThanTypeISinglePanel : Bool) : Bool :=
  24 ≤ nPrb || (c.isWideband && !codebookOtherThanTypeISinglePanel)

/-- Reports of a CSI-RS resource indicator quantities are always wideband: L1-RSRP style reports
have no sub-band variant. -/
theorem beam_reports_wideband (c : GranularityCfg) (h : c.quantity = .criRsrp) :
    c.isWideband = true := by
  simp [GranularityCfg.isWideband, GranularityCfg.isWidebandCqiPmi, GranularityCfg.isWidebandBeam,
    GranularityCfg.isWidebandOther, h]

/-! ### Slot of periodic and semi-persistent reports -/

/-- Periodic or semi-persistent report on PUCCH: `(N_slot^{frame,μ} · n_f + n_s − T_offset) mod
T_CSI = 0` with `N_slot^{frame,μ}` slots per frame of the UL BWP, system frame number `n_f`,
slot `n_s` in the frame, periodicity `T_CSI` and offset `T_offset` of `reportSlotConfig`. -/
@[req "REQ-38214-5.2.1.4-023" "REQ-38214-5.2.1.4-024"]
def periodicReportSlot (slotsPerFrame nf ns tCsi tOff : Nat) : Bool :=
  (((slotsPerFrame * nf + ns : Nat) : Int) - tOff) % (tCsi : Int) == 0

/-- Semi-persistent report on PUSCH: same equation with the frame and slot of the initial
semi-persistent PUSCH transmission of the activating DCI in place of `T_offset`. -/
@[req "REQ-38214-5.2.1.4-027" "REQ-38214-5.2.1.4-028" "REQ-38214-5.2.1.4-029"]
def spPuschReportSlot (slotsPerFrame nf ns tCsi nfInit nsInit : Nat) : Bool :=
  (((slotsPerFrame * nf + ns : Nat) : Int) - ((slotsPerFrame * nfInit + nsInit : Nat) : Int)) %
    (tCsi : Int) == 0

/-- The reports of a periodic configuration occur every `T_CSI` slots: if slot `x` carries a
report, so does `x + k · T_CSI` (absolute slot counts). -/
theorem periodicReportSlot_step (tCsi tOff x k : Nat)
    (h : ((((x : Nat) : Int) - tOff) % (tCsi : Int) == 0) = true) :
    ((((x + k * tCsi : Nat) : Int) - tOff) % (tCsi : Int) == 0) = true := by
  have h' : (((x : Nat) : Int) - tOff) % (tCsi : Int) = 0 := by simpa using h
  have e : ((((x + k * tCsi : Nat) : Int) - tOff)) =
      (((x : Nat) : Int) - tOff) + (k : Int) * tCsi := by
    push_cast; omega
  simp only [e, beq_iff_eq]
  rw [Int.add_mul_emod_self_right]
  exact h'

/-- The slot at which a semi-persistent report on PUSCH starts is a reporting slot, as is every
slot `T_CSI` slots later. -/
theorem spPuschReportSlot_init (slotsPerFrame tCsi nfInit nsInit : Nat) :
    spPuschReportSlot slotsPerFrame nfInit nsInit tCsi nfInit nsInit = true := by
  simp [spPuschReportSlot]

/-- Which higher layer parameter provides the allowed slot offsets of a semi-persistent or
aperiodic report on PUSCH. -/
inductive OffsetListSource where
  | dci02List
  | dci01List
  | defaultList
  deriving DecidableEq, Repr

/-- The DCI format that triggers or activates the report. -/
inductive UlDciFormat where
  | f0_1 | f0_2 | f0_3
  deriving DecidableEq, Repr

/-- Choice of the slot offset list: `reportSlotOffsetListDCI-0-2` for DCI format 0_2 if
configured, `reportSlotOffsetListDCI-0-1` for DCI format 0_1 or 0_3 if configured, otherwise the
default list `reportSlotOffsetList`. -/
@[req "REQ-38214-5.2.1.4-031" "REQ-38214-5.2.1.4-032" "REQ-38214-5.2.1.4-033"]
def reportOffsetListSource (fmt : UlDciFormat) (list02Cfg list01Cfg : Bool) : OffsetListSource :=
  if fmt = .f0_2 ∧ list02Cfg then .dci02List
  else if (fmt = .f0_1 ∨ fmt = .f0_3) ∧ list01Cfg then .dci01List
  else .defaultList

/-- The offset is one entry of the configured list, selected by the DCI. -/
@[req "REQ-38214-5.2.1.4-034"]
def selectedReportOffset (offsets : List Nat) (dciIndex : Nat) : Option Nat := offsets[dciIndex]?

/-! ### Sub-band sizes -/

/-- Table 5.2.1.4-2: the two configurable sub-band sizes for a bandwidth part of `nPrb` PRBs;
`none` below 24 and above 275 PRBs. -/
@[req "REQ-38214-5.2.1.4-035" "REQ-38214-5.2.1.4-038"
  "REQ-38214-5.2.1.4-039" "REQ-38214-5.2.1.4-040"]
def subbandSizeChoices (nPrb : Nat) : Option (Nat × Nat) :=
  if nPrb < 24 then none
  else if nPrb ≤ 72 then some (4, 8)
  else if nPrb ≤ 144 then some (8, 16)
  else if nPrb ≤ 275 then some (16, 32)
  else none

/-- The first sub-band has `NSB − N_start mod NSB` PRBs, the last has the remaining PRBs
(`(N_start + N_size) mod NSB`, or `NSB` when that is 0) and all others have `NSB` PRBs. -/
@[req "REQ-38214-5.2.1.4-069" "REQ-38214-5.2.1.4.2-074"]
def subbandPartition (nStart nSize nsb : Nat) : List Nat :=
  let first := nsb - nStart % nsb
  let full := (nSize - first) / nsb
  let rest := (nSize - first) % nsb
  first :: (List.replicate full nsb ++ (if rest > 0 then [rest] else []))

theorem replicate_sum (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

/-- The sub-bands cover exactly the bandwidth part (when the first sub-band fits). -/
theorem subbandPartition_sum (nStart nSize nsb : Nat)
    (h : nsb - nStart % nsb ≤ nSize) : (subbandPartition nStart nSize nsb).sum = nSize := by
  unfold subbandPartition
  simp only [List.sum_cons, List.sum_append, replicate_sum]
  have h1 := Nat.div_add_mod' (nSize - (nsb - nStart % nsb)) nsb
  by_cases hr : (nSize - (nsb - nStart % nsb)) % nsb > 0
  · simp [hr]; omega
  · simp [hr]; omega

/-- Every sub-band size of the partition is at most `NSB`, so the two configurable sizes bound the
sub-band width. -/
theorem subbandPartition_le (nStart nSize nsb : Nat) (hnsb : 0 < nsb) :
    ∀ x ∈ subbandPartition nStart nSize nsb, x ≤ nsb := by
  intro x hx
  unfold subbandPartition at hx
  simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hx
  have hmod : (nSize - (nsb - nStart % nsb)) % nsb < nsb := Nat.mod_lt _ hnsb
  rcases hx with rfl | ⟨_, rfl⟩ | hx
  · omega
  · exact Nat.le_refl _
  · split at hx
    · simp at hx; omega
    · simp at hx

/-- The larger configurable sub-band size is twice the smaller. -/
theorem subbandSizeChoices_double (nPrb a b : Nat) (h : subbandSizeChoices nPrb = some (a, b)) :
    b = 2 * a := by
  unfold subbandSizeChoices at h
  split at h
  · simp at h
  · split at h
    · simp at h; omega
    · split at h
      · simp at h; omega
      · split at h
        · simp at h; omega
        · simp at h

/-! ### PUSCH that carries an aperiodic report -/

/-- Clause 5.2.3: when DCI format 0_1 or 0_3 schedules two PUSCH allocations the aperiodic report
is on the second one; with more than two it is on the penultimate one. The result is the 0-based
index of the carrying PUSCH; the text defines the rule only for two or more allocations. -/
@[req "REQ-38214-5.2.3-003" "REQ-38214-5.2.3-004"]
def aperiodicCsiPuschIndex (nPusch : Nat) : Option Nat :=
  if nPusch < 2 then none else some (nPusch - 2 + (if nPusch = 2 then 1 else 0))

/-- With two allocations the second (index 1) carries the report. -/
theorem aperiodicCsiPuschIndex_two : aperiodicCsiPuschIndex 2 = some 1 := by decide

/-- With more than two allocations the index is that of the penultimate one. -/
theorem aperiodicCsiPuschIndex_penultimate (n : Nat) (h : 3 ≤ n) :
    aperiodicCsiPuschIndex n = some (n - 2) := by
  unfold aperiodicCsiPuschIndex
  have h1 : ¬ n < 2 := by omega
  have h2 : ¬ n = 2 := by omega
  simp [h1, h2]

/-- Semi-persistent CSI activated by a DCI format is not expected to be multiplexed with uplink
data on the PUSCH; other CSI on PUSCH can be. -/
@[req "REQ-38214-5.2.3-011"]
def csiMayMultiplexWithData (t : ReportConfigType) : Bool := t != .semiPersistentOnPusch

end FiveGLean.TS38214
