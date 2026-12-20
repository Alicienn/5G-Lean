/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Tbs

/-!
# TS 38.214 clauses 5.1.3.1 and 6.1.4.1: selection of the MCS index table

Which MCS index table applies to a PDSCH or PUSCH depends on the RRC parameter `mcs-Table` (and its
variants for DCI format 1_2/0_2, multicast, broadcast, SPS, configured grant), the RNTI that scrambles
the DCI, the DCI format and the search space type. The specification states the choice as a chain of
`if / elseif` conditions evaluated in order; the models below are that chain.

* `pdschMcsSelect`: clause 5.1.3.1 (result: table and effective MCS index).
* `puschMcsSelect`: clause 6.1.4.1 with transform precoding enabled or disabled (result: table).
* `msg3RepMcs`: Tables 6.1.4.1-3 and 6.1.4.1-4 (MCS index of a Msg3 repetition request).
-/

namespace FiveGLean.TS38214

/-- Value of the `mcs-Table` family of RRC parameters that selects an alternative to table 1. -/
inductive McsSel where
  | qam256
  | qam64LowSE
  deriving DecidableEq, Repr

/-! ### PDSCH -/

/-- RNTI types that can scramble the CRC of the DCI of a PDSCH (list of clause 5.1.3.1). -/
inductive PdschRnti where
  | cRnti | mcsCRnti | tcRnti | csRnti | siRnti | raRnti | msgbRnti
  | gRnti | gCsRnti | mcchRnti | multicastMcchRnti | pRnti
  deriving DecidableEq, Repr

/-- DCI formats that schedule a PDSCH (list of clause 5.1.3.1). -/
inductive PdschDci where
  | f1_0 | f1_1 | f1_2 | f1_3 | f4_0 | f4_1 | f4_2
  deriving DecidableEq, Repr

/-- How the PDSCH is scheduled: by a PDCCH, or without PDCCH using `SPS-Config` (activated by a DCI
of the given format). -/
inductive PdschSource where
  | pdcch (fmt : PdschDci) (rnti : PdschRnti) (ueSpecificSearchSpace : Bool)
  | sps (activatedBy : PdschDci)
  | gcSps
  deriving DecidableEq, Repr

/-- The RRC configuration relevant to the MCS table choice. `none` / `false` = not configured. -/
structure PdschMcsCfg where
  /-- `mcs-Table-r17` in `PDSCH-Config` is `qam1024` -/
  mcsTableR17 : Bool := false
  /-- `mcs-TableDCI-1-2-r17` in `PDSCH-Config` is `qam1024` -/
  mcsTableDci12R17 : Bool := false
  /-- `mcs-TableDCI-1-2` in `PDSCH-Config` -/
  mcsTableDci12 : Option McsSel := none
  /-- `mcs-Table` in `PDSCH-Config` -/
  mcsTable : Option McsSel := none
  /-- `mcs-Table` in `pdsch-ConfigMulticast` -/
  mcsTableMulticast : Option McsSel := none
  /-- `mcs-Table` in `pdsch-ConfigMCCH` or `pdsch-ConfigMTCH` for MBS broadcast -/
  mcsTableBroadcast : Option McsSel := none
  /-- `mcs-Table` in `pdsch-ConfigMCCH` or `pdsch-ConfigMTCH` for MBS multicast (RRC_INACTIVE) -/
  mcsTableMbsMulticast : Option McsSel := none
  /-- `mcs-Table` in `SPS-Config` -/
  spsMcsTable : Option McsSel := none
  /-- `mcs-Table` of `SPS-Config` or `pdsch-ConfigMulticast` in the same `CFR-ConfigMulticast` is
  `qam64LowSE` (G-CS-RNTI scheduling) -/
  gcSpsLowSE : Bool := false
  /-- the UE is configured with an MCS-C-RNTI -/
  mcsCRntiConfigured : Bool := false
  /-- the UE indicated support for PDSCH repetition of Msg4 via Msg3 -/
  msg4RepetitionSupported : Bool := false

/-- The PDSCH of a given scheduling context. -/
structure PdschCtx where
  source : PdschSource
  /-- the PDSCH is a multicast PDSCH of an RRC_INACTIVE UE (for 4_1 with G-RNTI) -/
  rrcInactive : Bool := false
  /-- the MCS index `I_MCS` (5-bit field; its MSB is set when `I_MCS ≥ 16`) -/
  imcs : Nat

/-- Accessors of the context. -/
def PdschSource.fmt? : PdschSource → Option PdschDci
  | .pdcch f _ _ => some f
  | _ => none

def PdschSource.rnti? : PdschSource → Option PdschRnti
  | .pdcch _ r _ => some r
  | _ => none

/-- The facts about a PDSCH scheduling context that the rules of clause 5.1.3.1 test. -/
structure PdschView where
  fmt : Option PdschDci
  rnti : Option PdschRnti
  isC : Bool
  isCs : Bool
  isG : Bool
  f11or13 : Bool
  f12 : Bool
  f41or42 : Bool
  f40 : Bool
  ue : Bool
  spsAct : Option PdschDci
  gcSps : Bool
  mbsInactive : Bool
  bcast : Bool
  spsNone : Bool
  i : Nat

/-- The facts of a scheduling context. -/
@[simp] def PdschView.of (cfg : PdschMcsCfg) (ctx : PdschCtx) : PdschView :=
  let fmt := ctx.source.fmt?
  let rnti := ctx.source.rnti?
  let isG := rnti == some .gRnti
  let f40 := fmt == some .f4_0
  { fmt := fmt, rnti := rnti, isC := rnti == some .cRnti, isCs := rnti == some .csRnti, isG := isG,
    f11or13 := fmt == some .f1_1 || fmt == some .f1_3, f12 := fmt == some .f1_2,
    f41or42 := fmt == some .f4_1 || fmt == some .f4_2, f40 := f40,
    ue := match ctx.source with | .pdcch _ _ u => u | _ => false,
    spsAct := match ctx.source with | .sps a => some a | _ => none,
    gcSps := ctx.source == .gcSps,
    mbsInactive := (f40 && rnti == some .multicastMcchRnti) ||
      (fmt == some .f4_1 && isG && ctx.rrcInactive),
    bcast := f40 && (rnti == some .mcchRnti || isG),
    spsNone := cfg.spsMcsTable == none,
    i := ctx.imcs }

/-- The scheduling is by the DCI format `f` with CS-RNTI, or by SPS activated by `f`. -/
@[simp] def PdschView.spsOr (v : PdschView) (f : PdschDci) : Bool :=
  (v.fmt == some f && v.isCs) || v.spsAct == some f

/-- Rule 1 of clause 5.1.3.1: `mcs-Table-r17 = qam1024` with DCI format 1_1 or 1_3 and C-RNTI: Table 5.1.3.1-4. -/
@[req "REQ-38214-5.1.3.1-002" "REQ-38214-5.1.3.1-003"]
def pdschRule01 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsTableR17 && v.f11or13 && v.isC, .qam1024, v.i)

/-- Rule 2 of clause 5.1.3.1: `mcs-TableDCI-1-2-r17 = qam1024` with DCI format 1_2 and C-RNTI: Table 5.1.3.1-4. -/
@[req "REQ-38214-5.1.3.1-004" "REQ-38214-5.1.3.1-005"]
def pdschRule02 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsTableDci12R17 && v.f12 && v.isC, .qam1024, v.i)

/-- Rule 3 of clause 5.1.3.1: `mcs-TableDCI-1-2 = qam256` with DCI format 1_2 and C-RNTI: Table 5.1.3.1-2. -/
@[req "REQ-38214-5.1.3.1-006" "REQ-38214-5.1.3.1-007"]
def pdschRule03 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsTableDci12 == some .qam256 && v.f12 && v.isC, .qam256, v.i)

/-- Rule 4 of clause 5.1.3.1: `mcs-TableDCI-1-2 = qam64LowSE` without MCS-C-RNTI, DCI format 1_2 and C-RNTI: Table 5.1.3.1-3. -/
@[req "REQ-38214-5.1.3.1-008" "REQ-38214-5.1.3.1-009"]
def pdschRule04 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (!cfg.mcsCRntiConfigured && cfg.mcsTableDci12 == some .qam64LowSE && v.f12 && v.isC, .qam64LowSE, v.i)

/-- Rule 5 of clause 5.1.3.1: `mcs-Table = qam256` with DCI format 1_1 or 1_3 and C-RNTI: Table 5.1.3.1-2. -/
@[req "REQ-38214-5.1.3.1-010" "REQ-38214-5.1.3.1-011"]
def pdschRule05 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsTable == some .qam256 && v.f11or13 && v.isC, .qam256, v.i)

/-- Rule 6 of clause 5.1.3.1: `mcs-Table = qam256` of `pdsch-ConfigMulticast` with DCI format 4_1 or 4_2 and G-RNTI: Table 5.1.3.1-2. -/
@[req "REQ-38214-5.1.3.1-012" "REQ-38214-5.1.3.1-013"]
def pdschRule06 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsTableMulticast == some .qam256 && v.f41or42 && v.isG, .qam256, v.i)

/-- Rule 7 of clause 5.1.3.1: `mcs-Table = qam256` for MBS broadcast: Table 5.1.3.1-2. -/
@[req "REQ-38214-5.1.3.1-014" "REQ-38214-5.1.3.1-015"]
def pdschRule07 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsTableBroadcast == some .qam256 && v.bcast, .qam256, v.i)

/-- Rule 8 of clause 5.1.3.1: `mcs-Table = qam256` for MBS multicast (RRC_INACTIVE): Table 5.1.3.1-2. -/
@[req "REQ-38214-5.1.3.1-016" "REQ-38214-5.1.3.1-017"]
def pdschRule08 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsTableMbsMulticast == some .qam256 && v.mbsInactive, .qam256, v.i)

/-- Rule 9 of clause 5.1.3.1: `mcs-Table = qam64LowSE` of `pdsch-ConfigMulticast` with DCI format 4_1 or 4_2 and G-RNTI: Table 5.1.3.1-3. -/
@[req "REQ-38214-5.1.3.1-018" "REQ-38214-5.1.3.1-019"]
def pdschRule09 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsTableMulticast == some .qam64LowSE && v.f41or42 && v.isG, .qam64LowSE, v.i)

/-- Rule 10 of clause 5.1.3.1: `mcs-Table = qam64LowSE` for MBS broadcast: Table 5.1.3.1-3. -/
@[req "REQ-38214-5.1.3.1-020" "REQ-38214-5.1.3.1-021"]
def pdschRule10 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsTableBroadcast == some .qam64LowSE && v.bcast, .qam64LowSE, v.i)

/-- Rule 11 of clause 5.1.3.1: `mcs-Table = qam64LowSE` for MBS multicast (RRC_INACTIVE): Table 5.1.3.1-3. -/
@[req "REQ-38214-5.1.3.1-022" "REQ-38214-5.1.3.1-023"]
def pdschRule11 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsTableMbsMulticast == some .qam64LowSE && v.mbsInactive, .qam64LowSE, v.i)

/-- Rule 12 of clause 5.1.3.1: `mcs-Table = qam64LowSE` without MCS-C-RNTI, DCI format other than 1_2 in a UE-specific search space and C-RNTI: Table 5.1.3.1-3. -/
@[req "REQ-38214-5.1.3.1-024" "REQ-38214-5.1.3.1-025"]
def pdschRule12 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (!cfg.mcsCRntiConfigured && cfg.mcsTable == some .qam64LowSE && !v.f12 && v.ue && v.isC, .qam64LowSE, v.i)

/-- Rule 13 of clause 5.1.3.1: MCS-C-RNTI configured and scrambling the PDCCH: Table 5.1.3.1-3. -/
@[req "REQ-38214-5.1.3.1-026" "REQ-38214-5.1.3.1-027"]
def pdschRule13 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.mcsCRntiConfigured && v.rnti == some .mcsCRnti, .qam64LowSE, v.i)

/-- Rule 14 of clause 5.1.3.1: `mcs-Table-r17 = qam1024`, no `mcs-Table` in `SPS-Config`, DCI format 1_1 with CS-RNTI or SPS activated by 1_1: Table 5.1.3.1-4. -/
@[req "REQ-38214-5.1.3.1-028" "REQ-38214-5.1.3.1-029" "REQ-38214-5.1.3.1-030" "REQ-38214-5.1.3.1-031"]
def pdschRule14 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (v.spsNone && cfg.mcsTableR17 && v.spsOr .f1_1, .qam1024, v.i)

/-- Rule 15 of clause 5.1.3.1: `mcs-TableDCI-1-2-r17 = qam1024`, no `mcs-Table` in `SPS-Config`, DCI format 1_2 with CS-RNTI or SPS activated by 1_2: Table 5.1.3.1-4. -/
@[req "REQ-38214-5.1.3.1-032" "REQ-38214-5.1.3.1-033" "REQ-38214-5.1.3.1-034" "REQ-38214-5.1.3.1-035"]
def pdschRule15 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (v.spsNone && cfg.mcsTableDci12R17 && v.spsOr .f1_2, .qam1024, v.i)

/-- Rule 16 of clause 5.1.3.1: `mcs-TableDCI-1-2 = qam256`, no `mcs-Table` in `SPS-Config`, DCI format 1_2 with CS-RNTI or SPS activated by 1_2: Table 5.1.3.1-2. -/
@[req "REQ-38214-5.1.3.1-036" "REQ-38214-5.1.3.1-037" "REQ-38214-5.1.3.1-038" "REQ-38214-5.1.3.1-039"]
def pdschRule16 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (v.spsNone && cfg.mcsTableDci12 == some .qam256 && v.spsOr .f1_2, .qam256, v.i)

/-- Rule 17 of clause 5.1.3.1: `mcs-Table = qam256`, no `mcs-Table` in `SPS-Config`, DCI format 1_1 with CS-RNTI or SPS activated by 1_1: Table 5.1.3.1-2. -/
@[req "REQ-38214-5.1.3.1-040" "REQ-38214-5.1.3.1-041" "REQ-38214-5.1.3.1-042" "REQ-38214-5.1.3.1-043"]
def pdschRule17 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (v.spsNone && cfg.mcsTable == some .qam256 && v.spsOr .f1_1, .qam256, v.i)

/-- Rule 18 of clause 5.1.3.1: `mcs-Table = qam64LowSE` in `SPS-Config` with CS-RNTI or SPS without PDCCH: Table 5.1.3.1-3. -/
@[req "REQ-38214-5.1.3.1-044" "REQ-38214-5.1.3.1-045" "REQ-38214-5.1.3.1-046" "REQ-38214-5.1.3.1-047"]
def pdschRule18 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.spsMcsTable == some .qam64LowSE && (v.isCs || v.spsAct.isSome), .qam64LowSE, v.i)

/-- Rule 19 of clause 5.1.3.1: `qam64LowSE` of `SPS-Config` or `pdsch-ConfigMulticast` with G-CS-RNTI or GC-PDSCH without GC-PDCCH: Table 5.1.3.1-3. -/
@[req "REQ-38214-5.1.3.1-048" "REQ-38214-5.1.3.1-049" "REQ-38214-5.1.3.1-050" "REQ-38214-5.1.3.1-051"]
def pdschRule19 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.gcSpsLowSE && (v.rnti == some .gCsRnti || v.gcSps), .qam64LowSE, v.i)

/-- Rule 20 of clause 5.1.3.1: PDSCH repetition of Msg4 with MSB of the MCS field set and `I_MCS` in 16 to 28: the MSB is assumed 0 and Table 5.1.3.1-1 is used. -/
@[req "REQ-38214-5.1.3.1-052" "REQ-38214-5.1.3.1-053"]
def pdschRule20 (cfg : PdschMcsCfg) (v : PdschView) : Bool × PdschMcsTable × Nat :=
  (cfg.msg4RepetitionSupported && decide (16 ≤ v.i) && decide (v.i < 29), .qam64, v.i - 16)

attribute [simp] pdschRule01 pdschRule02 pdschRule03 pdschRule04 pdschRule05 pdschRule06 pdschRule07 pdschRule08 pdschRule09 pdschRule10 pdschRule11 pdschRule12 pdschRule13 pdschRule14 pdschRule15 pdschRule16 pdschRule17 pdschRule18 pdschRule19 pdschRule20

/-- The rules of clause 5.1.3.1 in the order of the specification: each rule is a condition and the
table and effective `I_MCS` used when it is the first one that holds. -/
@[req "REQ-38214-5.1.3.1-001"]
def pdschRules (cfg : PdschMcsCfg) (ctx : PdschCtx) : List (Bool × PdschMcsTable × Nat) :=
  let v := PdschView.of cfg ctx
  [pdschRule01 cfg v,
    pdschRule02 cfg v,
    pdschRule03 cfg v,
    pdschRule04 cfg v,
    pdschRule05 cfg v,
    pdschRule06 cfg v,
    pdschRule07 cfg v,
    pdschRule08 cfg v,
    pdschRule09 cfg v,
    pdschRule10 cfg v,
    pdschRule11 cfg v,
    pdschRule12 cfg v,
    pdschRule13 cfg v,
    pdschRule14 cfg v,
    pdschRule15 cfg v,
    pdschRule16 cfg v,
    pdschRule17 cfg v,
    pdschRule18 cfg v,
    pdschRule19 cfg v,
    pdschRule20 cfg v]

/-- Clause 5.1.3.1: the table and the effective `I_MCS` of a PDSCH (the first rule that holds;
table 5.1.3.1-1 if none does). -/
@[req "REQ-38214-5.1.3.1-054" "REQ-38214-5.1.3.1-055"]
def pdschMcsSelect (cfg : PdschMcsCfg) (ctx : PdschCtx) : PdschMcsTable × Nat :=
  match (pdschRules cfg ctx).find? (·.1) with
  | some r => r.2
  | none => (.qam64, ctx.imcs)

/-- A UE is not expected to decode a PDSCH scheduled with P-RNTI, RA-RNTI or SI-RNTI with `Q_m > 2`. -/
@[req "REQ-38214-5.1.3.1-057"]
def pdschQmExpected (rnti : PdschRnti) (qm : Nat) : Bool :=
  match rnti with
  | .pRnti | .raRnti | .siRnti => qm ≤ 2
  | _ => true

/-- Without any optional configuration every PDSCH uses table 5.1.3.1-1 and the MCS index of the DCI. -/
theorem pdsch_default_table (ctx : PdschCtx) :
    pdschMcsSelect {} ctx = (.qam64, ctx.imcs) := by
  unfold pdschMcsSelect pdschRules
  cases ctx.source <;> simp [PdschSource.fmt?, PdschSource.rnti?]

/-- A rule that fires comes from the list and its condition holds. -/
theorem pdsch_rule_of_select (cfg : PdschMcsCfg) (ctx : PdschCtx) (r : Bool × PdschMcsTable × Nat)
    (h : (pdschRules cfg ctx).find? (·.1) = some r) :
    r ∈ pdschRules cfg ctx ∧ r.1 = true :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The 1024QAM table is used only if one of the two `qam1024` parameters is configured. -/
theorem pdsch_1024_needs_config (cfg : PdschMcsCfg) (ctx : PdschCtx)
    (h : (pdschMcsSelect cfg ctx).1 = .qam1024) :
    cfg.mcsTableR17 = true ∨ cfg.mcsTableDci12R17 = true := by
  unfold pdschMcsSelect at h
  split at h
  · rename_i r hr
    obtain ⟨hm, hc⟩ := pdsch_rule_of_select cfg ctx r hr
    unfold pdschRules at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · simp at h

/-- The effective MCS index is never larger than the signalled one. -/
theorem pdsch_imcs_le (cfg : PdschMcsCfg) (ctx : PdschCtx) :
    (pdschMcsSelect cfg ctx).2 ≤ ctx.imcs := by
  unfold pdschMcsSelect
  split
  · rename_i r hr
    obtain ⟨hm, _⟩ := pdsch_rule_of_select cfg ctx r hr
    unfold pdschRules at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    all_goals omega
  · exact Nat.le_refl _

/-- A PDSCH scheduled by a PDCCH with a P-RNTI, RA-RNTI, SI-RNTI or MsgB-RNTI always uses table
5.1.3.1-1 (no configuration can select another table for these RNTIs). -/
theorem pdsch_common_rnti_table1 (cfg : PdschMcsCfg) (fmt : PdschDci) (ue : Bool) (rnti : PdschRnti)
    (imcs : Nat) (hr : rnti = .pRnti ∨ rnti = .raRnti ∨ rnti = .siRnti ∨ rnti = .msgbRnti) :
    (pdschMcsSelect cfg { source := .pdcch fmt rnti ue, imcs := imcs }).1 = .qam64 := by
  unfold pdschMcsSelect
  split
  · rename_i r hr'
    obtain ⟨hm, hc⟩ := pdsch_rule_of_select cfg _ r hr'
    unfold pdschRules at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl <;> simp_all [PdschSource.fmt?, PdschSource.rnti?]
  · rfl

/-! ### PUSCH -/

/-- The MCS index tables that can apply to a PUSCH. -/
inductive PuschMcsTable where
  /-- Table 5.1.3.1-1 -/
  | table1
  /-- Table 5.1.3.1-2 (256QAM) -/
  | table2
  /-- Table 5.1.3.1-3 (64QAM low spectral efficiency) -/
  | table3
  /-- Table 6.1.4.1-1 (transform precoding, 64QAM) -/
  | tp1
  /-- Table 6.1.4.1-2 (transform precoding, 64QAM low spectral efficiency) -/
  | tp2
  deriving DecidableEq, Repr

/-- Where the `I_MCS` of the PUSCH comes from. -/
inductive PuschMcsRule where
  /-- the MCS field of the DCI or the configured grant -/
  | field (t : PuschMcsTable)
  /-- the higher layer parameter `msgA-MCS` (MsgA PUSCH) -/
  | msgA (t : PuschMcsTable)
  /-- the 2 LSBs of the MCS field of the RAR UL grant, Table 6.1.4.1-3 (Msg3 repetition) -/
  | rarRepetition (t : PuschMcsTable)
  /-- the 3 LSBs of the MCS field of DCI format 0_0 with TC-RNTI, Table 6.1.4.1-4 -/
  | tcRntiRepetition (t : PuschMcsTable)
  deriving DecidableEq, Repr

/-- DCI formats that schedule a PUSCH. -/
inductive PuschDci where
  | f0_0 | f0_1 | f0_2 | f0_3
  deriving DecidableEq, Repr

/-- RNTI types of a PUSCH scheduled by a PDCCH. -/
inductive PuschRnti where
  | cRnti | mcsCRnti | tcRnti | csRnti | spCsiRnti
  deriving DecidableEq, Repr

/-- How the PUSCH is scheduled. -/
inductive PuschSource where
  | rarUlGrant
  | fallbackRarUlGrant
  | msgA
  | pdcch (fmt : PuschDci) (rnti : PuschRnti) (ueSpecificSearchSpace : Bool)
  /-- transmitted with a configured grant -/
  | configuredGrant
  deriving DecidableEq, Repr

/-- The RRC configuration relevant to the PUSCH MCS table choice. -/
structure PuschMcsCfg where
  /-- `mcs-TableDCI-0-2` (transform precoding disabled) -/
  mcsTableDci02 : Option McsSel := none
  /-- `mcs-Table` of `pusch-Config` -/
  mcsTable : Option McsSel := none
  /-- `mcs-Table` of `configuredGrantConfig` -/
  cgMcsTable : Option McsSel := none
  /-- `mcs-TableTransformPrecoderDCI-0-2` -/
  mcsTableTpDci02 : Option McsSel := none
  /-- `mcs-TableTransformPrecoder` of `pusch-Config` -/
  mcsTableTp : Option McsSel := none
  /-- `mcs-TableTransformPrecoder` of `configuredGrantConfig` -/
  cgMcsTableTp : Option McsSel := none
  /-- the UE is configured with an MCS-C-RNTI -/
  mcsCRntiConfigured : Bool := false
  /-- the UE requests repetition of Msg3 PUSCH -/
  msg3RepetitionRequested : Bool := false

/-- The facts about a PUSCH scheduling that the rules of clause 6.1.4.1 test: the RNTI and DCI
format classes of the PDCCH (for a PUSCH scheduled by RAR UL grant, fallbackRAR UL grant, MsgA, DCI
format 0_0 to 0_3 with the listed RNTIs or a configured grant). -/
structure PuschView where
  rnti : Option PuschRnti
  ue : Bool
  isCOrSp : Bool
  f01or03 : Bool
  f02 : Bool
  csOrCg : Bool
  rar : Bool
  tc00 : Bool
  msgA : Bool

/-- The facts of a scheduling. -/
@[req "REQ-38214-6.1.4.1-004" "REQ-38214-6.1.4.1-005" "REQ-38214-6.1.4.1-006" "REQ-38214-6.1.4.1-007"]
def PuschView.of (src : PuschSource) : PuschView :=
  let fmt : Option PuschDci := match src with | .pdcch f _ _ => some f | _ => none
  let rnti : Option PuschRnti := match src with | .pdcch _ r _ => some r | _ => none
  { rnti := rnti,
    ue := match src with | .pdcch _ _ u => u | _ => false,
    isCOrSp := rnti == some .cRnti || rnti == some .spCsiRnti,
    f01or03 := fmt == some .f0_1 || fmt == some .f0_3,
    f02 := fmt == some .f0_2,
    csOrCg := rnti == some .csRnti || src == .configuredGrant,
    rar := src == .rarUlGrant || src == .fallbackRarUlGrant,
    tc00 := fmt == some .f0_0 && rnti == some .tcRnti,
    msgA := src == .msgA }

/-- Table 5.1.3.1-3 (`tp = false`) or Table 6.1.4.1-2 (`tp = true`). -/
def puschT3 (tp : Bool) : PuschMcsTable := if tp then .tp2 else .table3

/-- Table 5.1.3.1-1 (`tp = false`) or Table 6.1.4.1-1 (`tp = true`). -/
def puschT1 (tp : Bool) : PuschMcsTable := if tp then .tp1 else .table1

/-- `mcs-TableDCI-0-2` or `mcs-TableTransformPrecoderDCI-0-2`. -/
def PuschMcsCfg.dci02 (cfg : PuschMcsCfg) (tp : Bool) : Option McsSel :=
  if tp then cfg.mcsTableTpDci02 else cfg.mcsTableDci02

/-- `mcs-Table` or `mcs-TableTransformPrecoder` of `pusch-Config`. -/
def PuschMcsCfg.tbl (cfg : PuschMcsCfg) (tp : Bool) : Option McsSel :=
  if tp then cfg.mcsTableTp else cfg.mcsTable

/-- `mcs-Table` or `mcs-TableTransformPrecoder` of `configuredGrantConfig`. -/
def PuschMcsCfg.cg (cfg : PuschMcsCfg) (tp : Bool) : Option McsSel :=
  if tp then cfg.cgMcsTableTp else cfg.cgMcsTable

/-- Rule 1 of clause 6.1.4.1: `qam256` for DCI format 0_2 with C-RNTI or SP-CSI-RNTI: Table 5.1.3.1-2. -/
@[req "REQ-38214-6.1.4.1-009" "REQ-38214-6.1.4.1-010" "REQ-38214-6.1.4.1-038" "REQ-38214-6.1.4.1-039"]
def puschRule01 (cfg : PuschMcsCfg) (tp : Bool) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.dci02 tp == some .qam256 && v.f02 && v.isCOrSp, .field .table2)

/-- Rule 2 of clause 6.1.4.1: `qam64LowSE` for DCI format 0_2 without MCS-C-RNTI: Table 5.1.3.1-3 or
6.1.4.1-2. -/
@[req "REQ-38214-6.1.4.1-011" "REQ-38214-6.1.4.1-012" "REQ-38214-6.1.4.1-040" "REQ-38214-6.1.4.1-041"]
def puschRule02 (cfg : PuschMcsCfg) (tp : Bool) (v : PuschView) : Bool × PuschMcsRule :=
  (!cfg.mcsCRntiConfigured && cfg.dci02 tp == some .qam64LowSE && v.f02 && v.isCOrSp,
    .field (puschT3 tp))

/-- Rule 3 of clause 6.1.4.1: `qam256` for DCI format 0_1 or 0_3 with C-RNTI or SP-CSI-RNTI: Table
5.1.3.1-2. -/
@[req "REQ-38214-6.1.4.1-013" "REQ-38214-6.1.4.1-014" "REQ-38214-6.1.4.1-042" "REQ-38214-6.1.4.1-043"]
def puschRule03 (cfg : PuschMcsCfg) (tp : Bool) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.tbl tp == some .qam256 && v.f01or03 && v.isCOrSp, .field .table2)

/-- Rule 4 of clause 6.1.4.1: `qam64LowSE` for a DCI format other than 0_2 in a UE-specific search
space without MCS-C-RNTI: Table 5.1.3.1-3 or 6.1.4.1-2. -/
@[req "REQ-38214-6.1.4.1-015" "REQ-38214-6.1.4.1-016" "REQ-38214-6.1.4.1-044" "REQ-38214-6.1.4.1-045"]
def puschRule04 (cfg : PuschMcsCfg) (tp : Bool) (v : PuschView) : Bool × PuschMcsRule :=
  (!cfg.mcsCRntiConfigured && cfg.tbl tp == some .qam64LowSE && !v.f02 && v.ue && v.isCOrSp,
    .field (puschT3 tp))

/-- Rule 5 of clause 6.1.4.1: MCS-C-RNTI configured and scrambling the PDCCH: Table 5.1.3.1-3 or
6.1.4.1-2. -/
@[req "REQ-38214-6.1.4.1-017" "REQ-38214-6.1.4.1-018" "REQ-38214-6.1.4.1-046" "REQ-38214-6.1.4.1-047"]
def puschRule05 (cfg : PuschMcsCfg) (tp : Bool) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.mcsCRntiConfigured && v.rnti == some .mcsCRnti, .field (puschT3 tp))

/-- Rule 6 of clause 6.1.4.1 without transform precoding: `mcs-Table` of `configuredGrantConfig` is
`qam256` with CS-RNTI or a configured grant: Table 5.1.3.1-2. -/
@[req "REQ-38214-6.1.4.1-019" "REQ-38214-6.1.4.1-020" "REQ-38214-6.1.4.1-021" "REQ-38214-6.1.4.1-022"]
def puschRule06NoTp (cfg : PuschMcsCfg) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.cg false == some .qam256 && v.csOrCg, .field .table2)

/-- Rule 6 of clause 6.1.4.1 with transform precoding: `mcs-TableTransformPrecoder` of
`configuredGrantConfig` is `qam256` with CS-RNTI or a configured grant: Table 5.1.3.1-2. -/
@[req "REQ-38214-6.1.4.1-048" "REQ-38214-6.1.4.1-049" "REQ-38214-6.1.4.1-050" "REQ-38214-6.1.4.1-051"]
def puschRule06Tp (cfg : PuschMcsCfg) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.cg true == some .qam256 && v.csOrCg, .field .table2)

/-- Rule 6 of clause 6.1.4.1. -/
def puschRule06 (cfg : PuschMcsCfg) (tp : Bool) (v : PuschView) : Bool × PuschMcsRule :=
  if tp then puschRule06Tp cfg v else puschRule06NoTp cfg v

/-- Rule 7 of clause 6.1.4.1 without transform precoding: `mcs-Table` of `configuredGrantConfig` is
`qam64LowSE` with CS-RNTI or a configured grant: Table 5.1.3.1-3. -/
@[req "REQ-38214-6.1.4.1-023" "REQ-38214-6.1.4.1-024" "REQ-38214-6.1.4.1-025" "REQ-38214-6.1.4.1-026"]
def puschRule07NoTp (cfg : PuschMcsCfg) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.cg false == some .qam64LowSE && v.csOrCg, .field (puschT3 false))

/-- Rule 7 of clause 6.1.4.1 with transform precoding: `mcs-TableTransformPrecoder` of
`configuredGrantConfig` is `qam64LowSE` with CS-RNTI or a configured grant: Table 6.1.4.1-2. -/
@[req "REQ-38214-6.1.4.1-052" "REQ-38214-6.1.4.1-053" "REQ-38214-6.1.4.1-054" "REQ-38214-6.1.4.1-055"]
def puschRule07Tp (cfg : PuschMcsCfg) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.cg true == some .qam64LowSE && v.csOrCg, .field (puschT3 true))

/-- Rule 7 of clause 6.1.4.1. -/
def puschRule07 (cfg : PuschMcsCfg) (tp : Bool) (v : PuschView) : Bool × PuschMcsRule :=
  if tp then puschRule07Tp cfg v else puschRule07NoTp cfg v

/-- Rule 8 of clause 6.1.4.1: a MsgA PUSCH takes `I_MCS` from `msgA-MCS` and Table 5.1.3.1-1 (6.1.4.1-1
with transform precoding). -/
@[req "REQ-38214-6.1.4.1-027" "REQ-38214-6.1.4.1-028" "REQ-38214-6.1.4.1-056" "REQ-38214-6.1.4.1-057"]
def puschRule08 (_cfg : PuschMcsCfg) (tp : Bool) (v : PuschView) : Bool × PuschMcsRule :=
  (v.msgA, .msgA (puschT1 tp))

/-- Rule 9 of clause 6.1.4.1 without transform precoding: PUSCH scheduled by a RAR UL grant with
repetition requested: the 2 LSBs of the MCS field (Table 6.1.4.1-3) and Table 5.1.3.1-1. -/
@[req "REQ-38214-6.1.4.1-029" "REQ-38214-6.1.4.1-030" "REQ-38214-6.1.4.1-031"]
def puschRule09NoTp (cfg : PuschMcsCfg) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.msg3RepetitionRequested && v.rar, .rarRepetition (puschT1 false))

/-- Rule 9 of clause 6.1.4.1 with transform precoding: the 2 LSBs of the MCS field (Table 6.1.4.1-3)
and Table 6.1.4.1-1. -/
@[req "REQ-38214-6.1.4.1-059" "REQ-38214-6.1.4.1-060" "REQ-38214-6.1.4.1-061"]
def puschRule09Tp (cfg : PuschMcsCfg) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.msg3RepetitionRequested && v.rar, .rarRepetition (puschT1 true))

/-- Rule 9 of clause 6.1.4.1. -/
def puschRule09 (cfg : PuschMcsCfg) (tp : Bool) (v : PuschView) : Bool × PuschMcsRule :=
  if tp then puschRule09Tp cfg v else puschRule09NoTp cfg v

/-- Rule 10 of clause 6.1.4.1 without transform precoding: PUSCH scheduled by DCI format 0_0 with
TC-RNTI with repetition requested: the 3 LSBs of the MCS field (Table 6.1.4.1-4) and Table
5.1.3.1-1. -/
@[req "REQ-38214-6.1.4.1-032" "REQ-38214-6.1.4.1-033" "REQ-38214-6.1.4.1-034"]
def puschRule10NoTp (cfg : PuschMcsCfg) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.msg3RepetitionRequested && v.tc00, .tcRntiRepetition (puschT1 false))

/-- Rule 10 of clause 6.1.4.1 with transform precoding: the 3 LSBs of the MCS field (Table 6.1.4.1-4)
and Table 6.1.4.1-1. -/
@[req "REQ-38214-6.1.4.1-062" "REQ-38214-6.1.4.1-063" "REQ-38214-6.1.4.1-064"]
def puschRule10Tp (cfg : PuschMcsCfg) (v : PuschView) : Bool × PuschMcsRule :=
  (cfg.msg3RepetitionRequested && v.tc00, .tcRntiRepetition (puschT1 true))

/-- Rule 10 of clause 6.1.4.1. -/
def puschRule10 (cfg : PuschMcsCfg) (tp : Bool) (v : PuschView) : Bool × PuschMcsRule :=
  if tp then puschRule10Tp cfg v else puschRule10NoTp cfg v

attribute [simp] PuschView.of puschT3 puschT1 PuschMcsCfg.dci02 PuschMcsCfg.tbl PuschMcsCfg.cg
  puschRule01 puschRule02 puschRule03 puschRule04 puschRule05 puschRule06 puschRule06NoTp
  puschRule06Tp puschRule07 puschRule07NoTp puschRule07Tp puschRule08 puschRule09 puschRule09NoTp
  puschRule09Tp puschRule10 puschRule10NoTp puschRule10Tp

/-- Rules of clause 6.1.4.1 in the order of the specification, for transform precoding disabled
(`tp = false`) or enabled (`tp = true`); the first rule that holds applies, otherwise Table 5.1.3.1-1
(`tp = false`) or Table 6.1.4.1-1 (`tp = true`). -/
@[req "REQ-38214-6.1.4.1-001" "REQ-38214-6.1.4.1-002" "REQ-38214-6.1.4.1-003" "REQ-38214-6.1.4.1-008"]
def puschRules (cfg : PuschMcsCfg) (tp : Bool) (src : PuschSource) : List (Bool × PuschMcsRule) :=
  let v := PuschView.of src
  [ puschRule01 cfg tp v, puschRule02 cfg tp v, puschRule03 cfg tp v, puschRule04 cfg tp v,
    puschRule05 cfg tp v, puschRule06 cfg tp v, puschRule07 cfg tp v, puschRule08 cfg tp v,
    puschRule09 cfg tp v, puschRule10 cfg tp v ]

/-- Clause 6.1.4.1: the table (and the source of `I_MCS`) of a PUSCH. -/
@[req "REQ-38214-6.1.4.1-035" "REQ-38214-6.1.4.1-036" "REQ-38214-6.1.4.1-065" "REQ-38214-6.1.4.1-066"]
def puschMcsSelect (cfg : PuschMcsCfg) (tp : Bool) (src : PuschSource) : PuschMcsRule :=
  match (puschRules cfg tp src).find? (·.1) with
  | some r => r.2
  | none => .field (if tp then .tp1 else .table1)

/-- `q` of the transform precoding tables: 1 if `tp-pi2BPSK` is configured, else 2; always 2 for the
MsgA PUSCH and for Msg3 (re)transmissions using Table 6.1.4.1-1. -/
@[req "REQ-38214-6.1.4.1-058" "REQ-38214-6.1.4.1-067" "REQ-38214-6.1.4.1-069"]
def puschQ (tpPi2Bpsk : Bool) (msgAOrMsg3 : Bool) : Nat :=
  if tpPi2Bpsk && !msgAOrMsg3 then 1 else 2

/-- `q` is 1 or 2. -/
theorem puschQ_mem (a b : Bool) : puschQ a b = 1 ∨ puschQ a b = 2 := by
  unfold puschQ; split <;> simp

/-- The table of a PUSCH with transform precoding disabled is one of the three tables 5.1.3.1-x. -/
theorem pusch_no_tp_tables (cfg : PuschMcsCfg) (src : PuschSource) :
    ∃ t, puschMcsSelect cfg false src ∈ [PuschMcsRule.field t, .msgA t, .rarRepetition t,
      .tcRntiRepetition t] ∧ (t = .table1 ∨ t = .table2 ∨ t = .table3) := by
  unfold puschMcsSelect
  split
  · rename_i r hr
    have hm : r ∈ puschRules cfg false src := List.mem_of_find?_eq_some hr
    unfold puschRules at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact ⟨.table1, by simp⟩

/-- With transform precoding the only tables are 5.1.3.1-2 (256QAM), 6.1.4.1-1 and 6.1.4.1-2: the
64QAM tables 5.1.3.1-1 and 5.1.3.1-3 are never used. -/
theorem pusch_tp_tables (cfg : PuschMcsCfg) (src : PuschSource) :
    ∃ t, puschMcsSelect cfg true src ∈ [PuschMcsRule.field t, .msgA t, .rarRepetition t,
      .tcRntiRepetition t] ∧ (t = .tp1 ∨ t = .tp2 ∨ t = .table2) := by
  unfold puschMcsSelect
  split
  · rename_i r hr
    have hm : r ∈ puschRules cfg true src := List.mem_of_find?_eq_some hr
    unfold puschRules at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · exact ⟨.tp1, by simp⟩

/-- Without configuration, a PUSCH uses Table 5.1.3.1-1 (no transform precoding) or Table 6.1.4.1-1
(transform precoding). -/
theorem pusch_default (tp : Bool) (src : PuschSource) :
    puschMcsSelect {} tp src = (match src with
      | .msgA => .msgA (if tp then .tp1 else .table1)
      | _ => .field (if tp then .tp1 else .table1)) := by
  unfold puschMcsSelect puschRules
  cases src <;> cases tp <;> simp

/-- The `cp`-th value of `mcs-Msg3-Repetitions` if configured, else the codepoint itself. -/
def msg3RepEntry (cfg : Option (List Nat)) (cp : Nat) : Option Nat :=
  match cfg with
  | some l => l[cp]?
  | none => some cp

/-- Table 6.1.4.1-3: MCS index of a Msg3 repetition request from the 2 LSBs of the MCS field of the
RAR UL grant (codepoints 00 to 11). -/
@[req "REQ-38214-6.1.4.1-115" "REQ-38214-6.1.4.1-116" "REQ-38214-6.1.4.1-117" "REQ-38214-6.1.4.1-118"]
def msg3RepMcsRar (cfg : Option (List Nat)) (cp : Nat) : Option Nat :=
  if cp < 4 then msg3RepEntry cfg cp else none

/-- Table 6.1.4.1-4, codepoints 000 to 011: MCS index of a Msg3 repetition request from the 3 LSBs of
the MCS field of DCI format 0_0 with TC-RNTI. -/
@[req "REQ-38214-6.1.4.1-122" "REQ-38214-6.1.4.1-123" "REQ-38214-6.1.4.1-124" "REQ-38214-6.1.4.1-125"]
def msg3RepMcsTcLow (cfg : Option (List Nat)) (cp : Nat) : Option Nat :=
  if cp < 4 then msg3RepEntry cfg cp else none

/-- Table 6.1.4.1-4, codepoints 100 to 111: MCS index of a Msg3 repetition request from the 3 LSBs of
the MCS field of DCI format 0_0 with TC-RNTI. -/
@[req "REQ-38214-6.1.4.1-126" "REQ-38214-6.1.4.1-127" "REQ-38214-6.1.4.1-128" "REQ-38214-6.1.4.1-129"]
def msg3RepMcsTcHigh (cfg : Option (List Nat)) (cp : Nat) : Option Nat :=
  if 4 ≤ cp ∧ cp < 8 then msg3RepEntry cfg cp else none

/-- MCS index of a Msg3 repetition request (Tables 6.1.4.1-3 and 6.1.4.1-4): the `cp`-th value of
`mcs-Msg3-Repetitions` if configured, else the codepoint itself; `width` is 2 (RAR UL grant) or 3
(DCI format 0_0 with TC-RNTI) bits. `none` for a codepoint out of range. -/
@[req "REQ-38214-6.1.4.1-030" "REQ-38214-6.1.4.1-033" "REQ-38214-6.1.4.1-060" "REQ-38214-6.1.4.1-063"]
def msg3RepMcs (cfg : Option (List Nat)) (width cp : Nat) : Option Nat :=
  if cp < 2 ^ width then msg3RepEntry cfg cp else none

/-- For 2 bits the result is given by the rows of Table 6.1.4.1-3. -/
theorem msg3RepMcs_rar (cfg : Option (List Nat)) (cp : Nat) :
    msg3RepMcs cfg 2 cp = msg3RepMcsRar cfg cp := by
  simp [msg3RepMcs, msg3RepMcsRar]

/-- For 3 bits the result is given by the rows of Table 6.1.4.1-4. -/
theorem msg3RepMcs_tc (cfg : Option (List Nat)) (cp : Nat) :
    msg3RepMcs cfg 3 cp = (msg3RepMcsTcLow cfg cp).or (msg3RepMcsTcHigh cfg cp) := by
  unfold msg3RepMcs msg3RepMcsTcLow msg3RepMcsTcHigh
  by_cases h1 : cp < 4
  · have h2 : cp < 2 ^ 3 := by omega
    have h3 : ¬ 4 ≤ cp := by omega
    simp [h1, h2, h3]
  · by_cases h2 : cp < 2 ^ 3
    · have : cp < 8 := by omega
      simp [h1, this]
    · have : ¬ cp < 8 := by omega
      simp [h1, h2]

/-- Without `mcs-Msg3-Repetitions` the MCS index is the codepoint. -/
theorem msg3RepMcs_default (width cp : Nat) (h : cp < 2 ^ width) :
    msg3RepMcs none width cp = some cp := by
  simp [msg3RepMcs, msg3RepEntry, h]

end FiveGLean.TS38214
