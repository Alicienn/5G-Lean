/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clauses 5.4 and 5.5: CSI computation time and cross-carrier PDSCH timing

* The CSI computation delay requirements `(Z, Z')` (Tables 5.4-1 and 5.4-2), the
  choice of the requirement for a report and what the UE may do when the timing is
  not met.
* The minimum number of PDCCH symbols `N_pdsch` before a PDSCH on another
  carrier with another subcarrier spacing (clause 5.5).
-/

namespace FiveGLean.TS38214

/-! ### Tables 5.4-1 and 5.4-2 -/

/-- Table 5.4-1: `(Z_1, Z'_1)` for `μ ∈ {0, 1, 2, 3}`. -/
@[req "REQ-38214-5.4-033"]
def csiDelay1 : Nat → Option (Nat × Nat)
  | 0 => some (10, 8)
  | 1 => some (13, 11)
  | 2 => some (25, 21)
  | 3 => some (43, 36)
  | _ => none

/-- The UE capabilities that enter Table 5.4-2: `X_μ` (`beamReportTiming`) and
`KB_l` (`beamSwitchTiming`). -/
structure BeamTimings where
  x : Nat → Nat
  kb1 : Nat := 0
  kb2 : Nat := 0
  kb3 : Nat := 0
  kb4 : Nat := 0

/-- Table 5.4-2, first two columns: `(Z_1, Z'_1)`. -/
def csiDelay2z1 : Nat → Option (Nat × Nat)
  | 0 => some (22, 16)
  | 1 => some (33, 30)
  | 2 => some (44, 42)
  | 3 => some (97, 85)
  | 5 => some (388, 340)
  | 6 => some (776, 680)
  | _ => none

/-- Table 5.4-2: `(Z_2, Z'_2)`. -/
def csiDelay2z2 : Nat → Option (Nat × Nat)
  | 0 => some (40, 37)
  | 1 => some (72, 69)
  | 2 => some (141, 140)
  | 3 => some (152, 140)
  | 5 => some (608, 560)
  | 6 => some (1216, 1120)
  | _ => none

/-- Table 5.4-2: `(Z_3, Z'_3)`, with `Z'_3 = X_μ`. -/
def csiDelay2z3 (b : BeamTimings) : Nat → Option (Nat × Nat)
  | 0 => some (22, b.x 0)
  | 1 => some (33, b.x 1)
  | 2 => some (min 44 (b.x 2 + b.kb1), b.x 2)
  | 3 => some (min 97 (b.x 3 + b.kb2), b.x 3)
  | 5 => some (min 388 (b.x 5 + b.kb3), b.x 5)
  | 6 => some (min 776 (b.x 6 + b.kb4), b.x 6)
  | _ => none

/-- The classes of CSI reports of clause 5.4 that pick a column of the tables. -/
inductive CsiDelayClass where
  /-- Single wideband report without PUSCH data, `L = 0` CPUs, at most 4 ports,
  one resource, no CRI, Type I single panel or `cri-RI-CQI`, `μ ≤ 3`. -/
  | fastSingle
  /-- Wideband, at most 4 ports, one resource, no CRI, Type I single panel or
  `cri-RI-CQI`. -/
  | narrowPorts
  /-- L1-SINR report quantities. -/
  | sinr
  /-- L1-RSRP, L1-SRS-RSRP, CLI and LTM or event triggered reports. -/
  | beam
  /-- The predicted beam report quantities of Release 19: `Z_3 + d`. -/
  | beamPredicted (d d' : Nat)
  /-- Type II CJT codebooks with more than one TRP resource. -/
  | typeIICjt (doubled : Bool)
  /-- A list of sub-configurations. -/
  | subConfigs
  /-- Everything else. -/
  | other
  deriving DecidableEq, Repr

/-- `(Z(m), Z'(m))` of one report, with `μ` the smallest of the PDCCH, CSI-RS and
UL subcarrier spacings. -/
@[req "REQ-38214-5.4-013" "REQ-38214-5.4-014" "REQ-38214-5.4-015" "REQ-38214-5.4-016"]
def csiDelayOf (b : BeamTimings) (mu : Nat) : CsiDelayClass → Option (Nat × Nat)
  | .fastSingle => csiDelay1 mu
  | .narrowPorts => csiDelay2z1 mu
  | .sinr => csiDelay2z1 mu
  | .beam => csiDelay2z3 b mu
  | .beamPredicted d d' => (csiDelay2z3 b mu).map fun p => (p.1 + d, p.2 + d')
  | .typeIICjt doubled =>
    (csiDelay2z2 mu).map fun p => if doubled then (p.1 + p.2, 2 * p.2) else p
  | .subConfigs => csiDelay2z2 mu
  | .other => csiDelay2z2 mu

/-- Beam reports use `(Z_3, Z'_3)`, predicted ones `(Z_3 + d, Z'_3 + d')`; reports
of Type II CJT use `(Z_2, Z'_2)` or `(Z_2 + Z'_2, 2 Z'_2)`. -/
@[req "REQ-38214-5.4-017" "REQ-38214-5.4-018" "REQ-38214-5.4-019" "REQ-38214-5.4-031"]
theorem csiDelayOf_beam (b : BeamTimings) (mu d d' : Nat) :
    csiDelayOf b mu (.beamPredicted d d') =
      (csiDelayOf b mu .beam).map (fun p => (p.1 + d, p.2 + d')) := rfl

/-- With a list of sub-configurations only `(Z_2, Z'_2)` of Table 5.4-2 applies. -/
@[req "REQ-38214-5.4-057"]
theorem csiDelayOf_subConfigs (b : BeamTimings) (mu : Nat) :
    csiDelayOf b mu .subConfigs = csiDelay2z2 mu := rfl

/-- The `μ` of the tables: the smallest of the three spacings. -/
@[req "REQ-38214-5.4-032"]
def csiDelayMu (pdcch csiRs ul : Nat) : Nat := min pdcch (min csiRs ul)

/-- `Z = max_m Z(m)` and `Z' = max_m Z'(m)` over the updated reports. -/
@[req "REQ-38214-5.4-012" "REQ-38214-5.4-013"]
def csiDelayTotal (reports : List (Nat × Nat)) : Nat × Nat :=
  reports.foldl (fun a r => (max a.1 r.1, max a.2 r.2)) (0, 0)

/-! ### Doppler, Release 19 and other adjustments of `(Z_2, Z'_2)` -/

/-- Additional symbols of the Doppler codebooks with aperiodic CSI-RS:
`(Z_2 + 14 (K − 1) m + t, Z'_2 + t)`. -/
@[req "REQ-38214-5.4-020"]
def dopplerAperiodicDelay (z : Nat × Nat) (k m t : Nat) : Nat × Nat :=
  (z.1 + 14 * (k - 1) * m + t, z.2 + t)

/-- With periodic or semi-persistent CSI-RS, `w = 56 (K_P − 1)` or `56 K_P`
symbols by capability: `(Z_2 + w + t, Z'_2 + t)`. -/
@[req "REQ-38214-5.4-021"]
def dopplerPeriodicDelay (z : Nat × Nat) (kp t : Nat) (fullW : Bool) : Nat × Nat :=
  let w := if fullW then 56 * kp else 56 * (kp - 1)
  (z.1 + w + t, z.2 + t)

/-- With `N_4 > 1` the UE may report the capability that also adds `Z'_2`:
`(… + Z'_2, 2 Z'_2 + t)`. -/
@[req "REQ-38214-5.4-022" "REQ-38214-5.4-023"]
def dopplerN4Delay (base : Nat × Nat) (z' t : Nat) (extended : Bool) : Nat × Nat :=
  if extended then (base.1 + z', 2 * z' + t) else base

/-- With the Release 19 codebooks: `(Z_2, Z'_2)`, or both scaled by `⌈P / 32⌉`. -/
@[req "REQ-38214-5.4-024"]
def rel19PortDelay (z : Nat × Nat) (ports : Nat) (capability2 : Bool) : Nat × Nat :=
  if capability2 then (z.1 * ((ports + 31) / 32), z.2 * ((ports + 31) / 32)) else z

/-- With sub-configurations of `typeI-SinglePanel-r19` the scaling is
`s = ⌈max(Σ_i P_i, P) / 32⌉`, applied with the second capability. -/
@[req "REQ-38214-5.4-058"]
def rel19SubConfigDelay (z : Nat × Nat) (subPorts : List Nat) (ports : Nat)
    (capability2 : Bool) : Nat × Nat :=
  rel19PortDelay z (max subPorts.sum ports) capability2

/-- Sub-configurations never shorten the computation time. -/
theorem rel19PortDelay_le_subConfig (z : Nat × Nat) (subPorts : List Nat) (ports : Nat)
    (capability2 : Bool) :
    (rel19PortDelay z ports capability2).1 ≤
      (rel19SubConfigDelay z subPorts ports capability2).1 := by
  unfold rel19SubConfigDelay rel19PortDelay
  split
  · exact Nat.mul_le_mul_left _
      (Nat.div_le_div_right (Nat.add_le_add_right (Nat.le_max_right _ _) _))
  · exact Nat.le_refl _

/-- Release 19 Doppler codebook with `N_4 = 1` and aperiodic resource groups. -/
@[req "REQ-38214-5.4-025"]
def rel19DopplerAperiodic (z : Nat × Nat) (kDopp m : Nat) : Nat × Nat :=
  (z.1 + 14 * (kDopp - 1) * m, z.2)

/-- With periodic or semi-persistent resources: `(Z_2 + w, Z'_2)`. -/
@[req "REQ-38214-5.4-026"]
def rel19DopplerPeriodic (z : Nat × Nat) (kp : Nat) (fullW : Bool) : Nat × Nat :=
  (z.1 + if fullW then 56 * kp else 56 * (kp - 1), z.2)

/-- With `N_4 > 1`, the extended capability adds `Z'_2` and doubles `Z'_2`. -/
@[req "REQ-38214-5.4-027" "REQ-38214-5.4-028"]
def rel19DopplerN4 (base : Nat × Nat) (z' : Nat) (extended : Bool) : Nat × Nat :=
  if extended then (base.1 + z', 2 * z') else base

/-- `valueOfM` with Type I single panel or Type II: `(2 Z_2, 2 Z'_2)`. -/
@[req "REQ-38214-5.4-029"]
def valueOfMDelay (z : Nat × Nat) : Nat × Nat := (2 * z.1, 2 * z.2)

/-- Joint trigger of `cjtc-Dd` and Type II CJT: the relaxation `D_relax`, on its
own or with `Z'_2` added. -/
@[req "REQ-38214-5.4-030"]
def jointCjtDelay (z : Nat × Nat) (dRelax : Nat) (extended : Bool) : Nat × Nat :=
  if extended then (z.1 + z.2 + dRelax, 2 * z.2 + dRelax) else (z.1 + dRelax, z.2 + dRelax)

/-- With SBFD, when CSI-RS overlaps two DL subbands, `Z` and `Z'` may double
(subject to capability). -/
@[req "REQ-38214-5.4-059"]
def sbfdDelay (z : Nat × Nat) (twoSubbands capable : Bool) : Nat × Nat :=
  if twoSubbands && capable then (2 * z.1, 2 * z.2) else z

/-! ### Validity of triggered reports (clause 5.4) -/

/-- Timing of one triggered report: the first symbols of the report start and the
reference symbols `Z_ref`, `Z'_ref(n)`. -/
structure CsiTimingCheck where
  reportStart : Nat
  zRef : Nat
  zPrimeRef : Nat
  deriving Repr

/-- `Z_ref` is the first UL symbol with CP starting after the triggering PDCCH
(its later candidate with two candidates), `Z'_ref` after the last aperiodic
CSI-RS or CSI-IM used: given the end times and the symbol length. -/
@[req "REQ-38214-5.4-004" "REQ-38214-5.4-011"]
def nextSymbolAfter (endTimes : List Nat) (symbolStart : Nat → Nat) (symbols : List Nat) :
    Option Nat :=
  let last := endTimes.max?.getD 0
  symbols.find? fun s => decide (last < symbolStart s)

/-- The UE provides a valid report when the report starts no earlier than both
`Z_ref` and `Z'_ref(n)`. -/
@[req "REQ-38214-5.4-001" "REQ-38214-5.4-002" "REQ-38214-5.4-003"]
def csiReportValid (c : CsiTimingCheck) : Bool :=
  decide (c.zRef ≤ c.reportStart) && decide (c.zPrimeRef ≤ c.reportStart)

/-- The UE may ignore the scheduling DCI when the start is before `Z_ref` with no
HARQ-ACK or transport block on the PUSCH, or before `Z'_ref` with a single
report and nothing else; otherwise it need not update the CSI. -/
@[req "REQ-38214-5.4-006" "REQ-38214-5.4-007" "REQ-38214-5.4-008" "REQ-38214-5.4-009"]
def mayIgnoreDci (c : CsiTimingCheck) (numReports : Nat) (hasData : Bool) : Bool :=
  !hasData && (decide (c.reportStart < c.zRef) ||
    (decide (c.reportStart < c.zPrimeRef) && numReports == 1))

/-- A report that is late but whose DCI is not ignored need not be updated. -/
@[req "REQ-38214-5.4-010"]
def mayNotUpdate (c : CsiTimingCheck) (numReports : Nat) (hasData : Bool) : Bool :=
  !csiReportValid c && !mayIgnoreDci c numReports hasData

/-- A valid report is never skipped and its DCI is never ignored. -/
theorem valid_not_ignored (c : CsiTimingCheck) (n : Nat) (d : Bool)
    (h : csiReportValid c = true) : mayIgnoreDci c n d = false ∧ mayNotUpdate c n d = false := by
  simp only [csiReportValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : ¬ c.reportStart < c.zRef := by omega
  have h2 : ¬ c.reportStart < c.zPrimeRef := by omega
  have hv : csiReportValid c = true := by simp [csiReportValid, h.1, h.2]
  exact ⟨by simp [mayIgnoreDci, h1, h2], by simp [mayNotUpdate, hv]⟩

/-- A PUSCH overlapping a PUCCH or PUSCH multiplexes the CSI according to TS
38.213 clause 9.2.5 and clause 5.2.5; otherwise the CSI goes on the indicated
PUSCH. -/
@[req "REQ-38214-5.4-005"]
def csiOnIndicatedPusch (overlapsUplink : Bool) : Bool := !overlapsUplink

/-! ### PDSCH on another carrier (clause 5.5) -/

/-- The rule applies when the scheduling PDCCH and the PDSCH are on carriers of
different subcarrier spacings. -/
@[req "REQ-38214-5.5-001"]
def crossNumerology (muPdcch muPdsch : Nat) : Bool := muPdcch != muPdsch

/-- Table 5.5-1: `N_pdsch` PDCCH symbols. -/
@[req "REQ-38214-5.5-007" "REQ-38214-5.5-008" "REQ-38214-5.5-009" "REQ-38214-5.5-010"]
def nPdschLow : Nat → Option Nat
  | 0 => some 4
  | 1 => some 5
  | 2 => some 10
  | 3 => some 14
  | _ => none

/-- Table 5.5-1, rows `μ_PDCCH` 5 and 6. -/
@[req "REQ-38214-5.5-011" "REQ-38214-5.5-012"]
def nPdsch (mu : Nat) : Option Nat :=
  match mu with
  | 5 => some 56
  | 6 => some 112
  | m => nPdschLow m

/-- With `μ_PDCCH < μ_PDSCH`, the PDSCH starts no earlier than the first symbol of
the first PDSCH slot starting `N_pdsch` PDCCH symbols after the PDCCH end. Times
in a common unit; `slotStarts` are the PDSCH slot starts in increasing order. -/
@[req "REQ-38214-5.5-002"]
def earliestPdschLowPdcch (pdcchEnd n symLen : Nat) (slotStarts : List Nat) : Option Nat :=
  slotStarts.find? fun s => decide (pdcchEnd + n * symLen ≤ s)

/-- With `μ_PDCCH > μ_PDSCH`, the first PDSCH symbol itself must be at least
`N_pdsch` PDCCH symbols after the PDCCH. -/
@[req "REQ-38214-5.5-003"]
def pdschExpectedHighPdcch (pdcchEnd n symLen pdschStart : Nat) : Bool :=
  decide (pdcchEnd + n * symLen ≤ pdschStart)

/-- With two PDCCH candidates the later end is used. -/
@[req "REQ-38214-5.5-004"]
def pdcchEndForNpdsch (ends : List Nat) : Nat := ends.max?.getD 0

/-! ### Checks -/

#guard csiDelay1 1 = some (13, 11)
#guard csiDelayTotal [(10, 8), (33, 30), (22, 16)] = (33, 30)
#guard (csiDelay2z3 { x := fun _ => 14, kb1 := 4 } 2) = some (18, 14)
#guard nPdsch 6 = some 112

end FiveGLean.TS38214
