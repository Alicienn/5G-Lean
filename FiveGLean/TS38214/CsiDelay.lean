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

/-- The `μ` of the tables: the smallest of the three spacings. -/
@[req "REQ-38214-5.4-032"]
def csiDelayMu (pdcch csiRs ul : Nat) : Nat := min pdcch (min csiRs ul)

/-- `Z = max_m Z(m)` and `Z' = max_m Z'(m)` over the updated reports. -/
@[req "REQ-38214-5.4-013"]
def csiDelayTotal (reports : List (Nat × Nat)) : Nat × Nat :=
  reports.foldl (fun a r => (max a.1 r.1, max a.2 r.2)) (0, 0)

/-! ### The requirement of one report -/

/-- The `codebookType` values that select a requirement of clause 5.4. -/
inductive CsiDelayCodebook where
  | typeISinglePanel | typeIIR16 | typeIICjtR18 | typeIICjtPortSelectionR18
  | typeIIDopplerR18 | typeIIDopplerPortSelectionR18 | typeISinglePanelR19 | typeIMultiPanelR19
  | eTypeIIR19 | valueOfNR19 | typeIIDopplerR19 | other
  deriving DecidableEq, Repr

/-- The report quantities that select a requirement of clause 5.4. -/
inductive CsiDelayQuantity where
  | criRiCqi
  | criRiPmiCqi
  /-- `ssb-Index-SINR`, `cri-SINR` and their `-Index` variants. -/
  | sinr
  /-- `cri-RSRP`, `ssb-Index-RSRP`, their `-Index` variants, `L1-SRS-RSRP`, `L1-CLI-RSSI` and
  `rs-pai-r19`. -/
  | l1Measurement
  /-- `reportQuantity-r19` set to `p-CRI-r19`, `p-CRI-RSRP-r19` or `p-SSB-Index-r19`. -/
  | predictedBeam
  | cjtcDd
  | other
  deriving DecidableEq, Repr

/-- What clause 5.4 reads of one triggered report and its trigger. -/
structure CsiDelayReport where
  muPdcch : Nat
  muCsiRs : Nat
  muUl : Nat
  /-- The PUSCH of the trigger carries a transport block, HARQ-ACK or both. -/
  puschDataOrAck : Bool := false
  /-- `L`, the CPUs occupied when the report is triggered. -/
  occupiedCpus : Nat := 0
  singleCsi : Bool := true
  wideband : Bool := true
  /-- `P`, the CSI-RS ports across the resources for channel measurement. -/
  ports : Nat
  resources : Nat := 1
  criReported : Bool := false
  codebook : CsiDelayCodebook := .other
  quantity : CsiDelayQuantity := .other
  /-- Configured with `ltm-CSI-ReportConfig` for L1-RSRP measurement. -/
  ltmL1Rsrp : Bool := false
  eventTypeUeInitiated : Bool := false
  /-- `N_TRP`, the resources of the CJT channel measurement resource set. -/
  trpResources : Nat := 1
  n4 : Nat := 1
  aperiodicCsiRs : Bool := true
  /-- `K` CSI-RS resources, or `K_DOPP` resource groups. -/
  k : Nat := 1
  m : Nat := 0
  kp : Nat := 1
  /-- `csi-InferencePrediction-r19` is configured. -/
  inferencePrediction : Bool := false
  valueOfM : Bool := false
  /-- A `cjtc-Dd` report and a `cri-RI-PMI-CQI` report with `typeII-CJT-r18` are jointly
  triggered. -/
  jointCjtTrigger : Bool := false
  /-- The ports `P_i` of the sub-configurations, if the report has a list of them. -/
  subPorts : Option (List Nat) := none

/-- The UE capabilities that enter the requirement. -/
structure CsiDelayCapability where
  beam : BeamTimings
  predictedD : Nat := 0
  predictedD' : Nat := 0
  t : Nat := 0
  /-- The UE reports the alternative that also adds `Z'_2`. -/
  addsZPrime : Bool := false
  /-- `w = 56 K_P` rather than `56 (K_P − 1)`. -/
  fullW : Bool := false
  /-- Capability 2 of the Release 19 codebooks: scaling with the number of ports. -/
  portScaling : Bool := false
  /-- `D_relax = d_relax` rather than 0. -/
  relaxes : Bool := false
  dRelax : Nat := 0

/-- The `μ` of the tables for a report. -/
def CsiDelayReport.mu (r : CsiDelayReport) : Nat := csiDelayMu r.muPdcch r.muCsiRs r.muUl

/-- Wideband CSI of at most 4 ports in a single resource without CRI report, with `codebookType`
'typeI-SinglePanel' or `reportQuantity` 'cri-RI-CQI'. -/
def CsiDelayReport.narrowWideband (r : CsiDelayReport) : Bool :=
  r.wideband && decide (r.ports ≤ 4) && r.resources == 1 && !r.criReported &&
    (r.codebook == .typeISinglePanel || r.quantity == .criRiCqi)

/-- `(Z_1, Z'_1)` of Table 5.4-1: all the spacings at most `μ = 3`, triggered without a PUSCH
with a transport block or HARQ-ACK while no CPU is occupied, a single narrow wideband CSI. -/
@[req "REQ-38214-5.4-014"]
def fastSingleDelay (r : CsiDelayReport) : Option (Nat × Nat) :=
  if decide (max r.muPdcch (max r.muCsiRs r.muUl) ≤ 3) && !r.puschDataOrAck &&
      r.occupiedCpus == 0 && r.singleCsi && r.narrowWideband then csiDelay1 r.mu else none

/-- `(Z_1, Z'_1)` of Table 5.4-2: a narrow wideband CSI, or a wideband L1-SINR report. -/
@[req "REQ-38214-5.4-015" "REQ-38214-5.4-016"]
def widebandZ1Delay (r : CsiDelayReport) : Option (Nat × Nat) :=
  if r.narrowWideband || (r.wideband && r.quantity == .sinr) then csiDelay2z1 r.mu else none

/-- `(Z_3, Z'_3)` of Table 5.4-2 for L1 measurement reports, LTM L1-RSRP reports and UE-initiated
ones; `(Z_3 + d, Z'_3 + d')` for the predicted beam quantities of Release 19. -/
@[req "REQ-38214-5.4-017" "REQ-38214-5.4-018"]
def beamDelay (r : CsiDelayReport) (c : CsiDelayCapability) : Option (Nat × Nat) :=
  if r.quantity == .predictedBeam then
    (csiDelay2z3 c.beam r.mu).map fun p => (p.1 + c.predictedD, p.2 + c.predictedD')
  else if r.quantity == .l1Measurement || r.ltmL1Rsrp || r.eventTypeUeInitiated then
    csiDelay2z3 c.beam r.mu
  else none

/-- Type II CJT with `1 < N_TRP ≤ 4`: `(Z_2, Z'_2)` or `(Z_2 + Z'_2, 2 Z'_2)` by capability. -/
@[req "REQ-38214-5.4-019"]
def cjtDelay (r : CsiDelayReport) (c : CsiDelayCapability) : Option (Nat × Nat) :=
  if (r.codebook == .typeIICjtR18 || r.codebook == .typeIICjtPortSelectionR18) &&
      decide (1 < r.trpResources ∧ r.trpResources ≤ 4) then
    (csiDelay2z2 r.mu).map fun p => if c.addsZPrime then (p.1 + p.2, 2 * p.2) else p
  else none

/-- `w = 56 (K_P − 1)` or `56 K_P` symbols by capability. -/
def dopplerW (kp : Nat) (fullW : Bool) : Nat := if fullW then 56 * kp else 56 * (kp - 1)

/-- Release 18 Doppler codebooks: `(Z_2 + 14 (K − 1) m + t, Z'_2 + t)` with aperiodic CSI-RS,
`(Z_2 + w + t, Z'_2 + t)` with a single periodic or semi-persistent resource and
`K_P ∈ {1, 2, 4}`; `t` is 0 unless `csi-InferencePrediction-r19` is configured. -/
def rel18DopplerBase (r : CsiDelayReport) (c : CsiDelayCapability) (z : Nat × Nat) :
    Option (Nat × Nat) :=
  let t := if r.inferencePrediction then c.t else 0
  if r.aperiodicCsiRs then some (z.1 + 14 * (r.k - 1) * r.m + t, z.2 + t)
  else if r.resources == 1 && [1, 2, 4].contains r.kp then
    some (z.1 + dopplerW r.kp c.fullW + t, z.2 + t)
  else none

/-- `N_4 = 1` with 'typeII-Doppler-r18' or its port selection variant. -/
@[req "REQ-38214-5.4-020" "REQ-38214-5.4-021"]
def rel18DopplerDelay (r : CsiDelayReport) (c : CsiDelayCapability) : Option (Nat × Nat) :=
  if (r.codebook == .typeIIDopplerR18 || r.codebook == .typeIIDopplerPortSelectionR18) &&
      r.n4 == 1 then (csiDelay2z2 r.mu).bind (rel18DopplerBase r c)
  else none

/-- `N_4 > 1` with 'typeII-Doppler-r18': as for `N_4 = 1`, or by capability with `Z'_2` added:
`(… + Z'_2 + t, 2 Z'_2 + t)`. -/
@[req "REQ-38214-5.4-022" "REQ-38214-5.4-023"]
def rel18DopplerN4Delay (r : CsiDelayReport) (c : CsiDelayCapability) : Option (Nat × Nat) :=
  if r.codebook == .typeIIDopplerR18 && decide (1 < r.n4) then
    (csiDelay2z2 r.mu).bind fun z => (rel18DopplerBase r c z).map fun b =>
      if c.addsZPrime then
        (b.1 + z.2, 2 * z.2 + if r.inferencePrediction then c.t else 0)
      else b
  else none

/-- `⌈P / 32⌉`, the scaling of the second Release 19 capability. -/
def rel19Scaling (ports : Nat) : Nat := (ports + 31) / 32

/-- 'typeI-SinglePanel-r19', 'typeI-MultiPanel-r19', 'eTypeII-r19' and 'valueOfN-r19':
`(Z_2, Z'_2)` with capability 1, both times `⌈P / 32⌉` with capability 2. -/
@[req "REQ-38214-5.4-024"]
def rel19Delay (r : CsiDelayReport) (c : CsiDelayCapability) : Option (Nat × Nat) :=
  if r.codebook == .typeISinglePanelR19 || r.codebook == .typeIMultiPanelR19 ||
      r.codebook == .eTypeIIR19 || r.codebook == .valueOfNR19 then
    (csiDelay2z2 r.mu).map fun p =>
      if c.portScaling then (p.1 * rel19Scaling r.ports, p.2 * rel19Scaling r.ports) else p
  else none

/-- The Release 19 Doppler codebook: `Z_2` grows by `14 (K_DOPP − 1) m` with aperiodic resource
groups, by `w` with periodic or semi-persistent CSI-RS and `K_P ∈ {1, 2, 4}`. -/
def rel19DopplerBase (r : CsiDelayReport) (c : CsiDelayCapability) (z : Nat × Nat) :
    Option (Nat × Nat) :=
  if r.aperiodicCsiRs then some (z.1 + 14 * (r.k - 1) * r.m, z.2)
  else if [1, 2, 4].contains r.kp then some (z.1 + dopplerW r.kp c.fullW, z.2)
  else none

/-- `N_4 = 1` with 'typeII-Doppler-r19'. -/
@[req "REQ-38214-5.4-025" "REQ-38214-5.4-026"]
def rel19DopplerDelay (r : CsiDelayReport) (c : CsiDelayCapability) : Option (Nat × Nat) :=
  if r.codebook == .typeIIDopplerR19 && r.n4 == 1 then
    (csiDelay2z2 r.mu).bind (rel19DopplerBase r c)
  else none

/-- `N_4 > 1` with 'typeII-Doppler-r19': by capability also `(… + Z'_2, 2 Z'_2)`. -/
@[req "REQ-38214-5.4-027" "REQ-38214-5.4-028"]
def rel19DopplerN4Delay (r : CsiDelayReport) (c : CsiDelayCapability) : Option (Nat × Nat) :=
  if r.codebook == .typeIIDopplerR19 && decide (1 < r.n4) then
    (csiDelay2z2 r.mu).bind fun z => (rel19DopplerBase r c z).map fun b =>
      if c.addsZPrime then (b.1 + z.2, 2 * z.2) else b
  else none

/-- `valueOfM` with 'typeI-SinglePanel' or 'typeII-r16': `(2 Z_2, 2 Z'_2)`. -/
@[req "REQ-38214-5.4-029"]
def valueOfMDelay (r : CsiDelayReport) : Option (Nat × Nat) :=
  if r.valueOfM && (r.codebook == .typeISinglePanel || r.codebook == .typeIIR16) then
    (csiDelay2z2 r.mu).map fun p => (2 * p.1, 2 * p.2)
  else none

/-- Joint trigger of `cjtc-Dd` and Type II CJT: `(Z_2 + D_relax, Z'_2 + D_relax)` or
`(Z_2 + Z'_2 + D_relax, 2 Z'_2 + D_relax)` by capability, `D_relax ∈ {0, d_relax}`. -/
@[req "REQ-38214-5.4-030"]
def jointCjtDelay (r : CsiDelayReport) (c : CsiDelayCapability) : Option (Nat × Nat) :=
  if r.jointCjtTrigger && (r.quantity == .cjtcDd ||
      (r.quantity == .criRiPmiCqi && r.codebook == .typeIICjtR18)) then
    let d := if c.relaxes then c.dRelax else 0
    (csiDelay2z2 r.mu).map fun p =>
      if c.addsZPrime then (p.1 + p.2 + d, 2 * p.2 + d) else (p.1 + d, p.2 + d)
  else none

/-- A report with a list of sub-configurations uses only `(Z_2, Z'_2)` of Table 5.4-2; with
'typeI-SinglePanel-r19' and the second capability both are scaled by
`s = ⌈max(Σ_i P_i, P) / 32⌉`. -/
@[req "REQ-38214-5.4-057" "REQ-38214-5.4-058"]
def subConfigCsiDelay (r : CsiDelayReport) (c : CsiDelayCapability) (subPorts : List Nat) :
    Option (Nat × Nat) :=
  (csiDelay2z2 r.mu).map fun p =>
    if r.codebook == .typeISinglePanelR19 && c.portScaling then
      (p.1 * rel19Scaling (max subPorts.sum r.ports), p.2 * rel19Scaling (max subPorts.sum r.ports))
    else p

/-- `(Z(m), Z'(m))` of one report: the special cases of clause 5.4, and `(Z_2, Z'_2)` of
Table 5.4-2 otherwise. The joint CJT trigger is taken before the plain CJT case (our reading of
the more specific condition). -/
@[req "REQ-38214-5.4-031"]
def csiDelayOfReport (r : CsiDelayReport) (c : CsiDelayCapability) : Option (Nat × Nat) :=
  match r.subPorts with
  | some subPorts => subConfigCsiDelay r c subPorts
  | none =>
    jointCjtDelay r c <|> valueOfMDelay r <|> fastSingleDelay r <|> widebandZ1Delay r <|>
      beamDelay r c <|> cjtDelay r c <|> rel18DopplerDelay r c <|> rel18DopplerN4Delay r c <|>
      rel19Delay r c <|> rel19DopplerDelay r c <|> rel19DopplerN4Delay r c <|> csiDelay2z2 r.mu

/-- With SBFD, when CSI-RS overlaps two DL subbands, `Z` and `Z'` may double
(subject to capability). -/
@[req "REQ-38214-5.4-059"]
def sbfdDelay (z : Nat × Nat) (twoSubbands capable : Bool) : Nat × Nat :=
  if twoSubbands && capable then (2 * z.1, 2 * z.2) else z

/-! ### Validity of triggered reports (clause 5.4) -/

/-- The first symbol of `symbols` whose start is after all of `endTimes`. With two PDCCH
candidates both ends are given, so that the candidate that ends later is used. -/
@[req "REQ-38214-5.4-011"]
def nextSymbolAfter (endTimes : List Nat) (symbolStart : Nat → Nat) (symbols : List Nat) :
    Option Nat :=
  let last := endTimes.max?.getD 0
  symbols.find? fun s => decide (last < symbolStart s)

/-- `T_proc,CSI = Z (2048 + 144) κ 2^(−μ) T_c + T_switch` in units of `T_c`; `T'_proc,CSI` is the
same with `Z'` and no switching time. -/
def csiTproc (z mu tSwitch : Nat) : Nat := z * ((2048 + 144) * 64 / 2 ^ mu) + tSwitch

/-- `Z_ref` and `Z'_ref(n)`. `Z_ref` is the first uplink symbol with CP starting `T_proc,CSI` after
the last symbol of the triggering PDCCH, `T_switch` counting only when `Z_1` of Table 5.4-1
applies. `Z'_ref(n)` is the first one `T'_proc,CSI` after the latest of the aperiodic CSI-RS for
channel measurement, CSI-IM and NZP CSI-RS for interference measurement (of all triggered
sub-configurations); there is none without aperiodic CSI-RS for channel measurement. -/
@[req "REQ-38214-5.4-004"]
def csiReferenceSymbols (pdcchEnds csiRsEnds csiImEnds nzpImEnds : List Nat)
    (z zPrime mu tSwitch : Nat) (table541Applied : Bool) (symbolStart : Nat → Nat)
    (symbols : List Nat) : Option Nat × Option Nat :=
  let pdcchEnd := pdcchEnds.max?.getD 0
  let zRef := nextSymbolAfter
    [pdcchEnd + csiTproc z mu (if table541Applied then tSwitch else 0)] symbolStart symbols
  let rsEnd := (csiRsEnds ++ csiImEnds ++ nzpImEnds).max?.getD 0
  let zPrimeRef :=
    if csiRsEnds.isEmpty then none
    else nextSymbolAfter [rsEnd + csiTproc zPrime mu 0] symbolStart symbols
  (zRef, zPrimeRef)

/-- Timing of the `n`-th triggered report: the first uplink symbol carrying the CSI report(s), the
first one carrying the `n`-th report (both with the timing advance) and the reference symbols. -/
structure CsiTimingCheck where
  reportsStart : Nat
  nthStart : Nat
  zRef : Nat
  zPrimeRef : Option Nat
  deriving Repr

/-- The UE provides a valid `n`-th report when the reports start no earlier than `Z_ref` and the
`n`-th one no earlier than `Z'_ref(n)`. -/
@[req "REQ-38214-5.4-001" "REQ-38214-5.4-002" "REQ-38214-5.4-003"]
def csiReportValid (c : CsiTimingCheck) : Bool :=
  decide (c.zRef ≤ c.reportsStart) && c.zPrimeRef.all fun z => decide (z ≤ c.nthStart)

/-- The UE may ignore the scheduling DCI, with no HARQ-ACK or transport block on the PUSCH, when
the reports start before `Z_ref`, or when the single triggered report starts before
`Z'_ref(n)`. -/
@[req "REQ-38214-5.4-006" "REQ-38214-5.4-007" "REQ-38214-5.4-008" "REQ-38214-5.4-009"]
def mayIgnoreDci (c : CsiTimingCheck) (numReports : Nat) (hasData : Bool) : Bool :=
  !hasData && (decide (c.reportsStart < c.zRef) ||
    ((c.zPrimeRef.any fun z => decide (c.nthStart < z)) && numReports == 1))

/-- When the `n`-th report starts before `Z'_ref(n)` and the DCI may not be ignored for it (more
than one report, or data on the PUSCH), the UE is not required to update that CSI. -/
@[req "REQ-38214-5.4-010"]
def mayNotUpdate (c : CsiTimingCheck) (numReports : Nat) (hasData : Bool) : Bool :=
  (c.zPrimeRef.any fun z => decide (c.nthStart < z)) && !(numReports == 1 && !hasData)

/-- A valid report is never skipped and its DCI is never ignored. -/
theorem valid_not_ignored (c : CsiTimingCheck) (n : Nat) (d : Bool)
    (h : csiReportValid c = true) : mayIgnoreDci c n d = false ∧ mayNotUpdate c n d = false := by
  cases c with
  | mk reportsStart nthStart zRef zPrimeRef =>
    cases zPrimeRef with
    | none =>
      simp [csiReportValid, mayIgnoreDci, mayNotUpdate] at h ⊢
      omega
    | some z =>
      simp [csiReportValid, mayIgnoreDci, mayNotUpdate] at h ⊢
      omega

/-- The channel of the CSI report(s). -/
inductive CsiChannel where
  | multiplexed | indicatedPusch
  deriving DecidableEq, Repr

/-- A PUSCH overlapping a PUCCH or PUSCH multiplexes the CSI according to TS
38.213 clause 9.2.5 and clause 5.2.5; otherwise the CSI goes on the indicated
PUSCH. -/
@[req "REQ-38214-5.4-005"]
def csiChannel (overlapsUplink : Bool) : CsiChannel :=
  if overlapsUplink then .multiplexed else .indicatedPusch

/-! ### PDSCH on another carrier (clause 5.5) -/

/-- The rule applies when the scheduling PDCCH and the PDSCH are on two different carriers of
different subcarrier spacings. -/
@[req "REQ-38214-5.5-001"]
def crossNumerology (pdcchCarrier pdschCarrier muPdcch muPdsch : Nat) : Bool :=
  pdcchCarrier != pdschCarrier && muPdcch != muPdsch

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

/-- The start of the first PDSCH slot starting at least `N_pdsch` PDCCH symbols after the PDCCH
end. Times in a common unit; `slotStarts` are the PDSCH slot starts in increasing order. -/
def earliestPdschLowPdcch (pdcchEnd n symLen : Nat) (slotStarts : List Nat) : Option Nat :=
  slotStarts.find? fun s => decide (pdcchEnd + n * symLen ≤ s)

/-- With `μ_PDCCH < μ_PDSCH`, the UE is expected to receive the PDSCH if its first symbol starts
no earlier than the first symbol of that slot. -/
@[req "REQ-38214-5.5-002"]
def pdschExpectedLowPdcch (pdcchEnd n symLen pdschStart : Nat) (slotStarts : List Nat) : Bool :=
  (earliestPdschLowPdcch pdcchEnd n symLen slotStarts).any fun s => decide (s ≤ pdschStart)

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
-- A narrow wideband report alone uses Table 5.4-1, with data on the PUSCH Table 5.4-2.
private def narrowReport (data : Bool) (ports : Nat) : CsiDelayReport :=
  { muPdcch := 1
    muCsiRs := 1
    muUl := 1
    ports := ports
    codebook := .typeISinglePanel
    puschDataOrAck := data }

private def plainCapability : CsiDelayCapability := { beam := { x := fun _ => 14 } }

#guard csiDelayOfReport (narrowReport false 4) plainCapability = some (13, 11)
#guard csiDelayOfReport (narrowReport true 4) plainCapability = some (33, 30)
#guard csiDelayOfReport (narrowReport false 8) plainCapability = some (72, 69)
-- Zref is Z symbols after the PDCCH: with 100 Tc symbols the trigger ends at 0.
#guard (csiReferenceSymbols [0] [] [] [] 1 0 0 0 false (fun s => s * 100000) [0, 1, 2]).1 = some 2

end FiveGLean.TS38214
