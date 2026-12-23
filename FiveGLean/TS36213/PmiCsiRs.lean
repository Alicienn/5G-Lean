/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.CqiDefinition

/-!
# TS 36.213 clauses 7.2.4 to 7.2.8: PMI, CSI-RS, CSI-IM and activation

Which UEs report a PMI, the codebook index of a PMI, the precoder cycling of semi-open loop, the
second PMI that may be configured, the parameters of a CSI-RS resource, what a UE does not
expect with PMCH, the quasi co-location of CSI-RS ports, and the timing of CSI-RS activation.
-/

namespace FiveGLean.TS36213.Csi

/-! ### PMI reporting (clause 7.2.4) -/

/-- Whether a UE reports a PMI: in mode 8 with PMI/RI reporting, in modes 9 and 10 (non-BL/CE)
with PMI/RI reporting and more than one CSI-RS port, and a BL/CE UE in mode 9 with PMI/RI
reporting. -/
def reportsPmi (mode : Nat) (pmiRi blce : Bool) (ports : Nat) : Bool :=
  if mode == 8 then pmiRi
  else if mode == 9 && blce then pmiRi
  else if mode == 9 || mode == 10 then pmiRi && decide (1 < ports)
  else mode == 4 || mode == 5 || mode == 6

/-- Mode 8 reports a PMI with PMI/RI reporting. -/
@[req "REQ-36213-7.2.4-001"]
theorem reportsPmi_mode8 (b : Bool) (p : Nat) : reportsPmi 8 true b p = true := rfl

/-- Modes 9 and 10 report a PMI with PMI/RI reporting and several ports, and not with one. -/
@[req "REQ-36213-7.2.4-002"]
theorem reportsPmi_mode9 (p : Nat) (hp : 1 < p) :
    reportsPmi 9 true false p = true ∧ reportsPmi 10 true false p = true ∧
      reportsPmi 9 true false 1 = false := by
  simp [reportsPmi, hp]

/-- The reference signal of a BL/CE UE's PMI is the one of its CQI: CSI-RS exactly with
`ce-CSI-RS-Feedback` and 8 ports, else CRS. -/
@[req "REQ-36213-7.2.4-003"]
def blcePmiSignal (ceCsiRsFeedback : Bool) (ports : Nat) : MeasSignal :=
  channelSignal true 9 true ceCsiRsFeedback ports

/-- CSI-RS with the feedback parameter and 8 ports, CRS otherwise. -/
theorem blcePmiSignal_iff (c : Bool) (p : Nat) :
    blcePmiSignal c p = .csiRs ↔ c = true ∧ p = 8 := by
  simp [blcePmiSignal, channelSignal_blce]

/-! ### Codebook indices -/

/-- The codebook index of a PMI `n` for 2 antenna ports and rank `v` (Table 6.3.4.2.3-1 of
TS 36.211): `n` for one layer, `n + 1` for two. -/
def twoPortIndex (v n : Nat) : Option Nat :=
  if v = 1 ∧ n < 4 then some n else if v = 2 ∧ n < 2 then some (n + 1) else none

/-- Different PMIs of one rank use different codebook indices. -/
theorem twoPortIndex_injective (v a b c : Nat) (ha : twoPortIndex v a = some c)
    (hb : twoPortIndex v b = some c) : a = b := by
  unfold twoPortIndex at ha hb
  split at ha <;> split at hb <;> (try split at ha) <;> (try split at hb) <;>
    simp only [Option.some.injEq, reduceCtorEq] at ha hb <;> omega

/-- With `semiOpenLoop` and 2 CSI-RS ports, the only precoder is codebook index 0 with two
layers, and no PMI is reported. -/
def semiOpenLoopTwoPort : Nat × Nat := (0, 2)

/-- The precoder used and the absence of a report. -/
@[req "REQ-36213-7.2.4-005" "REQ-36213-7.2.4-013"]
def semiOpenLoopPmi (semiOpenLoop : Bool) (selected : Nat) : Option Nat :=
  if semiOpenLoop then none else some selected

/-- With `semiOpenLoop` and 4 ports, PRB pair `j` uses the rank 2 precoder `C_k`,
`k = (j mod 4) + 1`, where `C_1` to `C_4` are the precoder indices 12 to 15 of Table
6.3.4.2.3-2 of TS 36.211. -/
@[req "REQ-36213-7.2.4-006" "REQ-36213-7.2.4-014"]
def semiOpenLoopPrecoder (j : Nat) : Nat := 12 + j % 4

/-- The cycle has period 4 and covers exactly the indices 12 to 15. -/
theorem semiOpenLoopPrecoder_cycle (j : Nat) :
    semiOpenLoopPrecoder (j + 4) = semiOpenLoopPrecoder j ∧
      12 ≤ semiOpenLoopPrecoder j ∧ semiOpenLoopPrecoder j ≤ 15 := by
  unfold semiOpenLoopPrecoder
  omega

/-! ### The second PMI -/

/-- The single value of `i2` a UE is configured with: 0 to 15 for one layer and 0 to 7 for two
layers. -/
@[req "REQ-36213-7.2.4-007" "REQ-36213-7.2.4-009" "REQ-36213-7.2.4-011"]
def validSubsetI2 (layers i2 : Nat) : Bool :=
  (layers == 1 && decide (i2 < 16)) || (layers == 2 && decide (i2 < 8))

/-- With `semiOpenLoop` no `i2` is reported; otherwise the configured one is used. -/
def reportedI2 (semiOpenLoop : Bool) (configured : Nat) : Option Nat :=
  semiOpenLoopPmi semiOpenLoop configured

/-- `alternativeCodeBookEnabledFor4TX-r12` is per CSI process in mode 10. -/
@[req "REQ-36213-7.2.4-008"]
def alternativeCodebook (mode : Nat) (perProcess : Nat → Bool) (common : Bool) (p : Nat) :
    Bool := if mode = 10 then perProcess p else common

/-- With `codebookConfig-N2 = 1` the second dimension index is 0 and not reported. -/
@[req "REQ-36213-7.2.4-010" "REQ-36213-7.2.4-012"]
def i12Report (n2 selected : Nat) : Nat × Bool :=
  if n2 = 1 then (0, false) else (selected, true)

/-- The supported antenna layouts of Table 7.2.4-9: number of CSI-RS ports, `(N1, N2)` and the
oversampling `(O1, O2)`, `0` standing for no oversampling. -/
def antennaLayouts : List (Nat × (Nat × Nat) × (Nat × Nat)) :=
  [(8, (2, 2), (4, 4)), (8, (2, 2), (8, 8)), (12, (2, 3), (8, 4)), (12, (2, 3), (8, 8)),
    (12, (3, 2), (8, 4)), (12, (3, 2), (4, 4)), (16, (2, 4), (8, 4)), (16, (2, 4), (8, 8)),
    (16, (4, 2), (8, 4)), (16, (4, 2), (4, 4)), (16, (8, 1), (4, 0)), (16, (8, 1), (8, 0)),
    (20, (2, 5), (8, 4)), (20, (5, 2), (4, 4)), (20, (10, 1), (4, 0)), (24, (2, 6), (8, 4)),
    (24, (3, 4), (8, 4)), (24, (4, 3), (4, 4)), (24, (6, 2), (4, 4)), (24, (12, 1), (4, 0)),
    (28, (2, 7), (8, 4)), (28, (7, 2), (4, 4)), (28, (14, 1), (4, 0)), (32, (2, 8), (8, 4)),
    (32, (4, 4), (8, 4)), (32, (8, 2), (4, 4)), (32, (16, 1), (4, 0))]

/-- Every layout has `P = 2 N1 N2` ports, and oversampling `O2` exactly when `N2 > 1`. -/
theorem antennaLayouts_ports : ∀ l ∈ antennaLayouts,
    l.1 = 2 * l.2.1.1 * l.2.1.2 ∧ (l.2.2.2 = 0 ↔ l.2.1.2 = 1) := by decide

/-! ### CSI-RS resource parameters (clause 7.2.5) -/

/-- The parameters of a non-zero power CSI-RS resource configuration. -/
inductive CsiRsParameter where
  | identity
  | portCount
  | configuration
  | subframeConfig
  /-- `P_c`, the assumed PDSCH to CSI-RS power ratio. -/
  | referencePower
  | scramblingId
  | cdmType
  | frequencyDensity
  | transmissionComb
  | qclScramblingIdentity
  | qclCrsPortsCount
  | qclMbsfnConfigList
deriving DecidableEq, Repr

/-- The UE's configuration that decides which parameters it receives. -/
structure CsiRsContext where
  mode : Nat
  eMimo : EMimo := .none
  eMimoType2 : Bool := false
  aperiodic : Bool := false

/-- Whether `eMIMO-Type` is configured. -/
def CsiRsContext.hasEMimo (c : CsiRsContext) : Bool := c.eMimo != .none

/-- Whether a parameter is configured for a resource. -/
def configuredParameter (c : CsiRsContext) : CsiRsParameter → Bool
  | .identity => c.mode == 10 || (c.mode == 9 && (match c.eMimo with
      | .classB k _ => decide (1 < k)
      | _ => false))
  | .portCount | .configuration | .scramblingId => true
  | .subframeConfig => !c.aperiodic
  | .referencePower => c.mode == 9 || c.mode == 10
  | .cdmType => c.eMimo == .classA
  | .frequencyDensity | .transmissionComb => c.hasEMimo || c.eMimoType2
  | .qclScramblingIdentity | .qclCrsPortsCount | .qclMbsfnConfigList => c.mode == 10

/-- The resource identity: mode 10, or mode 9 with several CLASS B resources. -/
@[req "REQ-36213-7.2.5-001" "REQ-36213-7.2.5-002"]
theorem configuredParameter_identity (k : Nat) (hk : 1 < k) (m : Bool) :
    configuredParameter { mode := 9, eMimo := .classB k m } .identity = true ∧
      configuredParameter { mode := 9 } .identity = false ∧
      configuredParameter { mode := 10 } .identity = true := by
  simp [configuredParameter, hk]

/-- Ports, resource configuration and scrambling identity are always configured, the subframe
configuration except for aperiodic resources. -/
@[req "REQ-36213-7.2.5-003" "REQ-36213-7.2.5-005" "REQ-36213-7.2.5-006"
  "REQ-36213-7.2.5-010"]
theorem configuredParameter_common (c : CsiRsContext) :
    configuredParameter c .portCount = true ∧ configuredParameter c .configuration = true ∧
      configuredParameter c .scramblingId = true ∧
      (configuredParameter c .subframeConfig = true ↔ c.aperiodic = false) := by
  simp [configuredParameter]

/-- `P_c` in modes 9 and 10. -/
@[req "REQ-36213-7.2.5-008" "REQ-36213-7.2.5-009"]
theorem configuredParameter_referencePower :
    configuredParameter { mode := 9 } .referencePower = true ∧
      configuredParameter { mode := 10 } .referencePower = true := ⟨rfl, rfl⟩

/-- CDM type under CLASS A; frequency density and comb under `eMIMO-Type` or
`eMIMO-Type2`. -/
@[req "REQ-36213-7.2.5-012" "REQ-36213-7.2.5-014" "REQ-36213-7.2.5-016"]
theorem configuredParameter_eMimo (c : CsiRsContext) :
    (configuredParameter c .cdmType = true ↔ c.eMimo = .classA) ∧
    (configuredParameter c .frequencyDensity = configuredParameter c .transmissionComb) ∧
    (configuredParameter c .frequencyDensity = true ↔
      c.eMimo ≠ .none ∨ c.eMimoType2 = true) := by
  refine ⟨?_, rfl, ?_⟩ <;>
    simp [configuredParameter, CsiRsContext.hasEMimo]

/-- The quasi co-location parameters of `qcl-CRS-Info-r11` in mode 10. -/
@[req "REQ-36213-7.2.5-018" "REQ-36213-7.2.5-019" "REQ-36213-7.2.5-020"]
theorem configuredParameter_qcl (c : CsiRsContext) :
    (configuredParameter c .qclScramblingIdentity = true ↔ c.mode = 10) ∧
    configuredParameter c .qclCrsPortsCount
      = configuredParameter c .qclScramblingIdentity ∧
    configuredParameter c .qclMbsfnConfigList
      = configuredParameter c .qclScramblingIdentity := by
  simp [configuredParameter]

/-! ### PMCH and quasi co-location -/

/-- Signals a UE does not expect in a PMCH subframe. -/
inductive CsiResourceKind where
  | nzpCsiRs
  | csiIm
  | zeroPowerCsiRs
deriving DecidableEq, Repr

/-- A configuration is expected only if no resource of any kind lands in a PMCH subframe. -/
@[req "REQ-36213-7.2.5-021" "REQ-36213-7.2.6-001" "REQ-36213-7.2.7-001"]
def expectedWithPmch (pmch : Nat → Bool) (resources : List (CsiResourceKind × Nat)) : Bool :=
  resources.all fun r => !pmch r.2

/-- Antenna ports of the reference signals involved in quasi co-location. -/
inductive PortGroup where
  /-- Ports 15 to 46 of one CSI-RS resource configuration. -/
  | csiRsOfResource (resource : Nat)
  /-- CRS ports 0 to 3 of the `qcl-CRS-Info-r11` of a resource. -/
  | crsOfResource (resource : Nat)
deriving DecidableEq, Repr

/-- Large scale channel properties. -/
inductive ChannelProperty where
  | delaySpread
  | dopplerSpread
  | dopplerShift
  | averageGain
  | averageDelay
deriving DecidableEq, Repr

/-- What a UE may assume to be quasi co-located: the ports of one resource for all properties,
and in mode 10 with QCL type B or C the CRS ports of the resource for Doppler. -/
def assumedQcl (mode10TypeBC : Bool) (a b : PortGroup) (p : ChannelProperty) : Bool :=
  match a, b with
  | .csiRsOfResource r, .csiRsOfResource s => r == s
  | .crsOfResource r, .csiRsOfResource s | .csiRsOfResource s, .crsOfResource r =>
    mode10TypeBC && r == s && (p == .dopplerShift || p == .dopplerSpread)
  | _, _ => false

/-- The CSI-RS ports of one resource are quasi co-located for every property. -/
@[req "REQ-36213-7.2.5-022"]
theorem assumedQcl_resource (t : Bool) (r : Nat) (p : ChannelProperty) :
    assumedQcl t (.csiRsOfResource r) (.csiRsOfResource r) p = true := by
  simp [assumedQcl]

/-- With QCL type B or C, the CRS ports of the resource are quasi co-located with it for
Doppler shift and spread only. -/
@[req "REQ-36213-7.2.5-023"]
theorem assumedQcl_crs (r : Nat) (p : ChannelProperty) :
    assumedQcl true (.crsOfResource r) (.csiRsOfResource r) p = true ↔
      p = .dopplerShift ∨ p = .dopplerSpread := by
  simp [assumedQcl]

/-! ### Activation and deactivation (clause 7.2.8) -/

/-- The number of CSI-RS resources an activation command activates: `min(4, N, N_CSI-R)`. -/
def activatedCount (activated maxResources : Nat) : Nat := min 4 (min activated maxResources)

/-- An activation received in subframe `n` takes effect from `n + 8` at the earliest, by the
minimum requirement of TS 36.133 at the latest; a deactivation no later than `n + 8`. -/
@[req "REQ-36213-7.2.8-001"]
def activationWindow (n deadline applied : Nat) : Bool :=
  decide (n + 8 ≤ applied) && decide (applied ≤ deadline)

/-- A deactivation applies no later than the requirement and than `n + 8`. -/
@[req "REQ-36213-7.2.8-002"]
def deactivationInTime (n deadline applied : Nat) : Bool :=
  decide (applied ≤ deadline) && decide (applied ≤ n + 8)

/-- A deactivation is always in force before an activation received with it. -/
theorem deactivation_before_activation (n d1 d2 a b : Nat) (ha : activationWindow n d1 a)
    (hb : deactivationInTime n d2 b) : b ≤ a := by
  simp only [activationWindow, deactivationInTime, Bool.and_eq_true, decide_eq_true_eq] at ha hb
  omega

end FiveGLean.TS36213.Csi
