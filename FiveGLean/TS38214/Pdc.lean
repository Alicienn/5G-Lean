/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 9: RTT-based propagation delay compensation

The reference signals a UE may be configured with, and the DL PRS resource set
and resources of clause 9.1.
-/

namespace FiveGLean.TS38214

/-- The two configurations of RTT-based propagation delay compensation: a tracking
CSI-RS with `pdc-Info`, or a DL PRS resource set; each with one SRS resource set
with `usage-PDC`. -/
inductive PdcDownlink where
  | trackingCsiRs
  | prsResourceSet
  deriving DecidableEq, Repr

/-- A configuration for delay compensation. -/
structure PdcConfig where
  dl : PdcDownlink
  srsUsagePdcSets : Nat
  deriving Repr

/-- Exactly one SRS resource set with `usage-PDC` goes with either choice. -/
@[req "REQ-38214-9-001" "REQ-38214-9-002" "REQ-38214-9-003"]
def PdcConfig.ok (c : PdcConfig) : Bool := c.srsUsagePdcSets == 1

/-- Where the procedures of the reference signals are defined. -/
inductive PdcProcedure where
  | trackingCsiRsReception
  | prsReception
  | srsTransmission
  deriving DecidableEq, Repr

/-- The procedures a configuration uses: CSI-RS for tracking as in clause
5.1.6.1.1 or DL PRS as in clause 9.1, and SRS as in clause 6.2.1. -/
@[req "REQ-38214-9-004" "REQ-38214-9-005" "REQ-38214-9-006" "REQ-38214-9-007"]
def PdcConfig.procedures (c : PdcConfig) : List PdcProcedure :=
  [(match c.dl with
    | .trackingCsiRs => .trackingCsiRsReception
    | .prsResourceSet => .prsReception), .srsTransmission]

/-- A DL PRS resource of the set. -/
structure PdcPrsResource where
  /-- `nr-DL-PRS-ResourceID`, local to the set. -/
  id : Nat
  sequenceId : Nat
  combSize : Nat
  reOffset : Nat
  slotOffset : Nat
  symbolOffset : Nat
  numSymbols : Nat
  deriving DecidableEq, Repr

/-- The DL PRS resource set `nr-DL-PRS-PDC-ResourceSet`. -/
structure PdcPrsSet where
  mu : Nat
  /-- Periodicity in slots. -/
  periodSlots : Nat
  periodOffset : Nat
  repetition : Nat
  /-- `timeGap` in slots, when configured. -/
  timeGap : Option Nat
  bandwidthPrbs : Nat
  startPrb : Nat
  resources : List PdcPrsResource
  deriving Repr

/-- Base values of the periodicity, multiplied by `2^μ`. -/
def pdcPeriodBases : List Nat :=
  [4, 5, 8, 10, 16, 20, 32, 40, 64, 80, 160, 320, 640, 1280, 2560, 5120, 10240]

/-- `T_per ∈ 2^μ · {4, 5, …, 10240}` slots with `μ` 0 to 3. -/
@[req "REQ-38214-9.1-004" "REQ-38214-9.1-005" "REQ-38214-9.1-006"]
def pdcPeriodOk (s : PdcPrsSet) : Bool :=
  decide (s.mu ≤ 3) && pdcPeriodBases.any (fun b => s.periodSlots == b * 2 ^ s.mu)

/-- The repetition factor is one value of `{1, 2, 4, 6, 8, 16, 32}`, the same for
all resources; `timeGap` is only configured when it exceeds 1. -/
@[req "REQ-38214-9.1-007" "REQ-38214-9.1-008" "REQ-38214-9.1-009" "REQ-38214-9.1-010"]
def pdcRepetitionOk (s : PdcPrsSet) : Bool :=
  [1, 2, 4, 6, 8, 16, 32].contains s.repetition && (s.timeGap.isNone || decide (1 < s.repetition))

/-- The duration of one instance of the set, in slots, does not exceed the
periodicity; the same `timeGap` applies to all resources. -/
@[req "REQ-38214-9.1-011" "REQ-38214-9.1-012"]
def pdcDurationOk (s : PdcPrsSet) (instanceSlots : Nat) : Bool :=
  decide (instanceSlots ≤ s.periodSlots)

/-- Bandwidth: a multiple of 4 PRBs, between 24 and 272; start PRB: 0 to 2176,
both common to all resources. -/
@[req "REQ-38214-9.1-014" "REQ-38214-9.1-015" "REQ-38214-9.1-018" "REQ-38214-9.1-019"]
def pdcBandwidthOk (s : PdcPrsSet) : Bool :=
  decide (24 ≤ s.bandwidthPrbs ∧ s.bandwidthPrbs ≤ 272) && s.bandwidthPrbs % 4 == 0 &&
    decide (s.startPrb ≤ 2176)

/-- The set consists of `K ≥ 1` resources, identified by distinct local IDs,
with a common comb size. -/
@[req "REQ-38214-9.1-001" "REQ-38214-9.1-013" "REQ-38214-9.1-024" "REQ-38214-9.1-027"]
def pdcResourcesOk (s : PdcPrsSet) : Bool :=
  !s.resources.isEmpty && decide (s.resources.map (·.id)).Nodup &&
    s.resources.all fun r => s.resources.all fun r' => r.combSize == r'.combSize

/-- The subcarrier spacing and cyclic prefix are those of the active DL BWP. -/
@[req "REQ-38214-9.1-003"]
def pdcNumerology (bwpMu : Nat) (extendedCp : Bool) : Nat × Bool := (bwpMu, extendedCp)

/-- The UE does not expect any other DL channel or signal in the symbols and PRBs of
the DL PRS. -/
@[req "REQ-38214-9.1-035"]
def pdcPrsExclusive (prsRes otherRes : List (Nat × Nat)) : Bool :=
  prsRes.all fun r => !otherRes.contains r

/-- The DL PRS of the serving cell is not mapped to a symbol of its SS/PBCH
block. -/
@[req "REQ-38214-9.1-034"]
def pdcPrsSymbols (prs ssb : List Nat) : List Nat := prs.filter fun s => !ssb.contains s

theorem pdcPrsSymbols_disjoint (prs ssb : List Nat) : ∀ s ∈ pdcPrsSymbols prs ssb, s ∉ ssb := by
  intro s hs
  simp only [pdcPrsSymbols, List.mem_filter] at hs
  simpa using hs.2

/-- The UE receives the DL PRS for delay compensation only in RRC_CONNECTED and
within the active DL BWP. -/
@[req "REQ-38214-9.1-036"]
def pdcPrsReceived (rrcConnected : Bool) (prsPrbs bwpPrbs : List Nat) : Bool :=
  rrcConnected && prsPrbs.all bwpPrbs.contains

/-! ### Checks -/

#guard pdcRepetitionOk ⟨1, 8, 0, 4, some 2, 24, 0, []⟩
#guard !pdcRepetitionOk ⟨1, 8, 0, 1, some 2, 24, 0, []⟩
#guard pdcPeriodOk ⟨1, 8, 0, 1, none, 24, 0, []⟩

end FiveGLean.TS38214
