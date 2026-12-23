/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.LinkRecoveryApply

/-!
# TS 38.213 clause 6: beam failure detection sets, configuration limits and MAC CE content

The assessment, the application of the new beam and the power parameters are in `LinkRecovery`
and `LinkRecoveryApply`.
-/

namespace FiveGLean.TS38213.RecoverySets

/-- A failure detection set `q0` of periodic CSI-RS and a candidate set `q1` of CSI-RS or
SS/PBCH blocks. -/
structure Sets where
  detection : List Nat
  candidates : List Nat

/-- One pair per BWP, or two pairs, `q0,0` going with `q1,0` and `q0,1` with `q1,1`. -/
inductive Config
  | single (s : Sets)
  | twoTrp (first second : Sets)

@[req "REQ-38213-6-001" "REQ-38213-6-002" "REQ-38213-6-003"]
def Config.pairs : Config → List Sets
  | .single s => [s]
  | .twoTrp a b => [a, b]

theorem pairs_length (c : Config) : c.pairs.length = 1 ∨ c.pairs.length = 2 := by
  cases c <;> simp [Config.pairs]

/-- With two RS indexes in a TCI state the type D one goes in the detection set. -/
@[req "REQ-38213-6-006"]
def rsOfState (first : Nat) (second : Option (Nat × Bool)) : Nat :=
  match second with
  | some (rs, true) => rs
  | _ => first

/-- A CORESET with two TCI states under SFN PDCCH contributes the RS of both states. -/
@[req "REQ-38213-6-007"]
def rsOfCoreset (sfn : Bool) (states : List Nat) : List Nat := if sfn then states else states.take 1

/-- Two CORESET pool indexes and an SSB with an additional PCI: the additional cell can be in
`q1,1`, associated with `q0,1`. -/
@[req "REQ-38213-6-012" "REQ-38213-6-013" "REQ-38213-6-014" "REQ-38213-6-015"]
def additionalPciApplies (firstPoolZeroOrAbsent secondPoolOne ssbAdditionalPci : Bool) : Bool :=
  firstPoolZeroOrAbsent && secondPoolOne && ssbAdditionalPci

/-- The additional-PCI SSB indexes go to the second candidate set. -/
@[req "REQ-38213-6-016"]
def additionalPciSet (applies : Bool) : Option Nat := if applies then some 1 else none

/-- RS of `q0` is single port; RS of `q1` is single or two port with density 1 or 3. -/
@[req "REQ-38213-6-017"]
def detectionPortsOk (ports : Nat) : Bool := ports == 1

@[req "REQ-38213-6-018"]
def candidatePortsOk (ports density : Nat) : Bool :=
  (ports == 1 || ports == 2) && (density == 1 || density == 3)

/-- `Q_out,LR` comes from `rlmInSyncOutOfSyncThreshold`, `Q_in,LR` from
`rsrp-ThresholdSSB` or `rsrp-ThresholdBFR`. -/
@[req "REQ-38213-6-019"]
def qInThreshold (ssb bfr : Option Int) : Option Int := ssb.or bfr

/-- The quality of `q0` uses only SSBs of the PCell or PSCell and CSI-RS quasi co-located with
the PDCCH DM-RS. -/
@[req "REQ-38213-6-021"]
def assessable (isSsb onSpCell qcledWithPdcch : Bool) : Bool :=
  if isSsb then onSpCell else qcledWithPdcch

/-- In DRX the physical layer indication has the periodicity of TS 38.133. -/
@[req "REQ-38213-6-026"]
def drxPeriod (configured : Nat) : Nat := configured

/-- With `recoverySearchSpaceId` the CORESET of that set has no other search space set. -/
@[req "REQ-38213-6-029" "REQ-38213-6-030"]
def recoveryCoresetOk (searchSpaces : List Nat) (recovery : Nat) : Bool :=
  !searchSpaces.contains recovery || searchSpaces.length == 1

/-- The PRACH configuration of the PCell or PSCell recovery is `PRACH-ResourceDedicatedBFR`. -/
@[req "REQ-38213-6-031"]
def recoveryPrach {α : Type} (dedicated : Option α) : Option α := dedicated

/-- A PUCCH resource with spatial relation after a contention based recovery: from 28 symbols
after the PDCCH that completes the procedure, on the cell of the PRACH. -/
@[req "REQ-38213-6-048"]
def pucchStartSymbol (lastPdcchSymbol : Nat) : Nat := newBeamSymbol lastPdcchSymbol

/-- The same for TCI state operation: PDCCH, PDSCH and aperiodic CSI-RS use the QCL of
`q_new`; PUSCH, PUCCH and SRS use the spatial filter of the last PRACH. -/
@[req "REQ-38213-6-051" "REQ-38213-6-052" "REQ-38213-6-053"]
def tciBeams (before : Recovery.Beams) (qNew lastPrachFilter : Recovery.Beam) (now application : Nat) :
    Recovery.Beams :=
  Recovery.pcellBeams before qNew lastPrachFilter now application

/-- Path loss, `p0Alpha` and the adjustment state use the smallest `ul-powercontrolId`. -/
@[req "REQ-38213-6-057" "REQ-38213-6-074" "REQ-38213-6-076" "REQ-38213-6-108"]
def powerSetId (ids : List Nat) : Option Nat := Recovery.smallestControlId ids

/-- The LRR PUCCH of an SCell recovery is configured by `schedulingRequestID-BFR-SCell`. -/
@[req "REQ-38213-6-058"]
def lrrResource {α : Type} (configured : Option α) : Option α := configured

/-- The first PUSCH MAC CE lists the failed SCells with, for each, whether a candidate beam is
present and its index. -/
structure MacCeEntry where
  cell : Nat
  qNew : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-38213-6-062"]
def firstMacCe (failed : List (Nat × Option Nat)) : List MacCeEntry :=
  failed.map fun f => ⟨f.1, f.2⟩

theorem firstMacCe_cells (l : List (Nat × Option Nat)) :
    (firstMacCe l).map (·.cell) = l.map (·.1) := by
  simp [firstMacCe]

/-- TCI state operation of an SCell recovery: after 28 symbols, all CORESETs and receptions of
the SCells of the MAC CE use `q_new`. -/
@[req "REQ-38213-6-070" "REQ-38213-6-071"]
def scellTciBeams (before : Recovery.Beams) (qNew : Option Recovery.Beam) (now application : Nat) :
    Recovery.Beams :=
  Recovery.scellBeams before qNew now application

/-- With two sets per cell the UE can report, in a second MAC CE, the failed sets of each cell
and the candidate beam of each. -/
@[req "REQ-38213-6-077"]
def secondMacCe (failedSets : List (Nat × Nat × Option Nat)) : List (Nat × Nat × Option Nat) :=
  failedSets

/-- With TCI states, PUSCH, PUCCH and SRS apply the first (second) TCI state with the filter of
`q_new` from `q1,0` (`q1,1`). -/
@[req "REQ-38213-6-085" "REQ-38213-6-090" "REQ-38213-6-099" "REQ-38213-6-104"]
def trpTxFilter (first : Bool) (q10 q11 current : Option Recovery.Beam) : Option Recovery.Beam :=
  if first then q10.or current else q11.or current

/-- The same power parameter sources apply to PUSCH for the TRP cases. -/
@[req "REQ-38213-6-087" "REQ-38213-6-092" "REQ-38213-6-089" "REQ-38213-6-094"]
def trpP0Alpha {α : Type} (common : α) (sbfd : Option α) (inSbfd : Bool) : α :=
  Recovery.p0AlphaSet common sbfd inSbfd

/-- With two CORESET pools (or only the second one indexed) the recovery of a TRP follows the
CORESETs of that pool. -/
@[req "REQ-38213-6-096"]
def trpCase (bothIndexed onlySecondOne : Bool) : Bool := bothIndexed || onlySecondOne

end FiveGLean.TS38213.RecoverySets
