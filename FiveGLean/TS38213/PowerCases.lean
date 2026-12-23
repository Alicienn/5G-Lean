/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.PowerControl

/-!
# TS 38.213 clauses 7.2.1, 7.3.1, 7.4 and 7.7.1: cases of the uplink power rules

The formulas are in `PowerControl`, `PowerControlExt` and `ClosedLoop`; this file gives the
conditions that select their inputs.
-/

namespace FiveGLean.TS38213.PowerCases

/-! ### PUCCH (clause 7.2.1) -/

/-- The PUCCH power of the primary cell with adjustment state `l`: the minimum of `P_CMAX`
(for the k-th TCI state with several) and the open loop plus adjustment terms. -/
@[req "REQ-38213-7.2.1-001" "REQ-38213-7.2.1-013" "REQ-38213-7.2.1-071"]
def pucchPower (pcmax openLoop adjustment : Int) : Int := min pcmax (openLoop + adjustment)

theorem pucchPower_le (a b c : Int) : pucchPower a b c ≤ a := Int.min_le_left _ _

/-- The path loss RS set comes from `pathlossReferenceRSs`, on the active DL BWP of the primary
cell, estimated as for PUSCH. -/
@[req "REQ-38213-7.2.1-025" "REQ-38213-7.2.1-028"]
def pathlossRs (set : List Nat) (index : Nat) : Option Nat := set[index]?

/-- With no `coresetPoolIndex` 1 (or only 1) and no TCI codepoint with two states, the default
beam rule applies, and with two active TCI states the first one gives `q_d`. -/
@[req "REQ-38213-7.2.1-037" "REQ-38213-7.2.1-041" "REQ-38213-7.2.1-043"]
def defaultRs (poolOneOnSome twoTciCodepoint : Bool) (activatedStates : List Nat) : Option Nat :=
  if poolOneOnSome || twoTciCodepoint then none else activatedStates.head?

/-- `Δ_TF` is a power adjustment component of the PUCCH, with the bit counts of clauses
9.2.5.1, 9.2.5.2 and the HARQ-ACK codebook clauses, and the CRC of clause 9.2. -/
@[req "REQ-38213-7.2.1-046" "REQ-38213-7.2.1-052" "REQ-38213-7.2.1-059" "REQ-38213-7.2.1-060"]
def uciBits (oAck oSr oCsi oCrc : Nat) : Nat := oAck + oSr + oCsi + oCrc

@[req "REQ-38213-7.2.1-065" "REQ-38213-7.2.1-067" "REQ-38213-7.2.1-068" "REQ-38213-7.2.1-069"]
theorem uciBits_ack_only (a : Nat) : uciBits a 0 0 0 = a := rfl

/-- The TPC command is that of a DCI format associated with the PUCCH. With a spatial relation,
an activation command or power control sets, `l` follows the `closedLoopIndex` linked to it. -/
@[req "REQ-38213-7.2.1-072" "REQ-38213-7.2.1-074" "REQ-38213-7.2.1-075" "REQ-38213-7.2.1-076"]
def loopIndex (closedLoopOfSet : Option Nat) : Nat := closedLoopOfSet.getD 0

/-- Table 7.2.1-1 maps the TPC field to accumulated values like Table 7.1.2-1; otherwise the
value is that of the table. -/
@[req "REQ-38213-7.2.1-084" "REQ-38213-7.2.1-096" "REQ-38213-7.2.1-105" "REQ-38213-7.2.1-106"]
def tpcRow (field : Nat) : Option Int := tpcAccumulatedPucch field

/-! ### SRS (clause 7.3.1) -/

/-- The SRS power: `P_CMAX` capped, with the bandwidth, `α`, path loss and adjustment terms of
resource set `q_s`. -/
@[req "REQ-38213-7.3.1-007" "REQ-38213-7.3.1-009" "REQ-38213-7.3.1-010" "REQ-38213-7.3.1-011"]
def srsPower (pcmax openLoop adjustment : Int) : Int := min pcmax (openLoop + adjustment)

theorem srsPower_le (a b c : Int) : srsPower a b c ≤ a := Int.min_le_left _ _

/-- With `pathlossReferenceLinking` the RS is on the indicated serving cell. -/
@[req "REQ-38213-7.3.1-015"]
def rsCell (linking : Option Nat) (own : Nat) : Nat := linking.getD own

/-- Without a configured RS or spatial relation, `enableDefaultBeamPL-ForSRS` selects the
default beam, without `coresetPoolIndex` 1 on some CORESETs or two-state codepoints. -/
@[req "REQ-38213-7.3.1-016" "REQ-38213-7.3.1-017" "REQ-38213-7.3.1-018" "REQ-38213-7.3.1-019"]
def usesDefaultBeam (rsProvided spatialProvided enabled : Bool) : Bool :=
  !rsProvided && !spatialProvided && enabled

@[req "REQ-38213-7.3.1-020"]
def defaultAllowed (poolOneOnSome twoTciCodepoint : Bool) : Bool :=
  !(poolOneOnSome || twoTciCodepoint)

/-- The TPC command comes from Table 7.1.1-1, and can be jointly coded in DCI format 2_3 or
indicated by DCI format 1_1; positioning SRS uses its own path loss RS `pathlossReferenceRS-Pos`. -/
@[req "REQ-38213-7.3.1-025" "REQ-38213-7.3.1-028" "REQ-38213-7.3.1-030" "REQ-38213-7.3.1-059"]
def positioningRs (configured : Option Nat) (fallback : Nat) : Nat := configured.getD fallback

/-- The UE can maintain more path loss estimates for positioning SRS, on top of four. -/
@[req "REQ-38213-7.3.1-065"]
def estimates (capability : Nat) : Nat := 4 + capability

/-- In RRC_INACTIVE (or outside the BWP for RedCap hopping) the UL BWP is that of the NUL or SUL
configuration. -/
@[req "REQ-38213-7.3.1-066" "REQ-38213-7.3.1-068" "REQ-38213-7.3.1-070" "REQ-38213-7.3.1-071"]
def srsBwp {α : Type} (inactive : Bool) (active configured : α) : α :=
  if inactive then configured else active

/-- Without a usable `pathlossReferenceRS-Pos` the UE uses the SS/PBCH block of its MIB. -/
@[req "REQ-38213-7.3.1-069"]
def posRs {α : Type} (configured : Option α) (measurable : Bool) (mibSsb : α) : α :=
  if measurable then configured.getD mibSsb else mibSsb

/-! ### Power headroom (clause 7.7.1) -/

structure TwoTci where
  twoPhr : Bool
  twoSrsSets : Bool
  twoTciStates : Bool
  multipanel : Bool

/-- With `twoPHRMode`, two SRS resource sets, two indicated TCI states and SDM or SFN, a report
is computed per TCI state. -/
@[req "REQ-38213-7.7.1-002" "REQ-38213-7.7.1-003" "REQ-38213-7.7.1-004" "REQ-38213-7.7.1-005"]
def perTciReport (c : TwoTci) : Bool :=
  c.twoPhr && c.twoSrsSets && c.twoTciStates && c.multipanel

@[req "REQ-38213-7.7.1-006" "REQ-38213-7.7.1-007" "REQ-38213-7.7.1-022" "REQ-38213-7.7.1-023"]
def reports (c : TwoTci) : Nat := if perTciReport c then 2 else 1

@[req "REQ-38213-7.7.1-024" "REQ-38213-7.7.1-025" "REQ-38213-7.7.1-026" "REQ-38213-7.7.1-027"]
theorem reports_le_two (c : TwoTci) : reports c ≤ 2 := by
  unfold reports
  split <;> omega

/-- The second report uses the `p0AlphaSetforPUSCH` and path loss RS of the second TCI state. -/
@[req "REQ-38213-7.7.1-050"]
def secondSource {α : Type} (first second : α) (report : Nat) : α :=
  if report = 2 then second else first

/-- Dynamic power sharing in EN-DC or NE-DC: the headroom of the first PUSCH on the determined
NR slot. -/
@[req "REQ-38213-7.7.1-015"]
def enDcSlot (puschSlots : List Nat) : Option Nat := puschSlots.min?

@[req "REQ-38213-7.7.1-055" "REQ-38213-7.7.1-056" "REQ-38213-7.7.1-057" "REQ-38213-7.7.1-058"]
def providesSecond (c : TwoTci) : Bool := perTciReport c

/-- With two CORESET pools and `sTx-2Panel`, the reports follow the pools. -/
@[req "REQ-38213-7.7.1-066" "REQ-38213-7.7.1-067" "REQ-38213-7.7.1-068" "REQ-38213-7.7.1-069"]
def twoPanel (twoSrs twoTci secondPoolOne stx : Bool) : Bool := twoSrs && twoTci && secondPoolOne && stx

@[req "REQ-38213-7.7.1-070" "REQ-38213-7.7.1-073" "REQ-38213-7.7.1-074" "REQ-38213-7.7.1-075"]
theorem twoPanel_needs_capability (a b c : Bool) : twoPanel a b c false = false := by
  simp [twoPanel]

/-- With `phr-AssumedPUSCH-Reporting` and a dynamic transform precoder field, the assumed PUSCH
uses the parameters of the actual one except the waveform. -/
@[req "REQ-38213-7.7.1-077" "REQ-38213-7.7.1-080"]
def assumedParameters {α : Type} (actual : α) : α := actual

inductive Reduction | mpr | aMpr | pMpr | deltaTc
  deriving Repr, DecidableEq

/-- `MPR`, `A-MPR`, `P-MPR` and `ΔT_C` are defined in the parts of TS 38.101, not here. -/
@[req "REQ-38213-7.7.1-032"]
def definedIn (_r : Reduction) : List String := ["38.101-1", "38.101-2", "38.101-3", "38.101-5"]

/-! ### PRACH (clause 7.4) -/

/-- The path loss reference of a PDCCH order PRACH depends on the association indicator and cell
indicator fields: the SS/PBCH block of the cell of the order, or of the additional PCI. -/
@[req "REQ-38213-7.4-010" "REQ-38213-7.4-011" "REQ-38213-7.4-012" "REQ-38213-7.4-013"]
def usesOrderCell (indicatorPresent cellFieldZero indicatorZero additionalPci : Bool) : Bool :=
  !indicatorPresent || cellFieldZero || (indicatorZero && !additionalPci)

@[req "REQ-38213-7.4-014" "REQ-38213-7.4-015" "REQ-38213-7.4-017" "REQ-38213-7.4-020"]
def orderReference (orderCell : Bool) (own additional : Nat) : Nat :=
  if orderCell then own else additional

/-- Without a matching response in the window the UE retransmits and ramps, except when the beam
changes, which suspends the ramping counter; the same for reduced power or fewer repetitions. -/
@[req "REQ-38213-7.4-024" "REQ-38213-7.4-025" "REQ-38213-7.4-028"]
def suspendRamping (beamChanged fewerRepetitions : Bool) : Bool := beamChanged || fewerRepetitions

@[req "REQ-38213-7.4-026" "REQ-38213-7.4-027"]
def maySuspendForPower (reducedByAllocation : Bool) : Bool := reducedByAllocation

end FiveGLean.TS38213.PowerCases
