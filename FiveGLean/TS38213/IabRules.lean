/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.IabAvailability
import FiveGLean.TS38213.IabSlot
import FiveGLean.TS38213.IabSlotFormatTable

/-!
# TS 38.213 clause 14: configuration of the IAB-MT and IAB-DU
-/

namespace FiveGLean.TS38213.IabRules

open Iab SlotFormat

/-! ### Initial access of the IAB-MT -/

/-- The UE statements of clauses 4 to 13 apply to the IAB-MT, and its initial access is that
of a UE, with PRACH occasions of TS 38.211. -/
@[req "REQ-38213-14-001" "REQ-38213-14-002" "REQ-38213-14-004" "REQ-38213-14-007"]
def asUe {Procedure : Type} (ue : Procedure) : Procedure := ue

/-- The association period comes from the PRACH configuration period; an association pattern
period holds the association periods until the pattern repeats. -/
@[req "REQ-38213-14-005" "REQ-38213-14-006"]
def associationPattern (periodMs nPeriods : Nat) : Nat := periodMs * nPeriods

/-- Table 14-1 has a row for each PRACH configuration period. -/
@[req "REQ-38213-14-008"]
def tableRow (periodMs : Nat) : Option (List Nat) := assocPeriods periodMs

/-! ### Timing -/

/-- `T_TA` is the difference between reception and transmission time of the IAB-MT, and the
same `T_delta` index serves the Case-6 and Case-7 modes. -/
@[req "REQ-38213-14-018" "REQ-38213-14-022"]
def tTa (rx tx : Int) : Int := rx - tx

/-- A Timing Case Indication MAC CE gives the transmission timing mode of a slot. -/
@[req "REQ-38213-14-024"]
def modeOfSlot (indication : Nat → Option TxMode) (slot : Nat) : TxMode :=
  txMode (indication slot)

/-! ### Slot configuration -/

/-- The slot format has downlink, uplink and flexible symbols, per IAB-DU cell from the F1
configuration and per IAB-MT serving cell from `tdd-UL-DL-ConfigurationDedicated-IAB-MT`. -/
@[req "REQ-38213-14-030" "REQ-38213-14-031" "REQ-38213-14-032"]
def cellFormat (du : Bool) (duCfg mtCfg : List Sym) : List Sym := if du then duCfg else mtCfg

/-- A slot configuration gives the slot index and the symbols of the slot. -/
structure SlotConfig where
  slotIndex : Nat
  symbols : Slot
  deriving Repr

@[req "REQ-38213-14-034" "REQ-38213-14-035" "REQ-38213-14-036" "REQ-38213-14-037"]
def configOfSlot (configs : List SlotConfig) (slot : Nat) : Option SlotConfig :=
  configs.find? (·.slotIndex == slot)

/-- With several serving cells, directional collision handling and half-duplex TDD CA, the
directional collision rules of clause 11.1 apply. -/
@[req "REQ-38213-14-048"]
def resolvesCollisions (nCells : Nat) (handling halfDuplex : Bool) : Bool :=
  decide (1 < nCells) && handling && halfDuplex

/-- Table 14-2 gives for each format the symbols of a slot with normal cyclic prefix. -/
@[req "REQ-38213-14-051" "REQ-38213-14-052" "REQ-38213-14-053" "REQ-38213-14-054"]
def formatSymbol (format symbol : Nat) : Option Sym := (iabFormat format).bind (·[symbol]?)

/-! ### Guard symbols and RB sets -/

/-- Guard symbols for the Case-1, Case-6 and Case-7 modes are not used at IAB-MT and IAB-DU
transitions; symbols of a DU cell are hard, soft or unavailable. -/
@[req "REQ-38213-14-629" "REQ-38213-14-630"]
def usableSymbols (slot guard : Nat) : Nat := slot - guard

/-- RB sets are configured, at least as large as the smallest RBG of the FDM required cells. -/
@[req "REQ-38213-14-644" "REQ-38213-14-645"]
def rbSetSizeOk (size smallestRbg : Nat) : Bool := decide (smallestRbg ≤ size)

/-! ### Availability indicator, DCI format 2_5 -/

structure AiConfig where
  rnti : Nat
  payloadSize : Nat
  searchSpace : Nat
  duCell : Nat
  positionInDci : Nat
  deriving Repr

@[req "REQ-38213-14-657" "REQ-38213-14-658" "REQ-38213-14-660" "REQ-38213-14-661"]
def aiFieldStart (c : AiConfig) : Nat := c.positionInDci

/-- A combination gives the availability of the soft symbols or RB sets of the DU cell, mapped
to an AI index value. -/
structure Combination where
  id : Nat
  availability : List Nat
  deriving Repr, DecidableEq

@[req "REQ-38213-14-662" "REQ-38213-14-663" "REQ-38213-14-664"]
def combinationFor (combos : List Combination) (aiValue : Nat) : Option Combination :=
  combos.find? (·.id == aiValue)

/-- Without the frequency domain list the availability is that of the slot combinations; the
SCS is that of the cell configuration or RB set configuration. -/
@[req "REQ-38213-14-665" "REQ-38213-14-666" "REQ-38213-14-667"]
def availabilityScs (cellScs rbSetScs : Nat) (rbGroups : Bool) : Nat :=
  if rbGroups then rbSetScs else cellScs

/-- The values apply from the earliest DU slot overlapping the MT slot of the DCI, for at least
the monitoring periodicity of the format. -/
@[req "REQ-38213-14-668" "REQ-38213-14-669"]
def aiSlots (firstDuSlot nSlots periodicity : Nat) : Option (List Nat) :=
  if periodicity ≤ nSlots then some ((List.range nSlots).map (firstDuSlot + ·)) else none

theorem aiSlots_length (f n p : Nat) (l : List Nat) (h : aiSlots f n p = some l) :
    p ≤ l.length := by
  unfold aiSlots at h
  split at h
  · cases h; simpa
  · cases h

/-- Table 14-3 has the columns value and indication. -/
@[req "REQ-38213-14-672" "REQ-38213-14-673" "REQ-38213-14-674"]
def valueOfTypes (dl ul flexible : Bool) : Nat :=
  (if dl then 1 else 0) + (if ul then 2 else 0) + (if flexible then 4 else 0)

theorem valueOfTypes_roundtrip (a b c : Bool) :
    resourceAvailability (valueOfTypes a b c) .dl = a ∧
    resourceAvailability (valueOfTypes a b c) .ul = b ∧
    resourceAvailability (valueOfTypes a b c) .flexible = c := by
  cases a <;> cases b <;> cases c <;> decide

@[req "REQ-38213-14-679" "REQ-38213-14-681" "REQ-38213-14-683" "REQ-38213-14-685"]
theorem indication_rows_2_5 :
    resourceAvailability 2 .dl = false ∧ resourceAvailability 3 .flexible = false ∧
    resourceAvailability 4 .ul = false ∧ resourceAvailability 5 .ul = false := by decide

@[req "REQ-38213-14-686" "REQ-38213-14-687" "REQ-38213-14-688"]
theorem indication_rows_6_7 :
    resourceAvailability 6 .ul = true ∧ resourceAvailability 6 .dl = false ∧
    resourceAvailability 7 .flexible = true := by decide

/-- DCI format 2_5 is monitored in a Type3 CSS set or a USS set. -/
@[req "REQ-38213-14-690" "REQ-38213-14-691" "REQ-38213-14-692"]
def aiSearchSpaceOk (commonType3 ueSpecific : Bool) : Bool := commonType3 || ueSpecific

/-- The parent node can restrict the IAB-DU beams and give their QCL reference signals. -/
@[req "REQ-38213-14-693"]
def restrictedRs (restricted : List Nat) (rs : Nat) : Bool := restricted.contains rs

/-- The indication applies in the multiplexing mode, or for simultaneous operation with or
without overlapping frequency resources, or in a given slot. -/
@[req "REQ-38213-14-697" "REQ-38213-14-699" "REQ-38213-14-700"]
def restrictionApplies (modeOk frequencyOk slotOk : Bool) : Bool := modeOk && frequencyOk && slotOk

/-! ### DL transmit power adjustment -/

/-- TCI states or reference signals for the adjustment; the PDSCH EPRE follows from the CSI-RS
EPRE and the offset of the MAC CE. -/
@[req "REQ-38213-14-701" "REQ-38213-14-702" "REQ-38213-14-703" "REQ-38213-14-704"]
def pdschEpre (csiRsEpre offset : Int) : Int := csiRsEpre + offset

/-- Without a TCI state or reference signal the adjustment applies to all of them. -/
@[req "REQ-38213-14-705" "REQ-38213-14-706"]
def adjustedStates (provided : Option (List Nat)) (configured : List Nat) : List Nat :=
  provided.getD configured

/-- The adjustment can be tied to a multiplexing mode, frequency overlap and slots. -/
@[req "REQ-38213-14-707" "REQ-38213-14-708" "REQ-38213-14-709" "REQ-38213-14-710"]
def adjustmentApplies (modeOk frequencyOk slotOk : Bool) : Bool := modeOk && frequencyOk && slotOk

end FiveGLean.TS38213.IabRules
