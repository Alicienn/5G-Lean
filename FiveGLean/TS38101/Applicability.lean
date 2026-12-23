/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101.Types

/-!
# Applicability of requirements (clauses 4.2, 4.3, 5.1, 6.1, 6.1A, 6.2A.3)

The suffixes of the clause numbers select requirement sets: none for a single
carrier, A for CA, D for UL MIMO, E for sidelink, G for Tx diversity, H for CA
with UL MIMO.
-/

namespace FiveGLean.TS38101

/-- The requirement set of a clause suffix. -/
inductive Suffix
  | single
  | a
  | d
  | e
  | g
  | h
  deriving DecidableEq, Repr

/-- Tx diversity requirements: 4Tx for `txDiversity4Tx-r18`, 2Tx for
`txDiversity-r16` or `txDiversity2Tx-r18`. -/
@[req "REQ-38101-1-4.2-001"]
def txdRequirementTx (txd2 txd4 : Bool) : Option Nat :=
  if txd4 then some 4 else if txd2 then some 2 else none

/-- Advanced V2X, public safety and other sidelink terminals meet all
requirements of suffix E. -/
@[req "REQ-38101-1-4.3-001"]
def sidelinkSuffixes (v2x publicSafety commercial : Bool) : List Suffix :=
  if v2x || publicSafety || commercial then [.e] else []

/-- SUL: the terminal transmits on the uplink or the supplementary uplink at a
time, with the single carrier requirements (Table 5.2C-1) or those of the
active CA configuration (Tables 5.2C-2 to 5.2C-4). -/
@[req "REQ-38101-1-4.3-002" "REQ-38101-1-4.3-003"]
def sulRequirementSet (caOnUplink : Bool) : Suffix := if caOnUplink then .a else .single

/-- In a shared spectrum wideband channel the uplink sub-bands are contiguous. -/
@[req "REQ-38101-1-4.3-004"]
def subBandsContiguous : List Nat → Bool
  | a :: b :: rest => b == a + 1 && subBandsContiguous (b :: rest)
  | _ => true

/-- Inter-band NR-DC meets the requirements of the corresponding CA
configuration unless stated otherwise. -/
@[req "REQ-38101-1-4.3-005"]
def nrDcSuffix : Suffix := .a

/-- Intra-band contiguous uplink CA with UL MIMO or Tx diversity: the suffix
that applies, with all uplink carriers using the antenna feature. -/
@[req "REQ-38101-1-4.3-006" "REQ-38101-1-4.3-007"]
def intraCaAntennaSuffix (ulMimo : Bool) : Suffix := if ulMimo then .h else .a

/-- Inter-band uplink CA with UL MIMO: suffix H for the bands said to use it. -/
@[req "REQ-38101-1-4.3-008"]
def interBandCaSuffix (mimoBands : List Nat) : Suffix := if mimoBands.isEmpty then .a else .h

/-- A reference to FR2 covers FR2-1 and FR2-2 (Table 5.1-1, frequencies in
MHz). -/
@[req "REQ-38101-1-5.1-001"]
def inFr2 (fMHz : Nat) : Bool :=
  decide (24250 ≤ fMHz ∧ fMHz ≤ 52600) || decide (52600 < fMHz ∧ fMHz ≤ 71000)

/-- Band n90 takes the transmitter requirements of n41. -/
@[req "REQ-38101-1-6.1-003"]
def requirementBand (band : Nat) : Nat := if band = 90 then 41 else band

theorem requirementBand_idem (b : Nat) : requirementBand (requirementBand b) = requirementBand b := by
  unfold requirementBand
  split <;> simp_all

/-- SRS bandwidth aggregation with `posSRS-BWA-IndependentCA-RRC-Connected-r18`
takes the intra-band contiguous CA requirements for SRS only. -/
@[req "REQ-38101-1-6.1A-001"]
def srsAggregationSuffix (posSrsBwa : Bool) : Option Suffix :=
  if posSrsBwa then some .a else none

/-- The MPR table is a limit only when the clause condition holds (different
DMRS initialisation for CA, the same CDM group for UL MIMO); otherwise the UE
may reduce more. -/
def mprLimit (conditionHolds : Bool) (table : Db) : Option Db :=
  if conditionHolds then some table else none

/-- The reduction used is allowed. -/
def mprUseAllowed (limit : Option Db) (used : Db) : Bool := limit.all fun l => decide (used ≤ l)

/-- CA without `dualPA-Architecture`: higher MPR is allowed with identical DMRS
initialisation. -/
@[req "REQ-38101-1-6.1-001"]
def caMprAllowed (dmrsInitDiffers : Bool) (table used : Db) : Bool :=
  mprUseAllowed (mprLimit dmrsInitDiffers table) used

/-- UL MIMO: higher MPR is allowed outside transmission on ports of one CDM
group. -/
@[req "REQ-38101-1-6.1-002"]
def mimoMprAllowed (sameCdmGroup : Bool) (table used : Db) : Bool :=
  mprUseAllowed (mprLimit sameCdmGroup table) used

theorem caMprAllowed_outside (table used : Db) : caMprAllowed false table used = true := rfl

/-- Additional spurious emission requirements of intra-band CA are those the
network signals at handover or in broadcast. -/
@[req "REQ-38101-1-6.2A.3.1.3-001"]
def caSpurRequirementApplies (signalled : List String) (ns : String) : Bool :=
  signalled.contains ns

end FiveGLean.TS38101
