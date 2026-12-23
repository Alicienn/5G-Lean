/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.Fields.Basic

/-!
# TS 36.331 clause 6: what the UE assumes when a field is absent

The defaults and the assumptions that the field descriptions attach to an absent
field.
-/

namespace FiveGLean.TS36331.Fields.Defaults

open FiveGLean.TS36331.Fields

/-- A value that may also be infinite. -/
inductive Timer where
  | sf (subframes : Nat)
  | infinity
  deriving Repr, DecidableEq

/-! ## Random access -/

/-- `cb-Msg3-MaxAttemptNum` absent: no re-attempt, so one attempt in all. -/
@[req "REQ-36331-6.3.2-004"]
def msg3Attempts (field : Option Nat) : Nat := field.getD 1

/-- The same for NB-IoT. -/
@[req "REQ-36331-6.7.3.2-007"]
def nbMsg3Attempts (field : Option Nat) : Nat := msg3Attempts field

/-- `maxNumPreambleAttemptCE` absent: the value `n3`. -/
@[req "REQ-36331-6.3.2-108"]
def maxPreambleAttemptCe (field : Option Nat) : Nat := field.getD 3

/-- `connEstFailOffset` absent: the offset `Qoffsettemp` is infinite. -/
@[req "REQ-36331-6.3.2-126"]
def qOffsetTemp (connEstFailOffset : Option Nat) : Timer :=
  match connEstFailOffset with
  | some v => .sf v
  | none => .infinity

/-- The same for NB-IoT. -/
@[req "REQ-36331-6.7.3.2-048"]
def nbQOffsetTemp (connEstFailOffset : Option Nat) : Timer := qOffsetTemp connEstFailOffset

theorem absent_offset_is_infinite : qOffsetTemp none = .infinity := rfl

/-- `sCellDeactivationTimer`: an absent field deletes the value and the timer is
infinite, whatever was stored before. -/
@[req "REQ-36331-6.3.2-064"]
def sCellDeactivationTimer (_stored : Option Nat) (field : Option Nat) : Timer :=
  match field with
  | some v => .sf v
  | none => .infinity

theorem absent_deactivation_timer_forgets (a b : Option Nat) :
    sCellDeactivationTimer a none = sCellDeactivationTimer b none := rfl

/-- `ce-authorisationOffset` absent: `Qoffsetauthorization` is 0 dB. -/
@[req "REQ-36331-6.7.2-009"]
def qOffsetAuthorisation (field : Option Int) : Int := field.getD 0

/-! ## Physical channel configuration -/

/-- The maximum PDSCH channel bandwidth in CE mode A and B, in kHz: absent
means the existing value is released and 1.4 MHz applies. -/
@[req "REQ-36331-6.3.2-084"]
def ceMaxPdschBandwidthKHz (_stored field : Option Nat) : Nat := field.getD 1400

/-- The TBS index table: an index, with the standard index applied when the
alternative is not configured. -/
inductive TbsIndex where
  | standard (i : Nat)
  | alternative (i : Nat)
  deriving Repr, DecidableEq

/-- `tbsIndexAlt` not configured: ITBS 26 of the standard table. -/
@[req "REQ-36331-6.3.2-087"]
def itbs26 (tbsIndexAlt : Option Nat) : TbsIndex :=
  match tbsIndexAlt with
  | some i => .alternative i
  | none => .standard 26

/-- ITBS 33 is the standard one when neither `tbsIndexAlt` nor `tbsIndexAlt2`
configures an alternative. -/
@[req "REQ-36331-6.3.2-088" "REQ-36331-6.3.2-089"]
def itbs33 (tbsIndexAlt tbsIndexAlt2 : Option Nat) : TbsIndex :=
  match tbsIndexAlt, tbsIndexAlt2 with
  | some i, _ => .alternative i
  | none, some i => .alternative i
  | none, none => .standard 33

/-- The same rule for the slot and subslot operation. -/
@[req "REQ-36331-6.3.2-181" "REQ-36331-6.3.2-182"]
def itbs33Stti (tbsIndexAltStti tbsIndexAlt2Stti : Option Nat) : TbsIndex :=
  itbs33 tbsIndexAltStti tbsIndexAlt2Stti

/-- ITBS 37 is the standard one unless `tbsIndexAlt3-STTI` configures an
alternative. -/
@[req "REQ-36331-6.3.2-183"]
def itbs37Stti (tbsIndexAlt3Stti : Option Nat) : TbsIndex :=
  match tbsIndexAlt3Stti with
  | some i => .alternative i
  | none => .standard 37

/-- The CQI table of TS 36.213 in use. -/
inductive CqiTable where
  | table7231
  | alternative256
  | alternative1024
  deriving Repr, DecidableEq

/-- Without `altCQI-Table` and `altCQI-Table-1024QAM`, Table 7.2.3-1 applies for
all subframes and CSI processes. -/
@[req "REQ-36331-6.3.2-009"]
def cqiTable (altCqiTable altCqiTable1024 : Bool) : CqiTable :=
  if altCqiTable1024 then .alternative1024
  else if altCqiTable then .alternative256
  else .table7231

/-- The same rule for the slot and subslot operation. -/
@[req "REQ-36331-6.3.2-180"]
def cqiTableStti (altCqiTable altCqiTable1024 : Bool) : CqiTable :=
  cqiTable altCqiTable altCqiTable1024

theorem no_alternative_table_uses_7231 : cqiTable false false = .table7231 := rfl

/-- Where the starting OFDM symbol of EPDCCH and of the PDSCH it schedules comes
from. -/
inductive EpdcchStart where
  | configured (symbol : Nat)
  /-- Derived from PCFICH. -/
  | fromPcfich
  deriving Repr, DecidableEq

/-- Without `startSymbol` a stored value is released and the symbol is derived
from PCFICH. -/
@[req "REQ-36331-6.3.2-045"]
def epdcchStartSymbol (_stored field : Option Nat) : EpdcchStart :=
  match field with
  | some s => .configured s
  | none => .fromPcfich

/-- Subframes where the UE monitors the EPDCCH UE-specific search space: the
configured pattern, or every subframe without one, minus the exceptions of
TS 36.213. -/
@[req "REQ-36331-6.3.2-046" "REQ-36331-6.3.2-047"]
def epdcchMonitored (pattern : Option (List Nat)) (excepted : List Nat) (subframe : Nat) : Bool :=
  !excepted.contains subframe && (pattern.map (·.contains subframe)).getD true

theorem no_pattern_monitors_all_but_exceptions (e : List Nat) (s : Nat) (h : s ∉ e) :
    epdcchMonitored none e s = true := by
  simp [epdcchMonitored, h]

/-- The maximum energy detection threshold of TS 37.213: the signalled value,
otherwise the default. -/
@[req "REQ-36331-6.3.2-095"]
def maxEnergyDetectionThreshold (field : Option Int) (default37213 : Int) : Int :=
  field.getD default37213

/-- `pusch-maxNumRepetitionCEmodeA` not configured: the default of TS 36.213. -/
@[req "REQ-36331-6.3.2-124"]
def puschMaxRepetition (field : Option Nat) (default36213 : Nat) : Nat := field.getD default36213

/-! ## Physical cell identity ranges -/

/-- A range of identities: a start and a number of values; absent `range`
means the single start value. -/
def rangeSize (range : Option Nat) : Nat := range.getD 1

/-- Whether identity `p` is in the range that starts at `start`. -/
def inRange (start : Nat) (range : Option Nat) (p : Nat) : Bool :=
  decide (start ≤ p ∧ p < start + rangeSize range)

/-- `PhysCellIdRange`: an absent `range` is one value. -/
@[req "REQ-36331-6.3.4-021"]
def pciInRange := inRange

/-- `PhysCellIdRangeNR`. -/
@[req "REQ-36331-6.3.4-023"]
def nrPciInRange := inRange

/-- `PhysCellIdRangeUTRA-FDDList`, over primary scrambling codes. -/
@[req "REQ-36331-6.3.4-024"]
def scramblingCodeInRange := inRange

/-- Several ranges, which may overlap: an identity is listed when any of them
holds it. -/
@[req "REQ-36331-6.3.4-020" "REQ-36331-6.3.4-022"]
def inSomeRange (ranges : List (Nat × Option Nat)) (p : Nat) : Bool :=
  ranges.any fun r => inRange r.1 r.2 p

theorem single_value_range (s p : Nat) : inRange s none p = true ↔ p = s := by
  unfold inRange rangeSize
  rw [decide_eq_true_iff, Option.getD_none]
  omega

/-! ## Neighbour cell services -/

/-- A service list of neighbour cells: absent means that the service is not
available on them. -/
def availableInNeighbour (neighbourList : Option (List Nat)) (cell : Nat) : Bool :=
  (neighbourList.map (·.contains cell)).getD false

/-- MBMS services of `SCPTMConfiguration`. -/
@[req "REQ-36331-6.2.2-049"]
def scptmInNeighbour := availableInNeighbour

/-- The same in `SCPTMConfiguration-BR`, for BL UEs and UEs in CE. -/
@[req "REQ-36331-6.2.2-050"]
def scptmBrInNeighbour := availableInNeighbour

/-- The same in `SCPTMConfiguration-NB`. -/
@[req "REQ-36331-6.7.2-008"]
def scptmNbInNeighbour := availableInNeighbour

/-- A service of an `SC-MTCH-InfoList`. -/
@[req "REQ-36331-6.3.7-009"]
def scMtchInNeighbour := availableInNeighbour

/-- The same in `SC-MTCH-InfoList-BR`. -/
@[req "REQ-36331-6.3.7-011"]
def scMtchBrInNeighbour := availableInNeighbour

/-- The same in `SC-MTCH-InfoList-NB`. -/
@[req "REQ-36331-6.7.3.7-001"]
def scMtchNbInNeighbour := availableInNeighbour

theorem absent_neighbour_list_means_unavailable (c : Nat) :
    availableInNeighbour none c = false := rfl

/-- `sc-mtch-schedulingInfo` absent: SC-MTCH may be scheduled in any
subframe. -/
@[req "REQ-36331-6.3.7-010"]
def scMtchSubframes (scheduling : Option (List Nat)) (subframe : Nat) : Bool :=
  (scheduling.map (·.contains subframe)).getD true

/-! ## System information -/

/-- `semiStaticCFI-MBMS` value 0: CFI is read from PCFICH; otherwise the UE may
assume the signalled CFI in the CAS. `none` means PCFICH. -/
@[req "REQ-36331-6.2.2-013"]
def mbmsCfi (field : Nat) : Option Nat := if field == 0 then none else some field

/-- Extended DRX in idle mode stays in use only while the SIB1 field of the core
network the UE is connected to is present. -/
@[req "REQ-36331-6.2.2-051" "REQ-36331-6.2.2-052"]
def eDrxStays (connectedTo5gc eDrxAllowed eDrxAllowed5gc : Bool) : Bool :=
  if connectedTo5gc then eDrxAllowed5gc else eDrxAllowed

theorem eDrx_stops_without_the_field (b : Bool) :
    eDrxStays false false b = false ∧ eDrxStays true b false = false := ⟨rfl, rfl⟩

/-- A frequency without satellite information, while satellite assistance is
broadcast, has terrestrial cells, and any stored value is deleted. -/
@[req "REQ-36331-6.3.1-015"]
def terrestrialFrequency {α : Type} (satelliteSibBroadcast : Bool) (field _stored : Option α) :
    Option α × Bool :=
  (field, satelliteSibBroadcast && field.isNone)

/-- The same for NB-IoT. -/
@[req "REQ-36331-6.7.3.1-006"]
def nbTerrestrialFrequency {α : Type} (satelliteSibBroadcast : Bool)
    (field stored : Option α) : Option α × Bool :=
  terrestrialFrequency satelliteSibBroadcast field stored

/-- The NB-IoT downlink bitmap, one flag per subframe: absent means all valid,
except the subframes that carry synchronisation signals, broadcast channel or
SIB1-NB. -/
@[req "REQ-36331-6.7.2-010"]
def nbValidSubframe (bitmap : Option (Nat → Bool)) (carriesCommon : Nat → Bool) (sf : Nat) :
    Bool :=
  match bitmap with
  | some b => b sf
  | none => !carriesCommon sf

/-- A sidelink pool without the A2X field in any configured pool leaves the UE
free to use a non-dedicated pool. -/
@[req "REQ-36331-6.3.8-006"]
def a2xPool (dedicatedPools nonDedicatedPools : List Nat) : List Nat :=
  if dedicatedPools.isEmpty then nonDedicatedPools else dedicatedPools

/-- `uncertainty`: the number of inaccurate least significant bits of the
reference microseconds field. -/
@[req "REQ-36331-6.3.2-199"]
def refMicrosecondsAccurate (uncertaintyLsbs value : Nat) : Nat :=
  value / 2 ^ uncertaintyLsbs * 2 ^ uncertaintyLsbs

theorem exact_without_uncertainty (v : Nat) : refMicrosecondsAccurate 0 v = v := by
  simp [refMicrosecondsAccurate]

/-- The number of supported MIMO layers is one for category 0 and 1 UEs that
leave the field out. -/
@[req "REQ-36331-6.3.6-061"]
def supportedLayers (category : Nat) (field : Option Nat) : Option Nat :=
  match field with
  | some l => some l
  | none => if category == 0 || category == 1 then some 1 else none

end FiveGLean.TS36331.Fields.Defaults
