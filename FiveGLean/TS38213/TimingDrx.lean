/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.UplinkTiming
import FiveGLean.TS38213.PdcchValidation

/-!
# TS 38.213 clauses 4.2 and 10.3: timing advance offsets and the DCI format 2_6 configuration

The timing advance computation is in `UplinkTiming` and the wake-up and dormancy rules in
`PdcchValidation`.
-/

namespace FiveGLean.TS38213.TimingDrx

/-! ### Timing advance offsets (clause 4.2) -/

/-- `N_TA,offset` comes from `n-TimingAdvanceOffset`, else from TS 38.133. -/
@[req "REQ-38213-4.2-001" "REQ-38213-4.2-007"]
def taOffset (configured : Option Nat) (default133 : Nat) : Nat := configured.getD default133

/-- With two TAGs or two TCI state sets a second offset can be provided. -/
@[req "REQ-38213-4.2-002" "REQ-38213-4.2-003" "REQ-38213-4.2-005" "REQ-38213-4.2-006"]
def offsetOfTag (first : Nat) (second : Option Nat) (secondTag : Bool) : Nat :=
  if secondTag then second.getD first else first

/-- An SRS resource set without `followUnifiedTCI-StateSRS` takes the TAG from `tag-Id-ptr`. -/
@[req "REQ-38213-4.2-004"]
def srsTag (follow : Bool) (unifiedTag pointerTag : Nat) : Nat :=
  if follow then unifiedTag else pointerTag

/-- A timing advance command moves the uplink of every serving cell of the TAG. -/
@[req "REQ-38213-4.2-010"]
def cellsAdjusted (cellTag : List (Nat × Nat)) (tag : Nat) : List Nat :=
  (cellTag.filter (·.2 == tag)).map (·.1)

/-- Synchronous contiguous intra-band EN-DC with `ul-TimingAlignmentEUTRA-NR` 'required' and
different MCG and SCG timings: every serving cell of the band follows the MCG timing. -/
@[req "REQ-38213-4.2-011"]
def endcTiming (required differ : Bool) (mcg own : Int) : Int :=
  if required && differ then mcg else own

/-- Then the cells of the band transmit with one common timing, whatever their own is. -/
theorem endcTiming_common (mcg a b : Int) : endcTiming true true mcg a = endcTiming true true mcg b :=
  rfl

/-- A PUSCH, SRS or PUCCH of one CG does not overlap a preamble of the other CG. -/
@[req "REQ-38213-4.2-012"]
def ulAllowed (overlapsOtherCgPreamble : Bool) : Bool := !overlapsOtherCgPreamble

/-- An uncompensated downlink timing change moves the uplink accordingly. -/
@[req "REQ-38213-4.2-027"]
def followsDownlink (dlChange uplinkByCommand : Int) : Int := dlChange - uplinkByCommand

/-- Two TAGs on a UL BWP: the downlink timing difference stays within the limit. -/
@[req "REQ-38213-4.2-028"]
def timingDifferenceOk (first second limit : Nat) : Bool :=
  decide (max first second - min first second ≤ limit)

/-- A UE in RRC_INACTIVE with `posUE-TA-AutoAdjustment` updates `N_TA` at reselection only with
`autonomousTA-AdjustmentEnabled`, else keeps the last serving cell value. -/
@[req "REQ-38213-4.2-029" "REQ-38213-4.2-030" "REQ-38213-4.2-031"]
def nTaAfterReselection (autonomous : Bool) (lastServing updated : Nat) : Nat :=
  if autonomous then updated else lastServing

/-- No change of the UE or common TA within an OCC group if it would break phase continuity. -/
@[req "REQ-38213-4.2-034"]
def changeAllowed (inOccGroup breaksContinuity : Bool) : Bool := !(inOccGroup && breaksContinuity)

/-- Without `sTx-2Panel`, transmissions of two TAGs do not overlap unless the UE indicates the
capability. -/
@[req "REQ-38213-4.2-035"]
def tagOverlapAllowed (stx2Panel capability : Bool) : Bool := stx2Panel || capability

/-- With ephemeris or `atg-gNB-Location`, the UE pre-compensates the two way delay of the
service link; the synchronization reference point is aligned up to `N_TA,offset`. -/
@[req "REQ-38213-4.2-036" "REQ-38213-4.2-041"]
def preCompensation (roundTrip offset : Int) : Int := roundTrip + offset

/-! ### DCI format 2_6 configuration (clause 10.3) -/

structure PsConfig where
  psRnti : Nat
  searchSpaces : Nat
  payloadSize : Nat
  position : Nat

@[req "REQ-38213-10.3-001" "REQ-38213-10.3-002" "REQ-38213-10.3-003" "REQ-38213-10.3-004"]
def wakeUpBit (c : PsConfig) (payload : List Bool) : Option Bool := payload[c.position]?

@[req "REQ-38213-10.3-005"]
def bitLocation (c : PsConfig) : Nat := c.position

/-- The dormancy bitmap follows the wake-up bit. -/
@[req "REQ-38213-10.3-009" "REQ-38213-10.3-012"]
def bitmapAfter (c : PsConfig) (nGroups : Nat) (payload : List Bool) : List Bool :=
  (payload.drop (c.position + 1)).take nGroups

theorem bitmapAfter_length (c : PsConfig) (n : Nat) (p : List Bool) :
    (bitmapAfter c n p).length ≤ n := List.length_take_le _ _

/-- Monitoring starts `ps-Offset` before the on duration slot. -/
@[req "REQ-38213-10.3-016"]
def monitoringStart (onDurationSlot offset : Nat) : Nat := onDurationSlot - offset

/-- DCI formats 2_6 of one DRX cycle agree. -/
@[req "REQ-38213-10.3-018"]
def cycleConsistent (bits : List Bool) : Bool := bits.eraseDups.length ≤ 1

/-- With a minimum time gap the UE is not required to monitor within the `X` slots before the on
duration (Table 10.3-1). -/
@[req "REQ-38213-10.3-020" "REQ-38213-10.3-021"]
def monitoringRequired (onDurationSlot x slot : Nat) : Bool := decide (slot + x < onDurationSlot)

/-- A UE with the search spaces but no occasion outside Active Time reports nothing to skip the
timer. -/
@[req "REQ-38213-10.3-028" "REQ-38213-10.3-030"]
def noOccasion (outsideActiveTime : List Nat) : Bool := outsideActiveTime.isEmpty

/-- SCell dormancy by DCI formats 0_1, 0_3, 1_1 and 1_3 with an indication field (primary cell,
carrier indicator absent or 0); a `1` leaves the dormant BWP. -/
@[req "REQ-38213-10.3-032" "REQ-38213-10.3-035" "REQ-38213-10.3-037"]
def carriesDormancy (hasField : Bool) (carrierIndicator : Option Nat) : Bool :=
  hasField && carrierIndicator.all (· == 0)

/-- DCI format 1_1 or 1_3 without scheduling (all zero FDRA for resource allocation type 0, all
one for type 1, either for dynamic switching) indicates dormancy, with the fields of the scheduling information used as a bitmap. -/
@[req "REQ-38213-10.3-047" "REQ-38213-10.3-048" "REQ-38213-10.3-049"]
def dormancyOnly (fdra : List Bool) (type0 dynamicSwitch : Bool) : Bool :=
  if dynamicSwitch then Validation.allOnes fdra || Validation.allZeros fdra
  else if type0 then Validation.allZeros fdra
  else Validation.allOnes fdra

/-- The fields of the scheduled transport blocks that form the dormancy bitmap. -/
@[req "REQ-38213-10.3-051" "REQ-38213-10.3-052" "REQ-38213-10.3-053"]
def transportBlockFields : List String :=
  ["modulation and coding scheme", "new data indicator", "redundancy version"]

/-- The other fields that follow them. -/
@[req "REQ-38213-10.3-055" "REQ-38213-10.3-056" "REQ-38213-10.3-057"]
def otherFields : List String :=
  ["HARQ process number", "antenna port(s)", "DMRS sequence initialization"]

@[req "REQ-38213-10.3-049" "REQ-38213-10.3-050" "REQ-38213-10.3-060" "REQ-38213-10.3-062"]
def bitmapFields : List String := transportBlockFields ++ otherFields

/-- With a dormant BWP that is not the default one, the BWP inactivity timer is not used. -/
@[req "REQ-38213-10.3-064"]
def inactivityTimerUsed (dormantIsDefault dormantActive : Bool) : Bool :=
  !(dormantActive && !dormantIsDefault)

end FiveGLean.TS38213.TimingDrx
