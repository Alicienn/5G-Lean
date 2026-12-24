/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.FieldMessages
import FiveGLean.TS38331.FieldPhy
import FiveGLean.TS38331.Mbs
import FiveGLean.TS38101FR2.Pcmax

/-!
# TS 38.331 clause 6.3.1: field descriptions of the system information blocks

What the UE does with the fields of SIB2 to SIB26, and what the network has
to respect when it fills them.
-/

namespace FiveGLean.TS38331.FieldSib

open FiveGLean.Spec

/-! ## Cell reselection (SIB2, SIB3, SIB4, SIB5) -/

/-- Whether the UE may measure a high priority frequency only every `interval`
(in the unit of `tHigherPrioritySearch`). Without `highPriorityMeasRelax`, an
interval beyond `Thigher_priority_search` needs both the low mobility and the
not at cell edge criteria. -/
@[req "REQ-38331-6.3.1-001"]
def mayRelaxHighPriority (highPriorityMeasRelax lowMobility notAtCellEdge : Bool)
    (tHigherPrioritySearch interval : Nat) : Bool :=
  highPriorityMeasRelax || (lowMobility && notAtCellEdge)
    || decide (interval ≤ tHigherPrioritySearch)

theorem relax_needs_both_criteria (l e : Bool) (t i : Nat) (beyond : t < i)
    (h : mayRelaxHighPriority false l e t i = true) : l = true ∧ e = true := by
  simpa [mayRelaxHighPriority, Nat.not_le.mpr beyond] using h

/-- The `p-Max` of an FR2 carrier is ignored in this release. -/
def appliedPMax (fr2 : Bool) (pMax : Option Int) : Option Int := if fr2 then none else pMax

theorem fr2_power_is_rf_only (p : Option Int) : appliedPMax true p = none := rfl

/-- Whether a transmit power is allowed on an FR2-1 or FR2-2 carrier: `p-Max` plays no part
and the configured power is that of TS 38.101-2 clause 6.2.4. `none` for a carrier that is not
in FR2, which this rule does not limit. FR2-NTN (TS 38.101-5) is not modelled. -/
@[req "REQ-38331-6.3.1-031"]
def fr2PowerAllowed (fr2 : Bool) (_pMax : Option Int) (rf : TS38101FR2.PcmaxInput)
    (pumax ptmax : Int) : Option Bool :=
  if fr2 then some (TS38101FR2.withinPcmax rf pumax ptmax) else none

/-- A UE with fewer SMTCs than listed picks which to use. -/
def SmtcChoice (supported : Nat) (listed chosen : List Nat) : Prop :=
  chosen.length ≤ supported ∧ ∀ c ∈ chosen, c ∈ listed

theorem first_smtcs_are_a_choice (n : Nat) (l : List Nat) : SmtcChoice n l (l.take n) :=
  ⟨List.length_take_le _ _, fun _ h => List.mem_of_mem_take h⟩

def extensionLists {α β : Type} (base : List α) (extensions : List (Option (List β))) :
    Option (List (List (α × Option β))) :=
  extensions.mapM (ListRules.paired base)

/-- `intraFreqNeighCellList-v1610` has one entry per entry of
`intraFreqNeighCellList`, in the same order. -/
@[req "REQ-38331-6.3.1-004"]
def intraFreqNeighCellLists {α β : Type} (intraFreqNeighCellList : List α)
    (intraFreqNeighCellListV1610 : Option (List β)) :
    Option (List (List (α × Option β))) :=
  extensionLists intraFreqNeighCellList [intraFreqNeighCellListV1610]

/-- Each version of `interFreqCarrierFreqList` that is present has one entry
per entry of the list, in the same order. -/
@[req "REQ-38331-6.3.1-008"]
def interFreqCarrierFreqLists {α β : Type} (interFreqCarrierFreqList : List α)
    (interFreqCarrierFreqListV1610 interFreqCarrierFreqListV1700 interFreqCarrierFreqListV1720
      interFreqCarrierFreqListV1730 interFreqCarrierFreqListV1760 interFreqCarrierFreqListV1800
      interFreqCarrierFreqListV1900 : Option (List β)) :
    Option (List (List (α × Option β))) :=
  extensionLists interFreqCarrierFreqList
    [interFreqCarrierFreqListV1610, interFreqCarrierFreqListV1700,
      interFreqCarrierFreqListV1720, interFreqCarrierFreqListV1730,
      interFreqCarrierFreqListV1760, interFreqCarrierFreqListV1800,
      interFreqCarrierFreqListV1900]

/-- `interFreqNeighCellList-v1610` has one entry per entry of
`interFreqNeighCellList`, in the same order. -/
@[req "REQ-38331-6.3.1-009"]
def interFreqNeighCellLists {α β : Type} (interFreqNeighCellList : List α)
    (interFreqNeighCellListV1610 : Option (List β)) :
    Option (List (List (α × Option β))) :=
  extensionLists interFreqNeighCellList [interFreqNeighCellListV1610]

/-- Each version of `carrierFreqListEUTRA` that is present has one entry per
entry of the list, in the same order. -/
@[req "REQ-38331-6.3.1-014"]
def carrierFreqListsEutra {α β : Type} (carrierFreqListEUTRA : List α)
    (carrierFreqListEUTRAV1610 carrierFreqListEUTRAV1700
      carrierFreqListEUTRAV1800 : Option (List β)) :
    Option (List (List (α × Option β))) :=
  extensionLists carrierFreqListEUTRA
    [carrierFreqListEUTRAV1610, carrierFreqListEUTRAV1700, carrierFreqListEUTRAV1800]

/-- A two antenna XR UE only reselects among the listed NR frequencies. -/
@[req "REQ-38331-6.3.1-005"]
def candidateFrequencies (twoRxXr : Bool) (listed : Option (List Nat)) (all : List Nat) :
    List Nat :=
  match twoRxXr, listed with
  | true, some l => all.filter l.contains
  | _, _ => all

theorem candidates_subset (b : Bool) (l : Option (List Nat)) (all : List Nat) :
    ∀ f ∈ candidateFrequencies b l all, f ∈ all := by
  intro f hf
  unfold candidateFrequencies at hf
  split at hf
  · exact (List.mem_filter.mp hf).1
  · exact hf

inductive SibHighSpeed where
  /-- Enhanced inter-frequency RRM requirements in idle and inactive state. -/
  | nrInterFrequency
  /-- Enhanced NR to E-UTRA inter-RAT measurement requirements. -/
  | eutraInterRat
  deriving Repr, DecidableEq

/-- The high speed requirements that the fields of SIB4 and SIB5 switch on. The requirements
themselves (TS 38.133) are not modelled, so the sentences that have the UE apply them are not
linked. -/
def sibHighSpeed (interFreqField supportsInterFreq idleOrInactive eutraCarrierField : Bool) :
    List SibHighSpeed :=
  (if interFreqField && supportsInterFreq && idleOrInactive then [.nrInterFrequency] else [])
    ++ (if eutraCarrierField then [.eutraInterRat] else [])

/-! ## Time and dynamic content (SIB9, SIB19) -/

/-- UTC at the UE: in an NTN cell the time is given at the uplink
synchronisation reference point, so the delay from it is added. -/
@[req "REQ-38331-6.3.1-018"]
def timeAtUe (ntn : Bool) (indicated delayFromReference : Nat) : Nat :=
  if ntn then indicated + delayFromReference else indicated

theorem time_not_before_indicated (n : Bool) (t d : Nat) : t ≤ timeAtUe n t d := by
  unfold timeAtUe
  split <;> omega

/-- System information content, with the parts that change without notice. -/
structure SiContent where
  timeInfoUtc : Nat := 0
  movingReferenceLocation : Nat := 0
  posSiBroadcastStatus : Nat := 0
  rest : List Nat := []
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.1-034"]
def notifiable (old new : SiContent) : Bool := old.rest != new.rest

/-- Whether a change of content modifies `valueTag`. -/
def valueTagModified (old new : SiContent) : Bool := old.rest != new.rest

/-- Changes of `timeInfoUTC` and of `movingReferenceLocation`, among the parts
excluded, lead neither to a change notification nor to a new `valueTag`. -/
@[req "REQ-38331-6.3.1-019" "REQ-38331-6.3.1-024"]
theorem excluded_fields_do_not_notify (c : SiContent) (t m p : Nat) :
    notifiable c ⟨t, m, p, c.rest⟩ = false ∧ valueTagModified c ⟨t, m, p, c.rest⟩ = false := by
  simp [notifiable, valueTagModified]

/-! ## Segmented containers, SNPNs, repetitions -/

/-- The SIBs that carry a segment in a container. -/
inductive SegmentedSib where
  | sib12
  | sib17
  | sib17bis
  | sib23
  deriving Repr, DecidableEq

/-- When SIB12, SIB17, SIB17bis or SIB23 is broadcast, its segment is small
enough for the message to stay within the 2976 bits of the largest NR SI. -/
@[req "REQ-38331-6.3.1-020" "REQ-38331-6.3.1-021" "REQ-38331-6.3.1-022"
  "REQ-38331-6.3.1-028"]
def segmentFits (broadcast : SegmentedSib → Bool) (sib : SegmentedSib)
    (overhead segment : Nat) : Bool :=
  !broadcast sib || decide (overhead + segment ≤ 2976)

#guard segmentFits (fun _ => true) .sib12 100 2876
#guard !segmentFits (fun _ => true) .sib17 100 2877
#guard segmentFits (fun _ => false) .sib23 100 2877

/-- With no SNPN named, all group IDs of the element belong to the single
broadcast SNPN. -/
@[req "REQ-38331-6.3.1-023"]
def snpnOfGin (named : Option Nat) (broadcast : List Nat) : Option Nat :=
  named.or (match broadcast with | [s] => some s | _ => none)

theorem single_snpn_gets_all (s : Nat) : snpnOfGin none [s] = some s := rfl

/-- Repetition factor 1 never comes alone. -/
@[req "REQ-38331-6.3.1-025"]
def repetitionFactorsValid (factors : List Nat) : Bool :=
  !factors.contains 1 || factors.any (· != 1)

#guard repetitionFactorsValid [1] = false
#guard repetitionFactorsValid [1, 4] = true

/-! ## MBS (SIB20, SIB21) -/

@[req "REQ-38331-6.3.1-026"]
def inMcchWindow (start duration slot : Nat) : Bool := start ≤ slot && slot < start + duration

/-- The MBS frequencies of interest (5.9.4.3), with every FSAI listed in
`mbs-FSAI-IntraFreq` of `SIB21` standing for the serving frequency. -/
@[req "REQ-38331-6.3.1-027"]
def frequenciesWithIntraFsais (candidates : List Nat) (sessions : List Mbs.Session)
    (interFreq : Mbs.Sib21) (serving : Nat) (intraFsais : List Nat)
    (combinations : List (List Nat)) : List Nat :=
  Mbs.frequenciesOfInterest candidates sessions (intraFsais.map (serving, ·) ++ interFreq)
    combinations

/-! ## Small carriers and SIB1 request (SIB26) -/

/-- The carrier configured for a reduced transmission bandwidth. -/
def configuredBandwidth (transmissionPrb : Nat) : Nat :=
  if transmissionPrb = 12 then 15 else if transmissionPrb = 20 then 25 else transmissionPrb

/-- The location and bandwidth is a resource indicator value in a grid of
275 resource blocks. -/
@[req "REQ-38331-6.3.1-030" "REQ-38331-6.3.2-011"]
def locationAndBandwidth (riv : Nat) : Nat × Nat := FieldPhy.decodeRiv riv

/-- Beams above the threshold may carry a SIB1 request. -/
@[req "REQ-38331-6.3.1-032"]
def sib1RequestBeams (threshold : Int) (beams : List (Nat × Int)) : List (Nat × Int) :=
  beams.filter fun b => decide (threshold < b.2)

@[req "REQ-38331-6.3.1-033"]
def firstSupportedBand (listed : List Nat) (supported : Nat → Bool) : Option Nat :=
  listed.find? supported

theorem first_band_is_supported (l : List Nat) (s : Nat → Bool) (b : Nat)
    (h : firstSupportedBand l s = some b) : s b = true ∧ b ∈ l :=
  ⟨List.find?_some h, List.mem_of_find?_eq_some h⟩

/-! ## Positioning SI scheduling -/

/-- The positioning SI messages may be shifted by 8 radio frames, only when
the shortest period of the other SI messages is 80 ms. -/
@[req "REQ-38331-6.3.1-035"]
def posSiOffset (offsetUsed : Bool) (periodsMs : List Nat) : Option Nat :=
  if offsetUsed then (if periodsMs.min? = some 80 then some 8 else none) else some 0

#guard posSiOffset true [160, 80] = some 8
#guard posSiOffset true [160] = none

end FiveGLean.TS38331.FieldSib
