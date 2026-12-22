/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Types

/-!
# TS 29.507 clauses 4.2.2.3 and 4.2.2.4: the AMF access and mobility policy

Service area restrictions, RFSP index, UE-AMBR, SMF selection management, UE-Slice-MBR, 5G access
stratum time distribution, slice usage control, slice replacement and charging information.
-/

namespace FiveGLean.TS29507

open FiveGLean.Spec
open FiveGLean.TS29571 (ServiceAreaRestriction Area RestrictionType RfspIndex Ambr SliceMbr
  Snssai Tac Dnn)

/-! ## Service area restriction (clause 4.2.2.3.1) -/

/-- The restriction type "NOT_ALLOWED_AREAS" excludes `maxNumOfTAs`, "ALLOWED_AREAS" excludes
`maxNumOfTAsForNotAllowedAreas`. The data type validity of TS 29.571 includes both rules. -/
@[req "REQ-29507-4.2.2.3.1-001" "REQ-29507-4.2.2.3.1-002"]
def sarValid (s : ServiceAreaRestriction) : Bool := s.valid

theorem sarValid_notAllowed (s : ServiceAreaRestriction) (h : sarValid s = true)
    (ht : s.restrictionType = some .notAllowedAreas) : s.maxNumOfTAs = none := by
  unfold sarValid ServiceAreaRestriction.valid at h
  simp [ht] at h
  exact h.2

theorem sarValid_allowed (s : ServiceAreaRestriction) (h : sarValid s = true)
    (ht : s.restrictionType = some .allowedAreas) : s.maxNumOfTAsForNotAllowedAreas = none := by
  unfold sarValid ServiceAreaRestriction.valid at h
  simp [ht] at h
  exact h.2

/-- Clause 5.6.1: the `areas` of this service carry tracking area codes only, no area code. -/
@[req "REQ-29507-5.6.1-002"]
def tacsOnly (s : ServiceAreaRestriction) : Bool :=
  (s.areas.getD []).all fun a => a.areaCode.isNone

/-- Every tracking area of the list. -/
def tacsOf (s : ServiceAreaRestriction) : List Tac :=
  (s.areas.getD []).flatMap fun a => a.tacs.getD []

/-- The AMF extends a limited allowed area with tracking areas not yet visited, until the total
number of tracking areas reaches `maxNumOfTAs`. -/
@[req "REQ-29507-4.2.2.3.1-003"]
def extendAllowed (maxNumOfTAs : Nat) (allowed visited : List Tac) : List Tac :=
  allowed ++ (visited.filter fun t => !allowed.contains t).eraseDups.take
    (maxNumOfTAs - allowed.length)

theorem extendAllowed_length (m : Nat) (a v : List Tac) (h : a.length ≤ m) :
    (extendAllowed m a v).length ≤ m := by
  simp only [extendAllowed, List.length_append, List.length_take]
  omega

theorem extendAllowed_keeps (m : Nat) (a v : List Tac) (t : Tac) (h : t ∈ a) :
    t ∈ extendAllowed m a v := List.mem_append_left _ h

/-- The authorized result of the PCF decision. -/
inductive SarDecision where
  /-- All tracking areas are allowed. -/
  | unlimitedAllowed
  /-- All tracking areas are not allowed. -/
  | unlimitedNotAllowed
  | restricted (s : ServiceAreaRestriction)
  deriving DecidableEq, Repr

/-- The PCF encoding of the two unlimited cases: an empty object (or "NOT_ALLOWED_AREAS" with no
area) when everything is allowed, "ALLOWED_AREAS" with no area when nothing is. -/
@[req "REQ-29507-4.2.2.3.1-004" "REQ-29507-4.2.2.3.1-005" "REQ-29507-4.2.2.3.1-006"
  "REQ-29507-4.2.2.3.1-007"]
def encodeSar (emptyObject : Bool) : SarDecision → ServiceAreaRestriction
  | .unlimitedAllowed =>
    if emptyObject then {} else { restrictionType := some .notAllowedAreas, areas := some [] }
  | .unlimitedNotAllowed => { restrictionType := some .allowedAreas, areas := some [] }
  | .restricted s => s

/-- Whether a tracking area is allowed by an (area only) restriction. -/
def sarAllows (s : ServiceAreaRestriction) (t : Tac) : Bool :=
  match s.restrictionType with
  | none => true
  | some .allowedAreas => (tacsOf s).contains t
  | some .notAllowedAreas => !(tacsOf s).contains t

theorem unlimitedAllowed_allows (b : Bool) (t : Tac) :
    sarAllows (encodeSar b .unlimitedAllowed) t = true := by
  cases b <;> simp [encodeSar, sarAllows, tacsOf]

theorem unlimitedNotAllowed_forbids (t : Tac) :
    sarAllows (encodeSar true .unlimitedNotAllowed) t = false := by
  simp [encodeSar, sarAllows, tacsOf]

theorem encodeSar_valid (b : Bool) : sarValid (encodeSar b .unlimitedAllowed) = true ∧
    sarValid (encodeSar b .unlimitedNotAllowed) = true := by
  cases b <;> decide

/-! ## RFSP index (clause 4.2.2.3.2) -/

/-- The RFSP index is the `RfspIndex` of TS 29.571 (1 to 256). -/
@[req "REQ-29507-4.2.2.3.2-001"]
def rfspValid (r : RfspIndex) : Bool := TS29571.isValidRfspIndex r

/-- The PCF configuration: an RFSP index for each radio access technology and/or frequency. -/
@[req "REQ-29507-4.2.2.3.2-003"]
structure RfspPolicy where
  /-- Mapping from a RAT type and/or frequency name to the RFSP index. -/
  table : List (String × RfspIndex)
  /-- Indices whose meaning is "EPC/E-UTRAN access has priority over 5GS access". -/
  epsPriority : List RfspIndex
  /-- Operator validity time (seconds) for such an index. -/
  validityTime : Option Nat := none

/-- The index the PCF authorizes for a RAT type or frequency. -/
def RfspPolicy.lookup (p : RfspPolicy) (ratOrFreq : String) : Option RfspIndex :=
  (p.table.find? fun e => e.1 == ratOrFreq).map Prod.snd

/-- With "TargetNSSAI", when the Target NSSAI is received and "TARGET_NSSAI" is provisioned, the
RFSP index associated with the Target NSSAI is also provided. -/
@[req "REQ-29507-4.2.2.3.2-002"]
def targetRfsp (s : Features) (targetNssai : Option (List Snssai)) (triggers : List Trigger)
    (forTarget : List Snssai → Option RfspIndex) : Option RfspIndex :=
  if s.contains .targetNssai && triggers.contains .targetNssai then targetNssai.bind forTarget
  else none

/-- The validity time accompanies only an index that prioritizes EPC/E-UTRAN, only when the
"RFSPValidityTime" feature is supported and the operator policy gives one. -/
@[req "REQ-29507-4.2.2.3.2-004" "REQ-29507-4.2.2.3.2-005"]
def rfspValTime (s : Features) (p : RfspPolicy) (index : RfspIndex) : Option Nat :=
  if s.contains .rfspValidityTime && p.epsPriority.contains index then p.validityTime else none

theorem rfspValTime_only_eps (s : Features) (p : RfspPolicy) (i : RfspIndex) (v : Nat)
    (h : rfspValTime s p i = some v) : i ∈ p.epsPriority ∧ s.contains .rfspValidityTime = true := by
  unfold rfspValTime at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact ⟨List.contains_iff_mem.mp hc.2, hc.1⟩
  · simp at h

/-- The AMF chooses the RFSP index in use among the authorized and the local one as TS 23.501
clause 5.3.4.3.1 describes; the choice itself is operator policy (`choose`). -/
@[req "REQ-29507-4.2.2.3.2-006"]
def rfspInUse (authorized local_ : Option RfspIndex)
    (choose : RfspIndex → RfspIndex → RfspIndex) : Option RfspIndex :=
  match authorized, local_ with
  | some a, some l => some (choose a l)
  | some a, none => some a
  | none, l => l

/-! ## UE-AMBR and UE-Slice-MBR (clauses 4.2.2.3.3 and 4.2.2.3.5) -/

/-- The UE-AMBR uses the `Ambr` data type of TS 29.571. -/
@[req "REQ-29507-4.2.2.3.3-001"]
def ueAmbrValid (a : Ambr) : Bool := a.valid

/-- The UE-Slice-MBR uses the `SliceMbr` data type of TS 29.571. -/
@[req "REQ-29507-4.2.2.3.5-001"]
def ueSliceMbrValid (a : SliceMbr) : Bool := Ambr.valid a

/-! ## SMF selection management (clause 4.2.2.3.4) -/

/-- `CandidateForReplacement`: the S-NSSAI and the candidate DNNs for it (absent: all). -/
@[req "REQ-29507-4.2.2.3.4-004" "REQ-29507-4.2.2.3.4-005"]
structure Candidate where
  snssai : Snssai
  dnns : Option (List Dnn) := none
  deriving DecidableEq

/-- `SmfSelectionData`: the conditions of DNN replacement. -/
@[req "REQ-29507-4.2.2.3.4-001" "REQ-29507-4.2.2.3.4-002"]
structure SmfSelectionData where
  unsuppDnn : Option Bool := none
  /-- The map of candidates, keyed by the S-NSSAI. -/
  candidates : List Candidate := []
  deriving DecidableEq

/-- The key of the candidates map is the S-NSSAI, so there is at most one entry per S-NSSAI. -/
@[req "REQ-29507-4.2.2.3.4-003"]
def SmfSelectionData.keyed (d : SmfSelectionData) : Bool :=
  decide (d.candidates.map Candidate.snssai).Nodup

/-- An entry without `dnns` matches every DNN requested for its S-NSSAI. -/
@[req "REQ-29507-4.2.2.3.4-006"]
def Candidate.covers (c : Candidate) (snssai : Snssai) (dnn : Dnn) : Bool :=
  c.snssai == snssai && (c.dnns.map fun l => l.contains dnn).getD true

theorem Candidate.covers_all (s : Snssai) (d : Dnn) :
    Candidate.covers { snssai := s } s d = true := by
  simp [Candidate.covers]

/-- The AMF asks the PCF for a DNN replacement when the requested DNN is unsupported and
`unsuppDnn` is true, or the DNN and S-NSSAI match a candidate. -/
def SmfSelectionData.needsReplacement (d : SmfSelectionData) (snssai : Snssai) (dnn : Dnn)
    (supported : Bool) : Bool :=
  (!supported && d.unsuppDnn == some true) || d.candidates.any fun c => c.covers snssai dnn

/-! ## 5G access stratum time distribution (clause 4.2.2.3.6) -/

/-- `AsTimeDistributionParam` (the error budget is in nanoseconds). -/
structure AsTimeDistribution where
  asTimeDistInd : Option Bool := none
  uuErrorBudget : Option Nat := none
  clkQltDetLvl : Option String := none
  clkQltAcptCri : Option String := none
  deriving DecidableEq, Repr

/-- The most stringent (smallest) of several error budgets for one UE. -/
@[req "REQ-29507-4.2.2.3.6-001"]
def mostStringent (budgets : List Nat) : Option Nat := budgets.min?

theorem mostStringent_le (l : List Nat) (m b : Nat) (h : mostStringent l = some m)
    (hb : b ∈ l) : m ≤ b := by
  unfold mostStringent at h
  exact (List.min?_eq_some_iff.mp h).2 b hb

/-- The distribution parameters the PCF holds for a UE, one per AF request (by identifier). -/
abbrev TimeRequests := List (String × AsTimeDistribution)

/-- A change received from the TSCTSF. -/
inductive TimeChange where
  | provision (id : String) (p : AsTimeDistribution)
  | modify (id : String) (p : AsTimeDistribution)
  | remove (id : String)

/-- Modification and removal apply only to parameters that the AF provided before. -/
@[req "REQ-29507-4.2.2.3.6-002"]
def TimeChange.apply (s : TimeRequests) : TimeChange → TimeRequests
  | .provision id p => (id, p) :: s.filter fun e => e.1 != id
  | .modify id p => s.map fun e => if e.1 == id then (id, p) else e
  | .remove id => s.filter fun e => e.1 != id

theorem remove_unknown (s : TimeRequests) (id : String) (h : ∀ e ∈ s, e.1 ≠ id) :
    TimeChange.apply s (.remove id) = s := by
  simp only [TimeChange.apply, List.filter_eq_self]
  intro e he
  simpa using h e he

/-- What the PCF puts in `asTimeDisParam` after a removal. -/
inductive TimeAttribute where
  /-- The attribute set to NULL. -/
  | null
  /-- The attribute with the remaining parameters and their most stringent budget. -/
  | value (errorBudget : Option Nat)
  deriving DecidableEq, Repr

/-- When the last parameters for the UE are removed, `asTimeDisParam` is set to NULL. -/
@[req "REQ-29507-4.2.2.3.6-003"]
def timeAttribute (s : TimeRequests) : TimeAttribute :=
  if s.isEmpty then .null else .value (mostStringent (s.filterMap fun e => e.2.uuErrorBudget))

theorem removing_last_gives_null (id : String) (p : AsTimeDistribution) :
    timeAttribute (TimeChange.apply [(id, p)] (.remove id)) = .null := by
  simp [TimeChange.apply, timeAttribute]

/-! ## Network slice usage control and replacement (clauses 4.2.2.3.7 and 4.2.2.3.8) -/

/-- Usage control information of an on-demand slice. -/
structure SliceUsageCtrl where
  snssai : Snssai
  /-- Slice deregistration inactivity timer, in seconds. -/
  deregInactTimer : Option Nat := none
  deriving DecidableEq

/-- With "NetSliceUsageCtrl", the PCF may look for on-demand slices in the Allowed NSSAI and
give the control information for each of them. -/
@[req "REQ-29507-4.2.2.3.7-001" "REQ-29507-4.2.2.3.7-002"]
def sliceUsageInfo (s : Features) (allowed : List Snssai) (onDemand : Snssai → Option Nat) :
    List SliceUsageCtrl :=
  if s.contains .netSliceUsageCtrl then
    allowed.filterMap fun a => (onDemand a).map fun t => { snssai := a, deregInactTimer := some t }
  else []

theorem sliceUsageInfo_allowed (s : Features) (a : List Snssai) (f : Snssai → Option Nat)
    (i : SliceUsageCtrl) (h : i ∈ sliceUsageInfo s a f) : i.snssai ∈ a := by
  unfold sliceUsageInfo at h
  split at h
  · simp only [List.mem_filterMap, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, t, _, rfl⟩ := h
    exact hx
  · simp at h

/-- The status of a slice that may be replaced. -/
inductive SliceStatus where
  | unavailable | available
  deriving DecidableEq, Repr

/-- `SnssaiReplaceInfo`: the replaced slice, its status and the alternative. -/
structure SliceReplaceInfo where
  snssai : Snssai
  status : SliceStatus
  alternative : Option Snssai := none
  deriving DecidableEq

/-- Network Slice Replacement may take place with "NetSliceRepl": an unavailable or congested
slice of the (partially) Allowed NSSAI is replaced by an alternative one. The AF requested
variant needs "AfNetSliceRepl" and works the same way. -/
@[req "REQ-29507-4.2.2.3.8-001" "REQ-29507-4.2.2.3.8-002"]
def replaceSlice (s : Features) (afRequested : Bool) (nssai : List Snssai) (old alt : Snssai) :
    List Snssai :=
  if s.contains (if afRequested then .afNetSliceRepl else .netSliceRepl) then
    nssai.map fun x => if x == old then alt else x
  else nssai

theorem replaceSlice_length (s : Features) (af : Bool) (n : List Snssai) (o a : Snssai) :
    (replaceSlice s af n o a).length = n.length := by
  unfold replaceSlice
  repeat' split
  all_goals simp

/-! ## Charging information (clause 4.2.2.4) -/

/-- `ChargingInformation`: the CHF addresses and, if available, instance and set identifiers. -/
structure ChargingInformation where
  primaryChfAddress : String
  secondaryChfAddress : Option String := none
  primaryChfInstanceId : Option String := none
  primaryChfSetId : Option String := none
  secondaryChfInstanceId : Option String := none
  secondaryChfSetId : Option String := none
  deriving DecidableEq, Repr

/-- A CHF known to the PCF. -/
structure Chf where
  address : String
  instanceId : Option String := none
  setId : Option String := none
  /-- The PCF knows that this CHF supports redundancy with NF Sets (TS 29.500). -/
  nfSet : Bool := false

/-- The charging information of the primary CHF and of the secondary one, if any. -/
@[req "REQ-29507-4.2.2.4-005" "REQ-29507-4.2.2.4-006"]
def chargingInfo (primary : Chf) (secondary : Option Chf) : ChargingInformation :=
  { primaryChfAddress := primary.address
    secondaryChfAddress := secondary.map Chf.address
    primaryChfInstanceId := if primary.nfSet then primary.instanceId else none
    primaryChfSetId := if primary.nfSet then primary.setId else none
    secondaryChfInstanceId := secondary.bind Chf.instanceId
    secondaryChfSetId := secondary.bind Chf.setId }

/-- The operator data that the PCF uses for charging (retrieved as in TS 29.512 clause
4.2.2.3.1). -/
structure ChargingPolicy where
  /-- The home operator policy requires the same CHF for the PCF and the AMF. -/
  sameChf : Bool
  primary : Option Chf := none
  secondary : Option Chf := none
  groupId : Option String := none

/-- What the PCF provisions: nothing in roaming or without the home operator policy; otherwise
`chfInfo` with "SLAMUP" and `chfGroupId` with "CHFGroup". -/
structure ChargingProvision where
  chfInfo : Option ChargingInformation := none
  chfGroupId : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-29507-4.2.2.4-001" "REQ-29507-4.2.2.4-002" "REQ-29507-4.2.2.4-004"
  "REQ-29507-4.2.2.4-007"]
def provisionCharging (s : Features) (roaming : Bool) (p : ChargingPolicy) : ChargingProvision :=
  if roaming || !p.sameChf then {}
  else
    { chfInfo := if s.contains .slamup then
        p.primary.map fun c => chargingInfo c p.secondary else none
      chfGroupId := if s.contains .chfGroup then p.groupId else none }

/-- The PCF retrieves the charging address and, with "CHFGroup", the group identifier. -/
@[req "REQ-29507-4.2.2.4-003"]
def retrievedCharging (s : Features) (p : ChargingPolicy) : Option Chf × Option String :=
  (p.primary, if s.contains .chfGroup then p.groupId else none)

/-- Without a home operator policy for a common CHF nothing is provisioned. -/
@[req "REQ-29507-4.2.2.4-010"]
theorem no_policy_no_charging (s : Features) (r : Bool) (p : ChargingPolicy)
    (h : p.sameChf = false) : provisionCharging s r p = {} := by
  simp [provisionCharging, h]

/-- The charging function used by the AMF: the PCF provided information overwrites the
predefined one; without it the AMF selects as TS 32.256 clause 5.1.3 (`selected`). -/
@[req "REQ-29507-4.2.2.4-009"]
def amfChf (fromPcf predefined selected : Option ChargingInformation) :
    Option ChargingInformation :=
  fromPcf.or (predefined.or selected)

theorem pcf_overwrites (c : ChargingInformation) (a b : Option ChargingInformation) :
    amfChf (some c) a b = some c := rfl

/-- The AMF may use the CHF Group ID to discover the CHF instance at the NRF. -/
@[req "REQ-29507-4.2.2.4-008"]
def discoverByGroup (p : ChargingProvision) (registry : String → List String) : List String :=
  (p.chfGroupId.map registry).getD []

#guard extendAllowed 3 ["a", "b"] ["c", "c", "d"] == ["a", "b", "c"]
#guard mostStringent [900, 250, 400] == some 250
#guard (rfspValTime [.rfspValidityTime] { table := [], epsPriority := [5], validityTime := some 60 }
  5) == some 60

end FiveGLean.TS29507
