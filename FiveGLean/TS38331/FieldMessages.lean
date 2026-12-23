/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 6.2.2: field descriptions of the RRC messages

The constraints the message descriptions put on what is sent, as decidable
predicates, and what the UE does with a field or its absence.
-/

namespace FiveGLean.TS38331.FieldMsg

open FiveGLean.Spec

/-! ## System information requests and segmented messages -/

structure PosSibRequest where
  type : Nat
  periodicControl : Bool
  gnssIdIsSbas : Option Bool := none
  includesGnssId : Bool := false
  deriving Repr, DecidableEq

/-- In `DedicatedSIBRequest`, an SBAS identifier is given as `sbas`. -/
@[req "REQ-38331-6.2.2-001" "REQ-38331-6.2.2-002" "REQ-38331-6.2.2-003"]
def PosSibRequest.Valid (r : PosSibRequest) : Prop :=
  r.periodicControl = true ∧ (r.includesGnssId = true → r.gnssIdIsSbas = some true)

instance : DecidablePred PosSibRequest.Valid := fun _ => by unfold PosSibRequest.Valid; infer_instance

/-- Segments come with increasing numbers, so the receiver can concatenate
them as they arrive; each fits in one PDCP SDU. -/
@[req "REQ-38331-6.2.2-004" "REQ-38331-6.2.2-005" "REQ-38331-6.2.2-091"]
def segmentsValid (maxSdu : Nat) (segments : List (Nat × Nat)) : Bool :=
  segments.map (·.1) == List.range segments.length && segments.all fun s => s.2 ≤ maxSdu

/-! ## `LoggedMeasurementConfiguration` -/

structure LoggingArea where
  area16 : Option Nat := none
  area17 : Option Nat := none
  cagList : Option Nat := none
  snpnList : Option Nat := none
  ntnList : Option Nat := none
  deriving Repr, DecidableEq

/-- SNPN areas are not combined with PLMN ones, and NTN areas are not combined
with terrestrial ones. -/
@[req "REQ-38331-6.2.2-010" "REQ-38331-6.2.2-012"]
def LoggingArea.Valid (a : LoggingArea) : Prop :=
  (a.snpnList.isSome → a.area16 = none ∧ a.area17 = none ∧ a.cagList = none) ∧
    (a.ntnList.isSome → a.area16 = none ∧ a.area17 = none)

instance : DecidablePred LoggingArea.Valid := fun _ => by unfold LoggingArea.Valid; infer_instance

inductive Scope where
  | snpn (l : Nat)
  | ntn (l : Nat)
  /-- Public network area, and the non-public one inside it. -/
  | areas (publicArea : Option Nat) (nonPublic : Option Nat)
  deriving Repr, DecidableEq

/-- Where the UE logs: SNPN or NTN lists take over; else the Release 17 area
replaces the Release 16 one, and without a CAG list the same area serves both
kinds of network. -/
@[req "REQ-38331-6.2.2-006" "REQ-38331-6.2.2-007" "REQ-38331-6.2.2-008"
  "REQ-38331-6.2.2-009"]
def scope (a : LoggingArea) : Scope :=
  match a.snpnList, a.ntnList with
  | some l, _ => .snpn l
  | none, some l => .ntn l
  | none, none =>
    let area := a.area17.or a.area16
    .areas area (a.cagList.or area)

@[req "REQ-38331-6.2.2-011"]
theorem ntn_area_only (a : LoggingArea) (l : Nat) (h₁ : a.snpnList = none)
    (h₂ : a.ntnList = some l) : scope a = .ntn l := by
  simp [scope, h₁, h₂]

theorem release17_area_wins (a : LoggingArea) (x : Nat) (h₁ : a.snpnList = none)
    (h₂ : a.ntnList = none) (h₃ : a.area17 = some x) :
    scope a = .areas (some x) (a.cagList.or (some x)) := by
  simp [scope, h₁, h₂, h₃]

/-! ## MBS configuration -/

/-- Without its own PDSCH configuration for MTCH, that of MCCH applies. -/
@[req "REQ-38331-6.2.2-013" "REQ-38331-6.2.2-016"]
def mtchConfig {α : Type} (own : Option α) (mcch : α) : α := own.getD mcch

/-- Whether `cell` provides the services, as far as the neighbour list says:
`none` when the list is absent. -/
def neighbourProvides (list : Option (List Nat)) (cell : Nat) : Option Bool :=
  list.map (·.contains cell)

/-- An empty list says that no neighbour provides them. -/
@[req "REQ-38331-6.2.2-014" "REQ-38331-6.2.2-015"]
theorem empty_list_provides_nothing (cell : Nat) : neighbourProvides (some []) cell = some false :=
  rfl

/-! ## `MIB` -/

inductive Sib1Pointer where
  /-- CORESET#0 and search space of SIB1. -/
  | coreset0 (v : Nat)
  /-- Where to look for another SS/PBCH block, or the range without one. -/
  | searchElsewhere (v : Nat)
  deriving Repr, DecidableEq

/-- When `ssb-SubcarrierOffset` says that there is no SIB1, `pdcch-ConfigSIB1`
points elsewhere. -/
@[req "REQ-38331-6.2.2-017" "REQ-38331-6.2.2-019" "REQ-38331-6.2.2-020"]
def sib1Pointer (sib1Absent : Bool) (pdcchConfigSib1 : Nat) : Sib1Pointer :=
  if sib1Absent then .searchElsewhere pdcchConfigSib1 else .coreset0 pdcchConfigSib1

/-- The offset may get one more most significant bit from the PBCH. -/
@[req "REQ-38331-6.2.2-018"]
def ssbSubcarrierOffset (mibBits : Nat) (extensionBit : Bool) : Nat :=
  (if extensionBit then 16 else 0) + mibBits

theorem offset_below_32 (b : Nat) (e : Bool) (h : b < 16) : ssbSubcarrierOffset b e < 32 := by
  unfold ssbSubcarrierOffset
  split <;> omega

/-! ## `RRCReconfiguration` and `RRCResume` -/

/-- More than 32 segments of one positioning SIB type are spread over several
messages. -/
@[req "REQ-38331-6.2.2-022" "REQ-38331-6.2.2-023"]
def posSibMessages {α : Type} (segments : List α) : List (List α) :=
  if segments.length ≤ 32 then [segments]
  else segments.take 32 :: posSibMessages (segments.drop 32)
termination_by segments.length
decreasing_by simp; omega

theorem pos_sib_messages_lossless {α : Type} (l : List α) : (posSibMessages l).flatten = l := by
  induction l using posSibMessages.induct with
  | case1 l h => rw [posSibMessages]; simp [h]
  | case2 l h ih => rw [posSibMessages]; simp [h, ih]

theorem pos_sib_messages_small {α : Type} (l : List α) :
    ∀ m ∈ posSibMessages l, m.length ≤ 32 := by
  induction l using posSibMessages.induct with
  | case1 l h => rw [posSibMessages]; simp [h]
  | case2 l h ih =>
    rw [posSibMessages]
    simp only [h, ite_false, List.mem_cons]
    rintro m (rfl | hm)
    · exact List.length_take_le _ _
    · exact ih m hm

inductive FlowControl where
  | perBhRlcChannel
  | perRoutingId
  | both
  deriving Repr, DecidableEq

@[req "REQ-38331-6.2.2-024"]
def feedbackKinds : FlowControl → Bool × Bool
  | .perBhRlcChannel => (true, false)
  | .perRoutingId => (false, true)
  | .both => (true, true)

structure Reconfiguration where
  contents : List String := []
  /-- A new KgNB is to be derived. -/
  keyChange : Bool := false
  gapInterruptionReport : Bool := false
  enDc : Bool := false
  overSrb3 : Bool := false
  fieldOnlyOnSrb3 : Bool := false
  srb4 : Bool := false
  remoteUe : Bool := false
  keepCsiLogs : Bool := false
  withSync : Bool := false
  deriving Repr, DecidableEq

/-- SRB4 is not configured on a remote UE, a field that in (NG)EN-DC is bound
to SRB3 comes over SRB3, and CSI logs are kept across a reconfiguration with
sync. -/
@[req "REQ-38331-6.2.2-027" "REQ-38331-6.2.2-028" "REQ-38331-6.2.2-029"]
def Reconfiguration.Valid (r : Reconfiguration) : Prop :=
  (r.enDc = true → r.fieldOnlyOnSrb3 = true → r.overSrb3 = true) ∧
    (r.remoteUe = true → r.srb4 = false) ∧ (r.keepCsiLogs = true → r.withSync = true)

instance : DecidablePred Reconfiguration.Valid := fun _ => by
  unfold Reconfiguration.Valid; infer_instance

@[req "REQ-38331-6.2.2-021" "REQ-38331-6.2.2-025" "REQ-38331-6.2.2-026"
  "REQ-38331-6.2.2-038"]
def reconfigurationActions (r : Reconfiguration) : List String :=
  r.contents ++ (if r.keyChange then ["derive KgNB"] else [])
    ++ (if r.gapInterruptionReport then ["report interruption requirements"] else [])

structure ResumeFlags where
  idleReport : Bool := false
  reselectionReport : Bool := false
  restoreSCells : Bool := false
  restoreScg : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-6.2.2-037" "REQ-38331-6.2.2-039" "REQ-38331-6.2.2-040"
  "REQ-38331-6.2.2-041"]
def resumeActions (f : ResumeFlags) : List String :=
  (if f.idleReport then ["measResultIdle"] else [])
    ++ (if f.reselectionReport then ["measResultReselection"] else [])
    ++ (if f.restoreSCells then ["restore MCG SCells"] else [])
    ++ (if f.restoreScg then ["restore SCG"] else [])

/-! ## `RRCRelease` -/

/-- The last used cell of paging early indication is updated unless the field
says not to or security is not active. -/
@[req "REQ-38331-6.2.2-030" "REQ-38331-6.2.2-031" "REQ-38331-6.2.2-032"]
def lastUsedCell (noUpdate securityActivated : Bool) (old current : Nat) : Nat :=
  if noUpdate || !securityActivated then old else current

theorem last_used_cell_needs_security (n : Bool) (o c : Nat) : lastUsedCell n false o c = o := by
  simp [lastUsedCell]

/-- A redirection with suspension may answer a resume request from the upper
layers. -/
@[req "REQ-38331-6.2.2-033"]
def mayRedirectAndSuspend (capable answersResume fromNas : Bool) : Bool :=
  capable && answersResume && fromNas

/-- A logical channel may use only the listed CG-SDT type 1 configurations,
and none if type 1 is not allowed for it. -/
@[req "REQ-38331-6.2.2-034"]
def allowedCgSdt (type1Allowed : Bool) (listed type1 others : List Nat) : List Nat :=
  if type1Allowed then listed else listed.filter fun c => !type1.contains c && others.contains c

theorem no_type1_without_permission (l t o : List Nat) :
    ∀ c ∈ allowedCgSdt false l t o, c ∉ t := by
  intro c hc
  have := (List.mem_filter.mp hc).2
  simp at this
  exact this.1

@[req "REQ-38331-6.2.2-035" "REQ-38331-6.2.2-036"]
def releaseFlags (autonomousTa resumeIndication : Bool) : List String :=
  (if autonomousTa then ["adjust TA within the validity area"] else [])
    ++ (if resumeIndication then ["resume"] else [])

/-- A node is an IAB node or a mobile one, not both. -/
@[req "REQ-38331-6.2.2-042" "REQ-38331-6.2.2-043"]
def nodeIndicationsValid (iab mobileIab : Bool) : Bool := !(iab && mobileIab)

/-! ## `SIB1` -/

/-- A two antenna XR or (e)RedCap UE ignores the general barring when its own
says not barred. -/
@[req "REQ-38331-6.2.2-046" "REQ-38331-6.2.2-047" "REQ-38331-6.2.2-048"
  "REQ-38331-6.2.2-049"]
def redCapBarred (generalBarred : Bool) (ownNotBarred : Option Bool) : Bool :=
  match ownNotBarred with
  | some true => false
  | _ => generalBarred

/-- Barring by receive antennas is only used on bands that mandate four. -/
@[req "REQ-38331-6.2.2-044" "REQ-38331-6.2.2-045" "REQ-38331-6.2.2-057"]
def xrTwoRxBarred (bandMandates4Rx : Bool) (field : Option Bool) : Bool :=
  bandMandates4Rx && (field.getD false)

theorem xr_not_barred_without_field (b : Bool) : xrTwoRxBarred b none = false := by
  simp [xrTwoRxBarred]

structure Edrx where
  idle : Bool := false
  inactiveShort : Bool := false
  inactiveLong : Bool := false
  deriving Repr, DecidableEq

/-- Extended DRX stops where the cell does not allow it. -/
@[req "REQ-38331-6.2.2-050" "REQ-38331-6.2.2-051" "REQ-38331-6.2.2-052"]
def edrxAfter (allowedIdle allowedShort allowedLong : Bool) (e : Edrx) : Edrx :=
  ⟨e.idle && allowedIdle, e.inactiveShort && allowedShort, e.inactiveLong && allowedLong⟩

/-- A change of hyper SFN is not a change of system information. -/
@[req "REQ-38331-6.2.2-054"]
def siChanged (old new : Nat × Nat) : Bool := old.2 != new.2

theorem hsfn_alone_no_change (a b c : Nat) : siChanged (a, c) (b, c) = false := by
  simp [siChanged]

/-- The priority used when a feature maps to several preamble partitions. -/
@[req "REQ-38331-6.2.2-053"]
def preferredPartition (partitions : List (Nat × Nat)) : Option (Nat × Nat) :=
  partitions.foldl (fun best c =>
    match best with
    | none => some c
    | some b => if b.2 < c.2 then some c else some b) none

@[req "REQ-38331-6.2.2-055" "REQ-38331-6.2.2-056" "REQ-38331-6.2.2-058"]
def measurementsInCell (eutraIdle nrIdle reselection : Bool) : List String :=
  (if eutraIdle then ["E-UTRA idle measurements"] else [])
    ++ (if nrIdle then ["NR idle measurements"] else [])
    ++ (if reselection then ["reselection measurements"] else [])

@[req "REQ-38331-6.2.2-059" "REQ-38331-6.2.2-060"]
def accessCategory1Info {α : Type} (r16 legacy : Option α) : Option α := r16.or legacy

/-! ## `SidelinkUEInformationNR` -/

/-- A list extension has the entries of the base list, in the same order. -/
@[req "REQ-38331-6.2.2-062" "REQ-38331-6.2.2-063" "REQ-38331-6.2.2-064"
  "REQ-38331-6.2.2-066"]
def parallelList {α β : Type} (base : List α) (ext : Option (List β)) : Bool :=
  ext.all fun e => e.length == base.length

@[req "REQ-38331-6.2.2-067"]
def parallelSecondList {α β : Type} := @parallelList α β

/-- Frequencies interested in gaps are among those of interest. -/
@[req "REQ-38331-6.2.2-061" "REQ-38331-6.2.2-065"]
def subsetOfInterest (gapFrequencies interested : List Nat) : Bool :=
  gapFrequencies.all interested.contains

/-! ## `UEAssistanceInformation` -/

structure Assistance where
  drxShort : Option Nat := none
  drxLong : Option Nat := none
  burstArrivalReported : Bool := false
  jitter : Bool := false
  pduSetIdentified : Bool := false
  psiIdentified : Bool := false
  deriving Repr, DecidableEq

/-- The preferred long cycle is a multiple of the short one; jitter comes with
or after a burst arrival time; PSI identification implies PDU Set
identification. -/
@[req "REQ-38331-6.2.2-072" "REQ-38331-6.2.2-074" "REQ-38331-6.2.2-075"]
def Assistance.Valid (a : Assistance) : Prop :=
  (∀ s ∈ a.drxShort, ∀ l ∈ a.drxLong, l % s = 0) ∧
    (a.jitter = true → a.burstArrivalReported = true) ∧
    (a.psiIdentified = true → a.pduSetIdentified = true)

instance : DecidablePred Assistance.Valid := fun _ => by unfold Assistance.Valid; infer_instance

/-- The bands listed, possibly the PCell's too, bind the network when it
configures them. -/
@[req "REQ-38331-6.2.2-068" "REQ-38331-6.2.2-069" "REQ-38331-6.2.2-070"]
def respectsRestrictions (restricted configured : List Nat) : Bool :=
  configured.all fun b => !restricted.contains b

/-- Without the keep preference, the colliding gap of lower priority goes. -/
@[req "REQ-38331-6.2.2-071"]
def keptGaps (keepBoth : Bool) (higher lower : Nat) : List Nat :=
  if keepBoth then [higher, lower] else [higher]

@[req "REQ-38331-6.2.2-073"]
def drxPreferenceFields (cellDtxDrx : Option Nat) (long : Option Nat) : Option Nat :=
  cellDtxDrx.or long

/-! ## `UEInformationRequest` and `UEInformationResponse` -/

inductive Ask where
  | connEstFail
  | csiLog
  | flightPath
  | idleMeas
  | logMeas
  | mobilityHistory
  | randomAccess
  | reselectionMeas
  | radioLinkFailure
  | successHo
  | successPsCell
  deriving Repr, DecidableEq

@[req "REQ-38331-6.2.2-076" "REQ-38331-6.2.2-077" "REQ-38331-6.2.2-078"
  "REQ-38331-6.2.2-079"]
def firstAsks : List Ask := [.connEstFail, .csiLog, .flightPath, .idleMeas]

@[req "REQ-38331-6.2.2-080" "REQ-38331-6.2.2-081" "REQ-38331-6.2.2-082"
  "REQ-38331-6.2.2-083"]
def middleAsks : List Ask := [.logMeas, .mobilityHistory, .randomAccess, .reselectionMeas]

@[req "REQ-38331-6.2.2-084" "REQ-38331-6.2.2-085" "REQ-38331-6.2.2-086"]
def lastAsks : List Ask := [.radioLinkFailure, .successHo, .successPsCell]

/-- The request has one flag for each kind of report. -/
theorem every_report_can_be_asked (a : Ask) : a ∈ firstAsks ++ middleAsks ++ lastAsks := by
  cases a <;> decide

/-- With no SSB above the consolidation threshold, or no threshold, the number
of good SSBs is one. -/
@[req "REQ-38331-6.2.2-087"]
def numberOfGoodSsb (threshold : Option Int) (ssbs : List Int) : Nat :=
  max 1 (match threshold with
    | some t => (ssbs.filter fun s => decide (t < s)).length
    | none => 1)

theorem at_least_one_good_ssb (t : Option Int) (s : List Int) : 1 ≤ numberOfGoodSsb t s :=
  Nat.le_max_left _ _

@[req "REQ-38331-6.2.2-088"]
def perRaInfoParallel {α β : Type} := @parallelList α β

/-- Times are capped at 48 hours. -/
@[req "REQ-38331-6.2.2-089"]
def cappedSeconds (s : Nat) : Nat := min s 172800

/-- Distances are reported in steps of 50 m, rounded down. -/
@[req "REQ-38331-6.2.2-090"]
def distanceStep (metres : Nat) : Nat := metres / 50

theorem distance_rounded_down (m : Nat) : distanceStep m * 50 ≤ m := Nat.div_mul_le_self _ _

/-! ## Examples -/

#guard segmentsValid 9000 [(0, 9000), (1, 100)] = true
#guard scope { area16 := some 1, cagList := some 2 } = .areas (some 1) (some 2)
#guard numberOfGoodSsb (some (-90)) [-100, -95] = 1
#guard decide (Assistance.Valid { drxShort := some 8, drxLong := some 40 })

end FiveGLean.TS38331.FieldMsg
