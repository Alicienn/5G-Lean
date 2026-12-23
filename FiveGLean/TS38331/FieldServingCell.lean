/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 6.3.2: serving cell configuration fields

`ServingCellConfig`, `ServingCellConfigCommon` and
`ServingCellConfigCommonSIB`. Field descriptions hold two kinds of
requirements, modelled separately:

* what the network may configure: the decidable predicate
  `ServingCellDedicated.Valid`, usable to check a real configuration;
* what the UE does with a field or its absence: functions.
-/

namespace FiveGLean.TS38331.Field

open FiveGLean.Spec

/-! ## LTE CRS rate matching patterns -/

/-- The frequency range covered by an LTE CRS pattern, in resource blocks,
`first` included, `last` excluded. -/
structure CrsPattern where
  first : Nat
  last : Nat
  deriving Repr, DecidableEq

def CrsPattern.overlaps (a b : CrsPattern) : Bool := a.first < b.last && b.first < a.last

/-- `a` lies fully on top of `b` in frequency. -/
def CrsPattern.covers (a b : CrsPattern) : Bool := a.first == b.first && a.last == b.last

@[req "REQ-38331-6.3.2-440" "REQ-38331-6.3.2-444" "REQ-38331-6.3.2-446"]
def nonOverlapping : List CrsPattern → Bool
  | [] => true
  | p :: rest => rest.all (fun q => !p.overlaps q) && nonOverlapping rest

/-- The k-th pattern of the second list lies on the k-th of the first. -/
@[req "REQ-38331-6.3.2-442" "REQ-38331-6.3.2-447" "REQ-38331-6.3.2-448"]
def pairwiseCovering : List CrsPattern → List CrsPattern → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, q :: qs => p.covers q && pairwiseCovering ps qs

/-- A list that covers a non-overlapping one pairwise does not overlap
either. -/
theorem nonOverlapping_of_covering (ps qs : List CrsPattern) (h : pairwiseCovering ps qs = true)
    (hl : ps.length = qs.length) : nonOverlapping ps = nonOverlapping qs := by
  have : ps = qs := by
    induction ps generalizing qs with
    | nil => cases qs <;> simp_all
    | cons p ps ih =>
      cases qs with
      | nil => simp at hl
      | cons q qs =>
        simp only [pairwiseCovering, Bool.and_eq_true] at h
        obtain ⟨hc, hr⟩ := h
        simp only [CrsPattern.covers, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨a, b⟩ := p
        obtain ⟨c, d⟩ := q
        simp only at hc
        rw [ih qs hr (by simpa using hl), hc.1, hc.2]
  rw [this]

/-! ## Joint tables for multi-cell scheduling -/

/-- One joint table and the number of co-scheduled cells that its rows must
index: the cells of the scheduled cell list that have the feature
configured. -/
structure JointTable where
  rows : List (List Nat)
  cells : Nat
  deriving Repr

@[req "REQ-38331-6.3.2-465" "REQ-38331-6.3.2-466" "REQ-38331-6.3.2-467"]
def JointTable.Valid (t : JointTable) : Bool := t.rows.all (·.length == t.cells)

/-- The rate matching, SRS request and TCI tables of DCI format 1_3 and 0_3
follow the rule of `JointTable.Valid`; the TDRA and ZP-CSI-RS tables too. -/
@[req "REQ-38331-6.3.2-468" "REQ-38331-6.3.2-469" "REQ-38331-6.3.2-470"]
def tablesValid (ts : List JointTable) : Bool := ts.all JointTable.Valid

/-- Every row of a valid table has one entry per co-scheduled cell. -/
theorem row_length (t : JointTable) (h : t.Valid = true) :
    ∀ row ∈ t.rows, row.length = t.cells := by
  intro row hr
  simpa using List.all_eq_true.mp h row hr

/-! ## The dedicated configuration -/

inductive CellRole where
  | spCell
  | sCell
  deriving Repr, DecidableEq

structure CommonInfo where
  uplinkConfigCommon : Bool
  supplementaryUplinkCommon : Bool
  deriving Repr, DecidableEq

structure ServingCellDedicated where
  role : CellRole
  crossCarrierScheduling : Bool := false
  crossCarrierSchedulingRelease : Bool := false
  uplinkConfig : Bool := false
  supplementaryUplink : Bool := false
  supplementaryUplinkRelease : Bool := false
  lteCrs1 : List CrsPattern := []
  /-- Patterns for the CORESETs of pool index 1. -/
  lteCrs2 : List CrsPattern := []
  lteCrs3 : List CrsPattern := []
  lteCrs4 : List CrsPattern := []
  sfnSchemePdcch : Option Nat := none
  sfnSchemePdsch : Option Nat := none
  dormantBwp : Option Nat := none
  defaultDownlinkBwp : Nat := 0
  withinActiveTime : Bool := false
  outsideActiveTime : Bool := false
  jointTables : List JointTable := []

@[req "REQ-38331-6.3.2-435"]
def crossCarrierValid (c : ServingCellDedicated) : Bool :=
  !(c.crossCarrierScheduling && c.crossCarrierSchedulingRelease)

@[req "REQ-38331-6.3.2-456" "REQ-38331-6.3.2-463"]
def uplinkValid (common : CommonInfo) (c : ServingCellDedicated) : Bool :=
  (!c.supplementaryUplink || common.supplementaryUplinkCommon)
    && (!c.uplinkConfig || common.uplinkConfigCommon)

@[req "REQ-38331-6.3.2-454" "REQ-38331-6.3.2-455"]
def sfnValid (c : ServingCellDedicated) : Bool :=
  match c.sfnSchemePdcch, c.sfnSchemePdsch with
  | some a, some b => a == b
  | _, _ => true

/-- A dormant bandwidth part differs from the default one and comes with a
condition for leaving it. -/
@[req "REQ-38331-6.3.2-464"]
def dormantValid (c : ServingCellDedicated) : Bool :=
  match c.dormantBwp with
  | some b => b != c.defaultDownlinkBwp && (c.withinActiveTime || c.outsideActiveTime)
  | none => true

def crsValid (c : ServingCellDedicated) : Bool :=
  nonOverlapping c.lteCrs1 && nonOverlapping c.lteCrs3 && nonOverlapping c.lteCrs4
    && pairwiseCovering c.lteCrs2 c.lteCrs1 && pairwiseCovering c.lteCrs4 c.lteCrs3

/-- Everything the network must respect. -/
def ServingCellDedicated.Valid (common : CommonInfo) (c : ServingCellDedicated) : Bool :=
  crossCarrierValid c && uplinkValid common c && sfnValid c && dormantValid c && crsValid c
    && tablesValid c.jointTables

/-- A valid configuration never adds and releases cross carrier scheduling at
once. -/
theorem valid_cross_carrier (common : CommonInfo) (c : ServingCellDedicated)
    (h : c.Valid common = true) :
    ¬(c.crossCarrierScheduling = true ∧ c.crossCarrierSchedulingRelease = true) := by
  simp only [ServingCellDedicated.Valid, Bool.and_eq_true] at h
  have := h.1.1.1.1.1
  simp [crossCarrierValid] at this
  rintro ⟨h1, h2⟩
  simp [h1, h2] at this

/-! ## What the UE does -/

structure Stored where
  crossCarrierScheduling : Bool := false
  uplinkConfig : Bool := false
  supplementaryUplink : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-434" "REQ-38331-6.3.2-457"]
def applyReleases (s : Stored) (c : ServingCellDedicated) : Stored :=
  { crossCarrierScheduling :=
      !c.crossCarrierSchedulingRelease && (s.crossCarrierScheduling || c.crossCarrierScheduling),
    uplinkConfig := s.uplinkConfig || c.uplinkConfig,
    supplementaryUplink :=
      !c.supplementaryUplinkRelease && (s.supplementaryUplink || c.supplementaryUplink) }

theorem released_is_gone (s : Stored) (c : ServingCellDedicated) :
    (c.crossCarrierSchedulingRelease = true → (applyReleases s c).crossCarrierScheduling = false) ∧
      (c.supplementaryUplinkRelease = true → (applyReleases s c).supplementaryUplink = false) := by
  constructor <;> intro h <;> simp [applyReleases, h]

/-- Behaviour switched on by the presence of a flag. -/
structure Flags where
  energyDetectionThreshold : Option Int := none
  channelAccessFr22 : Bool := false
  rel16DefaultTciPerPool : Bool := false
  rel16TwoDefaultTci : Bool := false
  pathlossOfSpCell : Bool := true
  overlappingCrsMonitoring : Bool := false
  deriving Repr, DecidableEq

structure Behaviour where
  maxEnergyThreshold : Option Int
  channelAccess : Bool
  defaultTciRel16 : Bool × Bool
  pathlossCell : CellRole
  monitorOverCrs : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-432" "REQ-38331-6.3.2-433" "REQ-38331-6.3.2-437" "REQ-38331-6.3.2-438"]
def behaviour (f : Flags) : Behaviour :=
  { maxEnergyThreshold := f.energyDetectionThreshold,
    channelAccess := f.channelAccessFr22,
    defaultTciRel16 := (f.rel16DefaultTciPerPool, f.rel16TwoDefaultTci),
    pathlossCell := if f.pathlossOfSpCell then .spCell else .sCell,
    monitorOverCrs := f.overlappingCrsMonitoring }

/-- The pathloss reference cell and the monitoring over LTE CRS follow their
flags. -/
@[req "REQ-38331-6.3.2-450" "REQ-38331-6.3.2-451"]
theorem pathloss_and_crs (f : Flags) :
    (behaviour f).pathlossCell = (if f.pathlossOfSpCell then .spCell else .sCell) ∧
      (behaviour f).monitorOverCrs = f.overlappingCrsMonitoring := ⟨rfl, rfl⟩

/-- The patterns to rate match around, and the ignored field of
`REQ-38331-6.3.2-436` never changes them. -/
@[req "REQ-38331-6.3.2-436" "REQ-38331-6.3.2-439" "REQ-38331-6.3.2-441" "REQ-38331-6.3.2-443"]
def rateMatchPatterns (c : ServingCellDedicated) (pool1 : Bool) : List CrsPattern :=
  if pool1 then c.lteCrs2 else c.lteCrs1

@[req "REQ-38331-6.3.2-445" "REQ-38331-6.3.2-449"]
def additionalPatterns (c : ServingCellDedicated) : List CrsPattern := c.lteCrs3 ++ c.lteCrs4

/-- Rate match patterns with the same identity in the dedicated or common
configuration and in SIB20 or on MCCH are identical. -/
@[req "REQ-38331-6.3.2-452" "REQ-38331-6.3.2-453" "REQ-38331-6.3.2-479" "REQ-38331-6.3.2-480"]
def consistentRateMatch (own broadcast : List (Nat × Nat)) : Bool :=
  own.all fun p => broadcast.all fun q => p.1 != q.1 || p.2 == q.2

theorem same_id_same_pattern (own bc : List (Nat × Nat)) (h : consistentRateMatch own bc = true)
    (p q : Nat × Nat) (hp : p ∈ own) (hq : q ∈ bc) (hid : p.1 = q.1) : p.2 = q.2 := by
  have := List.all_eq_true.mp (List.all_eq_true.mp h p hp) q hq
  simpa [hid] using this

/-! ### Transmission configuration indication states -/

inductive TciUse where
  /-- Activated states, used for PDCCH and PDSCH at once. -/
  | activated (states : List Nat)
  /-- Kept for a later SCG activation. -/
  | pending (states : List Nat)
  deriving Repr, DecidableEq

/-- What the states of the message, or else the earlier ones, become. -/
@[req "REQ-38331-6.3.2-458" "REQ-38331-6.3.2-459" "REQ-38331-6.3.2-461"]
def tciUse (scgActivating : Bool) (role : CellRole) (received : Option (List Nat))
    (previous : List Nat) : TciUse :=
  let states := received.getD previous
  if role = .sCell ∨ scgActivating then .activated states else .pending states

/-- The states also serve as reference signals for radio link monitoring and
beam failure detection when none are configured. -/
@[req "REQ-38331-6.3.2-460" "REQ-38331-6.3.2-462"]
def monitoringRs (bfdAndRlm : Bool) (configured : List Nat) (use : TciUse) : List Nat :=
  if bfdAndRlm && configured.isEmpty then
    match use with
    | .activated s | .pending s => s
  else configured

/-! ## Common configuration -/

inductive ChannelAccess where
  | semiStatic
  | dynamic
  | none
  deriving Repr, DecidableEq

@[req "REQ-38331-6.3.2-471" "REQ-38331-6.3.2-472" "REQ-38331-6.3.2-473" "REQ-38331-6.3.2-474"]
def channelAccess (mode : Option Bool) : ChannelAccess :=
  match mode with
  | some true => .semiStatic
  | some false => .dynamic
  | .none => .none

@[req "REQ-38331-6.3.2-484" "REQ-38331-6.3.2-485" "REQ-38331-6.3.2-486" "REQ-38331-6.3.2-487"]
def channelAccessSib := channelAccess

/-- Common parameters repeat those of the MIB and SIB1, except the CORESET#0
and search space 0 that may be configured apart. -/
@[req "REQ-38331-6.3.2-475"]
def commonMatchesBroadcast (common broadcast : List (String × Nat)) : Bool :=
  common.all fun p =>
    p.1 = "controlResourceSetZero" || p.1 = "searchSpaceZero" || broadcast.contains p

/-- Among the preamble sets that fit a feature, the one with the highest
priority is used. -/
@[req "REQ-38331-6.3.2-476"]
def preferredPreambles (priority : Nat → Nat) : List Nat → Option Nat
  | [] => .none
  | f :: rest =>
    match preferredPreambles priority rest with
    | some g => some (if priority f < priority g then g else f)
    | .none => some f

@[req "REQ-38331-6.3.2-477"]
def commonCrsPattern (p : Option CrsPattern) : List CrsPattern := p.toList

@[req "REQ-38331-6.3.2-478"]
def lbtBeforeRach (fr22ChannelAccessForRach : Bool) : ChannelAccess :=
  if fr22ChannelAccessForRach then .dynamic else .none

/-- With the field present, channel access is applied before msg1. -/
@[req "REQ-38331-6.3.2-489"]
theorem lbt_when_present : lbtBeforeRach true = .dynamic := rfl

/-- Candidate SS/PBCH blocks of the discovery burst transmission window for a
block index, with shared spectrum (`q` is the number of positions). -/
@[req "REQ-38331-6.3.2-481" "REQ-38331-6.3.2-482"]
def candidateBlocks (q candidates k : Nat) : List Nat :=
  (List.range candidates).filter fun i => i % q == k

theorem candidate_index (q n k : Nat) : ∀ i ∈ candidateBlocks q n k, i % q = k := by
  intro i hi
  simpa using (List.mem_filter.mp hi).2

/-- Without the common supplementary uplink the dedicated one is released. -/
@[req "REQ-38331-6.3.2-483"]
def onCommonSul (present : Bool) (s : Stored) : Stored :=
  if present then s else { s with supplementaryUplink := false }

theorem absent_common_releases (s : Stored) : (onCommonSul false s).supplementaryUplink = false :=
  rfl

/-- NTN NGSO enhancements apply to a capable UE when the cell signals them. -/
@[req "REQ-38331-6.3.2-488"]
def enhancedNtnReselection (flag capable : Bool) : Bool := flag && capable

/-! ## Examples -/

#guard nonOverlapping [⟨0, 10⟩, ⟨10, 20⟩]
#guard !nonOverlapping [⟨0, 10⟩, ⟨5, 20⟩]
#guard (ServingCellDedicated.Valid ⟨true, false⟩ { role := .spCell, uplinkConfig := true })
#guard !(ServingCellDedicated.Valid ⟨true, false⟩ { role := .spCell, supplementaryUplink := true })
#guard candidateBlocks 4 10 1 = [1, 5, 9]

end FiveGLean.TS38331.Field
