/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS36331.MeasReportLists

/-!
# TS 36.331 clause 5.5.5.1: the further fields of the measurement report

The CGI information, the CSI-RS, CBR, sensing, SFTD and WLAN results and the
way the message is submitted. The serving cell and neighbour lists are in
`MeasContents.lean`.
-/

namespace FiveGLean.TS36331.MeasResultFields

/-- The radio access technology of a neighbour measurement object. -/
inductive Rat
  | eutra
  | nr
  | utraFdd
  | utraTdd
  | geran
  | cdma2000
  deriving Repr, DecidableEq

/-- CDMA2000 orders by increasing quantity, every other RAT by decreasing. -/
@[req "REQ-36331-5.5.5.1-018"]
def better (r : Rat) (a b : Int) : Bool := if r = .cdma2000 then a ≤ b else b ≤ a

theorem better_total (r : Rat) (a b : Int) : better r a b = true ∨ better r b a = true := by
  unfold better
  split <;> simp only [decide_eq_true_eq] <;> omega

/-- The sort order of the cells of one RAT. -/
@[req "REQ-36331-5.5.5.1-016"]
def order (r : Rat) (cells : List (Nat × Int)) : List (Nat × Int) :=
  cells.mergeSort fun a b => better r a.2 b.2

/-- Sorting keeps exactly the cells. -/
theorem order_perm (r : Rat) (l : List (Nat × Int)) : (order r l).Perm l :=
  List.mergeSort_perm _ _

/-- What the cell global identity report holds for an E-UTRA cell. -/
structure Cgi where
  /-- PLMN identities broadcast after the first one. -/
  furtherPlmns : List Nat
  csgIdentity : Option Nat
  csgMember : Bool
  /-- The identity is the RPLMN or an EPLMN. -/
  equivalent : Nat → Bool
  /-- The Permitted CSG list has an entry with the identity and the CSG identity
  of the cell. -/
  listed : Nat → Bool

/-- For a CSG member cell with `si-RequestForHO`, only the permitted further
PLMNs are included; without it all further PLMNs. -/
@[req "REQ-36331-5.5.5.1-023" "REQ-36331-5.5.5.1-024" "REQ-36331-5.5.5.1-025"]
def plmnList (c : Cgi) (siRequestForHo reportsOpenCells : Bool) : Option (List Nat) :=
  if !siRequestForHo then some c.furtherPlmns
  else if c.csgMember then
    let l := c.furtherPlmns.filter fun p => c.equivalent p && c.listed p
    if l.isEmpty then none else some l
  else if c.csgIdentity.isNone && reportsOpenCells then some c.furtherPlmns
  else none

/-- Without `si-RequestForHO` every further PLMN is reported. -/
theorem all_plmns (c : Cgi) (b : Bool) : plmnList c false b = some c.furtherPlmns := rfl

/-- A permitted list only holds broadcast identities. -/
theorem plmn_subset (c : Cgi) (s o : Bool) (l : List Nat) (h : plmnList c s o = some l) :
    ∀ p ∈ l, p ∈ c.furtherPlmns := by
  intro p hp
  unfold plmnList at h
  split at h
  · cases h; exact hp
  · split at h
    · dsimp only at h
      split at h
      · cases h
      · cases h; exact (List.mem_filter.mp hp).1
    · split at h
      · cases h; exact hp
      · cases h

/-- The band fields reported with `includeMultiBandInfo`. -/
structure Band where
  indicator : Option Nat
  multiBand : Option (List Nat)
  priority : Option Nat
  deriving Repr, DecidableEq

/-- Only broadcast fields, and only when configured. -/
@[req "REQ-36331-5.5.5.1-019"]
def bandInfo (configured : Bool) (b : Band) : Band :=
  if configured then b else ⟨none, none, none⟩

/-- A CSG cell adds its identity and the membership status. -/
@[req "REQ-36331-5.5.5.1-020" "REQ-36331-5.5.5.1-021"]
def csgFields (broadcastCsg : Option Nat) (member : Bool) : Option (Nat × Option Bool) :=
  broadcastCsg.map fun i => (i, if member then some true else none)

/-- What the NR CGI report holds, when SIB1 is broadcast. -/
structure NrCgi where
  plmnInfo : List Nat
  bandList : List Nat
  gnbIdLength : Option Nat
  noSib1 : Bool
  hsdn : Bool
  deriving Repr, DecidableEq

/-- Without SIB1 only `noSIB1` is reported. -/
@[req "REQ-36331-5.5.5.1-029" "REQ-36331-5.5.5.1-030" "REQ-36331-5.5.5.1-031"
  "REQ-36331-5.5.5.1-033"]
def nrCgi (broadcastsSib1 : Bool) (info : NrCgi) : NrCgi :=
  if broadcastsSib1 then { info with noSib1 := false }
  else ⟨[], [], none, true, info.hsdn⟩

/-- The pools reported for CBR. -/
structure Pool where
  id : Nat
  adjacent : Bool
  pssch : Option Int
  pscch : Option Int
  deriving Repr, DecidableEq

/-- What is filled for one pool: with adjacent control and data a single value,
else separate values when available. -/
@[req "REQ-36331-5.5.5.1-057" "REQ-36331-5.5.5.1-058" "REQ-36331-5.5.5.1-059"]
def cbrResult (p : Pool) : Option Int × Option Int :=
  if p.adjacent then (p.pssch, none) else (p.pssch, p.pscch)

theorem adjacent_single (p : Pool) (h : p.adjacent = true) : (cbrResult p).2 = none := by
  simp [cbrResult, h]

/-- The channel occupancy: the rounded percentage of samples above the
threshold. -/
def occupancy (samples : List Int) (threshold : Int) : Nat :=
  if samples.isEmpty then 0
  else ((samples.filter fun s => threshold < s).length * 200 + samples.length) /
    (2 * samples.length)

theorem occupancy_le (s : List Int) (t : Int) : occupancy s t ≤ 100 := by
  unfold occupancy
  split
  · omega
  · rename_i hs
    have h := List.length_filter_le (fun x => decide (t < x)) s
    have hn : 0 < s.length := List.length_pos_iff.mpr (by simpa using hs)
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    omega

/-- How the message leaves the UE. -/
inductive Submission
  /-- Embedded in NR `ULInformationTransferIRAT`. -/
  | irat
  /-- Embedded in NR `ULInformationTransferMRDC`. -/
  | mrdc
  | lowerLayers
  deriving Repr, DecidableEq

/-- Measurements configured over NR go back over NR, NE-DC uses MR-DC. -/
@[req "REQ-36331-5.5.5.1-083" "REQ-36331-5.5.5.1-084" "REQ-36331-5.5.5.1-085"]
def submission (configuredByNr neDc : Bool) : Submission :=
  if configuredByNr then .irat else if neDc then .mrdc else .lowerLayers

theorem nedc_mrdc : submission false true = .mrdc := rfl

/-- One UTRA FDD cell of the report with the quantities included for it. -/
structure UtraEntry where
  cell : Nat
  quantities : List Nat
  deriving Repr, DecidableEq

/-- The quantities of `reportQuantityUTRA-FDD`, best cell first by
`measQuantityUTRA-FDD`. A cell is given with that quantity and the quantities
measured for it. -/
@[req "REQ-36331-5.5.5.1-017"]
def utraFddEntries (reportQuantity : List Nat) (cells : List (Nat × Int × List Nat)) :
    List UtraEntry :=
  (cells.mergeSort fun a b => better .utraFdd a.2.1 b.2.1).map fun c =>
    ⟨c.1, reportQuantity.filter c.2.2.contains⟩

/-- The RSSI and channel occupancy fields of the measurement report. -/
structure RssiFields where
  rssiResult : Option Int
  channelOccupancy : Option Nat
  rssiResultNr : Option Int
  channelOccupancyNr : Option Nat
  deriving Repr, DecidableEq

/-- Each pair of fields is set when its RSSI report configuration is present,
from the samples of the report interval. -/
@[req "REQ-36331-5.5.5.1-043" "REQ-36331-5.5.5.1-044" "REQ-36331-5.5.5.1-045"
  "REQ-36331-5.5.5.1-046"]
def rssiFields (configured configuredNr : Bool) (samples samplesNr : List Int)
    (threshold thresholdNr : Int) : RssiFields :=
  ⟨if configured then MeasReportLists.average samples else none,
    if configured then some (occupancy samples threshold) else none,
    if configuredNr then MeasReportLists.average samplesNr else none,
    if configuredNr then some (occupancy samplesNr thresholdNr) else none⟩

end FiveGLean.TS36331.MeasResultFields
