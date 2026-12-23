/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: NG-RAN location reporting (clause 4.10)

Executable model of the Location Reporting Control, Location Report and Cancel
Location Reporting procedures.
-/

namespace FiveGLean.TS23502.Location

open FiveGLean.Spec

/-- Reporting types requested by the AMF. -/
inductive ReportingType where
  | single
  | cellChange
  | areaOfInterest (ref : Nat)
  deriving DecidableEq, Repr

/-- The Location Reporting Control message. -/
structure Control where
  ue : Nat
  reportingType : ReportingType
  level : Nat
  areaOfInterest : Option (List Nat)
  referenceId : Option Nat
  pscellRequested : Bool
  deriving DecidableEq, Repr

/-- The AMF needs accurate cell identification for services or for a
subscription; the control message names the UE, reporting type and level, and may
add the Area Of Interest and a Request Reference ID. -/
@[req "REQ-23502-4.10-002" "REQ-23502-4.10-003" "REQ-23502-4.10-005"]
def control (needed : Bool) (ue level : Nat) (t : ReportingType) (area : Option (List Nat))
    (ref : Option Nat) (pscell : Bool) : Option Control :=
  if needed then some ⟨ue, t, level, area, ref, pscell⟩ else none

/-- RAN view of the UE. -/
structure RanUe where
  connected : Bool
  inactive : Bool
  cell : Nat
  lastKnownCell : Nat
  pscell : Option Nat
  dualConnectivity : Bool
  timestamp : Nat
  deriving DecidableEq, Repr

/-- UE presence in the Area Of Interest. -/
inductive Presence where
  | inside
  | outside
  | unknown
  deriving DecidableEq, Repr

/-- A Location Report message. -/
structure Report where
  cell : Nat
  pscell : Option Nat
  timestamp : Option Nat
  presence : Option Presence
  deriving DecidableEq, Repr

/-- The PSCell ID included when requested, known and dual connectivity applies. -/
@[req "REQ-23502-4.10-007" "REQ-23502-4.10-012"]
def reportedPscell (requested : Bool) (u : RanUe) : Option Nat :=
  if requested && u.dualConnectivity then u.pscell else none

/-- The PSCell ID in the report for an inactive UE that is paged: included when PSCell reporting
is requested and the Master node knows the PSCell ID. -/
@[req "REQ-23502-4.10-010"]
def knownPscell (requested : Bool) (u : RanUe) : Option Nat :=
  if requested then u.pscell else none

/-- The Master node reports again when the PSCell changes under cell change
reporting with dual connectivity. -/
@[req "REQ-23502-4.10-004"]
def reportsPscellChange (c : Control) (u : RanUe) (oldPscell : Option Nat) : Bool :=
  c.reportingType == .cellChange && c.pscellRequested && u.dualConnectivity &&
    u.pscell != oldPscell

/-- A location at a reporting level: coarser for a higher level. -/
def atLevel (level cellId : Nat) : Nat := cellId / (level + 1)

/-- A requested Location Reporting Level. -/
inductive Level where
  /-- Tracking area. -/
  | trackingArea
  /-- Cell. -/
  | cell
  deriving DecidableEq, Repr

/-- The location in a Location Report. -/
inductive ReportedLocation where
  /-- A TAI. -/
  | tai (id : Nat)
  /-- A cell. -/
  | cellId (id : Nat)
  deriving DecidableEq, Repr

/-- The NG-RAN represents the location of the UE at the requested reporting level. -/
@[req "REQ-23502-4.10-006"]
def locationAtLevel (requested : Level) (tai cell : Nat) : ReportedLocation :=
  match requested with
  | .trackingArea => .tai tai
  | .cell => .cellId cell

/-- For a single report of an inactive UE the NG-RAN pages the UE before
reporting. -/
@[req "REQ-23502-4.10-008"]
def mustPageFirst (c : Control) (u : RanUe) : Bool := u.inactive && c.reportingType == .single

/-- When the NG-RAN sends a requested report. -/
inductive Sending where
  /-- At once. -/
  | now
  /-- After a Dual Connectivity configuration attempt. -/
  | afterDualConnectivity
  deriving DecidableEq, Repr

/-- The NG-RAN sends the Location Report at once: it does not wait to attempt to create a Dual
Connectivity configuration, whether or not it could create one. -/
@[req "REQ-23502-4.10-009"]
def whenToSend (_dualConnectivityPossible : Bool) : Sending := .now

/-- The report is sent promptly: it does not wait for a dual connectivity
configuration to be set up, and carries the PSCell ID when already known. -/
def promptReport (c : Control) (u : RanUe) : Report :=
  ⟨atLevel c.level u.cell, reportedPscell c.pscellRequested u, none, none⟩

/-- Under cell change reporting an inactive UE is reported with its last known
location and a time stamp. -/
def inactiveReport (c : Control) (u : RanUe) : Report :=
  ⟨atLevel c.level u.lastKnownCell, reportedPscell c.pscellRequested u, some u.timestamp, none⟩

/-- With continuous reporting on cell change, the NG-RAN reports an inactive UE with its last
known location and a time stamp. -/
@[req "REQ-23502-4.10-011"]
def cellChangeReportWhenInactive (c : Control) (u : RanUe) : Option Report :=
  if u.connected && u.inactive && c.reportingType == .cellChange then some (inactiveReport c u)
  else none

/-- Area Of Interest reporting tracks presence and reports, with current or last
known location, only when the presence differs from the last reported one. -/
def areaReport (c : Control) (u : RanUe) (area : List Nat) (last : Presence) :
    Option Report :=
  let where_ := if u.inactive then u.lastKnownCell else u.cell
  let now : Presence := if area.contains where_ then .inside else .outside
  if now != last then
    some ⟨atLevel c.level where_, reportedPscell c.pscellRequested u,
      if u.inactive then some u.timestamp else none, some now⟩
  else none

/-- No report when the presence is unchanged. -/
theorem areaReport_unchanged (c : Control) (u : RanUe) (a : List Nat)
    (h : u.inactive = false) (hin : a.contains u.cell = true) :
    areaReport c u a .inside = none := by
  unfold areaReport
  simp only [h, Bool.false_eq_true, ite_false, hin, ite_true]
  rfl

/-- With Area Of Interest reporting, the NG-RAN reports when the presence that it perceives
(IN, OUT or UNKNOWN) differs from the last reported one: with the current location in
RRC_CONNECTED, and with the last known location and a time stamp in RRC_INACTIVE. -/
@[req "REQ-23502-4.10-013"]
def interestReport (c : Control) (u : RanUe) (perceived last : Presence) : Option Report :=
  let isAreaType := match c.reportingType with | .areaOfInterest _ => true | _ => false
  if u.connected && isAreaType && perceived != last then
    some ⟨atLevel c.level (if u.inactive then u.lastKnownCell else u.cell),
      reportedPscell c.pscellRequested u,
      if u.inactive then some u.timestamp else none, some perceived⟩
  else none

/-- A UE returning to connected state is checked again with the connected rules. -/
@[req "REQ-23502-4.10-014"]
def onResume (c : Control) (u : RanUe) (area : List Nat) (last : Presence) : Option Report :=
  areaReport c { u with inactive := false, connected := true } area last

/-- An MWAB-gNB also reports ULI and Additional ULI. -/
@[req "REQ-23502-4.10-016"]
def mwabReport (isMwab : Bool) (uli additional : Nat) : List Nat :=
  if isMwab then [uli, additional] else [uli]

/-- The AMF cancels reporting for a UE by reporting type, or by Request Reference
ID for an Area Of Interest. -/
@[req "REQ-23502-4.10-018"]
def cancel (active : List Control) (ue : Nat) (ref : Option Nat) : List Control :=
  active.filter fun c => !(c.ue == ue && (ref.isNone || c.referenceId == ref))

/-- Cancelling without a reference removes every request of the UE. -/
theorem cancel_all (a : List Control) (ue : Nat) : ∀ c ∈ cancel a ue none, c.ue ≠ ue := by
  intro c h
  simp [cancel, List.mem_filter] at h
  exact h.2

/-- `Cancel Location Reporting` for a UE: it terminates the reporting of one Reporting Type, or
the Area Of Interest reporting that a Request Reference ID indicates. -/
@[req "REQ-23502-4.10-017"]
def cancelReporting (active : List Control) (ue : Nat) (what : ReportingType ⊕ Nat) :
    List Control :=
  active.filter fun c => !(c.ue == ue &&
    match what with
    | .inl t => c.reportingType == t
    | .inr ref => c.referenceId == some ref)

end FiveGLean.TS23502.Location
