/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.7.12, 5.7.14 and 5.7.20: IAB and positioning information

The `IABOtherInformation` of an IAB-MT, the UE Tx timing error group
association, and the preconfigured positioning SRS of an inactive UE.
-/

namespace FiveGLean.TS38331.IabPos

open FiveGLean.Spec

/-! ## IAB-MT other information (5.7.12) -/

inductive Usage where
  | f1c
  | f1u
  | nonF1
  | all
  deriving Repr, DecidableEq

inductive IpKind where
  | v4Address
  | v6Address
  | v6Prefix
  deriving Repr, DecidableEq

/-- What is asked for, or reported, for one usage. -/
structure IpItem where
  kind : IpKind
  usage : Usage
  value : Nat
  deriving Repr, DecidableEq

structure OtherInfo where
  requests : List (IpKind × Usage × Nat) := []
  reports : List IpItem := []
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.12.3-002" "REQ-38331-5.7.12.3-003" "REQ-38331-5.7.12.3-004"]
def requestEntry (usage : Usage) (kind : IpKind) (count : Nat) : IpKind × Usage × Nat :=
  match kind with
  | .v6Prefix => (kind, usage, 1)
  | _ => (kind, usage, count)

/-- A prefix is only asked for, not counted. -/
theorem prefix_is_a_flag (u : Usage) (n : Nat) : (requestEntry u .v6Prefix n).2.2 = 1 := rfl

/-- The field of the report an address goes in. -/
@[req "REQ-38331-5.7.12.3-005" "REQ-38331-5.7.12.3-006" "REQ-38331-5.7.12.3-007"
  "REQ-38331-5.7.12.3-008"]
def fieldOfUsage : Usage → String
  | .f1c => "f1-C-Traffic-IP-Address"
  | .f1u => "f1-U-Traffic-IP-Address"
  | .nonF1 => "non-f1-Traffic-IP-Address"
  | .all => "all-Traffic-IAB-IP-Address"

theorem usages_distinct (a b : Usage) (h : fieldOfUsage a = fieldOfUsage b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

@[req "REQ-38331-5.7.12.3-009" "REQ-38331-5.7.12.3-010" "REQ-38331-5.7.12.3-011"
  "REQ-38331-5.7.12.3-012"]
def addressReport (items : List IpItem) : List (String × Nat) :=
  (items.filter (·.kind == .v6Address)).map fun i => (fieldOfUsage i.usage, i.value)

/-- An address for all traffic goes in the field for all traffic. -/
@[req "REQ-38331-5.7.12.3-013"]
theorem address_all_traffic (items : List IpItem) (i : IpItem) (h : i ∈ items)
    (k : i.kind = .v6Address) (u : i.usage = .all) :
    ("all-Traffic-IAB-IP-Address", i.value) ∈ addressReport items := by
  refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨h, by simp [k]⟩, ?_⟩
  simp [u, fieldOfUsage]

@[req "REQ-38331-5.7.12.3-014" "REQ-38331-5.7.12.3-015" "REQ-38331-5.7.12.3-016"
  "REQ-38331-5.7.12.3-017"]
def prefixReport (items : List IpItem) : List (String × Nat) :=
  (items.filter (·.kind == .v6Prefix)).map fun i => (fieldOfUsage i.usage, i.value)

def message (requests : List (IpKind × Usage × Nat)) (items : List IpItem) : OtherInfo :=
  ⟨requests, items⟩

@[req "REQ-38331-5.7.12.3-018"]
theorem prefix_all_traffic (items : List IpItem) (i : IpItem) (h : i ∈ items)
    (k : i.kind = .v6Prefix) (u : i.usage = .all) :
    ("all-Traffic-IAB-IP-Address", i.value) ∈ prefixReport items := by
  refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨h, by simp [k]⟩, ?_⟩
  simp [u, fieldOfUsage]

theorem reports_complete (items : List IpItem) (i : IpItem) (h : i ∈ items)
    (k : i.kind = .v6Prefix) : (fieldOfUsage i.usage, i.value) ∈ prefixReport items := by
  refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨h, ?_⟩, rfl⟩
  simp [k]

inductive Path where
  | srb1
  | srb3
  | embeddedEutra
  | embeddedNr
  deriving Repr, DecidableEq

/-- Over SRB3 if set up for the SCG, else embedded in the MCG's transfer, and
directly without dual connectivity. -/
@[req "REQ-38331-5.7.12.3-019" "REQ-38331-5.7.12.3-020" "REQ-38331-5.7.12.3-021"
  "REQ-38331-5.7.12.3-022"]
def path (forScg srb3 enDc : Bool) : Path :=
  if !forScg then .srb1 else if srb3 then .srb3 else if enDc then .embeddedEutra else .embeddedNr

@[req "REQ-38331-5.7.12.2-001" "REQ-38331-5.7.12.2-002" "REQ-38331-5.7.12.3-001"]
def onInitiation (requests : List (IpKind × Usage × Nat)) (items : List IpItem)
    (forScg srb3 enDc : Bool) : OtherInfo × Path :=
  (message requests items, path forScg srb3 enDc)

/-! ## Positioning assistance information (5.7.14) -/

inductive Reporting where
  | oneShot
  | periodic
  deriving Repr, DecidableEq

structure Association where
  tegId : Nat
  srsResources : List Nat
  timeStamp : Nat
  deriving Repr, DecidableEq

/-- A capable UE may report once configured to. -/
@[req "REQ-38331-5.7.14.2-001" "REQ-38331-5.7.14.2-002" "REQ-38331-5.7.14.2-003"]
def mayReport (capable configured : Bool) : Bool := capable && configured

structure Assistance where
  associations : List Association
  errorMargin : Option Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.14.3-001" "REQ-38331-5.7.14.3-003" "REQ-38331-5.7.14.3-004"
  "REQ-38331-5.7.14.3-006"]
def assistance (associations : List Association) (margin : Option Nat) : Assistance :=
  ⟨associations, margin⟩

/-- The periods at which the results go out: every period, or only the first
one. -/
@[req "REQ-38331-5.7.14.3-002" "REQ-38331-5.7.14.3-005" "REQ-38331-5.7.14.3-007"]
def reportTimes (r : Reporting) (period periods : Nat) : List Nat :=
  match r with
  | .oneShot => [period]
  | .periodic => (List.range periods).map fun k => (k + 1) * period

theorem one_shot_once (p n : Nat) : (reportTimes .oneShot p n).length = 1 := rfl

theorem periodic_each_period (p n : Nat) : (reportTimes .periodic p n).length = n := by
  simp [reportTimes]

/-! ## Positioning SRS in RRC_INACTIVE (5.7.20) -/

/-- With preconfigured validity areas, the UE applies the SRS of the area of
the cell it is on and asks lower layers to transmit. -/
@[req "REQ-38331-5.7.20-001" "REQ-38331-5.7.20-002"]
def srsForCell (areas : List (List Nat × Nat)) (cell : Nat) : Option Nat :=
  (areas.find? fun a => a.1.contains cell).map (·.2)

theorem srs_from_area_of_cell (areas : List (List Nat × Nat)) (cell srs : Nat)
    (h : srsForCell areas cell = some srs) : ∃ a ∈ areas, cell ∈ a.1 ∧ a.2 = srs := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, List.mem_of_find?_eq_some ha, by simpa using List.find?_some ha, rfl⟩

end FiveGLean.TS38331.IabPos
