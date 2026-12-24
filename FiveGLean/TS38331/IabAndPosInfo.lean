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

/-- What an IAB-MT asks for, per usage. IPv6 prefixes are asked for only when
no IPv6 address is. -/
structure IpRequest where
  ipv4Counts : List (Usage × Nat) := []
  ipv6Counts : List (Usage × Nat) := []
  prefixUsages : List Usage := []
  deriving Repr, DecidableEq

structure RequestFields where
  ipv4AddressNumReq : List (Usage × Nat)
  ipv6AddressNumReq : List (Usage × Nat)
  ipv6AddressPrefixReq : List Usage
  deriving Repr, DecidableEq

@[req "REQ-38331-5.7.12.3-002" "REQ-38331-5.7.12.3-003" "REQ-38331-5.7.12.3-004"]
def requestFields (r : IpRequest) : RequestFields :=
  ⟨r.ipv4Counts, r.ipv6Counts, if r.ipv6Counts.isEmpty then r.prefixUsages else []⟩

/-- The addresses of a report, in the field of their usage. -/
structure IpFields where
  f1cTraffic : List Nat := []
  f1uTraffic : List Nat := []
  nonF1Traffic : List Nat := []
  allTraffic : List Nat := []
  deriving Repr, DecidableEq

def of (u : Usage) (items : List (Usage × Nat)) : List Nat :=
  (items.filter (·.1 == u)).map (·.2)

@[req "REQ-38331-5.7.12.3-005" "REQ-38331-5.7.12.3-006" "REQ-38331-5.7.12.3-007"
  "REQ-38331-5.7.12.3-008"]
def ipFields (items : List (Usage × Nat)) : IpFields :=
  ⟨of .f1c items, of .f1u items, of .nonF1 items, of .all items⟩

/-- `iab-IPv6-AddressReport`. -/
@[req "REQ-38331-5.7.12.3-009" "REQ-38331-5.7.12.3-010" "REQ-38331-5.7.12.3-011"
  "REQ-38331-5.7.12.3-012"]
def addressReport (addresses : List (Usage × Nat)) : Option IpFields :=
  if addresses.isEmpty then none else some (ipFields addresses)

/-- `iab-IPv6-PrefixReport`, reported when no IPv6 address is. -/
@[req "REQ-38331-5.7.12.3-014" "REQ-38331-5.7.12.3-015" "REQ-38331-5.7.12.3-016"
  "REQ-38331-5.7.12.3-017"]
def prefixReport (addresses prefixes : List (Usage × Nat)) : Option IpFields :=
  if addresses.isEmpty && !prefixes.isEmpty then some (ipFields prefixes) else none

/-- An address for all traffic goes in the field for all traffic. -/
@[req "REQ-38331-5.7.12.3-013"]
theorem address_all_traffic (addresses : List (Usage × Nat)) (v : Nat)
    (h : (.all, v) ∈ addresses) : ∃ f, addressReport addresses = some f ∧ v ∈ f.allTraffic := by
  refine ⟨ipFields addresses, ?_, ?_⟩
  · cases addresses <;> simp_all [addressReport]
  · exact List.mem_map.2 ⟨(.all, v), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩

@[req "REQ-38331-5.7.12.3-018"]
theorem prefix_all_traffic (prefixes : List (Usage × Nat)) (v : Nat) (h : (.all, v) ∈ prefixes) :
    ∃ f, prefixReport [] prefixes = some f ∧ v ∈ f.allTraffic := by
  refine ⟨ipFields prefixes, ?_, ?_⟩
  · cases prefixes <;> simp_all [prefixReport]
  · exact List.mem_map.2 ⟨(.all, v), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩

structure OtherInfo where
  request : Option RequestFields
  ipv4Report : Option IpFields
  ipv6AddressReport : Option IpFields
  ipv6PrefixReport : Option IpFields
  deriving Repr, DecidableEq

def message (request : Option IpRequest) (ipv4 ipv6 prefixes : List (Usage × Nat)) : OtherInfo :=
  ⟨request.map requestFields, if ipv4.isEmpty then none else some (ipFields ipv4),
    addressReport ipv6, prefixReport ipv6 prefixes⟩

inductive Path where
  | srb3
  | embeddedEutra
  | embeddedNr
  | direct
  deriving Repr, DecidableEq

/-- In (NG)EN-DC, or in NR-DC towards the CU of the SN, over SRB3 if
configured, else embedded in the MCG's transfer; else directly. -/
@[req "REQ-38331-5.7.12.3-019" "REQ-38331-5.7.12.3-020" "REQ-38331-5.7.12.3-021"
  "REQ-38331-5.7.12.3-022"]
def path (enDc nrDcTowardsSn srb3 : Bool) : Path :=
  if enDc || nrDcTowardsSn then
    if srb3 then .srb3 else if enDc then .embeddedEutra else .embeddedNr
  else .direct

@[req "REQ-38331-5.7.12.2-002"]
def onInitiation (request : Option IpRequest) (ipv4 ipv6 prefixes : List (Usage × Nat))
    (enDc nrDcTowardsSn srb3 : Bool) : OtherInfo × Path :=
  (message request ipv4 ipv6 prefixes, path enDc nrDcTowardsSn srb3)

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

/-- A capable UE in RRC_CONNECTED may report once configured to. -/
@[req "REQ-38331-5.7.14.2-001"]
def mayReport (capable connected configured : Bool) : Bool := capable && connected && configured

/-- Each TEG ID with its SRS resources and the time they were associated. -/
@[req "REQ-38331-5.7.14.3-004"]
def associations (tegs : List (Nat × List Nat)) (now : Nat) : List Association :=
  tegs.map fun t => ⟨t.1, t.2, now⟩

structure Assistance where
  associations : List Association
  errorMargin : Option Nat
  deriving Repr, DecidableEq

/-- Initiating the procedure sends the association. -/
@[req "REQ-38331-5.7.14.2-003"]
def assistanceMessage (tegs : List (Nat × List Nat)) (now : Nat) (margin : Option Nat) :
    Assistance :=
  ⟨associations tegs now, margin⟩

/-- The periods at which the results go out: every period, or only the first
one. -/
@[req "REQ-38331-5.7.14.3-002" "REQ-38331-5.7.14.3-005"]
def reportTimes (r : Reporting) (period periods : Nat) : List Nat :=
  match r with
  | .oneShot => [period]
  | .periodic => (List.range periods).map fun k => (k + 1) * period

theorem one_shot_once (p n : Nat) : (reportTimes .oneShot p n).length = 1 := rfl

theorem periodic_each_period (p n : Nat) : (reportTimes .periodic p n).length = n := by
  simp [reportTimes]

/-! ## Positioning SRS in RRC_INACTIVE (5.7.20) -/

inductive SrsAction where
  /-- The preconfigured SRS for positioning of the validity area. -/
  | apply (srs : Nat)
  /-- Lower layers are told to start the SRS for positioning transmission. -/
  | startTransmission
  deriving Repr, DecidableEq

/-- After a release answering a resume for SRS positioning, the preconfigured
SRS of the validity area of the camped cell is applied and lower layers start
its transmission. -/
@[req "REQ-38331-5.7.20-002"]
def srsForCell (releaseAfterPosResume : Bool) (areas : List (List Nat × Nat)) (cell : Nat) :
    List SrsAction :=
  if releaseAfterPosResume then
    match areas.find? fun a => a.1.contains cell with
    | some a => [.apply a.2, .startTransmission]
    | none => []
  else []

theorem srs_from_area_of_cell (areas : List (List Nat × Nat)) (b : Bool) (cell srs : Nat)
    (h : .apply srs ∈ srsForCell b areas cell) : ∃ a ∈ areas, cell ∈ a.1 ∧ a.2 = srs := by
  unfold srsForCell at h
  split at h
  · split at h
    · rename_i a heq
      simp at h
      exact ⟨a, List.mem_of_find?_eq_some heq, by simpa using List.find?_some heq, h.symm⟩
    · simp at h
  · simp at h

end FiveGLean.TS38331.IabPos
