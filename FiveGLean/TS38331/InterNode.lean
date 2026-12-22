/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 11 and annexes C and D: inter-node messages and early
implementation

What the nodes put in the inter-node messages, the compulsory information of
a handover preparation, and what a UE comprehends of the transfer syntax.
-/

namespace FiveGLean.TS38331.InterNode

open FiveGLean.Spec

/-! ## Fields of the inter-node messages (11.2.2) -/

/-- The source asks the target to keep the logged measurements over the
handover, and may name the cell for CGI reporting. -/
@[req "REQ-38331-11.2.2-001" "REQ-38331-11.2.2-002"]
def requestFields (retainCsiLog : Bool) (cgiCell : Option Nat) : List (String × Nat) :=
  (if retainCsiLog then [("retain logged measurements", 1)] else [])
    ++ (cgiCell.map (("cell for reportCGI", ·))).toList

/-- The SN tells the MN whenever the band combination or feature set it chose
for the SCG changes, allowed or not. -/
@[req "REQ-38331-11.2.2-003"]
def mustInform (old new : Nat × Nat) : Bool := old != new

theorem unchanged_selection_not_informed (s : Nat × Nat) : mustInform s s = false := by
  simp [mustInform]

/-- Two PHRs, one for each SRS resource set, when enabled. -/
@[req "REQ-38331-11.2.2-004" "REQ-38331-11.2.2-009"]
def powerHeadrooms (twoPhr : Bool) : Nat := if twoPhr then 2 else 1

/-- Additional information may go to the other node to set the SCG
configuration, and an empty measurement entry stands for no results. -/
@[req "REQ-38331-11.2.2-005" "REQ-38331-11.2.2-006"]
def measResultPerMo (results : List (Option Nat)) : List (Option Nat) :=
  if results.isEmpty then [none] else results

theorem never_empty_entry_list (r : List (Option Nat)) : measResultPerMo r ≠ [] := by
  cases r <;> simp [measResultPerMo]

/-- The band pairs to check for simultaneous reception and transmission. -/
@[req "REQ-38331-11.2.2-007"]
def pairsToCheck (selected : List (Nat × Nat)) : List (Nat × Nat) := selected.eraseDups

/-- The reconfiguration carried for the SCG. -/
@[req "REQ-38331-11.2.2-008"]
def scgReconfiguration (cellGroup measConfig conditional : Option Nat) : List (Option Nat) :=
  [cellGroup, measConfig, conditional]

/-- The older receive antenna number may be ignored when the newer field is
there. -/
@[req "REQ-38331-11.2.2-010" "REQ-38331-11.2.2-012" "REQ-38331-11.2.2-013"
  "REQ-38331-11.2.2-014"]
def newerWins {α : Type} (older newer : Option α) : Option α := newer.or older

@[req "REQ-38331-11.2.2-011"]
theorem newer_present_wins {α : Type} (a b : α) : newerWins (some a) (some b) = some b := rfl

/-! ## Compulsory information of a handover (11.2.3) -/

structure FieldValue where
  name : String
  value : Nat
  deriving Repr, DecidableEq

/-- Everything of the current AS configuration goes to the target, whatever
its need or condition, except the SCG and SN radio bearer containers. -/
@[req "REQ-38331-11.2.3-001" "REQ-38331-11.2.3-002" "REQ-38331-11.2.3-003"]
def handoverContent (current : List FieldValue) : List FieldValue :=
  current.filter fun f => f.name != "sourceSCG-NR-Config" && f.name != "sourceSCG-EUTRA-Config"
    && f.name != "sourceRB-SN-Config"

theorem current_configuration_carried (c : List FieldValue) (f : FieldValue) (h : f ∈ c)
    (h₁ : f.name ≠ "sourceSCG-NR-Config") (h₂ : f.name ≠ "sourceSCG-EUTRA-Config")
    (h₃ : f.name ≠ "sourceRB-SN-Config") : f ∈ handoverContent c := by
  simp [handoverContent, h, h₁, h₂, h₃]

/-- A changed listed field goes with its full configuration; other fields are
always signalled with their value, even unchanged. -/
@[req "REQ-38331-11.2.3-004" "REQ-38331-11.2.3-005"]
def interNodeContent (listed changed all : List FieldValue) : List FieldValue :=
  listed.filter changed.contains ++ all.filter fun f => !listed.contains f

/-- Inter-node messages may also travel via another radio access
technology. -/
@[req "REQ-38331-11.1-001"]
def mayTransferViaOtherRat (_rrcMessage : List Nat) : Bool := true

/-! ## Change requests and early implementation (annexes C, D) -/

/-- The changes an earlier release UE may implement. -/
@[req "REQ-38331-C-001"]
def mayImplementEarly (crReleaseNote : Bool) : Bool := crReleaseNote

structure Early where
  /-- The release the UE indicates in `accessStratumRelease`. -/
  release : Nat
  /-- Releases of the features implemented early. -/
  early : List Nat := []
  deriving Repr, DecidableEq

/-- The parts of the transfer syntax comprehended: all of the indicated
release, and of later releases what an early feature needs, including the
parts saying that it is absent. -/
@[req "REQ-38331-D-001" "REQ-38331-D-002" "REQ-38331-D-006" "REQ-38331-D-007"]
def comprehends (u : Early) (partRelease : Nat) : Bool :=
  partRelease ≤ u.release || u.early.contains partRelease

theorem indicated_release_comprehended (u : Early) (r : Nat) (h : r ≤ u.release) :
    comprehends u r = true := by
  simp [comprehends, h]

/-- Under a critically extended field or message, the UE supports the features
of the older version too, up to what each modified feature allows. -/
@[req "REQ-38331-D-003" "REQ-38331-D-004" "REQ-38331-D-005"]
def supportedUnderExtension (old extended modified : List Nat) : List Nat :=
  extended ++ old.filter fun f => !extended.contains f && !modified.contains f

/-- Intermediate fields of a system information block are comprehended without
their functionality being needed. -/
@[req "REQ-38331-D-008" "REQ-38331-D-009"]
def intermediateFields (from_ upTo : Nat) : List Nat :=
  (List.range (upTo - from_)).map (· + from_ + 1)

end FiveGLean.TS38331.InterNode
