/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.Selection

/-!
# TS 23.122 clauses 3.1B, 3.1C, 3.1D and 3.9A: selection triggered by PC5 services

ProSe, V2X and A2X communication over PC5 may make the MS select another PLMN
(or, for ProSe, another SNPN): the one whose cell provides the radio resources
it is provisioned with. The four procedures have the same shape, so they are
modelled once, over the identity `α` of the network (PLMN or SNPN) and the
service `Trigger`:

* what the MS remembers before it leaves (`Stored`);
* which networks qualify (`Candidate`, `eutraCondition`, `nrCondition`);
* what it may do when registration fails, coverage is lost or no suitable cell
  is found (`Fallback`);
* how it returns (`switchOffRplmn`, `userSelects`, `registered`, `endOfNeed`).

The V2X and A2X conditions do not say on which radio access technology each of
their two alternatives applies (finding F23122-05).
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec FiveGLean.TS23003

/-- The service that triggers the selection. -/
inductive Trigger where
  | prose
  | v2x
  | a2x
  | proseSnpn
  deriving DecidableEq, Repr

/-- The duplicate of the registered network and of the selection mode. -/
structure Stored (α : Type) where
  rplmn : Option α := none
  mode : Option SelMode := none
  deriving Repr

/-- A trigger applies only when the service needs a selection. -/
@[req "REQ-23122-3.1B-001" "REQ-23122-3.1C-001" "REQ-23122-3.1D-001" "REQ-23122-3.9A-001"]
def Trigger.applies (_t : Trigger) (supports needsSelection : Bool) : Bool :=
  supports && needsSelection

/-- The duplicate is stored, unless the selection follows another selection for
the same service (or, for PLMNs, a manual CSG selection). -/
@[req "REQ-23122-3.1B-002" "REQ-23122-3.1C-002" "REQ-23122-3.1D-002" "REQ-23122-3.9A-002"]
def Stored.store {α : Type} (chained : Bool) (old : Stored α) (rplmn : α) (mode : SelMode) :
    Stored α :=
  if chained then old else { rplmn := some rplmn, mode := some mode }

/-- The mode entered for the selection. -/
@[req "REQ-23122-3.1B-003" "REQ-23122-3.1C-003" "REQ-23122-3.1D-003" "REQ-23122-3.9A-003"]
def Trigger.mode (_t : Trigger) : SelMode := .automatic

/-- What the MS knows about a network advertised by a cell in the provisioned
radio resources. -/
structure Candidate (α : Type) where
  net : α
  /-- Allowable (not forbidden). -/
  allowable : Bool := true
  eutraCell : Bool := false
  nrCell : Bool := false
  eutraResources : Bool := false
  nrResources : Bool := false
  eutraAuthorized : Bool := false
  nrAuthorized : Bool := false
  /-- The network advertised by the layer-2 relay UE, when the MS is a remote
  UE: `false` if this is another one. -/
  relayNetwork : Bool := true
  eutranNotAllowed : Bool := false
  satEutranNotAllowed : Bool := false
  voiceNotPossible : Bool := false
  n1NotAllowed : Bool := false
  satNgNotAllowed : Bool := false
  deriving Repr

variable {α : Type}

/-- The first alternative: E-UTRA PC5. Only the ProSe text asks for an E-UTRA
cell. -/
@[req "REQ-23122-3.1B-005" "REQ-23122-3.1B-006" "REQ-23122-3.1B-007" "REQ-23122-3.1C-005"]
def eutraCondition (t : Trigger) (c : Candidate α) : Bool :=
  (t != .proseSnpn) && (t != .prose || c.eutraCell) && c.eutraResources && c.eutraAuthorized &&
  !c.eutranNotAllowed && !c.satEutranNotAllowed

/-- The second alternative: NR PC5. -/
@[req "REQ-23122-3.1B-010" "REQ-23122-3.1B-011" "REQ-23122-3.1B-012" "REQ-23122-3.1B-013"]
def nrCondition (t : Trigger) (c : Candidate α) : Bool :=
  (t != .prose && t != .proseSnpn || c.nrCell) && c.nrResources && c.nrAuthorized &&
  (t != .prose && t != .proseSnpn || c.relayNetwork) && !c.voiceNotPossible && !c.n1NotAllowed &&
  (t == .proseSnpn || !c.satNgNotAllowed)

/-- Lists that exclude the E-UTRA alternative. -/
@[req "REQ-23122-3.1B-008" "REQ-23122-3.1B-009" "REQ-23122-3.1C-007" "REQ-23122-3.1C-008"]
theorem eutraCondition_lists (t : Trigger) (c : Candidate α) (h : eutraCondition t c = true) :
    c.eutranNotAllowed = false ∧ c.satEutranNotAllowed = false := by
  simp only [eutraCondition, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.2, h.2⟩

@[req "REQ-23122-3.1D-005" "REQ-23122-3.1D-006" "REQ-23122-3.1D-007" "REQ-23122-3.1D-008"]
theorem eutraCondition_needs (t : Trigger) (c : Candidate α) (h : eutraCondition t c = true) :
    c.eutraResources = true ∧ c.eutraAuthorized = true := by
  simp only [eutraCondition, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

@[req "REQ-23122-3.1C-006" "REQ-23122-3.1C-009" "REQ-23122-3.1C-010" "REQ-23122-3.1D-009"]
theorem nrCondition_needs (t : Trigger) (c : Candidate α) (h : nrCondition t c = true) :
    c.nrResources = true ∧ c.nrAuthorized = true := by
  simp only [nrCondition, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩

@[req "REQ-23122-3.1B-014" "REQ-23122-3.1B-015" "REQ-23122-3.1B-016" "REQ-23122-3.1D-010"]
theorem nrCondition_lists (t : Trigger) (c : Candidate α) (h : nrCondition t c = true) :
    c.voiceNotPossible = false ∧ c.n1NotAllowed = false ∧
      (t = .proseSnpn ∨ c.satNgNotAllowed = false) := by
  simp only [nrCondition, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    beq_iff_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-- The network may be chosen: allowable and meeting one of the alternatives. -/
@[req "REQ-23122-3.1B-004" "REQ-23122-3.1C-004" "REQ-23122-3.1D-004" "REQ-23122-3.9A-004"]
def qualifies (t : Trigger) (c : Candidate α) : Bool :=
  c.allowable && (eutraCondition t c || nrCondition t c)

/-- The MS takes one qualifying network, here the first in the order given. -/
@[req "REQ-23122-3.1B-017" "REQ-23122-3.1C-014" "REQ-23122-3.1D-014" "REQ-23122-3.9A-011"]
def chooseCandidate (t : Trigger) (cs : List (Candidate α)) : Option (Candidate α) :=
  cs.find? (qualifies t)

@[req "REQ-23122-3.1C-011" "REQ-23122-3.1C-012" "REQ-23122-3.1C-013" "REQ-23122-3.1D-011"]
theorem chooseCandidate_qualifies {t : Trigger} {cs : List (Candidate α)} {c : Candidate α}
    (h : chooseCandidate t cs = some c) : c.allowable = true ∧ qualifies t c = true := by
  have hq : qualifies t c = true := List.find?_some h
  refine ⟨?_, hq⟩
  simp only [qualifies, Bool.and_eq_true] at hq
  exact hq.1

@[req "REQ-23122-3.1D-012" "REQ-23122-3.1D-013" "REQ-23122-3.9A-005" "REQ-23122-3.9A-006"]
theorem chooseCandidate_mem {t : Trigger} {cs : List (Candidate α)} {c : Candidate α}
    (h : chooseCandidate t cs = some c) : c ∈ cs :=
  List.mem_of_find?_eq_some h

/-- Without a qualifying network the MS goes back to the stored mode and RPLMN. -/
@[req "REQ-23122-3.1B-018" "REQ-23122-3.1C-015" "REQ-23122-3.1D-015" "REQ-23122-3.9A-012"]
theorem chooseCandidate_none (t : Trigger) (cs : List (Candidate α))
    (h : ∀ c ∈ cs, qualifies t c = false) : chooseCandidate t cs = none := by
  unfold chooseCandidate
  rw [List.find?_eq_none]
  intro c hc
  simp [h c hc]

@[req "REQ-23122-3.9A-007" "REQ-23122-3.9A-008" "REQ-23122-3.9A-009" "REQ-23122-3.9A-010"]
theorem proseSnpn_needs_nr (c : Candidate α) (h : qualifies .proseSnpn c = true) :
    c.nrCell = true ∧ c.nrAuthorized = true := by
  have hne : eutraCondition .proseSnpn c = false := rfl
  simp only [qualifies, hne, Bool.false_or, Bool.and_eq_true] at h
  have hnr := h.2
  simp only [nrCondition, Bool.and_eq_true] at hnr
  refine ⟨?_, hnr.1.1.1.1.2⟩
  simpa using hnr.1.1.1.1.1.1

/-- For ProSe, an E-UTRA-only network where E-UTRAN is not allowed is refused. -/
theorem prose_respects_eutran (c : Candidate α) (h : c.nrCell = false)
    (hl : c.eutranNotAllowed = true) : qualifies .prose c = false := by
  simp [qualifies, eutraCondition, nrCondition, h, hl]

/-- Finding F23122-05: for V2X, a network heard on E-UTRA only qualifies although
E-UTRAN is not allowed there, through the NR alternative. -/
theorem v2x_bypasses_eutran (p : α) :
    qualifies .v2x
      { net := p, eutraCell := true, eutraResources := true, nrResources := true,
        eutraAuthorized := true, nrAuthorized := true, eutranNotAllowed := true } = true := rfl

/-! ## Registration on the selected network -/

/-- The outcome of registration on the selected network. -/
inductive RegOutcome where
  | success
  /-- "PLMN not allowed", "EPS services not allowed" or "5GS services not
  allowed" (for an SNPN, the "not authorized for this SNPN" causes). -/
  | notAllowed
  /-- Another cause; `updatesList` when the failure handling updates a list. -/
  | otherFailure (updatesList : Bool)
  deriving DecidableEq, Repr

/-- What the MS does after a failure; the choice among the permitted ones is left
to the implementation. -/
inductive Fallback where
  /-- Use PC5 on the selected network in limited service state. -/
  | limitedOnSelected
  | returnToStored
  /-- Select again, excluding the networks on which registration failed. -/
  | reselectExcluding
  /-- Use PC5 in limited service state on a network where an earlier "not
  allowed" failure happened. -/
  | limitedOnRefused
  deriving DecidableEq, Repr

/-- The fallbacks permitted after a failed registration. -/
@[req "REQ-23122-3.1B-022" "REQ-23122-3.1C-019" "REQ-23122-3.1D-019" "REQ-23122-3.9A-016"]
def fallbacks (o : RegOutcome) (commonResources refusedBefore : Bool) : List Fallback :=
  match o with
  | .success => []
  | .notAllowed =>
    (if commonResources then [.limitedOnSelected] else []) ++
      [.returnToStored, .reselectExcluding]
  | .otherFailure _ =>
    [.returnToStored, .reselectExcluding] ++
      (if commonResources && refusedBefore then [.limitedOnRefused] else [])

/-- A "not allowed" failure puts the PLMN in the forbidden list (never a home
PLMN). -/
@[req "REQ-23122-3.1B-019" "REQ-23122-3.1C-016" "REQ-23122-3.1D-016" "REQ-23122-3.9A-013"]
def afterNotAllowed (sim : Sim) (p : PlmnId) (s : Lists) : Lists := Lists.addForbidden sim p s

/-- For other causes, the MS remembers the network when no list is updated. -/
@[req "REQ-23122-3.1B-021" "REQ-23122-3.1C-018" "REQ-23122-3.1D-018" "REQ-23122-3.9A-015"]
def remember [BEq α] (o : RegOutcome) (p : α) (failed : List α) : List α :=
  match o with
  | .otherFailure false => p :: failed
  | _ => failed

/-- The networks excluded when selecting again: those of the lists and those
remembered. -/
def reselect [BEq α] (t : Trigger) (failed : List α) (cs : List (Candidate α)) :
    Option (Candidate α) :=
  chooseCandidate t (cs.filter fun c => !failed.contains c.net)

theorem reselect_not_failed [BEq α] [LawfulBEq α] {t : Trigger} {failed : List α}
    {cs : List (Candidate α)} {c : Candidate α} (h : reselect t failed cs = some c) :
    c.net ∉ failed := by
  have := (List.mem_filter.mp (chooseCandidate_mem h)).2
  simpa using this

/-- In limited service state for PC5, the MS does not search for available and
allowable networks. -/
@[req "REQ-23122-3.1B-020" "REQ-23122-3.1C-017" "REQ-23122-3.1D-017" "REQ-23122-3.9A-014"]
def searches : Fallback → Bool
  | .limitedOnSelected | .limitedOnRefused => false
  | .returnToStored | .reselectExcluding => true

@[req "REQ-23122-3.1B-023" "REQ-23122-3.1C-020" "REQ-23122-3.1D-020" "REQ-23122-3.9A-017"]
theorem limited_after_refusal_does_not_search : searches .limitedOnRefused = false := rfl

/-! ## Coverage and return -/

/-- What the MS may do when it leaves the coverage of the selected network. -/
inductive Lost where
  | usePreconfiguredResources
  | returnToStored
  deriving DecidableEq, Repr

@[req "REQ-23122-3.1B-024" "REQ-23122-3.1C-021" "REQ-23122-3.1D-021" "REQ-23122-3.9A-018"]
def onCoverageLost : List Lost := [.usePreconfiguredResources, .returnToStored]

/-- When no suitable cell is found on the selected network. -/
@[req "REQ-23122-3.1B-025" "REQ-23122-3.1C-022" "REQ-23122-3.1D-022" "REQ-23122-3.9A-019"]
def noSuitableCell (commonResources : Bool) : List Fallback :=
  (if commonResources then [.limitedOnSelected] else []) ++ [.returnToStored]

@[req "REQ-23122-3.1B-026" "REQ-23122-3.1C-023" "REQ-23122-3.1D-023" "REQ-23122-3.9A-020"]
theorem noSuitableCell_without_resources : noSuitableCell false = [.returnToStored] := rfl

/-- Switched off on the selected network and on again, the stored RPLMN is the
RPLMN. -/
@[req "REQ-23122-3.1B-027" "REQ-23122-3.1C-024" "REQ-23122-3.1D-024" "REQ-23122-3.9A-021"]
def switchOffRplmn (s : Stored α) (current : Option α) : Option α := s.rplmn.or current

/-- The user starts a selection: the stored mode is deleted, the stored RPLMN
becomes the RPLMN. -/
@[req "REQ-23122-3.1B-028" "REQ-23122-3.1C-025" "REQ-23122-3.1D-025" "REQ-23122-3.9A-022"]
def userSelects (s : Stored α) : Stored α × Option α := ({ s with mode := none }, s.rplmn)

/-- After a successful registration the duplicate of the RPLMN is deleted. -/
@[req "REQ-23122-3.1B-029" "REQ-23122-3.1C-026" "REQ-23122-3.1D-026" "REQ-23122-3.9A-023"]
def registered (s : Stored α) : Stored α := { s with rplmn := none }

/-- When the service no longer needs the selection, the MS returns to the stored
mode and RPLMN. -/
@[req "REQ-23122-3.1B-030" "REQ-23122-3.1C-027" "REQ-23122-3.1D-027" "REQ-23122-3.9A-024"]
def endOfNeed (s : Stored α) : Option α × Option SelMode := (s.rplmn, s.mode)

/-- No periodic scan for higher priority PLMNs while on a VPLMN for PC5. -/
@[req "REQ-23122-3.1B-031" "REQ-23122-3.1C-028" "REQ-23122-3.1D-028"]
def periodicScanAllowed (onVplmn forPc5 : Bool) : Bool := onVplmn && !forPc5

theorem no_scan_on_pc5 (v : Bool) : periodicScanAllowed v true = false := by
  cases v <;> rfl

theorem endOfNeed_after_store (old : Stored α) (p : α) (m : SelMode) :
    endOfNeed (old.store false p m) = (some p, some m) := rfl

end FiveGLean.TS23122
