/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38306.AnnexTables
import FiveGLean.TS38306.Bandwidth

/-!
# Annex A: on which serving cells a supported capability applies

When a capability may be reported differently per duplex mode, frequency range or band, annex A
says for which serving cells a UE that indicates support has to support the feature. The mode
type `M` is a parameter (duplex mode, frequency range or band); `ind m` says that the UE indicates
support for the mode `m`.
-/

namespace FiveGLean.TS38306

/-- The serving cells a classification refers to, by their mode. -/
structure ServingContext (M : Type) where
  /-- Mode of the PCell. -/
  pcell : M
  /-- Mode of the PSCell, if one is configured. -/
  pscell : Option M := none
  /-- Mode of the serving cell under consideration. -/
  cell : M
  /-- Modes of the associated serving cells, including the sending and the applying cell. -/
  associated : List M := []
  /-- Mode of the scheduling, triggering or indicating cell. -/
  triggering : M
  /-- Mode of the scheduled, triggered or indicated cell. -/
  triggered : M
  deriving Repr

variable {M : Type}

/-- "PCell": supported for the PCell if indicated for the mode of the PCell. -/
@[req "REQ-38306-A-003" "REQ-38306-A-011"]
def requiredPCell (ind : M → Bool) (ctx : ServingContext M) : Bool := ind ctx.pcell

/-- "PSCell": supported for the PSCell if indicated for the mode of the PSCell. -/
@[req "REQ-38306-A-004"]
def requiredPSCell (ind : M → Bool) (ctx : ServingContext M) : Bool := ctx.pscell.any ind

/-- "Per serving cell": supported for a serving cell if indicated for its mode. -/
@[req "REQ-38306-A-005" "REQ-38306-A-016"]
def requiredPerCell (ind : M → Bool) (ctx : ServingContext M) : Bool := ind ctx.cell

/-- "All serving cells": supported for all serving cells of the cell group only if indicated for
every mode (both TDD and FDD). -/
@[req "REQ-38306-A-006"]
def requiredAllCells (modes : List M) (ind : M → Bool) : Bool := modes.all ind

/-- "Associated serving cells": supported if indicated for the modes of all associated cells. -/
@[req "REQ-38306-A-007" "REQ-38306-A-012" "REQ-38306-A-017"]
def requiredAssociated (ind : M → Bool) (ctx : ServingContext M) : Bool := ctx.associated.all ind

/-- "Triggered serving cell": supported if indicated for the band of the scheduled cell. -/
@[req "REQ-38306-A-024"]
def requiredTriggered (ind : M → Bool) (ctx : ServingContext M) : Bool := ind ctx.triggered

/-- "Triggering&Triggered serving cells": supported if indicated for the bands of both cells. -/
@[req "REQ-38306-A-025"]
def requiredBoth (ind : M → Bool) (ctx : ServingContext M) : Bool :=
  ind ctx.triggering && ind ctx.triggered

/-- A capability that is not differentiated is supported through its common capability bit. -/
@[req "REQ-38306-A-008" "REQ-38306-A-013" "REQ-38306-A-018"]
def requiredCommon (commonBit : Bool) : Bool := commonBit

/-- Whether a capability classified `k` in the tables of annex A has to be supported in the
serving cells of `ctx`; `modes` lists all the modes of the differentiation. -/
@[req "REQ-38306-A-002" "REQ-38306-A-010" "REQ-38306-A-015" "REQ-38306-A-023"]
def required (k : ServingKind) (modes : List M) (ind : M → Bool) (ctx : ServingContext M) : Bool :=
  match k with
  | .pcell => requiredPCell ind ctx
  | .pscell => requiredPSCell ind ctx
  | .perCell => requiredPerCell ind ctx
  | .allCells => requiredAllCells modes ind
  | .associated => requiredAssociated ind ctx
  | .triggered => requiredTriggered ind ctx
  | .both => requiredBoth ind ctx

/-- The classification of a capability for TDD/FDD carrier aggregation (table A.1-1). -/
@[req "REQ-38306-A-001"]
def kindDuplexCa (n : Name) : Option ServingKind := annexA1.lookup n

/-- The classification of a capability for FR1/FR2 carrier aggregation (table A.2-1). -/
@[req "REQ-38306-A-009"]
def kindFrCa (n : Name) : Option ServingKind := annexA2.lookup n

/-- The classification of a sidelink capability for TDD/FDD (table A.3-1). -/
@[req "REQ-38306-A-014"]
def kindSidelink (n : Name) : Option ServingKind := annexA3.lookup n

/-- The classification of a capability in cross-carrier operation (table A.5-1). -/
@[req "REQ-38306-A-022"]
def kindCrossCarrier (n : Name) : Option ServingKind := annexA5.lookup n

/-- The RRC message that carries a sidelink capability. -/
inductive SlContainer where
  /-- `UECapabilityInformation`, on the Uu interface. -/
  | uu
  /-- `UECapabilityInformationSidelink`, on the PC5 interface. -/
  | pc5
  deriving DecidableEq, Repr

/-- Whether table A.4-1 lets the sidelink capability `n` be reported in `c`. -/
@[req "REQ-38306-A-019" "REQ-38306-A-020" "REQ-38306-A-021"]
def reportedIn (n : Name) (c : SlContainer) : Bool :=
  annexA4.any (fun r => r.1 == n && match c with | .uu => r.2.1 | .pc5 => r.2.2)

/-! ## Properties -/

/-- Indicating support for more modes never removes an obligation. -/
theorem required_mono (k : ServingKind) (modes : List M) {ind ind' : M → Bool}
    (h : ∀ m, ind m = true → ind' m = true) (ctx : ServingContext M)
    (hr : required k modes ind ctx = true) : required k modes ind' ctx = true := by
  cases k with
  | pcell => exact h _ hr
  | pscell =>
    simp only [required, requiredPSCell] at hr ⊢
    cases hp : ctx.pscell with
    | none => simp [hp] at hr
    | some m => simp only [hp, Option.any_some] at hr ⊢; exact h _ hr
  | perCell => exact h _ hr
  | allCells =>
    simp only [required, requiredAllCells, List.all_eq_true] at hr ⊢
    exact fun m hm => h _ (hr m hm)
  | associated =>
    simp only [required, requiredAssociated, List.all_eq_true] at hr ⊢
    exact fun m hm => h _ (hr m hm)
  | triggered => exact h _ hr
  | both =>
    simp only [required, requiredBoth, Bool.and_eq_true] at hr ⊢
    exact ⟨h _ hr.1, h _ hr.2⟩

/-- A UE that indicates a capability for every mode has to support it under every
classification (given a PSCell for the PSCell one). -/
theorem required_of_all (k : ServingKind) (modes : List M) {ind : M → Bool}
    (h : ∀ m, ind m = true) (ctx : ServingContext M) (hp : ctx.pscell.isSome = true) :
    required k modes ind ctx = true := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hp
  cases k <;> simp [required, requiredPCell, requiredPSCell, requiredPerCell, requiredAllCells,
    requiredAssociated, requiredTriggered, requiredBoth, h, hm]

/-- "All serving cells" asks more of the indications than "per serving cell": once it applies,
every serving cell whose mode is listed has the feature required. -/
theorem perCell_of_allCells (modes : List M) (ind : M → Bool) (ctx : ServingContext M)
    (hm : ctx.cell ∈ modes) (h : requiredAllCells modes ind = true) :
    requiredPerCell ind ctx = true :=
  List.all_eq_true.mp h _ hm

/-- Every classification of table A.1-1 is one that annex A.1 defines a rule for. -/
theorem annexA1_kinds :
    ∀ r ∈ annexA1, r.2 = .pcell ∨ r.2 = .pscell ∨ r.2 = .perCell ∨ r.2 = .allCells ∨
      r.2 = .associated := by decide

/-- Table A.2-1 only uses the two classifications of annex A.2. -/
theorem annexA2_kinds : ∀ r ∈ annexA2, r.2 = .pcell ∨ r.2 = .associated := by decide

/-- Table A.5-1 only uses the two classifications of annex A.5. -/
theorem annexA5_kinds : ∀ r ∈ annexA5, r.2 = .triggered ∨ r.2 = .both := by decide

/-- Every sidelink capability of table A.4-1 is reported in at least one of the two messages. -/
theorem annexA4_reported : ∀ r ∈ annexA4, (r.2.1 || r.2.2) = true := by decide

#guard kindDuplexCa "longDRX-Cycle" == some .allCells
#guard kindFrCa "drx-Adaptation-r16" == some .pcell
#guard kindCrossCarrier "beamSwitchTiming-r16" == some .triggered
#guard reportedIn "sl-Reception" .uu && reportedIn "sl-Reception" .pc5
#guard !reportedIn "tx-Sidelink" .pc5
#guard required .allCells [Duplex.fdd, Duplex.tdd] (· == .fdd)
  { pcell := .fdd, cell := .fdd, triggering := .fdd, triggered := .fdd } == false

end FiveGLean.TS38306
