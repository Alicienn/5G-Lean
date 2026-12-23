/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Basic

/-!
# Paging (clause 8.5)

Which cells page a UE, and how the optional IEs of PAGING are used.
-/

namespace FiveGLean.TS36413

/-- A cell of the eNB. -/
structure PagingCell where
  id : Nat
  tai : Nat
  /-- CSG ID of a CSG cell. -/
  csg : Option Nat := none
  deriving DecidableEq, Repr

/-- The PAGING message, as far as the eNB's decision depends on it. -/
structure PagingMessage where
  tais : List Nat
  /-- The list of CSG IDs, if included. -/
  csgList : Option (List Nat) := none
  cnDomain : Nat := 0
  pagingDrx : Option Nat := none
  priority : Option Nat := none
  radioCapabilityForPaging : Option Nat := none
  enhancedCoverageRestricted : Option Nat := none
  ceModeBRestricted : Option Nat := none
  dataSize : Option Nat := none
  wusAssistance : Option Nat := none
  pagingCause : Option Nat := none
  eDrxPagingTimeWindow : Option Nat := none
  extendedUeIdentityIndex : Option Nat := none
  nbIotEDrxPagingTimeWindow : Option Nat := none
  nbIotUeIdentityIndex : Option Nat := none
  nbIotPagingDrx : Option Nat := none
  recommendedCells : Option (List Nat) := none
  pagingAttempt : Option Nat := none
  nextPagingAreaScope : Option Nat := none
  assistanceForCeCapable : Option Nat := none
  deriving Repr

/-- The cells that belong to the tracking areas of the List of TAIs. -/
@[req "REQ-36413-8.5.2-001"]
def taiCells (m : PagingMessage) (cells : List PagingCell) : List PagingCell :=
  cells.filter fun c => m.tais.contains c.tai

/-- With a list of CSG IDs the E-UTRAN may avoid paging at CSG cells outside the list. -/
@[req "REQ-36413-8.5.2-004" "REQ-36413-8.5.2-005"]
def csgAvoidable (m : PagingMessage) (c : PagingCell) : Bool :=
  match m.csgList, c.csg with
  | some l, some i => !l.contains i
  | _, _ => false

/-- The cells that page: all cells of the listed TAs; an eNB that chooses to skip CSG cells also
drops those the list does not name. -/
@[req "REQ-36413-8.5.2-006"]
def pagingCells (skipCsg : Bool) (m : PagingMessage) (cells : List PagingCell) : List PagingCell :=
  (taiCells m cells).filter fun c => !(skipCsg && csgAvoidable m c)

/-- One page is generated in every cell of the listed TAs, and only there. -/
theorem pages_each_cell (m : PagingMessage) (cells : List PagingCell) (c : PagingCell) :
    c ∈ pagingCells false m cells ↔ c ∈ cells ∧ c.tai ∈ m.tais := by
  simp [pagingCells, taiCells]

/-- One page per cell: no cell is paged twice if the cell list has no duplicates. -/
theorem one_page_per_cell (s : Bool) (m : PagingMessage) (cells : List PagingCell)
    (h : cells.Nodup) : (pagingCells s m cells).Nodup := (h.filter _).filter _

/-- Cells without a CSG ID are never skipped. -/
theorem open_cells_paged (s : Bool) (m : PagingMessage) (cells : List PagingCell)
    (c : PagingCell) (hc : c ∈ cells) (ht : c.tai ∈ m.tais) (ho : c.csg = none) :
    c ∈ pagingCells s m cells := by
  cases h : m.csgList <;> simp [pagingCells, taiCells, csgAvoidable, hc, ht, ho, h]

/-- What is put on the radio interface in the page: the CN domain transparently, and the paging
cause when supported. -/
@[req "REQ-36413-8.5.2-002" "REQ-36413-8.5.2-026"]
def pageContent (supportsCause : Bool) (m : PagingMessage) : Nat × Option Nat :=
  (m.cnDomain, if supportsCause then m.pagingCause else none)

/-- The Paging DRX (and the NB-IoT one) applies when present. -/
@[req "REQ-36413-8.5.2-003" "REQ-36413-8.5.2-025"]
def drx (default : Nat) (nbIot : Bool) (m : PagingMessage) : Nat :=
  (if nbIot then m.nbIotPagingDrx else m.pagingDrx).getD default

/-- The paging occasion uses the eDRX paging time window when included. -/
@[req "REQ-36413-8.5.2-013" "REQ-36413-8.5.2-014" "REQ-36413-8.5.2-018" "REQ-36413-8.5.2-019"]
def pagingTimeWindow (supported nbIot : Bool) (m : PagingMessage) : Option Nat :=
  if supported then (if nbIot then m.nbIotEDrxPagingTimeWindow else m.eDrxPagingTimeWindow)
  else none

/-- The paging resources are identified by the extended or NB-IoT UE identity index. -/
@[req "REQ-36413-8.5.2-016" "REQ-36413-8.5.2-021"]
def identityIndex (supported nbIot : Bool) (basic : Nat) (m : PagingMessage) : Nat :=
  if supported then
    ((if nbIot then m.nbIotUeIdentityIndex else m.extendedUeIdentityIndex)).getD basic
  else basic

/-- The MME includes the Extended UE Identity Index Value when it supports it. -/
@[req "REQ-36413-8.5.2-017"]
def mmeIdentityIndex (supported : Bool) (extended : Nat) : Option Nat :=
  if supported then some extended else none

/-- The paging priority may be used; the radio capability for paging may select a specific
paging scheme; enhanced coverage and CE-mode-B restrictions are used as TS 23.401 defines, the
latter only when enhanced coverage is not restricted. -/
@[req "REQ-36413-8.5.2-007" "REQ-36413-8.5.2-008" "REQ-36413-8.5.2-009" "REQ-36413-8.5.2-022"]
def pagingRestrictions (m : PagingMessage) : Option Nat × Option Nat :=
  (m.enhancedCoverageRestricted,
    if m.enhancedCoverageRestricted = some 1 then none else m.ceModeBRestricted)

theorem ce_mode_b_ignored_when_restricted (m : PagingMessage)
    (h : m.enhancedCoverageRestricted = some 1) : (pagingRestrictions m).2 = none := by
  simp [pagingRestrictions, h]

/-- Assistance data for recommended cells and CE capable UEs, with the paging attempt
information and the next paging area scope, order the paging attempts (TS 36.300). -/
@[req "REQ-36413-8.5.2-010" "REQ-36413-8.5.2-011" "REQ-36413-8.5.2-012"]
def pagingAssistance (m : PagingMessage) : Option (List Nat) × Option Nat × Option Nat :=
  (m.recommendedCells, m.pagingAttempt, m.nextPagingAreaScope)

/-- The reception time of PAGING on S1-MME decides when to page. -/
@[req "REQ-36413-8.5.2-015" "REQ-36413-8.5.2-020"]
def pageNoEarlierThan (received processing : Nat) : Nat := received + processing

theorem page_after_reception (r p : Nat) : r ≤ pageNoEarlierThan r p := Nat.le_add_right r p

/-- With Data Size the eNB decides whether to start a mobile terminated EDT procedure, with WUS
Assistance Information which WUS group the UE is in. -/
@[req "REQ-36413-8.5.2-023" "REQ-36413-8.5.2-024"]
def edtAndWus (supported : Bool) (edtLimit : Nat) (m : PagingMessage) : Bool × Option Nat :=
  (supported && m.dataSize.any (· ≤ edtLimit), if supported then m.wusAssistance else none)

end FiveGLean.TS36413
