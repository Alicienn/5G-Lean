/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PucchUci

/-!
# TS 36.213 clause 10.1.2: FDD PUCCH resources and formats

The PUCCH resource of a downlink assignment for formats 1a/1b, the channel selection tables of
two cells (Tables 10.1.2.2.1-3 to -5), and the format 3, 4 and 5 procedures.

The channel selection results: the eNB recovers exactly which blocks were acknowledged from the
resource and the two bits, and the resource used always belongs to a cell whose assignment the
UE detected.
-/

namespace FiveGLean.TS36213.Pucch

/-! ### Formats 1a/1b of one cell (clause 10.1.2.1) -/

/-- With PDCCH, the resource of antenna port `p` (0 or 1) is `n_CCE + p + N1`. -/
@[req "REQ-36213-10.1.2.1-001" "REQ-36213-10.1.2.1-002"]
def resourcePdcch (nCce n1 p : Nat) : Nat := nCce + p + n1

/-- Assignments on different CCEs use different resources of a port. -/
theorem resourcePdcch_injective (n1 p a b : Nat) (h : resourcePdcch a n1 p = resourcePdcch b n1 p) :
    a = b := by
  simp only [resourcePdcch] at h
  omega

/-- The resource of port 1 for an assignment is that of port 0 for the assignment on the next
CCE: with two ports, two assignments on adjacent CCEs collide. -/
theorem resourcePdcch_port1 (nCce n1 : Nat) :
    resourcePdcch nCce n1 1 = resourcePdcch (nCce + 1) n1 0 := by
  unfold resourcePdcch
  omega

/-- Table 10.1.2.1-1: `Δ_ARO` of the HARQ-ACK resource offset field. -/
def deltaAro (v : Fin 4) : Int :=
  match v with
  | 0 => 0
  | 1 => -1
  | 2 => -2
  | 3 => 2

/-- The four offsets are different. -/
theorem deltaAro_injective : Function.Injective deltaAro := by
  intro a b
  revert a b
  decide

/-- The resource of an EPDCCH (or MPDCCH) assignment: from its first ECCE, rounded down to the
ECCEs of a PRB and offset by the antenna port `n'` when localized, plus `p` for port 1, `Δ_ARO`
and the configured start. -/
@[req "REQ-36213-10.1.2.1-003" "REQ-36213-10.1.2.1-004"]
def resourceEpdcch (localized : Bool) (nEcce nRbEcce nPrime p : Nat) (aro : Int) (start : Nat) :
    Int :=
  if localized then ((nEcce / nRbEcce * nRbEcce + p + nPrime + start : Nat) : Int) + aro
  else ((nEcce + p + start : Nat) : Int) + aro

/-- Localized assignments of the same PRB pair and antenna port share their resource whatever
their first ECCE. -/
theorem resourceEpdcch_localized (a b r n p s : Nat) (aro : Int) (h : a / r = b / r) :
    resourceEpdcch true a r n p aro s = resourceEpdcch true b r n p aro s := by
  simp [resourceEpdcch, h]

/-- Table 10.1.2.1-2: the slot-PUCCH resource (pair for two ports) of the SPUCCH indication. -/
@[req "REQ-36213-10.1.2.1-005"]
def slotResource {α : Type} (configured : Fin 4 → α) (field : Fin 4) : α := configured field

/-- Tables 10.1.2.1-3 to -5: the subslot-PUCCH resource: a group from the indication, the member
from the HARQ-ACK bits. -/
@[req "REQ-36213-10.1.2.1-006"]
def subslotResource {α : Type} (groups : Fin 4 → Fin 4 → α) (field : Fin 4) (bits : List Bool) :
    α :=
  groups field (match bits with
    | [a] => if a then 1 else 0
    | [a, b] => if a then (if b then 3 else 1) else (if b then 2 else 0)
    | _ => 0)

/-- Each combination of two bits has its own member of the group. -/
theorem subslotResource_two (groups : Fin 4 → Fin 4 → Nat)
    (hg : ∀ f, Function.Injective (groups f)) (f : Fin 4) (a b c d : Bool)
    (h : subslotResource groups f [a, b] = subslotResource groups f [c, d]) : a = c ∧ b = d := by
  have := hg f h
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-! ### Number of HARQ-ACK bits (clause 10.1.2) -/

/-- Two bits for a cell in a mode with two transport blocks, one otherwise. -/
@[req "REQ-36213-10.1.2-001" "REQ-36213-10.1.2-002"]
def harqBits (twoBlock : List Bool) : Nat := (twoBlock.map fun t => if t then 2 else 1).sum

/-- Between one and two bits per cell. -/
theorem harqBits_bounds (l : List Bool) : l.length ≤ harqBits l ∧ harqBits l ≤ 2 * l.length := by
  induction l with
  | nil => simp [harqBits]
  | cons a l ih =>
    simp only [harqBits, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    split <;> omega

/-- With the counting codebook for both durations, the subframe and the slot or subslot cells
are both counted. -/
@[req "REQ-36213-10.1.2-003"]
def harqBitsShortTti (subframeCells shortCells : List Bool) : Nat :=
  harqBits subframeCells + harqBits shortCells

/-- A UE aggregating at most two FDD cells uses channel selection with more than one cell. -/
@[req "REQ-36213-10.1.2-004"]
def usesChannelSelection (maxCells configured : Nat) : Bool :=
  decide (maxCells ≤ 2) && decide (1 < configured)

/-! ### Channel selection (clause 10.1.2.2.1) -/

/-- A HARQ-ACK response: `dtx` when no assignment was detected. -/
inductive Resp where
  | ack
  | nack
  | dtx
deriving DecidableEq, Repr

/-- A table entry: a response, or "NACK/DTX". -/
inductive Want where
  | ack
  | nack
  | dtx
  | nd
deriving DecidableEq, Repr

/-- Whether a response matches an entry. -/
def Want.matches : Want → Resp → Bool
  | .ack, r => r == .ack
  | .nack, r => r == .nack
  | .dtx, r => r == .dtx
  | .nd, r => r != .ack

/-- A row: the responses, the resource index `j` and the bits `b(0) b(1)`. -/
abbrev Row := List Want × Nat × Bool × Bool

/-- Table 10.1.2.2.1-3, `A = 2`. -/
def table2 : List Row :=
  [([.ack, .ack], 1, true, true), ([.ack, .nd], 0, true, true),
    ([.nd, .ack], 1, false, false), ([.nack, .nd], 0, false, false)]

/-- Table 10.1.2.2.1-4, `A = 3`. -/
def table3 : List Row :=
  [([.ack, .ack, .ack], 1, true, true), ([.ack, .nd, .ack], 1, true, false),
    ([.nd, .ack, .ack], 1, false, true), ([.nd, .nd, .ack], 2, true, true),
    ([.ack, .ack, .nd], 0, true, true), ([.ack, .nd, .nd], 0, true, false),
    ([.nd, .ack, .nd], 0, false, true), ([.nd, .nd, .nack], 2, false, false),
    ([.nack, .nd, .dtx], 0, false, false), ([.nd, .nack, .dtx], 0, false, false)]

/-- Table 10.1.2.2.1-5, `A = 4`. -/
def table4 : List Row :=
  [([.ack, .ack, .ack, .ack], 1, true, true), ([.ack, .nd, .ack, .ack], 2, false, true),
    ([.nd, .ack, .ack, .ack], 1, false, true), ([.nd, .nd, .ack, .ack], 3, true, true),
    ([.ack, .ack, .ack, .nd], 1, true, false), ([.ack, .nd, .ack, .nd], 2, false, false),
    ([.nd, .ack, .ack, .nd], 1, false, false), ([.nd, .nd, .ack, .nd], 3, true, false),
    ([.ack, .ack, .nd, .ack], 2, true, true), ([.ack, .nd, .nd, .ack], 2, true, false),
    ([.nd, .ack, .nd, .ack], 3, false, true), ([.nd, .nd, .nd, .ack], 3, false, false),
    ([.ack, .ack, .nd, .nd], 0, true, true), ([.ack, .nd, .nd, .nd], 0, true, false),
    ([.nd, .ack, .nd, .nd], 0, false, true), ([.nd, .nack, .nd, .nd], 0, false, false),
    ([.nack, .nd, .nd, .nd], 0, false, false)]

/-- The transmission of the responses: the first matching row, `none` for no transmission. -/
@[req "REQ-36213-10.1.2.2.1-001"]
def select (table : List Row) (r : List Resp) : Option (Nat × Bool × Bool) :=
  (table.find? fun row => (List.zipWith Want.matches row.1 r).all id).map (·.2)

/-- Every response vector of length `n`. -/
def vectors : Nat → List (List Resp)
  | 0 => [[]]
  | n + 1 => (vectors n).flatMap fun v => [.ack :: v, .nack :: v, .dtx :: v]

/-- Which positions were acknowledged. -/
def acked (r : List Resp) : List Bool := r.map (· == .ack)

/-- The eNB learns exactly the acknowledged blocks from the resource and bits. -/
theorem select_decodes :
    ∀ t ∈ [(2, table2), (3, table3), (4, table4)], ∀ v ∈ vectors t.1, ∀ w ∈ vectors t.1,
      select t.2 v = select t.2 w → (select t.2 v).isSome = true → acked v = acked w := by
  decide +kernel

/-- Nothing is transmitted only when the primary cell assignment was missed and no block is
acknowledged. -/
theorem select_silent :
    ∀ t ∈ [(2, table2), (3, table3), (4, table4)], ∀ v ∈ vectors t.1,
      select t.2 v = none → (∀ x ∈ v, x ≠ .ack) ∧ v.head? = some .dtx := by
  decide +kernel

/-- The serving cell of each response position (Table 10.1.2.2.1-1): the primary cell is 0. -/
def cellOf : Nat → List Nat
  | 2 => [0, 1]
  | 3 => [0, 0, 1]
  | _ => [0, 0, 1, 1]

/-- The UE only ever transmits on a resource of a cell whose assignment it detected. -/
theorem select_resource_detected :
    ∀ t ∈ [(2, table2), (3, table3), (4, table4)], ∀ v ∈ vectors t.1, ∀ s ∈ select t.2 v,
      (List.zipWith (fun c x => c == (cellOf t.1).getD s.1 0 && x != .dtx) (cellOf t.1) v).any id
        = true := by
  decide +kernel

/-- A single transport block of a two-block mode gives both positions the same response. -/
@[req "REQ-36213-10.1.2.2.1-002"]
def spreadSingle (r : Resp) : List Resp := [r, r]

/-- The resources of a primary cell assignment: `n_CCE + N1` and, with two blocks, the next. -/
@[req "REQ-36213-10.1.2.2.1-003"]
def primaryResources (nCce n1 : Nat) (twoBlock : Bool) : List Nat :=
  if twoBlock then [nCce + n1, nCce + 1 + n1] else [nCce + n1]

/-- The resources of a secondary cell assignment from the TPC field (Table 10.1.2.2.1-2). -/
@[req "REQ-36213-10.1.2.2.1-004"]
def secondaryResources {α : Type} (configured : Fin 4 → List α) (tpc : Fin 4) : List α :=
  configured tpc

/-! ### Formats 3, 4 and 5 (clauses 10.1.2.2.2 to 10.1.2.2.4) -/

/-- What the UE received in a subframe that needs HARQ-ACK. -/
structure Received where
  /-- A PDSCH or SPS release with a PDCCH/EPDCCH on the primary cell only. -/
  primaryOnly : Bool
  /-- Any assignment on a secondary cell. -/
  secondary : Bool
  /-- A semi-persistent PDSCH without a control channel. -/
  sps : Bool

/-- The PUCCH format and resource source of format 3 operation. -/
inductive Choice where
  /-- Format 1a/1b with the resource of the primary assignment. -/
  | fmt1FromCce
  /-- Format 1a/1b with the semi-persistent resource. -/
  | fmt1Sps
  /-- Format 3 with the resource indicated by the TPC field of the secondary assignments. -/
  | fmt3
  /-- Format 4 with the resource indicated by the TPC field. -/
  | fmt4
deriving DecidableEq, Repr

/-- A primary-only assignment (or SPS) uses format 1a/1b, anything on a secondary cell format
3. -/
@[req "REQ-36213-10.1.2.2.2-001" "REQ-36213-10.1.2.2.2-002" "REQ-36213-10.1.2.2.2-003"
  "REQ-36213-10.1.2.2.2-005"]
def format3Choice (r : Received) : Choice :=
  if r.secondary then .fmt3 else if r.sps && !r.primaryOnly then .fmt1Sps else .fmt1FromCce

/-- Format 1a/1b with the resource indications of clause 10.1.2.1 for short and EPDCCH
assignments of the primary cell. -/
@[req "REQ-36213-10.1.2.2.2-004" "REQ-36213-10.1.2.2.2-008" "REQ-36213-10.1.2.2.2-009"]
def format3ShortResource {α : Type} (shortAssignment : Bool) (indicated epdcch : α) : α :=
  if shortAssignment then indicated else epdcch

/-- The TPC fields of secondary assignments indicate the resource, and all of them agree. -/
@[req "REQ-36213-10.1.2.2.2-006" "REQ-36213-10.1.2.2.2-007"]
def tpcResource {α : Type} (configured : Fin 4 → α) (fields : List (Fin 4)) : Option α :=
  if fields.all (fun f => fields.head? == some f) then fields.head?.map configured else none

/-- Agreeing fields give the configured resource. -/
theorem tpcResource_agree {α : Type} (c : Fin 4 → α) (f : Fin 4) (n : Nat) :
    tpcResource c (List.replicate (n + 1) f) = some (c f) := by
  have h : (List.replicate (n + 1) f).all
      (fun x => (List.replicate (n + 1) f).head? == some x) = true := by
    simp [List.replicate_succ, List.all_replicate]
  unfold tpcResource
  rw [ite_eq_left h]
  rfl

/-- With format 4 configured: more than 22 bits of HARQ-ACK, SR and CSI use format 4, else
format 3. -/
@[req "REQ-36213-10.1.2.2.3-005" "REQ-36213-10.1.2.2.3-006" "REQ-36213-10.1.2.2.3-009"]
def format4Choice (r : Received) (bits : Nat) : Choice :=
  if !r.secondary then format3Choice r else if 22 < bits then .fmt4 else .fmt3

/-- Format 4 is only chosen above 22 bits. -/
theorem format4Choice_large (r : Received) (n : Nat) (h : format4Choice r n = .fmt4) :
    22 < n := by
  unfold format4Choice format3Choice at h
  split at h
  · split at h
    · exact absurd h (by decide)
    · split at h <;> exact absurd h (by decide)
  · split at h
    · assumption
    · exact absurd h (by decide)

/-- Primary-only assignments of format 4 operation use the format 1a/1b resources. -/
@[req "REQ-36213-10.1.2.2.3-001" "REQ-36213-10.1.2.2.3-002" "REQ-36213-10.1.2.2.3-003"
  "REQ-36213-10.1.2.2.3-004"]
theorem format4Choice_primary (r : Received) (n : Nat) (h : r.secondary = false) :
    format4Choice r n = format3Choice r := by
  simp [format4Choice, h]

/-- The resource of format 3 or 4 comes from the TPC field, which the secondary assignments
share. -/
@[req "REQ-36213-10.1.2.2.3-007" "REQ-36213-10.1.2.2.3-008" "REQ-36213-10.1.2.2.3-010"
  "REQ-36213-10.1.2.2.3-011"]
def largeFormatResource {α : Type} (format3Set format4Set : Fin 4 → α) (useFormat4 : Bool)
    (fields : List (Fin 4)) : Option α :=
  tpcResource (if useFormat4 then format4Set else format3Set) fields

/-- Slot and subslot PUCCH: format 4 for more than 2 bits without format 3, or 12 bits or more
with it. -/
@[req "REQ-36213-10.1.2.2.3-012" "REQ-36213-10.1.2.2.3-013" "REQ-36213-10.1.2.2.3-014"]
def shortFormat4 (format3Configured : Bool) (bits : Nat) : Bool :=
  if format3Configured then decide (12 ≤ bits) else decide (2 < bits)

/-! ### FDD-TDD with a primary FDD cell (clause 10.1.2A) -/

/-- The bits of channel selection in FDD-TDD: those of the cells for which subframe `n - 4` is a
downlink or special subframe. -/
@[req "REQ-36213-10.1.2.2.4-001"]
def fddTddBits (cells : List (Bool × Bool)) : Nat :=
  harqBits ((cells.filter Prod.fst).map Prod.snd)

/-- Format 3 excludes besides the special subframes without PDSCH. -/
@[req "REQ-36213-10.1.2.2.4-002" "REQ-36213-10.1.2.2.4-003"]
def fddTddFormat3Bits (cells : List (Bool × Bool × Bool)) : Nat :=
  harqBits ((cells.filter fun c => c.1 && !c.2.1).map fun c => c.2.2)

private theorem harqBits_sublist {a b : List Bool} (h : a.Sublist b) : harqBits a ≤ harqBits b := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons x _ ih =>
    simp only [harqBits, List.map_cons, List.sum_cons] at ih ⊢
    omega
  | cons_cons x _ ih =>
    simp only [harqBits, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem filterSubframes_sublist (cells : List (Bool × Bool × Bool)) :
    (cells.filter fun c => c.1 && !c.2.1).Sublist (cells.filter fun c => c.1) := by
  induction cells with
  | nil => exact List.Sublist.slnil
  | cons c l ih =>
    obtain ⟨dl, sp, tb⟩ := c
    cases dl <;> cases sp
    · exact ih
    · exact ih
    · exact ih.cons_cons _
    · exact ih.cons _

/-- Excluding subframes never adds bits. -/
theorem fddTddFormat3Bits_le (cells : List (Bool × Bool × Bool)) :
    fddTddFormat3Bits cells ≤ fddTddBits (cells.map fun c => (c.1, c.2.2)) := by
  unfold fddTddFormat3Bits fddTddBits
  apply harqBits_sublist
  have : (cells.map fun c => (c.1, c.2.2)).filter Prod.fst =
      (cells.filter fun c => c.1).map fun c => (c.1, c.2.2) := by
    rw [List.filter_map]
    rfl
  rw [this, List.map_map]
  exact List.Sublist.map _ (filterSubframes_sublist cells)

/-- With a primary FDD and a secondary TDD cell, a UE aggregating at most two cells uses channel
selection. -/
@[req "REQ-36213-10.1.2.2.4-004"]
def fddTddChannelSelection (maxCells : Nat) (secondaryTdd : Bool) : Bool :=
  decide (maxCells ≤ 2) && secondaryTdd

end FiveGLean.TS36213.Pucch
