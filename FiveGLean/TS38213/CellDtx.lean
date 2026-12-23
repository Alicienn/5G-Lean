/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 11.5 and 11.6: cell DTX/DRX and SS/PBCH periodicity indication

The fields of DCI format 2_9 and the slot from which an indication applies. Slots are counted
in the numerology of the BWP they belong to; `mu` is the SCS configuration.
-/

namespace FiveGLean.TS38213.CellDtx

/-- State of cell DTX and cell DRX of a serving cell; `none` when not configured. -/
structure State where
  dtx : Option Bool
  drx : Option Bool
  deriving DecidableEq, Repr

/-- The cell DTX/DRX indication field: two bits (DTX first, DRX second) when both are
configured, one bit for the configured one otherwise; `'1'` activates, `'0'`
deactivates. -/
@[req "REQ-38213-11.5-002" "REQ-38213-11.5-003" "REQ-38213-11.5-004" "REQ-38213-11.5-005"]
def applyField (s : State) (bits : List Bool) : Option State :=
  match s.dtx, s.drx, bits with
  | some _, some _, [a, b] => some ⟨some a, some b⟩
  | some _, none, [a] => some ⟨some a, none⟩
  | none, some _, [a] => some ⟨none, some a⟩
  | _, _, _ => none

/-- The field has one bit per configured operation. -/
theorem applyField_width (s t : State) (bits : List Bool) (h : applyField s bits = some t) :
    bits.length = s.dtx.toList.length + s.drx.toList.length := by
  unfold applyField at h
  cases hd : s.dtx <;> cases hr : s.drx <;> rcases bits with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;>
    simp [hd, hr] at h ⊢

/-- With a supplementary uplink, the cell DRX bit applies to the UL carrier and to the SUL
carrier. -/
@[req "REQ-38213-11.5-006"]
def drxCarriers (sul : Bool) : List Nat := if sul then [0, 1] else [0]

/-- NES-mode indication bit: `'1'` enables the NES specific conditional handover
execution condition. -/
@[req "REQ-38213-11.5-007" "REQ-38213-11.5-008" "REQ-38213-11.5-009"]
def nesEnabled (nesEvent bit : Bool) : Option Bool := if nesEvent then some bit else none

/-- DCI format 2_9 is monitored on at most one serving cell of a cell group. -/
@[req "REQ-38213-11.5-010"]
def monitorCellsOk (cells : List Nat) : Bool := decide (cells.length ≤ 1)

/-- Table 11.5-1: minimum time gap `d` in slots of the active DL BWP, by SCS in kHz. -/
@[req "REQ-38213-11.5-014" "REQ-38213-11.5-015" "REQ-38213-11.5-016" "REQ-38213-11.5-017"]
def gapSlots15to30 : List (Nat × Nat) := [(15, 3), (30, 6)]

@[req "REQ-38213-11.5-018" "REQ-38213-11.5-019" "REQ-38213-11.5-020" "REQ-38213-11.5-021"]
def gapSlotsFrom60 : List (Nat × Nat) := [(60, 12), (120, 24), (480, 96), (960, 192)]

def gapSlots (scs : Nat) : Option Nat := (gapSlots15to30 ++ gapSlotsFrom60).lookup scs

/-- The gap is the same time for every SCS: `d` slots last 3 subframes of 1 ms divided by
`15`, i.e. `d * 15 = 3 * scs`. -/
theorem gapSlots_time : ∀ r ∈ gapSlots15to30 ++ gapSlotsFrom60, r.2 * 15 = 3 * r.1 := by
  decide

/-- First slot with SCS configuration `muTo` that does not begin before the beginning of
slot `n` with SCS configuration `muFrom` (frame timing aligned). -/
def firstSlotNotBefore (n muFrom muTo : Nat) : Nat := (n * 2 ^ muTo + 2 ^ muFrom - 1) / 2 ^ muFrom

/-- Without `cellSpecificKoffset`, an indication received in slot `m` of the first cell
applies to the second cell from its first slot not before slot `m + d` of the first. -/
@[req "REQ-38213-11.5-011"]
def applySlot (m d muFirst muSecond : Nat) : Nat := firstSlotNotBefore (m + d) muFirst muSecond

/-- The same with `cellSpecificKoffset`, for cell DTX (downlink). -/
@[req "REQ-38213-11.5-012"]
def applySlotDtxNtn (m d : Nat) : Nat := m + d

/-- With `cellSpecificKoffset`, cell DRX starts in the uplink slot
`floor((m + d) 2^muUl / 2^muDl) + Koffset 2^muUl`. -/
@[req "REQ-38213-11.5-013"]
def applySlotDrxNtn (m d muDl muUl kOffset : Nat) : Nat :=
  (m + d) * 2 ^ muUl / 2 ^ muDl + kOffset * 2 ^ muUl

/-- The first slot not before a time does not start before it. -/
theorem firstSlotNotBefore_spec (n muFrom muTo : Nat) :
    n * 2 ^ muTo ≤ firstSlotNotBefore n muFrom muTo * 2 ^ muFrom := by
  unfold firstSlotNotBefore
  have hp : 0 < 2 ^ muFrom := Nat.two_pow_pos _
  have h1 := Nat.div_add_mod (n * 2 ^ muTo + 2 ^ muFrom - 1) (2 ^ muFrom)
  have h2 := Nat.mod_lt (n * 2 ^ muTo + 2 ^ muFrom - 1) hp
  rw [Nat.mul_comm (2 ^ muFrom)] at h1
  omega

theorem applySlot_same (m d mu : Nat) : applySlot m d mu mu = m + d := by
  have hp : 0 < 2 ^ mu := Nat.two_pow_pos _
  unfold applySlot firstSlotNotBefore
  rw [Nat.add_sub_assoc hp, Nat.add_comm, Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Periodicity of SS/PBCH blocks on an SCell. -/
inductive Periodicity
  | servingCell
  | burst (index : Nat)
  deriving DecidableEq, Repr

/-- The SS/PBCH periodicity field of DCI format 2_9: with `n` values in
`ssb-BurstPeriodicityList` (one or two), value 0 keeps `ssb-periodicityServingCell` and
value `k ≤ n` selects the `k`-th listed periodicity. -/
@[req "REQ-38213-11.6-003" "REQ-38213-11.6-004" "REQ-38213-11.6-006" "REQ-38213-11.6-007"]
def periodicity (n value : Nat) : Option Periodicity :=
  if value = 0 then some .servingCell
  else if value ≤ n then some (.burst (value - 1))
  else none

/-- With two listed periodicities, `'10'` selects the second one. -/
@[req "REQ-38213-11.6-005" "REQ-38213-11.6-008"]
theorem periodicity_two : periodicity 2 2 = some (.burst 1) ∧ periodicity 2 3 = none := by
  decide

/-- The new SS/PBCH periodicity is expected from the first slot of the second cell that
holds the first transmitted SS/PBCH block (`candidates`, in increasing order) and does not
begin before slot `m + d` of the first cell. -/
@[req "REQ-38213-11.6-009" "REQ-38213-11.6-012"]
def ssbStartSlot (candidates : List Nat) (m d muFirst muSecond : Nat) : Option Nat :=
  candidates.find? (applySlot m d muFirst muSecond ≤ ·)

theorem ssbStartSlot_late (c : List Nat) (m d a b s : Nat)
    (h : ssbStartSlot c m d a b = some s) : applySlot m d a b ≤ s := by
  have := List.find?_some h
  simpa using this

end FiveGLean.TS38213.CellDtx
