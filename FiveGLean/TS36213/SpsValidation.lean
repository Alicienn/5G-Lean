/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PhichTiming

/-!
# TS 36.213 clauses 9, 9.2, 9.2A and 9.3: activation, release and discarding of control channels

The validation of semi-persistent scheduling and autonomous uplink activations and releases by
the special field values of Tables 9.2-1 to 9.2A-2, and the control information a UE discards.

For formats 0, 1/1A and the uplink of autonomous transmission no grant passes both the activation
and the release check. For the slot formats 7-0 and 7-1 the release fields are a special case of
the activation fields, see AMB-3621310.
-/

namespace FiveGLean.TS36213.Sps

/-! ### Field patterns -/

/-- A DCI field as its bits, most significant first. -/
abbrev Bits := List Bool

/-- A required value of a field. -/
inductive Pattern where
  /-- All bits 0. -/
  | zeros
  /-- All bits 1. -/
  | ones
  /-- The given number of most significant bits 0. -/
  | msbZero (k : Nat)
deriving DecidableEq, Repr

/-- Whether bits match a pattern; a field is never empty. -/
def Pattern.matches (b : Bits) : Pattern → Bool
  | .zeros => !b.isEmpty && b.all (!·)
  | .ones => !b.isEmpty && b.all id
  | .msbZero k => !b.isEmpty && (b.take (max k 1)).all (!·)

/-- No field is both all zeros and all ones, or zero in its top bits and all ones. -/
theorem Pattern.ones_excludes (b : Bits) (p : Pattern) (hp : p = .zeros ∨ ∃ k, p = .msbZero k)
    (h1 : p.matches b = true) : Pattern.ones.matches b = false := by
  cases b with
  | nil => simp [Pattern.matches]
  | cons x xs =>
    rcases hp with rfl | ⟨k, rfl⟩
    · simp [Pattern.matches] at h1 ⊢
      simp [h1.1]
    · have hk : max k 1 = (max k 1 - 1) + 1 := by omega
      simp only [Pattern.matches, List.isEmpty_cons, Bool.not_false, Bool.true_and] at h1 ⊢
      rw [hk, List.take_succ_cons] at h1
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h1
      simp [h1.1]

/-- The DCI fields that validation looks at. -/
inductive Field where
  | tpcPusch | cyclicShift | mcsRv | mcs | rv | harq | resourceBlock | tpcSlotPucch
  | shiftMapping | tpcPucch | repetition
  | puschTriggerA | timingOffset | ndi | csiRequest | srsRequest | startPosition
  | endPosition | accessType | priorityClass
deriving DecidableEq, Repr

/-- A table column: the fields set to a required value. -/
abbrev Column := List (Field × Pattern)

/-- Whether a DCI (its fields) matches every requirement of a column. -/
def Column.matches (c : Column) (d : Field → Bits) : Bool := c.all fun r => r.2.matches (d r.1)

/-- Two columns that require of the same field a zero pattern and all ones can never both
match. -/
theorem Column.exclusive (a r : Column) (f : Field) (p : Pattern)
    (hp : p = .zeros ∨ ∃ k, p = .msbZero k) (ha : (f, p) ∈ a) (hr : (f, Pattern.ones) ∈ r)
    (d : Field → Bits) : ¬ (a.matches d = true ∧ r.matches d = true) := by
  intro ⟨h1, h2⟩
  simp only [Column.matches, List.all_eq_true] at h1 h2
  have h := Pattern.ones_excludes (d f) p hp (h1 _ ha)
  rw [h2 _ hr] at h
  exact Bool.noConfusion h

/-! ### Semi-persistent scheduling (clause 9.2) -/

/-- The DCI formats that can activate or release semi-persistent scheduling. -/
inductive SpsFormat where
  | f0 | f1_1A | f2x | f7_0 | f7_1 | f6_0A | f6_1A
deriving DecidableEq, Repr

/-- Table 9.2-1 and 9.2-1B, activation. -/
def activation : SpsFormat → Column
  | .f0 => [(.tpcPusch, .zeros), (.cyclicShift, .zeros), (.mcsRv, .msbZero 1)]
  | .f1_1A => [(.harq, .zeros), (.mcs, .msbZero 1), (.rv, .zeros)]
  | .f2x => [(.harq, .zeros), (.mcs, .msbZero 1), (.rv, .zeros)]
  | .f7_0 => [(.tpcPusch, .zeros), (.cyclicShift, .zeros), (.harq, .zeros), (.rv, .zeros),
      (.shiftMapping, .zeros)]
  | .f7_1 => [(.harq, .zeros), (.rv, .zeros), (.tpcSlotPucch, .zeros)]
  | .f6_0A => [(.harq, .zeros), (.rv, .zeros), (.tpcPusch, .zeros)]
  | .f6_1A => [(.harq, .zeros), (.rv, .zeros), (.tpcPucch, .zeros)]

/-- Table 9.2-1A and 9.2-1C, release; `none` for formats that cannot release. -/
def release : SpsFormat → Option Column
  | .f0 => some [(.tpcPusch, .zeros), (.cyclicShift, .zeros), (.mcsRv, .ones),
      (.resourceBlock, .ones)]
  | .f1_1A => some [(.harq, .zeros), (.mcs, .ones), (.rv, .zeros), (.resourceBlock, .ones)]
  | .f2x => none
  | .f7_0 => some [(.tpcPusch, .zeros), (.cyclicShift, .zeros), (.harq, .zeros),
      (.mcs, .ones), (.rv, .zeros), (.resourceBlock, .ones), (.shiftMapping, .zeros)]
  | .f7_1 => some [(.harq, .zeros), (.mcs, .ones), (.rv, .zeros), (.resourceBlock, .ones),
      (.tpcSlotPucch, .zeros)]
  | .f6_0A => some [(.harq, .zeros), (.rv, .zeros), (.repetition, .zeros), (.mcs, .ones),
      (.tpcPusch, .zeros), (.resourceBlock, .ones)]
  | .f6_1A => some [(.harq, .zeros), (.rv, .zeros), (.repetition, .zeros), (.mcs, .ones),
      (.resourceBlock, .ones)]

/-- Format 0 and 1A grants can never pass both checks. -/
theorem activation_release_exclusive (d : Field → Bits) :
    (∀ r ∈ release .f0, ¬ ((activation .f0).matches d = true ∧ r.matches d = true)) ∧
      (∀ r ∈ release .f1_1A, ¬ ((activation .f1_1A).matches d = true ∧ r.matches d = true)) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · obtain rfl : _ = r := Option.some.inj hr
    exact Column.exclusive _ _ .mcsRv (.msbZero 1) (.inr ⟨1, rfl⟩) (by simp [activation])
      (by simp) d
  · obtain rfl : _ = r := Option.some.inj hr
    exact Column.exclusive _ _ .mcs (.msbZero 1) (.inr ⟨1, rfl⟩) (by simp [activation])
      (by simp) d

/-- Every format 7-0 and 7-1 release also passes the activation check: the release must be
tested first (AMB-3621310). -/
theorem slot_release_passes_activation (d : Field → Bits) :
    (∀ r ∈ release .f7_0, r.matches d = true → (activation .f7_0).matches d = true) ∧
      (∀ r ∈ release .f7_1, r.matches d = true → (activation .f7_1).matches d = true) := by
  refine ⟨fun r hr h => ?_, fun r hr h => ?_⟩ <;>
    obtain rfl : _ = r := Option.some.inj hr <;>
    simp_all [Column.matches, activation]

/-- What the CRC of a grant was scrambled with. -/
inductive Rnti where
  | spsC
  | ulSpsV
  | aulC
  | other
deriving DecidableEq, Repr

/-- The outcome of validation. -/
inductive Result where
  | activate (config : Nat)
  | release (config : Nat)
  /-- Treated as received with a non-matching CRC. -/
  | discard
deriving DecidableEq, Repr

/-- A received grant for semi-persistent scheduling. -/
structure Grant where
  format : SpsFormat
  rnti : Rnti
  ndi : Bool
  fields : Field → Bits
  /-- The UL SPS configuration index field, or the 3 low bits of the HARQ process number when
  several uplink configurations exist. -/
  configIndex : Nat
  /-- Subslot PUSCH formats 7-0 and subslot PDSCH formats 7-1F/7-1G carry a DMRS field: whether
  it has the required value. -/
  dmrsOk : Bool

/-- With several uplink SPS configurations on the cell, the 3 least significant bits of the HARQ
process number are not checked. -/
def maskHarq (several : Bool) (d : Field → Bits) : Field → Bits := fun f =>
  if several && f == .harq then (d f).take ((d f).length - 3) ++ List.replicate 3 false else d f

/-- Validation of clause 9.2: the CRC RNTI, NDI 0 (of the enabled block), the DMRS field, then
the release fields, else the activation fields. -/
@[req "REQ-36213-9.2-001" "REQ-36213-9.2-002" "REQ-36213-9.2-003"
  "REQ-36213-9.2-016"]
def validate (several : Bool) (g : Grant) : Result :=
  let rntiOk := g.rnti == .spsC || (g.rnti == .ulSpsV && g.format == .f0)
  if !rntiOk || g.ndi || !g.dmrsOk then .discard
  else
    let d := maskHarq several g.fields
    let config := if several then g.configIndex else 0
    if (Sps.release g.format).any (·.matches d) then .release config
    else if (activation g.format).matches d then .activate config
    else .discard

/-- A grant with NDI 1 or another RNTI is discarded as a CRC mismatch. -/
@[req "REQ-36213-9.2-019"]
theorem validate_discard (s : Bool) (g : Grant) (h : g.ndi = true ∨ g.rnti = .other) :
    validate s g = .discard := by
  unfold validate
  rcases h with h | h <;> simp [h]

/-- The same conditions for EPDCCH, MPDCCH and SPDCCH; UL-SPS-V-RNTI is not used on MPDCCH and
SPDCCH. -/
@[req "REQ-36213-9.2-004" "REQ-36213-9.2-005" "REQ-36213-9.2-006"
  "REQ-36213-9.2-007"]
def rntiAllowed (mpdcchOrSpdcch : Bool) (r : Rnti) : Bool :=
  r == .spsC || (r == .ulSpsV && !mpdcchOrSpdcch)

/-- MPDCCH and SPDCCH/PDCCH slot formats: SPS C-RNTI and NDI 0. -/
@[req "REQ-36213-9.2-008" "REQ-36213-9.2-009" "REQ-36213-9.2-010"
  "REQ-36213-9.2-011"]
def shortValid (r : Rnti) (ndi : Bool) : Bool := rntiAllowed true r && !ndi

/-- The DMRS condition of subslot formats: position indicator 0 for 7-1F/7-1G, and for 7-0 the
DMRS pattern field `0` in its LSB (short interval or repetitions) or `00` for activation and
`11` for release. -/
@[req "REQ-36213-9.2-012" "REQ-36213-9.2-013" "REQ-36213-9.2-014"
  "REQ-36213-9.2-015"]
def dmrsPatternOk (release oneSubslotOrRepetitions : Bool) (pattern : Bool × Bool) : Bool :=
  if release then pattern == (true, true)
  else if oneSubslotOrRepetitions then pattern.2 == false else pattern == (false, false)

/-- No DMRS pattern is valid for both activation and release. -/
theorem dmrsPatternOk_exclusive : ∀ (o a b : Bool),
    ¬ (dmrsPatternOk false o (a, b) = true ∧ dmrsPatternOk true o (a, b) = true) := by
  decide

/-- The SPS configuration a valid grant addresses: the index field with UL-SPS-V-RNTI, the 3 low
bits of the HARQ process number with SPS C-RNTI and several configurations. -/
@[req "REQ-36213-9.2-017" "REQ-36213-9.2-018"]
def addressedConfig (r : Rnti) (indexField harqNumber : Nat) (several : Bool) : Nat :=
  if r = .ulSpsV then indexField else if several then harqNumber % 8 else 0

/-- Table 9.2-2: the PUCCH resource of a downlink activation, from the TPC field. -/
@[req "REQ-36213-9.2-020"]
def spsPucchResource (resources : Fin 4 → Nat) (tpc : Fin 4) : Nat := resources tpc

/-! ### Autonomous uplink (clause 9.2A) -/

/-- Table 9.2A-1, activation (format 0A). -/
def aulActivation : Column :=
  [(.puschTriggerA, .zeros), (.timingOffset, .zeros), (.harq, .zeros), (.ndi, .zeros),
    (.rv, .zeros), (.tpcPusch, .zeros), (.csiRequest, .zeros), (.srsRequest, .zeros),
    (.startPosition, .zeros), (.endPosition, .zeros), (.accessType, .zeros),
    (.priorityClass, .zeros)]

/-- Table 9.2A-2, release (format 0A). -/
def aulRelease : Column :=
  [(.puschTriggerA, .zeros), (.timingOffset, .ones), (.resourceBlock, .ones), (.mcs, .ones),
    (.harq, .zeros), (.ndi, .zeros), (.rv, .zeros), (.tpcPusch, .zeros),
    (.cyclicShift, .zeros), (.csiRequest, .zeros), (.srsRequest, .zeros),
    (.startPosition, .zeros), (.endPosition, .zeros), (.accessType, .zeros),
    (.priorityClass, .zeros)]

/-- No autonomous uplink grant passes both checks. -/
theorem aul_exclusive (d : Field → Bits) :
    ¬ (aulActivation.matches d = true ∧ aulRelease.matches d = true) :=
  Column.exclusive _ _ .timingOffset .zeros (.inl rfl) (by simp [aulActivation])
    (by simp [aulRelease]) d

/-- Validation of clause 9.2A: the AUL C-RNTI and the flag for AUL differentiation, then the
special fields. -/
@[req "REQ-36213-9.2A-001" "REQ-36213-9.2A-002" "REQ-36213-9.2A-003"
  "REQ-36213-9.2A-004"]
def aulValidate (r : Rnti) (flag : Bool) (d : Field → Bits) : Result :=
  if r ≠ .aulC || !flag then .discard
  else if aulRelease.matches d then .release 0
  else if aulActivation.matches d then .activate 0
  else .discard

/-- Without the AUL C-RNTI the format is treated as a CRC mismatch. -/
@[req "REQ-36213-9.2A-005"]
theorem aulValidate_discard (flag : Bool) (d : Field → Bits) (r : Rnti) (h : r ≠ .aulC) :
    aulValidate r flag d = .discard := by
  simp [aulValidate, h]

/-! ### Discarding control information (clauses 9 and 9.3) -/

/-- Inconsistent control information is discarded. -/
@[req "REQ-36213-9.3-001"]
def acceptControl (consistent : Bool) : Bool := consistent

/-- While receiving a repeated PDSCH given by a DCI 1A in the UE-specific space (or a slot format
7-1), other downlink grants of the same duration are discarded. -/
@[req "REQ-36213-9.3-002" "REQ-36213-9.3-003"]
def discardDuringRepetition (repetitionsConfigured receivingRepetition forPdsch : Bool) : Bool :=
  repetitionsConfigured && receivingRepetition && forPdsch

/-- The clauses apply to both cell groups with an SCG, and to a LAA SCell as frame structure
type 1. -/
@[req "REQ-36213-9-001" "REQ-36213-9-002"]
def controlFs (fs : Ul.Fs) : Ul.Fs := if fs = .laa then .fdd else fs

end FiveGLean.TS36213.Sps
