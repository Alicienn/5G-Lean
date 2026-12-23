/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.SpsCg
import FiveGLean.TS38214.PuschTdra

/-!
# TS 38.214 clauses 6.1.2.3 and 6.1.2.4: configured grants and UL resource muting

The parameters of a configured grant PUSCH, redundancy versions and start
occasions with two SRS resource sets, repetition termination, TB processing over
multiple slots with a Type 2 grant, and uplink resource muting. The core RV
rules are in `SpsCg`.
-/

namespace FiveGLean.TS38214

/-! ### Configured grant parameters -/

/-- The source of the parameters of a configured grant transmission. -/
inductive CgGrantKind where
  | type1
  | type2
  deriving DecidableEq, Repr

/-- Type 1 takes its parameters from `configuredGrantConfig`; Type 2 takes the
repetition type and TDRA table of the activating UL grant. -/
@[req "REQ-38214-6.1.2.3-001" "REQ-38214-6.1.2.3-002" "REQ-38214-6.1.2.3-017"
  "REQ-38214-6.1.2.3-018"]
def cgTableFromDci (k : CgGrantKind) : Bool := k == .type2

/-- Type A uses the table rules of DCI 0_0 in a UE-specific search space. -/
@[req "REQ-38214-6.1.2.3-004" "REQ-38214-6.1.2.3-005"]
def cgTypeAUsesDci00Table (repTypeB : Bool) : Bool := !repTypeB

/-- `pusch-RepTypeB` for the grant needs it on DCI 0_1 or 0_2. -/
@[req "REQ-38214-6.1.2.3-008"]
def cgRepTypeConfigOk (grantTypeB dci01B dci02B : Bool) : Bool :=
  !grantTypeB || dci01B || dci02B

/-- `timeDomainAllocation = m` selects row `m + 1` of the table. -/
@[req "REQ-38214-6.1.2.3-009"]
def cgTdRowIndex (m : Nat) : Nat := m + 1

/-- The frequency domain field is the `N` least significant bits of
`frequencyDomainAllocation`, `N` the field size of DCI 0_1 or 0_2. -/
@[req "REQ-38214-6.1.2.3-010"]
def cgFdBits (configured n : Nat) : Nat := configured % 2 ^ n

theorem cgFdBits_lt (c n : Nat) : cgFdBits c n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)

/-- Type 1 takes `I_MCS` from `mcsAndTBS`, Type 2 from the activating DCI. -/
@[req "REQ-38214-6.1.2.3-011"]
def cgMcsOf (k : CgGrantKind) (mcsAndTbs dciMcs : Nat) : Nat :=
  if k == .type1 then mcsAndTbs else dciMcs

/-- The SRS resource indication source: `srs-ResourceSetToAddModList` sets the first and
second `srs-ResourceIndicator` when two sets are there, else the list for DCI 0_2. -/
@[req "REQ-38214-6.1.2.3-013" "REQ-38214-6.1.2.3-014" "REQ-38214-6.1.2.3-015"]
def cgSrsSetList (list01HasTwo list02HasTwo : Bool) : Option Bool :=
  if list01HasTwo then some false else if list02HasTwo then some true else none

/-- `Koffset`, if configured, delays the first transmission occasion. -/
@[req "REQ-38214-6.1.2.3-019"]
def cgFirstOccasion (slot : Nat) (koffset : Option Nat) : Nat := slot + koffset.getD 0

/-- The SRS set of a repetition for the Type 1 and Type 2 grants without SDM or SFN. -/
@[req "REQ-38214-6.1.2.3-022" "REQ-38214-6.1.2.3-023"]
def cgMultiTrpRepetitions (sdm sfn twoSets : Bool) : Bool := !sdm && !sfn && twoSets

/-- The consecutive slots of a period with `nrofSlotsInCG-Period`, each using the same
TDRA allocation. -/
@[req "REQ-38214-6.1.2.3-033" "REQ-38214-6.1.2.3-035"]
def cgPeriodSlots (first nrofSlots : Nat) : List Nat := List.range' first nrofSlots

theorem cgPeriodSlots_length (f n : Nat) : (cgPeriodSlots f n).length = n := by
  simp [cgPeriodSlots]

/-- `nrofSlotsInCG-Period` excludes `cg-nrofSlots` and `cg-nrofPUSCH-InSlot`. -/
@[req "REQ-38214-6.1.2.3-036"]
def cgSlotsConfigOk (nrofSlotsInPeriod nrofSlots nrofInSlot : Option Nat) : Bool :=
  nrofSlotsInPeriod.isNone || (nrofSlots.isNone && nrofInSlot.isNone)

/-! ### Starting position with shared spectrum -/

/-- The set of starting positions for a transmission over all RBs of an RB set, by
who initiated the channel occupancy. -/
@[req "REQ-38214-6.1.2.3-037" "REQ-38214-6.1.2.3-038" "REQ-38214-6.1.2.3-039"]
def cgStartingFullBw {α : Type} (insideCot : Bool) (inside outside : α) : α :=
  if insideCot then inside else outside

/-- The `Δ_i` index for a transmission on fewer than all RBs. -/
@[req "REQ-38214-6.1.2.3-040" "REQ-38214-6.1.2.3-041" "REQ-38214-6.1.2.3-042"]
def cgStartingPartialBw (insideCot : Bool) (inside outside : Nat) : Nat :=
  if insideCot then inside else outside

/-! ### Type A repetitions -/

/-- With OCC the RV is constant within an OCC group, the sequence applying per
group; with `cg-RetransmissionTimer` the UE chooses the RV. -/
@[req "REQ-38214-6.1.2.3.1-001" "REQ-38214-6.1.2.3.1-003" "REQ-38214-6.1.2.3.1-004"]
def cgRvChoice (retransmissionTimer : Bool) (chosen configured : Nat) : Nat :=
  if retransmissionTimer then chosen else configured

/-- With OCC the RV of occasion `n` (from 1) is that of its group of `lOcc` occasions. -/
@[req "REQ-38214-6.1.2.3.1-002"]
def cgRvOccOccasion (rvSeq : List Nat) (lOcc n : Nat) : Nat :=
  cgRvOcc rvSeq ((n - 1) / lOcc + 1)

theorem cgRvOccOccasion_group (s : List Nat) (l a b : Nat) (h : (a - 1) / l = (b - 1) / l) :
    cgRvOccOccasion s l a = cgRvOccOccasion s l b := by
  simp [cgRvOccOccasion, h]

/-- Transmission occasions of one SRS resource set, numbered `n` from 1, take the RV of
the `repK-RV` sequence, offset by `RVoffset` for the second set. -/
@[req "REQ-38214-6.1.2.3.1-013"]
def cgSetRv (rvSeq : Option (List Nat)) (second : Bool) (rvOffset n : Nat) : Nat :=
  (cgRv rvSeq n + (if second then rvOffset else 0)) % 4

theorem cgSetRv_lt (s : Option (List Nat)) (b : Bool) (o n : Nat) : cgSetRv s b o n < 4 :=
  Nat.mod_lt _ (by decide)

/-- May the TB start at occasion `n` of `K` with two sets? `firstOfSet` is the first
occasion of RV 0 of either set, `rvZero` tells that the occasion has RV 0. -/
@[req "REQ-38214-6.1.2.3.1-014" "REQ-38214-6.1.2.3.1-015" "REQ-38214-6.1.2.3.1-016"
  "REQ-38214-6.1.2.3.1-017"]
def cgSetStartAllowed (startFromRv0Off : Bool) (rvSeq : List Nat) (firstOfSet rvZero : Bool)
    (n k : Nat) : Bool :=
  if startFromRv0Off then n == 1
  else if rvSeq == rvSeq0231 then firstOfSet && rvZero
  else if rvSeq == rvSeq0303 then rvZero
  else !(n == k && 8 ≤ k)

/-- With `{0,0,0,0}` and `K ≥ 8` the TB cannot start at the last occasion. -/
@[req "REQ-38214-6.1.2.3.1-018"]
theorem cgSetStart_0000_last (first rvZero : Bool) (k : Nat) (hk : 8 ≤ k) :
    cgSetStartAllowed false rvSeq0000 first rvZero k k = false := by
  simp [cgSetStartAllowed, rvSeq0000, rvSeq0231, rvSeq0303, hk]

/-- After the start at occasion `start`, any later occasion of the `K` repetitions may
carry the TB, whatever its RV and SRS resource set. -/
@[req "REQ-38214-6.1.2.3.1-019" "REQ-38214-6.1.2.3.2-017"]
def cgLaterAllowed (start n k : Nat) : Bool := decide (start < n ∧ n ≤ k)

/-- The repetitions end after `K`, at the end of the period, at an overlap with a
dynamic PUSCH of the same HARQ process, or on a DFI ACK. -/
@[req "REQ-38214-6.1.2.3.1-020" "REQ-38214-6.1.2.3.1-021"]
def cgRepetitionsStop (sent k : Nat) (periodEnd overlapsDynamic dfiAck : Bool) : Bool :=
  decide (k ≤ sent) || periodEnd || overlapsDynamic || dfiAck

/-- With `K > 1` the TB is repeated over `N·K` consecutive slots, or over the earliest
`repK` counted occasions when `cg-nrofSlots` is set; the same allocation applies
in every slot. -/
@[req "REQ-38214-6.1.2.3.1-024" "REQ-38214-6.1.2.3.1-025" "REQ-38214-6.1.2.3.1-028"
  "REQ-38214-6.1.2.3.1-029"]
def cgTypeARepSlots (nrofSlotsSet : Bool) (occasions : List Nat) (first n k : Nat) : List Nat :=
  if nrofSlotsSet then occasions.take k else List.range' first (n * k)

/-- Reduced capability half-duplex and available slot counting use `N·K` slots;
a paired spectrum band uses consecutive slots. -/
@[req "REQ-38214-6.1.2.3.1-030" "REQ-38214-6.1.2.3.1-031" "REQ-38214-6.1.2.3.1-032"]
def cgAvailableCounted (availableCounting redCapHd dlOrSsbOverlap switchTooShort : Bool) : Bool :=
  !(availableCounting || redCapHd) || (!dlOrSsbOverlap && !switchTooShort)

/-- An occasion is omitted for the reasons of TS 38.213 and TS 38.321. -/
@[req "REQ-38214-6.1.2.3.1-033"]
def cgOccasionOmitted (reasons : List Bool) : Bool := reasons.any id

/-! ### Type B repetitions -/

/-- Nominal and actual repetitions follow clause 6.1.2.1; without `repK-RV` the RV of
every actual repetition is 0. -/
@[req "REQ-38214-6.1.2.3.2-001" "REQ-38214-6.1.2.3.2-002" "REQ-38214-6.1.2.3.2-003"
  "REQ-38214-6.1.2.3.2-004"]
def cgTypeBRv (rvSeq : Option (List Nat)) (n : Nat) : Nat := cgRv rvSeq n

theorem cgTypeBRv_none (n : Nat) : cgTypeBRv none n = 0 := rfl

/-- The `n`-th occasion (from 1) among all actual repetitions takes the sequence value
of index `(n - 1) mod 4`; omitted repetitions are counted. -/
@[req "REQ-38214-6.1.2.3.2-005"]
def cgTypeBRvAll (rvSeq : List Nat) (n : Nat) : Nat := rvSeq.getD ((n - 1) % 4) 0

/-- Start occasions of a type B grant: with `startingFromRV0 = off` only the first,
else by sequence; with `{0,0,0,0}` and `K ≥ 8` not inside the last nominal one. -/
@[req "REQ-38214-6.1.2.3.2-007" "REQ-38214-6.1.2.3.2-008" "REQ-38214-6.1.2.3.2-009"
  "REQ-38214-6.1.2.3.2-010"]
def cgTypeBStartAllowed (startFromRv0Off : Bool) (rvSeq : List Nat) (n : Nat)
    (inLastNominal : Bool) (k : Nat) : Bool :=
  if startFromRv0Off then n == 1
  else if rvSeq == rvSeq0231 then n == 1
  else if rvSeq == rvSeq0303 then cgTypeBRvAll rvSeq n == 0
  else !(inLastNominal && 8 ≤ k)

/-- With `startingFromRV0 = off` only the first occasion starts a TB. -/
@[req "REQ-38214-6.1.2.3.2-006"]
theorem cgTypeBStart_off (s : List Nat) (n : Nat) (l : Bool) (k : Nat) :
    cgTypeBStartAllowed true s n l k = true ↔ n = 1 := by
  simp [cgTypeBStartAllowed]

/-- Two SRS resource sets with type B: the same RV and start rules per set. -/
@[req "REQ-38214-6.1.2.3.2-011" "REQ-38214-6.1.2.3.2-012" "REQ-38214-6.1.2.3.2-013"
  "REQ-38214-6.1.2.3.2-014"]
def cgTypeBSetStartAllowed (startFromRv0Off : Bool) (rvSeq : List Nat)
    (firstOfSet rvZero : Bool) (n k : Nat) : Bool :=
  cgSetStartAllowed startFromRv0Off rvSeq firstOfSet rvZero n k

@[req "REQ-38214-6.1.2.3.2-015"]
theorem cgTypeBSetStart_rv0 (s : List Nat) (f z : Bool) (n k : Nat)
    (h : s = rvSeq0303) (hs : cgTypeBSetStartAllowed false s f z n k = true) : z = true := by
  subst h
  simpa [cgTypeBSetStartAllowed, cgSetStartAllowed, rvSeq0231, rvSeq0303] using hs

/-- With `{0,0,0,0}` and `K ≥ 8` the TB cannot start at the last occasion. -/
@[req "REQ-38214-6.1.2.3.2-016"]
theorem cgTypeBSetStart_0000_last (first rvZero : Bool) (k : Nat) (hk : 8 ≤ k) :
    cgTypeBSetStartAllowed false rvSeq0000 first rvZero k k = false :=
  cgSetStart_0000_last first rvZero k hk

/-- Type B repetitions end after `K` nominal ones, at the period end or at an overlap;
`K` nominal repetitions must fit in the period. -/
@[req "REQ-38214-6.1.2.3.2-018" "REQ-38214-6.1.2.3.2-019"]
def cgTypeBDurationOk (kDuration period : Nat) : Bool := cgRepetitionDurationOk kDuration period

/-! ### TB processing over multiple slots, Type 2 -/

/-- Without `repK-RV` the RV is 0; else occasion `n` (from 0) of `N·K` takes value
`(n / N) mod 4`. -/
@[req "REQ-38214-6.1.2.3.3-001" "REQ-38214-6.1.2.3.3-002" "REQ-38214-6.1.2.3.3-003"
  "REQ-38214-6.1.2.3.3-004"]
def cgTbomsRv (rvSeq : Option (List Nat)) (bigN n : Nat) : Nat :=
  match rvSeq with
  | none => 0
  | some l => l.getD ((n / bigN) % 4) 0

/-- Start of a TB: with `K = 1` or `startingFromRV0 = off` only the first occasion,
else the first for `{0,2,3,1}`, or any RV 0 occasion with `n mod N = 0`. -/
@[req "REQ-38214-6.1.2.3.3-005" "REQ-38214-6.1.2.3.3-006" "REQ-38214-6.1.2.3.3-007"
  "REQ-38214-6.1.2.3.3-008"]
def cgTbomsStartAllowed (startFromRv0Off : Bool) (rvSeq : List Nat) (bigN k n : Nat) : Bool :=
  if k == 1 || startFromRv0Off then n == 0
  else if rvSeq == rvSeq0231 then n == 0
  else (rvSeq == rvSeq0303 || rvSeq == rvSeq0000) &&
    cgTbomsRv (some rvSeq) bigN n == 0 && n % bigN == 0

/-- The first occasion is always a possible start. -/
theorem cgTbomsStart_zero (off : Bool) (s : List Nat) (bigN k : Nat)
    (hs : s = rvSeq0231 ∨ s = rvSeq0303 ∨ s = rvSeq0000) :
    cgTbomsStartAllowed off s bigN k 0 = true := by
  rcases hs with h | h | h <;> subst h <;> cases off <;>
    simp [cgTbomsStartAllowed, cgTbomsRv, rvSeq0231, rvSeq0303, rvSeq0000]

/-- The `N·K` transmissions fit within the period, and an occasion with fewer than
`L` available symbols is not sent. -/
@[req "REQ-38214-6.1.2.3.3-009" "REQ-38214-6.1.2.3.3-010"]
def cgTbomsOccasionSent (available l : Nat) : Bool := cgOccasionTransmits available l

/-- Unpaired spectrum counts slots by the TDD configuration and SS/PBCH symbols; paired
and SUL use consecutive slots, and a half-duplex RedCap UE also checks switching
gaps. -/
@[req "REQ-38214-6.1.2.3.3-011" "REQ-38214-6.1.2.3.3-012" "REQ-38214-6.1.2.3.3-013"
  "REQ-38214-6.1.2.3.3-014"]
def cgTbomsSlots (unpaired redCapHd : Bool) (counted : Nat → Bool) (first nk horizon : Nat) :
    List Nat :=
  if unpaired || redCapHd then ((List.range' first horizon).filter counted).take nk
  else List.range' first nk

theorem cgTbomsSlots_consecutive (c : Nat → Bool) (f nk h : Nat) :
    cgTbomsSlots false false c f nk h = List.range' f nk := rfl

theorem cgTbomsSlots_length_le (u r : Bool) (c : Nat → Bool) (f nk h : Nat) :
    (cgTbomsSlots u r c f nk h).length ≤ nk := by
  unfold cgTbomsSlots
  split
  · exact List.length_take_le _ _
  · simp

/-- The paired and reduced capability cases. -/
@[req "REQ-38214-6.1.2.3.3-015" "REQ-38214-6.1.2.3.3-016" "REQ-38214-6.1.2.3.3-017"
  "REQ-38214-6.1.2.3.3-018"]
def cgTbomsCounted (dlOrSsb switchTooShort : Bool) : Bool := !dlOrSsb && !switchTooShort

/-- An occasion in a slot is omitted for the reasons of TS 38.213 and TS 38.321. -/
@[req "REQ-38214-6.1.2.3.3-019"]
def cgTbomsOmitted (reasons : List Bool) : Bool := reasons.any id

/-! ### Uplink resource muting (clause 6.1.2.4) -/

/-- A muting resource: one or two symbols, and which subcarriers (even or odd) stay. -/
structure UlMuting where
  symbols : List Nat
  evenAvailable : Bool
  deriving DecidableEq, Repr

/-- One or two symbol positions; either even or odd subcarriers remain. -/
@[req "REQ-38214-6.1.2.4-001" "REQ-38214-6.1.2.4-002"]
def ulMutingOk (m : UlMuting) : Bool := decide (1 ≤ m.symbols.length ∧ m.symbols.length ≤ 2)

/-- The RE (symbol `l`, subcarrier `k`) is available to the PUSCH. -/
@[req "REQ-38214-6.1.2.4-002"]
def ulMutingAvailable (m : UlMuting) (l k : Nat) : Bool :=
  !m.symbols.contains l || ((k % 2 == 0) == m.evenAvailable)

theorem ulMutingAvailable_other (m : UlMuting) (l k : Nat) (h : m.symbols.contains l = false) :
    ulMutingAvailable m l k = true := by
  simp [ulMutingAvailable] at *
  exact Or.inl h

/-- The indicator turns muting on; without it (or without the DCI field) none is
applied, and DCI 0_0 never mutes. -/
@[req "REQ-38214-6.1.2.4-003" "REQ-38214-6.1.2.4-004" "REQ-38214-6.1.2.4-009"]
def ulMutingApplies (f : Option PuschDciFormat) (indicator : Option Bool) : Bool :=
  match f with
  | some .f00 => false
  | _ => indicator.getD false

/-- With SBFD, muting applies in non-SBFD symbols only when
`ul-Muting-NonSBFD-Symbol` is enabled; without SBFD in flexible and UL symbols. -/
@[req "REQ-38214-6.1.2.4-005" "REQ-38214-6.1.2.4-006" "REQ-38214-6.1.2.4-007"
  "REQ-38214-6.1.2.4-008"]
def ulMutingSymbolApplies (sbfdConfigured nonSbfdEnabled symbolIsSbfd symbolIsDownlink : Bool) :
    Bool :=
  if sbfdConfigured then symbolIsSbfd || nonSbfdEnabled else !symbolIsDownlink

/-- No muting on DM-RS symbols; with transform precoding none on PT-RS symbols either,
without it muted REs must not overlap PT-RS REs. -/
@[req "REQ-38214-6.1.2.4-010" "REQ-38214-6.1.2.4-011" "REQ-38214-6.1.2.4-012"]
def ulMutingInSymbol (transformPrecoding dmrsSymbol ptrsSymbol : Bool) : Bool :=
  !dmrsSymbol && !(transformPrecoding && ptrsSymbol)

/-! ### Checks -/

#guard cgTbomsRv (some rvSeq0231) 2 2 = 2
#guard cgTbomsStartAllowed false rvSeq0303 2 4 4
#guard !cgTbomsStartAllowed false rvSeq0231 2 4 2
#guard ulMutingAvailable ⟨[3], true⟩ 3 0
#guard !ulMutingAvailable ⟨[3], true⟩ 3 1

end FiveGLean.TS38214
