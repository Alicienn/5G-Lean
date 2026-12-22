/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Batteries.Data.List.Lemmas
import FiveGLean.Core.Spec
import Mathlib.Data.Nat.Log

/-!
# TS 38.213 clause 12: bandwidth part operation

* Configured BWP sets (at most four per direction), initial and first active BWP, default BWP.
* Unpaired spectrum: the DL and UL BWP with the same `BWP-Id` are linked.
* BWP indicator field in a DCI format: the indicated BWP becomes active, the field sizes are
  adapted (prepend zeros or keep the least significant bits), conditions under which DCI format
  0_3/1_3 applies the field, scheduling on a dormant BWP.
* BWP switching delay: the UE is not required to receive or transmit from the end of the third
  symbol of the PDCCH slot until the slot given by the time domain resource assignment; the
  slot offset must be at least the delay required by the UE (TS 38.133), DCI restrictions.
* `bwp-InactivityTimer`: decrement per subframe (FR1) or half subframe (FR2), restart, expiry
  window and the delay of a timer triggered change behind an ongoing change.

The switching delays themselves are specified in TS 38.133 and are inputs here. The
frequency domain resource assignment conditions and the sizes in the Type 2 uplink
allocation adaptation, lost by the plain conversion (AMB-3820), were compared with the
rendered specification.
-/

namespace FiveGLean.TS38213.Bwp

/-! ### Configured BWP sets -/

/-- The BWP identifiers configured for the DL or the UL: at most four BWPs. -/
@[req "REQ-38213-12-005"]
def bwpSetValid (ids : List Nat) : Bool := ids.length ≤ 4

/-- Parameters of a configured BWP: SCS (as `μ`), cyclic prefix (`true` = extended),
the start RB and the number of RBs (decoded from `locationAndBandwidth`), the index `BWP-Id`. -/
@[req "REQ-38213-12-012" "REQ-38213-12-013" "REQ-38213-12-015"]
structure BwpParams where
  mu : Nat
  extendedCp : Bool
  startRb : Nat
  numRb : Nat
  bwpId : Nat
  deriving Repr, DecidableEq

/-- Initial DL BWP when `initialDownlinkBWP` is not provided: the contiguous PRBs from the lowest to
the highest PRB of the CORESET of the Type0-PDCCH CSS set, with the SCS and CP of that CORESET.
Otherwise the BWP provided by `initialDownlinkBWP`. -/
@[req "REQ-38213-12-007"]
def initialDlBwp (provided : Option BwpParams) (coreset0 : BwpParams) : BwpParams :=
  match provided with
  | some p => p
  | none => coreset0

/-- First active BWP of a carrier of a primary or secondary cell: the BWP provided by
`firstActiveDownlinkBWP-Id` / `firstActiveUplinkBWP-Id` when present. Clause 12 states no default;
the initial BWP fallback is a modelling convenience for callers and carries no requirement link. -/
def firstActiveBwp (provided : Option Nat) (initial : Nat) : Nat :=
  provided.getD initial

/-- Default DL BWP: `defaultDownlinkBWP-Id` when provided, otherwise the initial DL BWP. -/
@[req "REQ-38213-12-062" "REQ-38213-12-063"]
def defaultDlBwp (provided : Option Nat) (initial : Nat) : Nat :=
  provided.getD initial

/-- With shared spectrum channel access the BWP of `initialUplinkBWP` in
`UplinkConfigCommonSIB` is mapped to a single RB set. -/
@[req "REQ-38213-12-006"]
def initialUlBwpSingleRbSet (numRbSets : Nat) : Bool := numRbSets == 1

/-- Unpaired spectrum: a DL BWP is linked with the UL BWP of the same `BWP-Id`. -/
@[req "REQ-38213-12-017"]
def linkedUlBwp (dlId : Nat) (ulIds : List Nat) : Option Nat :=
  if dlId ∈ ulIds then some dlId else none

/-- Unpaired spectrum: the UE does not expect a configuration in which a DL BWP and an UL BWP
with the same `BWP-Id` have different center frequencies. `centerDl`/`centerUl` are the center
frequencies in kHz. -/
@[req "REQ-38213-12-018"]
def centerFrequencyConfigValid (dlId ulId centerDl centerUl : Nat) : Bool :=
  dlId != ulId || centerDl == centerUl

/-- The UE determines the Type0-PDCCH monitoring occasions in an active DL BWP that is not the
initial DL BWP only if the CORESET bandwidth is within the active DL BWP and the active BWP has
the same SCS and cyclic prefix as the initial DL BWP. -/
@[req "REQ-38213-12-022"]
def type0MonitoredInActiveBwp (active initial : BwpParams) (isInitial : Bool)
    (coresetStartRb coresetNumRb : Nat) : Bool :=
  isInitial ||
    (active.startRb ≤ coresetStartRb && coresetStartRb + coresetNumRb ≤ active.startRb + active.numRb
      && active.mu == initial.mu && active.extendedCp == initial.extendedCp)

/-- The SS/PBCH blocks of `NonCellDefiningSSB` and the SS/PBCH blocks used to obtain SIB1 have the
same QCL properties if they have the same index. -/
@[req "REQ-38213-12-069"]
def ncdSsbSameQcl (idxNcd idxSib1 : Nat) : Bool := idxNcd == idxSib1

/-- The UE does not expect to monitor PDCCH when it performs RRM measurements over a bandwidth
that is not within the active DL BWP. -/
@[req "REQ-38213-12-072"]
def pdcchMonitoringExpected (rrmMeasurementOutsideActiveBwp : Bool) : Bool :=
  !rrmMeasurementOutsideActiveBwp

/-! ### BWP indicator field -/

/-- Activation of the indicated BWP: the BWP indicator field value indexes the configured set. -/
@[req "REQ-38213-12-026" "REQ-38213-12-027" "REQ-38213-12-048"]
def activeBwpAfterIndicator (configured : List Nat) (current indicator : Nat) : Nat :=
  if indicator ∈ configured then indicator else current

/-- Interpretation of an information field of `bits` (MSB first) for a BWP whose DCI format
interpretation needs `required` bits: zeros are prepended when the field is smaller, the
`required` least significant bits are kept when it is larger. -/
@[req "REQ-38213-12-045" "REQ-38213-12-046"]
def adaptField (bits : List Bool) (required : Nat) : List Bool :=
  if bits.length < required then List.replicate (required - bits.length) false ++ bits
  else bits.drop (bits.length - required)

/-- For DCI formats 0_3 and 1_3 the adaptation applies separately to each block of a field. -/
@[req "REQ-38213-12-047"]
def adaptBlocks (blocks : List (List Bool)) (required : Nat) : List (List Bool) :=
  blocks.map (adaptField · required)

/-- A frequency domain resource assignment block is "all zeros" / "all ones". -/
def allZero (b : List Bool) : Bool := b.all (!·)
def allOne (b : List Bool) : Bool := b.all id

/-- Resource allocation type configured for the serving cell. -/
inductive RaType | type0 | type1 | dynamicSwitch
  deriving Repr, DecidableEq

/-- The frequency domain resource assignment block of DCI format 0_3/1_3 is not the special
pattern: not all zeros for type 0, not all ones for type 1, neither for `dynamicSwitch`. -/
@[req "REQ-38213-12-032" "REQ-38213-12-033" "REQ-38213-12-034"]
def fdraNotSpecial (ra : RaType) (block : List Bool) : Bool :=
  match ra with
  | .type0 => !allZero block
  | .type1 => !allOne block
  | .dynamicSwitch => !allZero block && !allOne block

/-- With `useInterlacePUCCH-PUSCH` (DCI format 0_3) the block is not the special pattern when not
all its bits are 1 for `μ = 0`, or not all its bits are 0 for `μ = 1`. -/
def interlaceNotSpecial (mu : Nat) (block : List Bool) : Bool :=
  (mu == 0 && !allOne block) || (mu == 1 && !allZero block)

/-- DCI format 0_3/1_3: the UE applies the BWP indicator for a serving cell only if it is
scheduled on the serving cell, the serving cell has a configured BWP with the indicated index and
the frequency domain resource assignment block is not the special pattern; otherwise the value is
not applied. The `useInterlacePUCCH-PUSCH` alternative of the list of conditions (DCI format 0_3
only) is the input `interlaceAlt`, computed by `interlaceNotSpecial` when that parameter is
provided. -/
@[req "REQ-38213-12-029" "REQ-38213-12-030" "REQ-38213-12-031" "REQ-38213-12-036"]
def bwpIndicatorApplied (scheduled : Bool) (configured : List Nat) (indicator : Nat)
    (ra : RaType) (block : List Bool) (interlaceAlt : Bool := false) : Bool :=
  scheduled && decide (indicator ∈ configured) && (fdraNotSpecial ra block || interlaceAlt)

/-- The UE does not expect to be scheduled on an activated SCell by DCI format 0_3/1_3 when the
DCI indicates the dormant BWP and the resource assignment block is not the special pattern. -/
@[req "REQ-38213-12-037" "REQ-38213-12-038" "REQ-38213-12-039" "REQ-38213-12-040"]
def scheduleOnDormantBwpUnexpected (indicator dormantBwpId : Nat) (ra : RaType)
    (block : List Bool) (interlaceAlt : Bool := false) : Bool :=
  indicator == dormantBwpId && (fdraNotSpecial ra block || interlaceAlt)

/-- Uplink resource allocation Type 2 after a change of SCS or number of RB sets: the MSB bits and
the LSB bits of the field are independently truncated (from the MSBs) or zero padded (prepended). -/
@[req "REQ-38213-12-049" "REQ-38213-12-054"]
def adaptType2 (msbs lsbs : List Bool) (newMsbBits newLsbBits : Nat) : List Bool × List Bool :=
  (adaptField msbs newMsbBits, adaptField lsbs newLsbBits)

/-- `X'`: the number of MSBs after a change from SCS configuration `muOld` to `muNew`: one less from
`μ = 0` to `μ = 1`, one more from `μ = 1` to `μ = 0`, otherwise unchanged. -/
@[req "REQ-38213-12-050" "REQ-38213-12-051"]
def type2MsbBits (x muOld muNew : Nat) : Nat :=
  if muOld == 0 && muNew == 1 then x - 1
  else if muOld == 1 && muNew == 0 then x + 1
  else x

/-- `Y' = ⌈log2 (N (N + 1) / 2)⌉` bits for `N` RB sets of the indicated UL BWP. -/
@[req "REQ-38213-12-053"]
def type2LsbBits (nRbSets : Nat) : Nat := Nat.clog 2 (nRbSets * (nRbSets + 1) / 2)

theorem adaptField_length (bits : List Bool) (r : Nat) : (adaptField bits r).length = r := by
  unfold adaptField
  split
  · simp only [List.length_append, List.length_replicate]; omega
  · simp only [List.length_drop]; omega

/-- A field of the required size is unchanged ("otherwise, the MSBs are unchanged"). -/
@[req "REQ-38213-12-052"]
theorem adaptField_self (bits : List Bool) : adaptField bits bits.length = bits := by
  unfold adaptField; simp

/-- A smaller field is extended by zeros without changing its value. -/
theorem adaptField_prepend (bits : List Bool) (r : Nat) (h : bits.length < r) :
    adaptField bits r = List.replicate (r - bits.length) false ++ bits := by
  unfold adaptField; simp [h]

/-- A larger field keeps its least significant bits. -/
theorem adaptField_suffix (bits : List Bool) (r : Nat) (h : r ≤ bits.length) :
    adaptField bits r = bits.drop (bits.length - r) := by
  unfold adaptField
  have : ¬ bits.length < r := by omega
  simp [this]

theorem adaptBlocks_length (blocks : List (List Bool)) (r : Nat) :
    (adaptBlocks blocks r).length = blocks.length := by
  simp [adaptBlocks]

theorem adaptType2_sizes (m l : List Bool) (a b : Nat) :
    ((adaptType2 m l a b).1.length, (adaptType2 m l a b).2.length) = (a, b) := by
  simp [adaptType2, adaptField_length]

/-- A special frequency domain resource assignment never lets the indicator apply. -/
theorem bwpIndicatorApplied_special_type0 (configured : List Nat) (i : Nat) (blk : List Bool)
    (h : allZero blk = true) : bwpIndicatorApplied true configured i .type0 blk false = false := by
  simp [bwpIndicatorApplied, fdraNotSpecial, h]

/-- The indicator applies only to a configured BWP. -/
theorem bwpIndicatorApplied_configured (s : Bool) (configured : List Nat) (i : Nat) (ra : RaType)
    (blk : List Bool) (h : bwpIndicatorApplied s configured i ra blk = true) : i ∈ configured := by
  unfold bwpIndicatorApplied at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem activeBwpAfterIndicator_mem (configured : List Nat) (cur i : Nat)
    (hc : cur ∈ configured) : activeBwpAfterIndicator configured cur i ∈ configured := by
  unfold activeBwpAfterIndicator; split <;> simp_all

/-! ### BWP switching delay -/

/-- Symbols per slot (normal cyclic prefix). -/
def symbPerSlot : Nat := 14

/-- Absolute symbol index (counted from slot 0) of the start of the interval in which the UE is
not required to receive or transmit after a DCI format with a BWP indicator that changes the
active BWP: from the end of the third symbol of the slot `pdcchSlot` of the PDCCH. -/
@[req "REQ-38213-12-056"]
def dlChangeInterruptionStart (pdcchSlot : Nat) : Nat := pdcchSlot * symbPerSlot + 3

/-- The interval ends at the beginning of the slot `pdcchSlot + k0` indicated by the slot offset
of the time domain resource assignment (for several PDSCH: the offset of the first PDSCH). -/
@[req "REQ-38213-12-056"]
def dlChangeInterruptionEnd (pdcchSlot k0 : Nat) : Nat := (pdcchSlot + k0) * symbPerSlot

/-- The same window for an UL BWP change, ending at the slot of the first PUSCH. -/
@[req "REQ-38213-12-058"]
def ulChangeInterruptionEnd (pdcchSlot k2 : Nat) : Nat := (pdcchSlot + k2) * symbPerSlot

/-- Symbol `s` lies in the window where the UE is not required to receive or transmit. -/
def inInterruption (pdcchSlot k s : Nat) : Bool :=
  decide (dlChangeInterruptionStart pdcchSlot ≤ s) && decide (s < dlChangeInterruptionEnd pdcchSlot k)

/-- The UE does not expect a BWP change DCI whose slot offset is smaller than the delay required
for the change (TS 38.133), in slots. -/
@[req "REQ-38213-12-055"]
def slotOffsetAllowed (slotOffset delaySlots : Nat) : Bool := delaySlots ≤ slotOffset

/-- A BWP change indicated in a PDCCH is expected only if the PDCCH is received within the first
three symbols of a slot (`lastSymbol` is the index of its last symbol). -/
@[req "REQ-38213-12-060"]
def bwpChangeDciPositionOk (lastSymbol : Nat) : Bool := lastSymbol < 3

/-- With two PDCCH receptions linked by `searchSpaceLinkingId` the UE takes the one that ends later
(end given as absolute symbol index). -/
@[req "REQ-38213-12-061"]
def linkedPdcchReference (endA endB : Nat) : Nat := max endA endB

/-- The UE does not expect a BWP change DCI for a scheduled cell in a slot other than the first slot
of the set of slots that overlaps the interval `[a, b]` (slots of the scheduling cell) in which the
UE is not required to receive or transmit because of a BWP change in a different cell. -/
@[req "REQ-38213-12-059"]
def changeDciSlotAllowed (slot a b : Nat) : Bool :=
  !(decide (a ≤ slot) && decide (slot ≤ b)) || slot == a

/-- A zero slot offset leaves no window. -/
theorem inInterruption_zero_offset (pdcchSlot s : Nat) : inInterruption pdcchSlot 0 s = false := by
  unfold inInterruption dlChangeInterruptionStart dlChangeInterruptionEnd
  simp only [Nat.add_zero, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  by_cases h : pdcchSlot * symbPerSlot + 3 ≤ s
  · right; omega
  · left; omega

/-- The window never reaches into the PDCCH symbols before its third symbol. -/
theorem not_inInterruption_before (pdcchSlot k s : Nat) (h : s < pdcchSlot * symbPerSlot + 3) :
    inInterruption pdcchSlot k s = false := by
  unfold inInterruption dlChangeInterruptionStart
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left; omega

/-- A slot offset that is at least the delay ends the interruption window before the first
scheduled slot. -/
theorem interruption_ends_at_slot (pdcchSlot k : Nat) :
    dlChangeInterruptionEnd pdcchSlot k = (pdcchSlot + k) * symbPerSlot := rfl

theorem changeDciSlotAllowed_first (a b : Nat) : changeDciSlotAllowed a a b = true := by
  simp [changeDciSlotAllowed]

theorem changeDciSlotAllowed_outside (slot a b : Nat) (h : b < slot) :
    changeDciSlotAllowed slot a b = true := by
  simp [changeDciSlotAllowed]; omega

/-! ### bwp-InactivityTimer -/

/-- Timer state: remaining ticks when running; a tick is a subframe in FR1 and a half subframe in
FR2. -/
abbrev InactState := Option Nat

/-- Result of one tick: the new state and whether the timer expired in this tick. -/
structure InactStep where
  state : InactState
  expired : Bool
  deriving Repr, DecidableEq

/-- One subframe (FR1) or half subframe (FR2) of a running timer: when no restarting condition of
TS 38.321 was met in the interval the timer is decremented, it expires on reaching 0; when a
restarting condition was met the timer is restarted with the configured value `init`
(TS 38.321). Only the decrement is stated in clause 12; the restart reload and the expiry at 0 are
delegated to TS 38.321 and modelled here for executability. -/
@[req "REQ-38213-12-064"]
def inactivityTick (init : Nat) (restart : Bool) : InactState → InactStep
  | none => { state := none, expired := false }
  | some n =>
    if restart then { state := some init, expired := false }
    else if n ≤ 1 then { state := none, expired := true }
    else { state := some (n - 1), expired := false }

/-- Ticks per millisecond: one subframe in FR1, two half subframes in FR2. -/
def ticksPerMs (fr2 : Bool) : Nat := if fr2 then 2 else 1

/-- Slots per tick for the SCS configuration `mu` of the cell: `2^μ` per subframe in FR1,
`2^(μ-1)` per half subframe in FR2. -/
def slotsPerTick (fr2 : Bool) (mu : Nat) : Nat :=
  if fr2 then 2 ^ mu / 2 else 2 ^ mu

/-- After the timer expires at the end of tick `t`, the UE is not required to receive or transmit
from the beginning of the next subframe (FR1) or half subframe (FR2) until the beginning of the
slot where it can receive or transmit; `delaySlots` is the BWP change delay of TS 38.133.
Returned as the interval `[start, end)` in slots. -/
@[req "REQ-38213-12-065"]
def timerExpiryInterruption (fr2 : Bool) (mu t delaySlots : Nat) : Nat × Nat :=
  let s := (t + 1) * slotsPerTick fr2 mu
  (s, s + delaySlots)

/-- A timer triggered change that expires inside an interval `[busyStart, busyEnd)` (in slots) in
which an active BWP change is being completed (in this or another cell) is delayed to the first
subframe (half subframe) boundary at or after the end of that change. Otherwise the change starts
at the next boundary after the expiry (slot `expirySlot`). -/
@[req "REQ-38213-12-066"]
def timerChangeStart (fr2 : Bool) (mu expirySlot busyStart busyEnd : Nat) : Nat :=
  let p := slotsPerTick fr2 mu
  if busyStart ≤ expirySlot && expirySlot < busyEnd then (busyEnd + p - 1) / p * p
  else (expirySlot / p + 1) * p

/-- A stopped timer stays stopped and never expires. -/
theorem inactivityTick_none (init : Nat) (r : Bool) :
    inactivityTick init r none = { state := none, expired := false } := rfl

/-- Without a restart a running timer of `n` ticks expires after exactly `n` ticks. -/
theorem inactivityTick_expires (init n : Nat) (hn : 1 ≤ n) :
    (inactivityTick init false (some n)).expired = decide (n = 1) := by
  unfold inactivityTick
  by_cases h : n ≤ 1
  · have : n = 1 := by omega
    simp [this]
  · simp [h]; omega

/-- A restart reloads the configured value. -/
theorem inactivityTick_restart (init n : Nat) :
    inactivityTick init true (some n) = { state := some init, expired := false } := by
  simp [inactivityTick]

/-- Timer run of `k` ticks without restarts from `some n`. -/
def runTicks (init : Nat) : Nat → InactState → Bool
  | 0, _ => false
  | k + 1, s =>
    let r := inactivityTick init false s
    if r.expired then true else runTicks init k r.state

/-- A timer started with `n ≥ 1` ticks has expired after `n` ticks without restart. -/
theorem runTicks_expires (init : Nat) : ∀ n : Nat, 1 ≤ n → runTicks init n (some n) = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    by_cases hm : m = 0
    · subst hm; simp [runTicks, inactivityTick]
    · have : ¬ (m + 1 ≤ 1) := by omega
      simp only [runTicks, inactivityTick, this, Bool.false_eq_true, ite_false]
      simp only [Nat.add_sub_cancel]
      exact ih (by omega)

theorem timerChangeStart_ge (fr2 : Bool) (mu e bs be : Nat) (hp : 0 < slotsPerTick fr2 mu)
    (h : bs ≤ e ∧ e < be) : be ≤ timerChangeStart fr2 mu e bs be := by
  unfold timerChangeStart
  dsimp only
  have h' : (decide (bs ≤ e) && decide (e < be)) = true := by simp [h.1, h.2]
  rw [ite_eq_left h']
  generalize slotsPerTick fr2 mu = p at hp ⊢
  have h1 := Nat.div_add_mod (be + p - 1) p
  have h2 := Nat.mod_lt (be + p - 1) hp
  have h3 : (be + p - 1) / p * p = p * ((be + p - 1) / p) := Nat.mul_comm _ _
  omega

end FiveGLean.TS38213.Bwp
