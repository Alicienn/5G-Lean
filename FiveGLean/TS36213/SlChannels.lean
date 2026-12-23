/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.SlPools
import FiveGLean.TS38214.Alloc
import FiveGLean.TS38214.PuschFdra
import Mathlib.Data.Nat.ModEq

/-!
# TS 36.213: sidelink control and shared channel procedures

The PSSCH resources named by SCI format 1 (clause 14.1.1.4C), the channel occupancy limit
(14.1.1.4B), the two selections with retransmission (14.1.1.7), the SCI contents and the PSCCH
resources (clauses 14.2.1 and 14.2.2), and the discovery rules of clause 14.2.4.

The frequency resource location of SCI format 1 is the resource indication value of
TS 36.213 clause 7.1.6.3, which is also the type 1 value of TS 38.214: `TS38214.slEncode`.
-/

namespace FiveGLean.TS36213.Sl

/-! ### PSSCH resources of an SCI format 1 (clause 14.1.1.4C) -/

/-- One PSSCH transmission: pool subframe index, first sub-channel, number of sub-channels. -/
structure PsschTx where
  subframe : Nat
  start : Nat
  len : Nat
deriving DecidableEq, Repr

/-- The PSSCH transmissions named by an SCI format 1 received on PSCCH resource `m` in pool
subframe `n`: `gap` is the time gap field, `ri` the retransmission index and `riv` the
frequency resource location of the other transmission, in a pool of `nSub` sub-channels. -/
@[req "REQ-36213-14.1.1.4C-001"]
def psschOfSci (nSub n m gap : Nat) (ri : Bool) (riv : Nat) : List PsschTx :=
  let (s, l) := TS38214.slDecode nSub riv
  if gap = 0 then [⟨n, m, l⟩]
  else if ri then [⟨n - gap, s, l⟩, ⟨n, m, l⟩]
  else [⟨n, m, l⟩, ⟨n + gap, s, l⟩]

/-- A configured sidelink grant with a retransmission: the initial transmission in pool
subframe `first` on sub-channels `init ..`, the retransmission `gap` subframes later on
sub-channels `other ..`, both `len` sub-channels wide. -/
structure RetxGrant where
  first : Nat
  init : Nat
  gap : Nat
  other : Nat
  len : Nat
deriving DecidableEq, Repr

def RetxGrant.valid (nSub : Nat) (g : RetxGrant) : Prop :=
  0 < g.gap ∧ 1 ≤ g.len ∧ g.init < nSub ∧ g.other < nSub ∧ g.len ≤ nSub - g.init ∧
    g.len ≤ nSub - g.other

def RetxGrant.resources (g : RetxGrant) : List PsschTx :=
  [⟨g.first, g.init, g.len⟩, ⟨g.first + g.gap, g.other, g.len⟩]

/-- Both SCIs of a grant name the same two transmissions: the fields the UE sets in each are
the ones a receiver needs, whichever of the two it decodes. -/
@[req "REQ-36213-14.2.1-016" "REQ-36213-14.2.1-026"]
theorem sci_pair_consistent (nSub : Nat) (g : RetxGrant) (h : g.valid nSub) :
    psschOfSci nSub g.first g.init g.gap false (TS38214.slEncode nSub g.other g.len)
        = g.resources ∧
    psschOfSci nSub (g.first + g.gap) g.other g.gap true (TS38214.slEncode nSub g.init g.len)
        = g.resources := by
  obtain ⟨hg, hl, hi, ho, hli, hlo⟩ := h
  have h0 : g.gap ≠ 0 := by omega
  simp only [psschOfSci, TS38214.slDecode_slEncode nSub g.other g.len ho hl hlo,
    TS38214.slDecode_slEncode nSub g.init g.len hi hl hli, h0, RetxGrant.resources]
  simp

/-- The largest number of the form `2^a 3^b 5^c` not above `b`. -/
def largest235 (b : Nat) : Nat := ((List.range (b + 1)).filter TS38214.is235).max?.getD 0

theorem largest235_le (b : Nat) : largest235 b ≤ b := by
  unfold largest235
  cases h : ((List.range (b + 1)).filter TS38214.is235).max? with
  | none => simp
  | some x =>
    have hx := List.max?_mem h
    rw [List.mem_filter, List.mem_range] at hx
    simp only [Option.getD_some]
    omega

/-- The offset `β` and the number of PSSCH resource blocks on `len` sub-channels of `size`
blocks: two blocks are left to the PSCCH when it is adjacent. -/
def psschOffset (adjacent : Bool) : Nat := if adjacent then 2 else 0

def psschRbCount (adjacent : Bool) (len size : Nat) : Nat :=
  largest235 (len * size - psschOffset adjacent)

/-- The physical resource block numbers of a PSSCH transmission from sub-channel `m`. -/
def psschPrbs (adjacent : Bool) (subStart size m len : Nat) : List Nat :=
  (List.range (psschRbCount adjacent len size)).map fun j =>
    subStart + m * size + j + psschOffset adjacent

/-- The PSSCH stays inside its sub-channels. -/
theorem psschPrbs_within (adjacent : Bool) (subStart size m len : Nat) :
    ∀ p ∈ psschPrbs adjacent subStart size m len,
      subStart + m * size ≤ p ∧ p < subStart + (m + len) * size := by
  intro p hp
  simp only [psschPrbs, List.mem_map, List.mem_range] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  have h := Nat.lt_of_lt_of_le hj (largest235_le (len * size - psschOffset adjacent))
  rw [Nat.add_mul]
  omega

/-! ### Channel occupancy and retransmission selection -/

private theorem le_sum_of_mem (l : List Nat) (x : Nat) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with h | h
    · omega
    · have := ih h; omega

/-- The priority values of the "Priority" field. -/
def priorities : List Nat := List.range' 1 8

/-- With `cr-Limit` configured, the channel occupancy ratio of the priorities `k` and above
(numerically) stays within the limit of `k`, for every `k`. -/
@[req "REQ-36213-14.1.1.4B-001"]
def crWithinLimit (cr limit : Nat → Nat) : Bool :=
  priorities.all fun k => decide (((List.range' k (9 - k)).map cr).sum ≤ limit k)

/-- The limit of a priority value bounds the occupancy of every priority value at or above it. -/
theorem cr_le_of_withinLimit (cr limit : Nat → Nat) (h : crWithinLimit cr limit = true)
    (k i : Nat) (hk : 1 ≤ k) (hki : k ≤ i) (hi : i ≤ 8) : cr i ≤ limit k := by
  have hmem : k ∈ priorities := by
    simp only [priorities, List.mem_range'_1]; omega
  have hsum := of_decide_eq_true (List.all_eq_true.mp h k hmem)
  refine Nat.le_trans (le_sum_of_mem _ _ (List.mem_map_of_mem ?_)) hsum
  rw [List.mem_range'_1]; omega

/-- The offset `k` between the two subframe sets selected for a grant with two HARQ
transmissions: within 15 subframes, not zero and not a multiple of the reservation period. -/
@[req "REQ-36213-14.1.1.7-001"]
def retxOffsetOk (k period : Int) : Prop := -15 ≤ k ∧ k ≤ 15 ∧ k ≠ 0 ∧ k % period ≠ 0

/-- The two sets of periodic subframes never share a subframe. -/
theorem retx_sets_disjoint (n k period j j' : Int) (h : retxOffsetOk k period) :
    n + k + j * period ≠ n + j' * period := by
  intro he
  have hk : k = (j' - j) * period := by rw [Int.sub_mul]; omega
  exact h.2.2.2 (by rw [hk]; exact Int.mul_emod_left _ _)

/-- Frequency hopping of sidelink transmission mode 1. -/
inductive Hopping
  | interSubframe
  | intraAndInterSubframe
deriving DecidableEq, Repr

/-- Only inter-subframe hopping is used. -/
@[req "REQ-36213-14.1.1.2.2-001"]
def mode1HoppingAllowed (h : Hopping) : Bool := h == .interSubframe

/-! ### PSCCH monitoring for scheduling (clause 14.2) -/

inductive SlControlChannel
  | pdcch
  | epdcch
deriving DecidableEq, Repr

inductive SlSearchSpace
  | commonByCrnti
  | ueSpecificByCrnti
deriving DecidableEq, Repr

/-- Tables 14.2-1 and 14.2-2: where DCI formats 5 and 5A are looked for. -/
@[req "REQ-36213-14.2-001" "REQ-36213-14.2-002"]
def dci5SearchSpaces : SlControlChannel → List SlSearchSpace
  | .pdcch => [.commonByCrnti, .ueSpecificByCrnti]
  | .epdcch => [.ueSpecificByCrnti]

/-! ### PSCCH of transmission modes 1 and 2 (clause 14.2.1) -/

/-- The two transmissions `(resource block, subframe)` of PSCCH resource `n` in a pool of
`m` resource blocks and `l` subframes (clause 14.2.1.1). -/
@[req "REQ-36213-14.2.1-001"]
def psccMode1 (m l n : Nat) : (Nat × Nat) × (Nat × Nat) :=
  ((n / l, n % l), (n / l + m / 2, (n + 1 + n / l % (l - 1)) % l))

/-- The two transmissions use different halves of the pool and different subframes. -/
theorem psccMode1_distinct (m l n : Nat) (hl : 2 ≤ l) (hn : n < m / 2 * l) :
    (psccMode1 m l n).1.1 < (psccMode1 m l n).2.1 ∧
      (psccMode1 m l n).1.2 ≠ (psccMode1 m l n).2.2 := by
  have hm : 0 < m / 2 := by
    rcases Nat.eq_zero_or_pos (m / 2) with h | h
    · simp [h] at hn
    · exact h
  refine ⟨by simp only [psccMode1]; omega, ?_⟩
  simp only [psccMode1]
  intro he
  have hx : n / l % (l - 1) < l - 1 := Nat.mod_lt _ (by omega)
  have h1 : (n + (1 + n / l % (l - 1))) % l = n % l := by
    rw [← Nat.add_assoc]; exact he.symm
  have h2 : (1 + n / l % (l - 1)) % l = 0 := by
    have := Nat.sub_mod_eq_zero_of_mod_eq h1
    rwa [Nat.add_sub_cancel_left] at this
  rw [Nat.mod_eq_of_lt (by omega)] at h2
  omega

/-- The second transmissions of different resources do not collide. -/
theorem psccMode1_second_injective (m l n n' : Nat)
    (h : (psccMode1 m l n).2 = (psccMode1 m l n').2) : n = n' := by
  simp only [psccMode1, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hq : n / l = n' / l := by omega
  rw [← hq, Nat.add_assoc, Nat.add_assoc] at h2
  have hr : n % l = n' % l := Nat.ModEq.add_right_cancel' _ h2
  have a := Nat.div_add_mod n l
  have b := Nat.div_add_mod n' l
  rw [hq, hr] at a
  omega

/-- Two resources that collide in time at both transmissions have first resource blocks that
agree modulo `l - 1`: the second transmission separates the others, which helps half-duplex
receivers. -/
theorem psccMode1_half_duplex (m l n n' : Nat) (hl : 2 ≤ l)
    (h1 : (psccMode1 m l n).1.2 = (psccMode1 m l n').1.2)
    (h2 : (psccMode1 m l n).2.2 = (psccMode1 m l n').2.2) :
    n / l % (l - 1) = n' / l % (l - 1) := by
  simp only [psccMode1] at h1 h2
  have x : n / l % (l - 1) < l - 1 := Nat.mod_lt _ (by omega)
  have y : n' / l % (l - 1) < l - 1 := Nat.mod_lt _ (by omega)
  have e : ∀ a b : Nat, (a + 1 + b) % l = (a % l + (1 + b)) % l := fun a b => by
    rw [Nat.add_assoc, Nat.mod_add_mod]
  rw [e n, e n', h1] at h2
  have h3 := Nat.ModEq.add_left_cancel' _ h2
  unfold Nat.ModEq at h3
  rw [Nat.mod_eq_of_lt (a := 1 + n / l % (l - 1)) (b := l) (by omega),
    Nat.mod_eq_of_lt (a := 1 + n' / l % (l - 1)) (b := l) (by omega)] at h3
  omega

/-- The eleven-bit timing advance indication: `⌊N_TA / 16⌋` in mode 1, zero in mode 2. -/
@[req "REQ-36213-14.2.1-007" "REQ-36213-14.2.1-008"]
def timingAdvanceIndication (mode2 : Bool) (nTa : Nat) : Nat :=
  if mode2 then 0 else nTa / 16

/-- The indication fits its eleven bits for every timing advance of the cell (up to
`1282 · 16`). -/
theorem timingAdvanceIndication_lt (mode2 : Bool) (nTa : Nat) (h : nTa ≤ 1282 * 16) :
    timingAdvanceIndication mode2 nTa < 2 ^ 11 := by
  unfold timingAdvanceIndication; split <;> omega

/-- The fields of a configured sidelink grant copied into SCI format 0. -/
structure Sci0Grant where
  hoppingFlag : Bool
  rbAssignment : Nat
  timeResourcePattern : Nat
deriving DecidableEq, Repr

structure Sci0 where
  mcs : Nat
  grant : Sci0Grant
  timingAdvance : Nat
deriving DecidableEq, Repr

/-- The contents of SCI format 0: the configured `mcs-r12` when there is one (otherwise the
UE chooses), the grant fields and the timing advance indication. -/
@[req "REQ-36213-14.2.1-002" "REQ-36213-14.2.1-003" "REQ-36213-14.2.1-004"
  "REQ-36213-14.2.1-005"]
def sci0 (mode2 : Bool) (mcsR12 : Option Nat) (chosenMcs : Nat) (g : Sci0Grant)
    (nTa : Nat) : Sci0 :=
  ⟨mcsR12.getD chosenMcs, g, timingAdvanceIndication mode2 nTa⟩

@[req "REQ-36213-14.2.1-006"]
theorem sci0_grant_fields (mode2 : Bool) (mcsR12 : Option Nat) (chosen : Nat) (g : Sci0Grant)
    (nTa : Nat) : (sci0 mode2 mcsR12 chosen g nTa).grant = g := rfl

/-! ### SCI format 1 of transmission modes 3 and 4 -/

/-- SCI format 1 goes on two resource blocks per slot in every subframe of the PSSCH: the
PSCCH resource starting at sub-channel `m`. -/
@[req "REQ-36213-14.2.1-009" "REQ-36213-14.2.1-010" "REQ-36213-14.2.1-020"
  "REQ-36213-14.2.1-021"]
def sci1Allocation (adjacent : Bool) (subStart size psccStart : Nat) (txs : List PsschTx) :
    List (Nat × List Nat) :=
  txs.map fun t => (t.subframe, (List.range 2).map fun j =>
    psccPrb adjacent subStart size psccStart t.start j)

/-- One subframe and two resource blocks for each PSSCH transmission. -/
@[req "REQ-36213-14.2.1-018" "REQ-36213-14.2.1-028"]
theorem sci1Allocation_shape (adjacent : Bool) (subStart size psccStart : Nat)
    (txs : List PsschTx) :
    (sci1Allocation adjacent subStart size psccStart txs).map (·.1) = txs.map (·.subframe) ∧
      ∀ a ∈ sci1Allocation adjacent subStart size psccStart txs, a.2.length = 2 := by
  refine ⟨by simp [sci1Allocation, Function.comp_def], ?_⟩
  intro a ha
  simp only [sci1Allocation, List.mem_map] at ha
  obtain ⟨t, _, rfl⟩ := ha
  simp

/-- The "Priority" value of a transport block: the highest priority among those of its data,
which is the smallest number. -/
@[req "REQ-36213-14.2.1-014" "REQ-36213-14.2.1-024"]
def tbPriority (prios : List Nat) : Nat := prios.min?.getD 8

/-- The three-bit "Priority" field: `000` is priority 1. -/
@[req "REQ-36213-14.2.1-015" "REQ-36213-14.2.1-025"]
def priorityField (p : Nat) : Nat := p - 1

def priorityOfField (f : Nat) : Nat := f + 1

theorem priorityOfField_field (p : Nat) (h : 1 ≤ p) : priorityOfField (priorityField p) = p := by
  unfold priorityOfField priorityField; omega

theorem priorityField_lt (p : Nat) (h : 1 ≤ p) (h8 : p ≤ 8) : priorityField p < 2 ^ 3 := by
  unfold priorityField; omega

/-- Table 14.2.1-2: the "Resource reservation" field for the reservation interval in ms given
by higher layers (`0` when the resource is not kept); `X` is the interval divided by 100. -/
@[req "REQ-36213-14.2.1-017" "REQ-36213-14.2.1-027"]
def reservationField? (ms : Nat) : Option Nat :=
  if ms = 0 then some 0
  else if ms = 50 then some 11
  else if ms = 20 then some 12
  else if ms % 100 = 0 ∧ ms ≤ 1000 then some (ms / 100)
  else none

/-- The interval in ms read from the field; `1101` to `1111` are reserved. -/
def reservationMs? (f : Nat) : Option Nat :=
  if f ≤ 10 then some (100 * f)
  else if f = 11 then some 50
  else if f = 12 then some 20
  else none

theorem reservation_roundtrip (ms f : Nat) (h : reservationField? ms = some f) :
    reservationMs? f = some ms := by
  unfold reservationField? at h
  split at h
  · cases h; subst ms; rfl
  split at h
  · cases h; subst ms; rfl
  split at h
  · cases h; subst ms; rfl
  split at h
  · rename_i hm
    cases h
    unfold reservationMs?
    rw [ite_eq_left (by omega)]
    exact congrArg some (by omega)
  · cases h

/-- The cyclic shifts of the PSCCH DM-RS, one of which the UE draws at random. -/
@[req "REQ-36213-14.2.1-019" "REQ-36213-14.2.1-029"]
def psccCyclicShift (draw : Fin 4) : Nat := 3 * draw.val

theorem psccCyclicShift_mem (d : Fin 4) : psccCyclicShift d ∈ [0, 3, 6, 9] := by
  revert d; decide

/-- The contents of SCI format 1. -/
structure Sci1 where
  priority : Nat
  reservation : Nat
  riv : Nat
  gap : Nat
  retxIndex : Bool
  mcs : Nat
  reserved : Nat
deriving DecidableEq, Repr

/-- SCI format 1 built by the UE: the MCS of higher layers, the priority of the transport
block, the reservation field and the resource fields of the grant. -/
@[req "REQ-36213-14.2.1-012" "REQ-36213-14.2.1-013" "REQ-36213-14.2.1-022"
  "REQ-36213-14.2.1-023"]
def sci1 (mcs : Nat) (prios : List Nat) (reservation riv gap : Nat) (retx : Bool) : Sci1 :=
  ⟨priorityField (tbPriority prios), reservation, riv, gap, retx, mcs, 0⟩

/-- An SPS activation or release by DCI format 5A concerns only the SPS configuration named
by the SL SPS configuration index field. -/
@[req "REQ-36213-14.2.1-011"]
def applySlSps (active : Nat → Bool) (index : Nat) (activate : Bool) : Nat → Bool :=
  fun i => if i = index then activate else active i

theorem applySlSps_other (active : Nat → Bool) (index i : Nat) (b : Bool) (h : i ≠ index) :
    applySlSps active index b i = active i := by
  simp [applySlSps, h]

/-! ### Receiving the PSCCH (clause 14.2.2) -/

/-- Modes 1 and 2: a decoded SCI format 0 is taken if its group destination ID is one that
higher layers gave. -/
@[req "REQ-36213-14.2.2-001" "REQ-36213-14.2.2-002"]
def takesSci0 (groupIds : List Nat) (destination : Nat) : Bool := groupIds.contains destination

/-- Modes 3 and 4: every configured PSCCH resource is tried. -/
@[req "REQ-36213-14.2.2-003" "REQ-36213-14.2.2-005"]
def attemptedResources (configured : List (List Nat)) : List Nat := configured.flatten

/-- What a receiver reads of SCI format 1: everything but the reserved bits. -/
@[req "REQ-36213-14.2.2-004" "REQ-36213-14.2.2-006"]
def Sci1.content (s : Sci1) : Nat × Nat × Nat × Nat × Bool × Nat :=
  (s.priority, s.reservation, s.riv, s.gap, s.retxIndex, s.mcs)

/-- No value of the reserved bits changes what is read. -/
theorem Sci1.content_reserved (s : Sci1) (r : Nat) :
    { s with reserved := r }.content = s.content := rfl

/-! ### Discovery (clause 14.2.4) -/

inductive DiscoveryType
  | type1
  | type2B
deriving DecidableEq, Repr

/-- In a subframe with a PSDCH transmission of discovery type 2B, those of type 1 are
dropped. -/
@[req "REQ-36213-14.2.4-002"]
def keptPsdch (txs : List DiscoveryType) : List DiscoveryType :=
  if txs.contains .type2B then txs.filter (· != .type1) else txs

theorem keptPsdch_no_type1 (txs : List DiscoveryType) (h : .type2B ∈ txs) :
    .type1 ∉ keptPsdch txs := by
  simp [keptPsdch, h]

/-- The reference synchronization window: a signal of the cell is within `±w` ms of the
resource indicated by higher layers, for both the synchronization signals (`w1`) and the
PSDCH (`w2`). -/
@[req "REQ-36213-14.2.4-005" "REQ-36213-14.2.4-006"]
def inSyncWindow (w : Nat) (indicated received : Int) : Prop :=
  indicated - w ≤ received ∧ received ≤ indicated + w

end FiveGLean.TS36213.Sl
