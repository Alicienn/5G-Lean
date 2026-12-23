/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import Mathlib.Data.List.Nodup
import FiveGLean.TS36213.Common

/-!
# TS 36.213 clause 8.2: sounding reference signal configuration and triggering

Trigger types, the parameter sets used by each, SRS request fields, the periodicity and offset
tables 8.2-1 to 8.2-6, the subframe in which a triggered SRS starts and the antenna that
transmits it.
-/

namespace FiveGLean.TS36213.Srs

/-! ### Trigger types and DCI formats -/

/-- Periodic SRS (type 0) and the two aperiodic types. -/
inductive Trigger where
  | type0
  | type1
  | type2
deriving DecidableEq, Repr

/-- The duplex mode of the serving cell. -/
inductive Duplex where
  | fdd
  | tdd
  | laa
deriving DecidableEq, Repr

/-- The DCI formats that can carry an SRS request. -/
inductive SrsDci where
  | f0 | f0A | f0B | f4 | f4A | f4B | f1A | f6_0A | f6_1A | f2B | f2C | f2D | f3B
  | f7_0A | f7_0B | f7_1E | f7_1F | f7_1G
deriving DecidableEq, Repr

/-- The formats of 7-0/7-1, which need the capability and the trigger configuration. -/
def SrsDci.isSlot : SrsDci → Bool
  | .f7_0A | .f7_0B | .f7_1E | .f7_1F | .f7_1G => true
  | _ => false

/-- Whether a DCI format triggers SRS of type 1 (`capable`: the UE is configured for and
supports SRS triggering by format 7). -/
@[req "REQ-36213-8.2-004"]
def triggersType1 (d : Duplex) (capable : Bool) (f : SrsDci) : Bool :=
  match f with
  | .f0 | .f0A | .f0B | .f4 | .f4A | .f4B | .f1A | .f6_0A | .f6_1A => true
  | .f2B | .f2C | .f2D | .f3B => d != .fdd
  | _ => d == .tdd && capable

/-- Whether a DCI format triggers SRS of type 2. -/
@[req "REQ-36213-8.2-005"]
def triggersType2 (d : Duplex) (capable : Bool) (f : SrsDci) : Bool :=
  match f with
  | .f0 | .f4 | .f1A => d != .laa
  | .f2B | .f2C | .f2D | .f3B => d == .tdd
  | .f7_0A | .f7_0B | .f7_1E | .f7_1F | .f7_1G => d == .tdd && capable
  | _ => false

/-- Every format of type 2 also carries type 1, except on a LAA SCell where type 2 does not
exist. -/
theorem triggersType2_imp_type1 (d : Duplex) (c : Bool) (f : SrsDci)
    (h : triggersType2 d c f = true) : triggersType1 d c f = true := by
  cases d <;> cases f <;> cases c <;> simp_all [triggersType1, triggersType2]

/-- SRS of each type: by higher layers, or by a DCI. -/
@[req "REQ-36213-8.2-002" "REQ-36213-8.2-003"]
def triggeredBy (t : Trigger) (d : Duplex) (capable : Bool) : Option SrsDci → Bool
  | none => t == .type0
  | some f => match t with
    | .type0 => false
    | .type1 => triggersType1 d capable f
    | .type2 => triggersType2 d capable f

/-! ### Parameter sets -/

/-- The RRC SRS configurations. -/
inductive Config where
  | dedicated
  | dedicatedUpPtsExt
  | aperiodic
  | aperiodicUpPtsExt
  | dedicatedAdd
deriving DecidableEq, Repr

/-- The configuration whose parameters apply to a trigger type: the `UpPTsExt` one when
configured. -/
@[req "REQ-36213-8.2-011" "REQ-36213-8.2-015" "REQ-36213-8.2-016" "REQ-36213-8.2-017"]
def configUsed (t : Trigger) (upPtsExt : Bool) : Config :=
  match t with
  | .type0 => if upPtsExt then .dedicatedUpPtsExt else .dedicated
  | .type1 => if upPtsExt then .aperiodicUpPtsExt else .aperiodic
  | .type2 => .dedicatedAdd

/-- With several configurations of a type, each one is used. -/
@[req "REQ-36213-8.2-012" "REQ-36213-8.2-013" "REQ-36213-8.2-014"]
def allConfigs (t : Trigger) (upPtsExt : Bool) (n : Nat) : List (Config × Nat) :=
  (List.range n).map (configUsed t upPtsExt, ·)

/-- Each configuration index appears once. -/
theorem allConfigs_nodup (t : Trigger) (b : Bool) (n : Nat) : (allConfigs t b n).Nodup := by
  unfold allConfigs
  exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) List.nodup_range

/-- The primary or secondary PUCCH group, to each of which clause 8.2 applies separately. -/
@[req "REQ-36213-8.2-001"]
def pucchGroups (pucchSCell : Bool) : List Nat := if pucchSCell then [0, 1] else [0]

/-- With the short special subframe pattern `ssp10` the special subframe configuration used for
`k_SRS` is the one without suffix. -/
@[req "REQ-36213-8.2-010"]
def specialConfigForSrs (ssp10 : Bool) (suffixed unsuffixed : Nat) : Nat :=
  if ssp10 then unsuffixed else suffixed

/-! ### SRS request fields -/

/-- Table 8.1-1: the parameter set of a 2-bit request in formats 4/4A/4B/7-0B and 3B. -/
def requestSet (v : Fin 4) : Option (Fin 3) :=
  match v with
  | 0 => none
  | 1 => some 0
  | 2 => some 1
  | 3 => some 2

/-- Table 8.2-0B: the offset `l` of the timing offset field of a LAA SCell (formats
1A/2B/2C/2D); 0 triggers nothing. -/
def timingOffset (v : Fin 8) : Option Nat := if v.val = 0 then none else some v.val

/-- A format without the 2-bit field, and 3B with at most five cells: whether the field has one
or two bits. -/
def format3BBits (cells : Nat) (configApDciFormat4 : Bool) : Nat :=
  if 5 < cells ∨ configApDciFormat4 then 2 else 1

/-- With more than five TDD cells without PUSCH, value `'00'` triggers no SRS, yet the power
control commands of format 3B still apply. -/
@[req "REQ-36213-8.2-023"]
def format3BEffect (v : Fin 4) : Bool × Bool := (v.val != 0, true)

/-- DCI format 3B carries a request field for a TDD cell without PUSCH when `fieldTypeFormat3B`
is 3 or 4. -/
@[req "REQ-36213-8.2-022"]
def format3BHasRequest (fieldType : Nat) : Bool := fieldType == 3 || fieldType == 4

/-- Higher layer configuration of SRS parameters for the DCI formats. -/
structure ApConfigured where
  format0 : Bool
  format1a2b2c : Bool
  slotTrigger : Bool

/-- The number of SRS request bits in a format of a non-LAA cell: 6-0A/6-1A always have one,
reserved without parameters. -/
@[req "REQ-36213-8.2-018" "REQ-36213-8.2-019" "REQ-36213-8.2-020" "REQ-36213-8.2-021"]
def requestBits (d : Duplex) (c : ApConfigured) : SrsDci → Nat
  | .f6_0A | .f6_1A => 1
  | .f0 | .f1A => if c.format0 || c.format1a2b2c then 1 else 0
  | .f2B | .f2C | .f2D => if d == .tdd && c.format1a2b2c then 1 else 0
  | .f7_0A => if d == .tdd && c.format0 && c.slotTrigger then 1 else 0
  | .f7_1E | .f7_1F | .f7_1G => if d == .tdd && c.format1a2b2c && c.slotTrigger then 1 else 0
  | _ => 0

/-! ### Antenna ports -/

/-- The numbers of SRS antenna ports: up to 4, by transmission mode of the PUSCH. -/
@[req "REQ-36213-8.2-024"]
def portsAllowed (puschTm2 : Bool) (puschPorts np : Nat) : Bool :=
  if puschTm2 then
    if puschPorts = 2 then np ∈ [0, 1, 2]
    else if puschPorts = 4 then np ∈ [0, 1, 4] else np ∈ [0, 1, 2, 4]
  else np ∈ [0, 1, 2, 4]

/-- All configured ports of an SRS transmission are sent in one SC-FDMA symbol: the symbols of
the ports of a transmission are equal. -/
@[req "REQ-36213-8.2-025"]
def portsInOneSymbol (symbolOfPort : List Nat) : Bool :=
  symbolOfPort.all fun s => symbolOfPort.head? == some s

/-! ### Periodicity and subframe offset -/

/-- Tables 8.2-1 (FDD, type 0) and 8.2-4 (FDD, type 1): periodicity and offset of `I_SRS`. -/
def fddPeriodRows (t : Trigger) : List (Nat × Nat × Nat) :=
  if t = .type0 then
    [(0, 1, 2), (2, 6, 5), (7, 16, 10), (17, 36, 20), (37, 76, 40), (77, 156, 80),
      (157, 316, 160), (317, 636, 320)]
  else [(0, 1, 2), (2, 6, 5), (7, 16, 10)]

/-- `(T_SRS, T_offset)` of an FDD configuration index. -/
def fddConfig (t : Trigger) (i : Nat) : Option (Nat × Nat) :=
  ((fddPeriodRows t).find? fun r => decide (r.1 ≤ i) && decide (i ≤ r.2.1)).map fun r =>
    (r.2.2, i - r.1)

/-- Every FDD type 0 index below 637 gives an offset below its periodicity, and every
periodicity and offset is given by exactly one index. -/
theorem fddConfig_type0 :
    (∀ i < 637, (fddConfig .type0 i).any (fun r => decide (r.2 < r.1)) = true) ∧
      ((List.range 637).filterMap (fddConfig .type0)).Nodup ∧
      ((List.range 637).filterMap (fddConfig .type0)).length =
        2 + 5 + 10 + 20 + 40 + 80 + 160 + 320 := by
  decide +kernel

/-- The offset pairs of a periodicity of 2 ms in TDD, in the order of Table 8.2-2; type 1/2
(Table 8.2-5) omits the first one, its index 0 being reserved. -/
def tddPairs : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- Table 8.2-2 lists every pair of the five uplink positions of a half frame once. -/
theorem tddPairs_all : ∀ a < 5, ∀ b < 5, a < b → tddPairs.count (a, b) = 1 := by
  decide

/-- `(T_SRS, offsets)` of a TDD configuration index (Tables 8.2-2 and 8.2-5). -/
def tddConfig (t : Trigger) (i : Nat) : Option (Nat × List Nat) :=
  if i < 10 then
    if t ≠ .type0 ∧ i = 0 then none
    else tddPairs[i]?.map fun p => (2, [p.1, p.2])
  else
    let rows : List (Nat × Nat × Nat) :=
      if t = .type0 then
        [(10, 14, 5), (15, 24, 10), (25, 44, 20), (45, 84, 40), (85, 164, 80), (165, 324, 160),
          (325, 644, 320)]
      else [(10, 14, 5), (15, 24, 10)]
    (rows.find? fun r => decide (r.1 ≤ i) && decide (i ≤ r.2.1)).map fun r => (r.2.2, [i - r.1])

/-- The reserved indices: from 645 for type 0, index 0 and from 25 for type 1/2 in TDD. -/
theorem tddConfig_reserved : (∀ i < 700, ((tddConfig .type0 i).isSome = true ↔ i < 645)) ∧
    (∀ i < 40, ((tddConfig .type1 i).isSome = true ↔ 0 < i ∧ i < 25)) := by
  decide +kernel

/-- Table 8.2-3 (and 8.2-6 with additional UpPTS symbols): `k_SRS` of UpPTS symbol `s` of
special subframe `n` with `len` UpPTS symbols, or of uplink subframe `n`. -/
def kSrs (n s len : Nat) : Option Nat :=
  if n = 1 ∨ n = 6 then
    let base := if n = 1 then 0 else 5
    if len = 1 then if s = 0 then some (base + 1) else none
    else if s < len ∧ len ≤ 4 then some (base + s) else none
  else if n ∈ [2, 3, 4, 7, 8, 9] then some n else none

/-- With two additional symbol rows (Table 8.2-6, length 2), the symbols take `k_SRS` 2, 3 and
7, 8. -/
def kSrsExt2 (n s : Nat) : Option Nat :=
  if n = 1 ∧ s < 2 then some (2 + s) else if n = 6 ∧ s < 2 then some (7 + s) else none

/-- Whether an SRS instance of periodicity `p > 2` and offset `o` falls in `(n_f, k_SRS)`. -/
def periodicInstance (nf k p o : Nat) : Bool := (10 * nf + k + p - o % p) % p == 0

/-- Within a periodicity of `p` consecutive subframes there is exactly one instance. -/
theorem periodicInstance_once (p o : Nat) (h : o < p) (start : Nat) (hp : p ∣ 10) :
    ((List.range' start p).filter fun t => periodicInstance (t / 10) (t % 10) p o).length = 1 := by
  have hpos : 0 < p := by omega
  have hp10 : p ≤ 10 := Nat.le_of_dvd (by decide) hp
  have key : ∀ t, periodicInstance (t / 10) (t % 10) p o = (t % p == o) := by
    intro t
    unfold periodicInstance
    rw [Nat.mod_eq_of_lt h]
    rw [show 10 * (t / 10) + t % 10 = t by omega]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    have h1 := Nat.div_add_mod t p
    have h2 := Nat.mod_lt t hpos
    have : (t + p - o) % p = (t % p + (p - o)) % p := by
      rw [Nat.mod_add_mod, show t + p - o = t + (p - o) by omega]
    rw [this]
    by_cases hc : t % p < o
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [show t % p + (p - o) = (t % p - o) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
  rw [List.filter_congr (fun t _ => key t)]
  have shift : ∀ s, ((List.range' s p).filter fun t => t % p == o).length = 1 := by
    intro s
    induction s with
    | zero =>
      rw [← List.range_eq_range']
      have : (List.range p).filter (fun t => t % p == o) = (List.range p).filter (· == o) :=
        List.filter_congr fun t ht => by rw [Nat.mod_eq_of_lt (List.mem_range.mp ht)]
      rw [this, List.filter_beq, List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr h)]
      rfl
    | succ s ih =>
      have hstep : List.range' s (p + 1) = s :: List.range' (s + 1) p := by
        rw [List.range'_succ]
      have hend : List.range' s (p + 1) = List.range' s p ++ [s + p] := by
        rw [List.range'_concat, Nat.one_mul]
      have h3 := congrArg (fun l => (l.filter fun t => t % p == o).length) (hstep.symm.trans hend)
      simp only [List.filter_cons, List.filter_append, List.filter_nil, List.length_append,
        Nat.add_mod_right] at h3
      split at h3 <;> simp only [List.length_cons, List.length_nil] at h3 <;> omega
  exact shift start

/-! ### Triggered transmission -/

/-- The smallest delay `k_p` from the positive request to a type 1/2 transmission: 2 for slots
with format 7, 3 with short processing time, else 4. -/
def minDelay (slot7 shortProcessing : Bool) : Nat :=
  if slot7 then 2 else if shortProcessing then 3 else 4

/-- The first subframe `n + k`, `k ≥ k_p`, among the configured SRS instances. -/
@[req "REQ-36213-8.2-055" "REQ-36213-8.2-058"]
def firstInstance (instance_ : Nat → Bool) (n kp horizon : Nat) : Option Nat :=
  (List.range' (n + kp) horizon).find? instance_

/-- The chosen subframe is an SRS instance at least `k_p` after the request, and there is none
in between. -/
theorem firstInstance_spec (inst : Nat → Bool) (n kp h m : Nat)
    (hm : firstInstance inst n kp h = some m) :
    inst m = true ∧ n + kp ≤ m ∧ ∀ j, n + kp ≤ j → j < m → inst j = false := by
  unfold firstInstance at hm
  rw [List.find?_range'_eq_some] at hm
  obtain ⟨h1, h2, h3⟩ := hm
  refine ⟨h1, ?_, fun j hj hjm => ?_⟩
  · simp only [List.mem_range'_1] at h2
    omega
  · simpa using h3 j hj hjm

/-- With `soundingRS-FlexibleTiming-r14`, a type 1 SRS colliding with HARQ-ACK moves by
`l = max(5, T_SRS,1)` subframes. -/
@[req "REQ-36213-8.2-056"]
def flexibleTiming (first period : Nat) (collides : Bool) : Nat :=
  if collides then first + max 5 period else first

/-- A request for a cell without carrier indicator field triggers on the scheduled cell; with it,
on the cell the field points to. -/
@[req "REQ-36213-8.2-053" "REQ-36213-8.2-054"]
def triggeredCell (cif : Option Nat) (scheduledCell : Nat) : Nat := cif.getD scheduledCell

/-- A LAA SCell starts the SRS in subframe `n + k`, after its channel access procedure. -/
@[req "REQ-36213-8.2-057"]
def laaTrigger (n k : Nat) (channelAccessOk : Bool) : Option Nat :=
  if channelAccessOk then some (n + k) else none

/-! ### The transmitting antenna with two antennas -/

/-- The antenna of the `n`-th SRS with frequency hopping over `K` sub-bands. -/
def srsAntenna (k n : Nat) : Nat :=
  if k % 2 = 0 then (n + n / 2 + (if k % 4 = 0 then 1 else 0) * (n / k)) % 2 else n % 2

/-- With hopping, both antennas sound every sub-band within `2K` transmissions, for every number
of sub-bands up to 24. -/
theorem srsAntenna_covers : ∀ k < 25, 0 < k → (k % 2 = 0) →
    ((List.range (2 * k)).map fun n => (n % k, srsAntenna k n)).Nodup := by
  decide +kernel

end FiveGLean.TS36213.Srs
