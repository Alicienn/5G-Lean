/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36213.PucchResource
import FiveGLean.TS36213.HarqAckTdd
import FiveGLean.TS36213.SpsValidation

/-!
# TS 36.213 clause 10.1.3: TDD HARQ-ACK feedback of one serving cell

Clauses 10.1.3 and 10.1.3.1: the downlink association sets of Tables 10.1.3.1-1 to -1E, the
acknowledgement resource offsets of Tables 10.1.3.1-2 and -3, the PUCCH resources derived from
PDCCH, EPDCCH and MPDCCH assignments, and the channel selection tables 10.1.3-2 to -7.

The association sets are checked against the TDD configurations: every downlink or special
subframe (or slot) is acknowledged exactly once, and the eIMTA sets of Table 10.1.3.1-1A are
exactly the difference between the reference configuration and the configured one.
-/

namespace FiveGLean.TS36213.Pucch

open FiveGLean.TS36213.HarqAck (ulDlConfig isUplink SubframeKind)

/-! ### Downlink association sets -/

/-- Table 10.1.3.1-1: the rows of the downlink association set `K`, per uplink subframe. -/
def assocRow : Fin 7 → List (Nat × List Nat)
  | 0 => [(2, [6]), (4, [4]), (7, [6]), (9, [4])]
  | 1 => [(2, [7, 6]), (3, [4]), (7, [7, 6]), (8, [4])]
  | 2 => [(2, [8, 7, 4, 6]), (7, [8, 7, 4, 6])]
  | 3 => [(2, [7, 6, 11]), (3, [6, 5]), (4, [5, 4])]
  | 4 => [(2, [12, 8, 7, 11]), (3, [6, 5, 4, 7])]
  | 5 => [(2, [13, 12, 9, 8, 7, 5, 4, 11, 6])]
  | 6 => [(2, [7]), (3, [7]), (4, [5]), (7, [7]), (8, [7])]

/-- The set `K` of uplink subframe `n` of a radio frame. -/
def assocSet (c : Fin 7) (n : Nat) : List Nat := ((assocRow c).lookup n).getD []

/-- The downlink and special subframes of a TDD configuration. -/
def dlSubframes (c : Fin 7) : List Nat := (List.range 10).filter fun n => !isUplink c n

/-- The subframes (of some radio frame) acknowledged in the uplink subframes of one radio
frame. -/
def targets (table : Nat → List Nat) : List Nat :=
  (List.range 10).flatMap fun n => (table n).map fun k => (n + 20 - k) % 10

/-- Every downlink and special subframe is acknowledged exactly once, and nothing else is. -/
theorem assocSet_covers : ∀ c : Fin 7, (targets (assocSet c)).Perm (dlSubframes c) := by
  decide +kernel

/-- Acknowledgements are sent in uplink subframes, at least 4 subframes later. -/
theorem assocSet_uplink :
    ∀ c : Fin 7, ∀ n < 10, ∀ k ∈ assocSet c n, 4 ≤ k ∧ isUplink c n = true := by
  decide +kernel

/-- Table 10.1.3.1-1A: the eIMTA set `K^A` for a reference configuration and the configured
`subframeAssignment`. -/
def eimtaRow : Nat → Nat → List (Nat × List Nat)
  | 2, 0 => [(2, [7, 8, 4]), (7, [7, 8, 4])]
  | 2, 1 => [(2, [8, 4]), (7, [8, 4])]
  | 2, 6 => [(2, [6, 8, 4]), (7, [8, 6, 4])]
  | 4, 0 => [(2, [12, 7, 11, 8]), (3, [7, 4, 5, 6])]
  | 4, 1 => [(2, [12, 8, 11]), (3, [7, 5, 6])]
  | 4, 3 => [(2, [12, 8]), (3, [4, 7])]
  | 4, 6 => [(2, [12, 11, 8]), (3, [4, 5, 6])]
  | 5, 0 => [(2, [12, 7, 11, 13, 8, 4, 9, 5])]
  | 5, 1 => [(2, [13, 12, 8, 11, 4, 9, 5])]
  | 5, 2 => [(2, [13, 12, 9, 11, 5])]
  | 5, 3 => [(2, [13, 12, 5, 4, 8, 9])]
  | 5, 4 => [(2, [13, 5, 4, 6, 9])]
  | 5, 6 => [(2, [13, 12, 11, 6, 8, 4, 9, 5])]
  | _, _ => []

/-- The set `K^A` of uplink subframe `n`. -/
def eimtaSet (ref sa : Fin 7) (n : Nat) : List Nat := ((eimtaRow ref sa).lookup n).getD []

/-- The pairs of reference and configured configurations of Table 10.1.3.1-1A. -/
def eimtaPairs : List (Fin 7 × Fin 7) :=
  [(2, 0), (2, 1), (2, 6), (4, 0), (4, 1), (4, 3), (4, 6),
    (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 6)]

/-- Table 10.1.3.1-1A holds exactly the subframes of the reference set that the configured set
lacks. -/
theorem eimta_difference :
    ∀ p ∈ eimtaPairs, ∀ n < 10, (eimtaSet p.1 p.2 n).Perm
      ((assocSet p.1 n).filter fun k => !(assocSet p.2 n).contains k) := by
  decide +kernel

/-- Table 10.1.3.1-1B: the set `K^A` with shortened processing time. -/
def shortRow : Fin 7 → List (Nat × List Nat)
  | 0 => [(3, [3]), (4, [3]), (8, [3]), (9, [3])]
  | 1 => [(2, [3]), (3, [3]), (7, [3]), (8, [3])]
  | 2 => [(2, [3]), (7, [3])]
  | 3 => [(2, [5]), (3, [4]), (4, [3])]
  | 4 => [(2, [6]), (3, [3])]
  | 5 => [(2, [3])]
  | 6 => [(2, [6]), (3, [4]), (4, [4]), (7, [6]), (8, [3])]

/-- The set of Table 10.1.3.1-1B of uplink subframe `n`. -/
def shortSet (c : Fin 7) (n : Nat) : List Nat := ((shortRow c).lookup n).getD []

/-- Shortened processing acknowledges a downlink or special subframe at least 3 subframes
later, and always a later one than the normal timing does in the same uplink subframe. -/
theorem shortSet_later :
    ∀ c : Fin 7, ∀ n < 10, ∀ k ∈ shortSet c n, 3 ≤ k ∧ isUplink c n = true ∧
      isUplink c (n + 20 - k) = false ∧ ∀ k' ∈ assocSet c n, k < k' := by
  decide +kernel

/-- The special subframe configurations of the slot tables: 1, 2, 6, 7 (Table 10.1.3.1-1C),
3, 4, 8 (Table 10.1.3.1-1D) and 0, 5, 9, 10 (Table 10.1.3.1-1E). -/
inductive SpecialClass where
  | cfg1267
  | cfg348
  | cfg05910
deriving DecidableEq, Repr

/-- The rows of Table 10.1.3.1-1C, per uplink slot. -/
def slotRow1267 : Fin 7 → List (Nat × List Nat)
  | 0 => [(4, [4]), (5, [4]), (6, [4]), (14, [4]), (15, [4]), (16, [4])]
  | 1 => [(4, [6, 5]), (5, [5, 4]), (6, [4]), (14, [6, 5]), (15, [5, 4]), (16, [4])]
  | 2 => [(4, [8, 7, 12]), (5, [7, 6, 5, 4]), (14, [8, 7, 12]), (15, [7, 6, 5, 4])]
  | 3 => [(4, [14, 13, 12]), (5, [12, 11, 10]), (6, [10, 9]), (7, [9, 8]), (8, [8, 7]),
      (9, [7])]
  | 4 => [(4, [16, 15, 14, 13]), (5, [13, 12, 11, 10]), (6, [10, 9, 8, 7]), (7, [7, 6, 5])]
  | 5 => [(4, [18, 17, 16, 15, 14, 13, 12, 22]), (5, [12, 11, 10, 9, 8, 7, 6, 5, 4])]
  | 6 => [(4, [6]), (5, [6]), (6, [6]), (7, [6]), (8, [6]), (14, [4]), (15, [4]), (16, [4])]

/-- The rows of Table 10.1.3.1-1D, per uplink slot. -/
def slotRow348 : Fin 7 → List (Nat × List Nat)
  | 0 => [(4, [4]), (5, [4]), (6, [4]), (7, [4]), (14, [4]), (15, [4]), (16, [4]), (17, [4])]
  | 1 => [(4, [6, 5]), (5, [5, 4]), (6, [4]), (7, [4]), (14, [6, 5]), (15, [5, 4]), (16, [4]),
      (17, [4])]
  | 2 => [(4, [8, 7, 12, 11]), (5, [7, 6, 5, 4]), (14, [8, 7, 12, 11]), (15, [7, 6, 5, 4])]
  | 3 => [(4, [14, 13, 12]), (5, [12, 11, 10]), (6, [10, 9]), (7, [9, 8]), (8, [8, 7]),
      (9, [7, 6])]
  | 4 => [(4, [16, 15, 14, 13]), (5, [13, 12, 11, 10]), (6, [10, 9, 8, 7]),
      (7, [7, 6, 5, 4])]
  | 5 => [(4, [18, 17, 16, 15, 14, 13, 12, 22, 21]), (5, [12, 11, 10, 9, 8, 7, 6, 5, 4])]
  | 6 => [(4, [6]), (5, [6]), (6, [6]), (7, [6]), (8, [6]), (9, [6]), (14, [4]), (15, [4]),
      (16, [4]), (17, [4])]

/-- The rows of Table 10.1.3.1-1E, per uplink slot. -/
def slotRow05910 : Fin 7 → List (Nat × List Nat)
  | 1 => [(4, [6, 5]), (5, [5]), (6, [5]), (7, [5]), (14, [6, 5]), (15, [5]), (16, [5]),
      (17, [5])]
  | 6 => [(4, [6, 5]), (6, [6, 5]), (8, [6]), (14, [4]), (15, [4]), (16, [4])]
  | c => slotRow1267 c

/-- The set `K` of uplink slot `n` with slot-PDSCH. -/
def slotSet : SpecialClass → Fin 7 → Nat → List Nat
  | .cfg1267, c, n => ((slotRow1267 c).lookup n).getD []
  | .cfg348, c, n => ((slotRow348 c).lookup n).getD []
  | .cfg05910, c, n => ((slotRow05910 c).lookup n).getD []

/-- The slots that can carry PDSCH: both slots of a downlink subframe, the first slot of a
special subframe, and its second slot too for special configurations 3, 4 and 8. -/
def isDlSlot (cls : SpecialClass) (c : Fin 7) (s : Nat) : Bool :=
  match (ulDlConfig c)[s / 2 % 10]? with
  | some .d => true
  | some .s => s % 2 == 0 || cls == .cfg348
  | _ => false

/-- The slots acknowledged in the uplink slots of one radio frame. -/
def slotTargets (table : Nat → List Nat) : List Nat :=
  (List.range 20).flatMap fun n => (table n).map fun k => (n + 40 - k) % 20

/-- Every downlink slot is acknowledged exactly once, and nothing else is. -/
theorem slotSet_covers :
    ∀ cls ∈ [SpecialClass.cfg1267, .cfg348, .cfg05910], ∀ c : Fin 7,
      (slotTargets (slotSet cls c)).Perm ((List.range 20).filter (isDlSlot cls c)) := by
  decide +kernel

/-- Slot acknowledgements are sent in uplink slots, at least 4 slots later. -/
theorem slotSet_uplink :
    ∀ cls ∈ [SpecialClass.cfg1267, .cfg348, .cfg05910], ∀ c : Fin 7, ∀ n < 20,
      ∀ k ∈ slotSet cls c n, 4 ≤ k ∧ isUplink c (n / 2) = true := by
  decide +kernel

/-! ### Number of HARQ-ACK bits -/

/-- The HARQ-ACK bits of format 3 in an uplink subframe: the sum over the configured cells. -/
@[req "REQ-36213-10.1.3-002"]
def tddAckBits (cells : List Nat) : Nat := cells.sum

/-! ### PUCCH resources from PDCCH -/

/-- `N_c`: the CCEs before the `c`-th group, `⌊N_RB^DL (12 c - 4) / 36⌋`, 0 for `c = 0`. -/
def cceBound (nRbDl c : Nat) : Nat := nRbDl * (12 * c - 4) / 36

theorem cceBound_mono (nRbDl : Nat) {a b : Nat} (h : a ≤ b) :
    cceBound nRbDl a ≤ cceBound nRbDl b := by
  unfold cceBound
  exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))

/-- The resource of antenna port `p` for the `m`-th of the `bigM` subframes of the set, with
the CCE in group `c`: `(M - m - 1) N_c + m N_(c+1) + n_CCE + N1` (plus 1 on port 1). -/
@[req "REQ-36213-10.1.3.1-001" "REQ-36213-10.1.3.1-002"]
def pdcchTddResource (nRbDl c bigM m nCce n1 p : Nat) : Nat :=
  (bigM - m - 1) * cceBound nRbDl c + m * cceBound nRbDl (c + 1) + nCce + p + n1

/-- With one subframe in the set, the resource is the FDD one. -/
theorem pdcchTddResource_single (nRbDl c nCce n1 p : Nat) :
    pdcchTddResource nRbDl c 1 0 nCce n1 p = resourcePdcch nCce n1 p := by
  simp [pdcchTddResource, resourcePdcch]

/-- The block form of the resource: group `c` occupies `[M N_c, M N_(c+1))`, subframe `m` its
`m`-th part. -/
theorem pdcchTddResource_block (nRbDl c bigM m nCce n1 : Nat) (hm : m < bigM)
    (h1 : cceBound nRbDl c ≤ nCce) :
    pdcchTddResource nRbDl c bigM m nCce n1 0 =
      bigM * cceBound nRbDl c + m * (cceBound nRbDl (c + 1) - cceBound nRbDl c)
        + (nCce - cceBound nRbDl c) + n1 := by
  have hw : cceBound nRbDl c ≤ cceBound nRbDl (c + 1) := cceBound_mono nRbDl (Nat.le_succ c)
  have hsplit : bigM * cceBound nRbDl c =
      (bigM - m - 1) * cceBound nRbDl c + m * cceBound nRbDl c + cceBound nRbDl c := by
    have : bigM = (bigM - m - 1) + m + 1 := by omega
    conv_lhs => rw [this]
    simp [Nat.add_mul]
  have hmw : m * cceBound nRbDl (c + 1) =
      m * cceBound nRbDl c + m * (cceBound nRbDl (c + 1) - cceBound nRbDl c) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  unfold pdcchTddResource
  omega

/-- Assignments in different subframes of the set, or on different CCEs, never share a PUCCH
resource: the blocks of the groups and subframes are disjoint. -/
theorem pdcchTddResource_injective (nRbDl bigM c c' m m' a b n1 : Nat)
    (hm : m < bigM) (hm' : m' < bigM)
    (ha1 : cceBound nRbDl c ≤ a) (ha2 : a < cceBound nRbDl (c + 1))
    (hb1 : cceBound nRbDl c' ≤ b) (hb2 : b < cceBound nRbDl (c' + 1))
    (h : pdcchTddResource nRbDl c bigM m a n1 0 = pdcchTddResource nRbDl c' bigM m' b n1 0) :
    m = m' ∧ a = b := by
  rw [pdcchTddResource_block nRbDl c bigM m a n1 hm ha1,
    pdcchTddResource_block nRbDl c' bigM m' b n1 hm' hb1] at h
  have key : ∀ d k x, k < bigM → cceBound nRbDl d ≤ x → x < cceBound nRbDl (d + 1) →
      bigM * cceBound nRbDl d + k * (cceBound nRbDl (d + 1) - cceBound nRbDl d)
        + (x - cceBound nRbDl d) < bigM * cceBound nRbDl (d + 1) := by
    intro d k x hk hx1 hx2
    have hw : cceBound nRbDl d ≤ cceBound nRbDl (d + 1) := cceBound_mono nRbDl (Nat.le_succ d)
    have h1 : (k + 1) * (cceBound nRbDl (d + 1) - cceBound nRbDl d) ≤
        bigM * (cceBound nRbDl (d + 1) - cceBound nRbDl d) := Nat.mul_le_mul_right _ hk
    have h2 : bigM * cceBound nRbDl (d + 1) =
        bigM * cceBound nRbDl d + bigM * (cceBound nRbDl (d + 1) - cceBound nRbDl d) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have hcc : c = c' := by
    rcases Nat.lt_trichotomy c c' with hlt | heq | hgt
    · have h1 := key c m a hm ha1 ha2
      have h2 := Nat.mul_le_mul_left bigM (cceBound_mono nRbDl (show c + 1 ≤ c' by omega))
      omega
    · exact heq
    · have h1 := key c' m' b hm' hb1 hb2
      have h2 := Nat.mul_le_mul_left bigM (cceBound_mono nRbDl (show c' + 1 ≤ c by omega))
      omega
  subst hcc
  have ha3 : a - cceBound nRbDl c < cceBound nRbDl (c + 1) - cceBound nRbDl c := by omega
  have hb3 : b - cceBound nRbDl c < cceBound nRbDl (c + 1) - cceBound nRbDl c := by omega
  have h' : (a - cceBound nRbDl c) + (cceBound nRbDl (c + 1) - cceBound nRbDl c) * m =
      (b - cceBound nRbDl c) + (cceBound nRbDl (c + 1) - cceBound nRbDl c) * m' := by
    rw [Nat.mul_comm _ m, Nat.mul_comm _ m']
    omega
  have hmod := congrArg (· % (cceBound nRbDl (c + 1) - cceBound nRbDl c)) h'
  have hdiv := congrArg (· / (cceBound nRbDl (c + 1) - cceBound nRbDl c)) h'
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha3, Nat.mod_eq_of_lt hb3] at hmod
  have hpos : 0 < cceBound nRbDl (c + 1) - cceBound nRbDl c := by omega
  simp only [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha3, Nat.div_eq_of_lt hb3,
    Nat.zero_add] at hdiv
  omega

/-- The subframe whose assignment sets the resource: the detected one with the smallest `k`
(the latest subframe), with its index in the set. -/
@[req "REQ-36213-10.1.3.1-002" "REQ-36213-10.1.3.1-004" "REQ-36213-10.1.3.1-006"]
def latestDetected (bigK : List Nat) (detected : Nat → Bool) : Option (Nat × Nat) :=
  ((bigK.filter detected).min?).map fun k => (bigK.idxOf k, k)

/-- The chosen subframe was detected, sits at its index, and no detected one is later. -/
theorem latestDetected_spec (bigK : List Nat) (detected : Nat → Bool) (m k : Nat)
    (h : latestDetected bigK detected = some (m, k)) :
    bigK[m]? = some k ∧ detected k = true ∧ ∀ k' ∈ bigK, detected k' = true → k ≤ k' := by
  unfold latestDetected at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨j, hj, hjk⟩ := h
  simp only [Prod.mk.injEq] at hjk
  obtain ⟨hm, rfl⟩ := hjk
  rw [List.min?_eq_some_iff] at hj
  obtain ⟨hmem, hmin⟩ := hj
  rw [List.mem_filter] at hmem
  refine ⟨?_, hmem.2, fun k' hk' hd => hmin k' (List.mem_filter.2 ⟨hk', hd⟩)⟩
  subst hm
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hmem.1), List.getElem_idxOf]

/-! ### Acknowledgement resource offset -/

/-- Table 10.1.3.1-2: `Δ_ARO` for `m > 0`, from the ECCE numbers `N` of the `m` earlier
subframes of the set. -/
@[req "REQ-36213-10.1.3.1-004" "REQ-36213-10.1.3.1-008"]
def aroTdd (v : Fin 4) (n : List Nat) : Int :=
  match v with
  | 0 => 0
  | 1 => -(n.sum : Int) - 2
  | 2 => -((n.drop (n.length - (n.length + 2) / 3)).sum : Int) - 1
  | 3 => 2

/-- Table 10.1.3.1-3: `Δ'_ARO` when the assignment is past `K'` (`n` for the subframes of `K'`,
`a` for the earlier ones of `K^A`). -/
@[req "REQ-36213-10.1.3.1-011"]
def aroTddExt (v : Fin 4) (n a : List Nat) : Int :=
  let δ := (n.length + a.length + 2) / 3
  match v with
  | 0 => 0
  | 1 => -(n.sum : Int) - (a.sum : Int) - 2
  | 2 => -((n.drop (min n.length (n.length - δ + a.length))).sum : Int)
      - ((a.drop (a.length - δ)).sum : Int) - 1
  | 3 => 2

/-- Table 10.1.3.1-3 is Table 10.1.3.1-2 applied to the subframes of `K'` followed by those of
`K^A`. -/
theorem aroTddExt_eq (v : Fin 4) (n a : List Nat) : aroTddExt v n a = aroTdd v (n ++ a) := by
  match v with
  | 0 => rfl
  | 1 =>
    simp only [aroTddExt, aroTdd, List.sum_append]
    omega
  | 2 =>
    have hδ : (n.length + a.length + 2) / 3 ≤ n.length + a.length := by omega
    have h1 : n.drop (min n.length (n.length - (n.length + a.length + 2) / 3 + a.length)) =
        n.drop (n.length + a.length - (n.length + a.length + 2) / 3) := by
      by_cases hc : (n.length + a.length + 2) / 3 ≤ a.length
      · have h2 : n.length ≤ n.length - (n.length + a.length + 2) / 3 + a.length
            ∨ n.length - (n.length + a.length + 2) / 3 + a.length
              = n.length + a.length - (n.length + a.length + 2) / 3 := by omega
        rcases h2 with h2 | h2
        · rw [Nat.min_eq_left h2, List.drop_length, List.drop_eq_nil_of_le (by omega)]
        · rw [h2]
          rcases Nat.le_total n.length (n.length + a.length - (n.length + a.length + 2) / 3)
            with h3 | h3
          · rw [Nat.min_eq_left h3, List.drop_length, List.drop_eq_nil_of_le h3]
          · rw [Nat.min_eq_right h3]
      · have h2 : min n.length (n.length - (n.length + a.length + 2) / 3 + a.length)
            = n.length + a.length - (n.length + a.length + 2) / 3 := by omega
        rw [h2]
    have h4 : n.length + a.length - (n.length + a.length + 2) / 3 - n.length =
        a.length - (n.length + a.length + 2) / 3 := by omega
    simp only [aroTddExt, aroTdd, List.length_append, List.drop_append, List.sum_append, h1, h4]
    omega
  | 3 => rfl

/-! ### PUCCH resources from EPDCCH and MPDCCH -/

/-- The EPDCCH resource with TDD: the FDD form, after the ECCEs of the earlier subframes of
the set (`prev`). -/
@[req "REQ-36213-10.1.3.1-004" "REQ-36213-10.1.3.1-008" "REQ-36213-10.1.3.1-011"]
def epdcchTddResource (localized : Bool) (nEcce nRbEcce nPrime p : Nat) (prev : List Nat)
    (aro : Int) (start : Nat) : Int :=
  resourceEpdcch localized nEcce nRbEcce nPrime p aro (prev.sum + start)

/-- Offset value 1 cancels the earlier subframes: the resource is two below that of the same
ECCE with no earlier subframe. -/
theorem epdcchTddResource_aro1 (nEcce nRbEcce nPrime p start : Nat) (prev : List Nat) :
    epdcchTddResource false nEcce nRbEcce nPrime p prev (aroTdd 1 prev) start =
      (nEcce + p + start : Nat) - 2 := by
  simp only [epdcchTddResource, resourceEpdcch, aroTdd, Bool.false_eq_true, ite_false]
  omega

/-- Without offset, distributed assignments of different subframes of the set use different
resources: each subframe has its own block of `N` ECCEs. -/
theorem epdcchTdd_disjoint (n : List Nat) (start e e' m m' : Nat) (h : m < m')
    (hm' : m' ≤ n.length) (he : e < n.getD m 0) :
    epdcchTddResource false e 1 0 0 (n.take m) 0 start <
      epdcchTddResource false e' 1 0 0 (n.take m') 0 start := by
  have key : (n.take m).sum + n.getD m 0 ≤ (n.take m').sum := by
    have hm : m < n.length := Nat.lt_of_lt_of_le h hm'
    have h1 : (n.take (m + 1)).sum = (n.take m).sum + n.getD m 0 := by
      rw [List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hm]
      simp
    have h2 : n.take m' = n.take (m + 1) ++ (n.drop (m + 1)).take (m' - (m + 1)) := by
      rw [← List.take_add]
      congr 1
      omega
    rw [h2, List.sum_append, h1]
    exact Nat.le_add_right _ _
  simp only [epdcchTddResource, resourceEpdcch, Bool.false_eq_true, ite_false, Int.add_zero,
    Nat.add_zero]
  exact Int.ofNat_lt.2 (by omega)

/-- ECCEs counted for a subframe of the set: none in the special subframes where EPDCCH is not
monitored (configurations 0, 5 and 10 with normal cyclic prefix, 0, 4 and 7 with extended). -/
@[req "REQ-36213-10.1.3.1-008"]
def ecceCounted (extendedCp : Bool) (specialCfg : Option Nat) (configured : Nat) : Nat :=
  let none? := match specialCfg with
    | some c => if extendedCp then [0, 4, 7].contains c else [0, 5, 10].contains c
    | none => false
  if none? then 0 else configured

/-- The `N_EREG^ECCE` a BL/CE UE assumes in a special subframe without MPDCCH. -/
@[req "REQ-36213-10.1.3.1-007" "REQ-36213-10.1.3.1-010"]
def assumedEreg (extendedCp : Bool) : Nat := if extendedCp then 8 else 4

/-- The MPDCCH resource of a BL/CE UE: format 5 counts as ECCE 0, and a 4-PRB set adds
`2 N_RB^ECCE`. -/
@[req "REQ-36213-10.1.3.1-006" "REQ-36213-10.1.3.1-009"]
def mpdcchTddResource (localized format5 : Bool) (prbs nEcce nRbEcce nPrime : Nat)
    (prev : List Nat) (aro : Int) (start : Nat) : Int :=
  epdcchTddResource localized (if format5 then 0 else nEcce) nRbEcce nPrime 0 prev aro start
    + (if prbs = 4 then 2 * (nRbEcce : Int) else 0)

/-- Semi-persistent PDSCH without a control channel: the resources of Table 9.2-2, a pair with
two antenna ports. -/
@[req "REQ-36213-10.1.3.1-003" "REQ-36213-10.1.3.1-005"]
def tddSpsResources (twoPorts : Bool) (table : Fin 4 → Nat × Nat) (tpc : Fin 4) :
    Nat × Option Nat :=
  (Sps.spsPucchResource (fun i => (table i).1) tpc,
    if twoPorts then some (Sps.spsPucchResource (fun i => (table i).2) tpc) else none)

/-! ### Channel selection of one cell (Tables 10.1.3-2 to -7) -/

/-- Table 10.1.3-2, `M = 2`, first set. -/
def tableA2 : List Row :=
  [([.ack, .ack], 1, true, true), ([.ack, .nd], 0, false, true),
    ([.nd, .ack], 1, false, false), ([.nd, .nack], 1, true, false),
    ([.nack, .dtx], 0, true, false)]

/-- Table 10.1.3-3, `M = 3`, first set. -/
def tableA3 : List Row :=
  [([.ack, .ack, .ack], 2, true, true), ([.ack, .ack, .nd], 1, true, true),
    ([.ack, .nd, .ack], 0, true, true), ([.ack, .nd, .nd], 0, false, true),
    ([.nd, .ack, .ack], 2, true, false), ([.nd, .ack, .nd], 1, false, false),
    ([.nd, .nd, .ack], 2, false, false), ([.dtx, .dtx, .nack], 2, false, true),
    ([.dtx, .nack, .nd], 1, true, false), ([.nack, .nd, .nd], 0, true, false)]

/-- Table 10.1.3-4, `M = 4`, first set. -/
def tableA4 : List Row :=
  [([.ack, .ack, .ack, .ack], 1, true, true), ([.ack, .ack, .ack, .nd], 1, true, false),
    ([.nd, .nd, .nack, .dtx], 2, true, true), ([.ack, .ack, .nd, .ack], 1, true, false),
    ([.nack, .dtx, .dtx, .dtx], 0, true, false), ([.ack, .ack, .nd, .nd], 1, true, false),
    ([.ack, .nd, .ack, .ack], 3, false, true), ([.nd, .nd, .nd, .nack], 3, true, true),
    ([.ack, .nd, .ack, .nd], 2, false, true), ([.ack, .nd, .nd, .ack], 0, false, true),
    ([.ack, .nd, .nd, .nd], 0, true, true), ([.nd, .ack, .ack, .ack], 3, false, true),
    ([.nd, .nack, .dtx, .dtx], 1, false, false), ([.nd, .ack, .ack, .nd], 2, true, false),
    ([.nd, .ack, .nd, .ack], 3, true, false), ([.nd, .ack, .nd, .nd], 1, false, true),
    ([.nd, .nd, .ack, .ack], 3, false, true), ([.nd, .nd, .ack, .nd], 2, false, false),
    ([.nd, .nd, .nd, .ack], 3, false, false)]

/-- Table 10.1.3-5, `M = 2`, second set. -/
def tableB2 : List Row :=
  [([.ack, .ack], 1, true, false), ([.ack, .nd], 0, true, true),
    ([.nd, .ack], 1, false, true), ([.nack, .nd], 0, false, false)]

/-- Table 10.1.3-6, `M = 3`, second set. -/
def tableB3 : List Row :=
  [([.ack, .ack, .ack], 2, true, true), ([.ack, .ack, .nd], 1, true, false),
    ([.ack, .nd, .ack], 2, true, false), ([.ack, .nd, .nd], 0, true, true),
    ([.nd, .ack, .ack], 2, false, true), ([.nd, .ack, .nd], 1, false, true),
    ([.nd, .nd, .ack], 2, false, false), ([.nack, .nd, .nd], 0, false, false)]

/-- Table 10.1.3-7, `M = 4`, second set. -/
def tableB4 : List Row :=
  [([.ack, .ack, .ack, .ack], 1, true, true), ([.ack, .ack, .ack, .nd], 2, true, true),
    ([.ack, .ack, .nd, .ack], 0, true, false), ([.ack, .ack, .nd, .nd], 1, true, false),
    ([.ack, .nd, .ack, .ack], 3, true, true), ([.ack, .nd, .ack, .nd], 2, true, false),
    ([.ack, .nd, .nd, .ack], 0, false, true), ([.ack, .nd, .nd, .nd], 0, true, true),
    ([.nd, .ack, .ack, .ack], 1, false, false), ([.nd, .ack, .ack, .nd], 2, false, true),
    ([.nd, .ack, .nd, .ack], 3, true, false), ([.nd, .ack, .nd, .nd], 1, false, true),
    ([.nd, .nd, .ack, .ack], 3, false, true), ([.nd, .nd, .ack, .nd], 2, false, false),
    ([.nd, .nd, .nd, .ack], 3, false, false), ([.nack, .nd, .nd, .nd], 0, false, false)]

/-- The second set of tables applies with two antenna ports, with eIMTA, or when signalled. -/
@[req "REQ-36213-10.1.3.1-012"]
def useSecondSet (twoPorts eimta signalled : Bool) : Bool := twoPorts || eimta || signalled

/-- The second set of tables is decodable: the resource and bits tell the acknowledged
subframes. -/
theorem selectB_decodes :
    ∀ t ∈ [(2, tableB2), (3, tableB3), (4, tableB4)], ∀ v ∈ vectors t.1, ∀ w ∈ vectors t.1,
      select t.2 v = select t.2 w → (select t.2 v).isSome = true → acked v = acked w := by
  decide +kernel

/-- So is the first set for `M = 2` and `M = 3`. -/
theorem selectA_decodes :
    ∀ t ∈ [(2, tableA2), (3, tableA3)], ∀ v ∈ vectors t.1, ∀ w ∈ vectors t.1,
      select t.2 v = select t.2 w → (select t.2 v).isSome = true → acked v = acked w := by
  decide +kernel

/-- Table 10.1.3-4 is not decodable: different acknowledged subframes can give the same
transmission. -/
theorem tableA4_overlap :
    select tableA4 [.ack, .ack, .ack, .nack] = select tableA4 [.ack, .ack, .nack, .ack] ∧
      select tableA4 [.ack, .nack, .ack, .ack] = select tableA4 [.nack, .ack, .ack, .ack] := by
  decide

/-- The overlap of Table 10.1.3-4 stays safe: among the states sharing a transmission, one
acknowledges only subframes that all of them acknowledge, so reading the transmission as that
state never gives a false ACK. -/
theorem tableA4_safe :
    ∀ x ∈ (vectors 4).filterMap (select tableA4),
      ∃ u ∈ (vectors 4).filter (fun v => select tableA4 v == some x),
        ∀ v ∈ (vectors 4).filter (fun v => select tableA4 v == some x),
          (List.zipWith (fun a b => !a || b) (acked u) (acked v)).all id = true := by
  decide +kernel

/-- Nothing is transmitted with the first set exactly when every subframe is DTX. -/
theorem selectA_silent :
    ∀ t ∈ [(2, tableA2), (3, tableA3), (4, tableA4)], ∀ v ∈ vectors t.1,
      (select t.2 v = none ↔ v.all (· == .dtx) = true) := by
  decide +kernel

/-- With the second set, nothing is transmitted only when the first assignment was missed and
nothing is acknowledged. -/
theorem selectB_silent :
    ∀ t ∈ [(2, tableB2), (3, tableB3), (4, tableB4)], ∀ v ∈ vectors t.1,
      select t.2 v = none → (∀ x ∈ v, x ≠ .ack) ∧ v.head? = some .dtx := by
  decide +kernel

/-- The UE only transmits on the resource of a subframe whose assignment it detected. -/
theorem selectTdd_resource_detected :
    ∀ t ∈ [(2, tableA2), (3, tableA3), (4, tableA4), (2, tableB2), (3, tableB3),
        (4, tableB4)],
      ∀ v ∈ vectors t.1, ∀ s ∈ select t.2 v, v.getD s.1 .dtx ≠ .dtx := by
  decide +kernel

end FiveGLean.TS36213.Pucch
