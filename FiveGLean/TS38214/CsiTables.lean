/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.2.1: channel quality indicator (CQI)

* Tables 5.2.2.1-2 to 5.2.2.1-5 (the four 4-bit CQI tables selected by
  `cqi-Table`): modulation order, code rate times 1024 and spectral efficiency
  (times 10000, as printed in the specification).
* The target transport block error probability of each table.
* CQI index selection: the highest CQI index whose transport block could be
  received with an error probability not above the target. How a UE decides
  that a combination "could be received" is implementation dependent, so the
  model takes it as a predicate argument.
* Table 5.2.2.1-1: the 2-bit sub-band differential CQI.
-/

namespace FiveGLean.TS38214

/-- The value of the higher layer parameter `cqi-Table` of `CSI-ReportConfig`. -/
inductive CqiTable where
  /-- `table1`: Table 5.2.2.1-2 (up to 64QAM). -/
  | table1
  /-- `table2`: Table 5.2.2.1-3 (up to 256QAM). -/
  | table2
  /-- `table3`: Table 5.2.2.1-4 (up to 64QAM, block error target 10^-5). -/
  | table3
  /-- `table4-r17`: Table 5.2.2.1-5 (up to 1024QAM). -/
  | table4
  deriving DecidableEq, Repr

/-- One row of a CQI table. -/
structure CqiEntry where
  /-- Modulation order `Q_m` (2 = QPSK, 4 = 16QAM, 6 = 64QAM, 8 = 256QAM, 10 = 1024QAM). -/
  qm : Nat
  /-- Code rate times 1024. -/
  rate1024 : Nat
  /-- Spectral efficiency times 10000 as printed in the table. -/
  eff10000 : Nat
  deriving DecidableEq, Repr

/-- Table 5.2.2.1-2: 4-bit CQI table, rows for CQI indices 1 to 4. -/
@[req "REQ-38214-5.2.2.1-034" "REQ-38214-5.2.2.1-035" "REQ-38214-5.2.2.1-036" "REQ-38214-5.2.2.1-037"]
def cqiRows1a : List CqiEntry :=
  [⟨2, 78, 1523⟩, ⟨2, 120, 2344⟩, ⟨2, 193, 3770⟩, ⟨2, 308, 6016⟩]

/-- Table 5.2.2.1-2: 4-bit CQI table, rows for CQI indices 5 to 8. -/
@[req "REQ-38214-5.2.2.1-038" "REQ-38214-5.2.2.1-039" "REQ-38214-5.2.2.1-040" "REQ-38214-5.2.2.1-041"]
def cqiRows1b : List CqiEntry :=
  [⟨2, 449, 8770⟩, ⟨2, 602, 11758⟩, ⟨4, 378, 14766⟩, ⟨4, 490, 19141⟩]

/-- Table 5.2.2.1-2: 4-bit CQI table, rows for CQI indices 9 to 12. -/
@[req "REQ-38214-5.2.2.1-042" "REQ-38214-5.2.2.1-043" "REQ-38214-5.2.2.1-044" "REQ-38214-5.2.2.1-045"]
def cqiRows1c : List CqiEntry :=
  [⟨4, 616, 24063⟩, ⟨6, 466, 27305⟩, ⟨6, 567, 33223⟩, ⟨6, 666, 39023⟩]

/-- Table 5.2.2.1-2: 4-bit CQI table, rows for CQI indices 13 to 15. -/
@[req "REQ-38214-5.2.2.1-046" "REQ-38214-5.2.2.1-047" "REQ-38214-5.2.2.1-048"]
def cqiRows1d : List CqiEntry :=
  [⟨6, 772, 45234⟩, ⟨6, 873, 51152⟩, ⟨6, 948, 55547⟩]

/-- Table 5.2.2.1-2: 4-bit CQI table, rows for CQI indices 1 to 15 (index 0 is "out of range"). -/
def cqiRows1 : List CqiEntry :=
  cqiRows1a ++ cqiRows1b ++ cqiRows1c ++ cqiRows1d

/-- Table 5.2.2.1-3: 4-bit CQI table 2, rows for CQI indices 1 to 4. -/
@[req "REQ-38214-5.2.2.1-055" "REQ-38214-5.2.2.1-056" "REQ-38214-5.2.2.1-057" "REQ-38214-5.2.2.1-058"]
def cqiRows2a : List CqiEntry :=
  [⟨2, 78, 1523⟩, ⟨2, 193, 3770⟩, ⟨2, 449, 8770⟩, ⟨4, 378, 14766⟩]

/-- Table 5.2.2.1-3: 4-bit CQI table 2, rows for CQI indices 5 to 8. -/
@[req "REQ-38214-5.2.2.1-059" "REQ-38214-5.2.2.1-060" "REQ-38214-5.2.2.1-061" "REQ-38214-5.2.2.1-062"]
def cqiRows2b : List CqiEntry :=
  [⟨4, 490, 19141⟩, ⟨4, 616, 24063⟩, ⟨6, 466, 27305⟩, ⟨6, 567, 33223⟩]

/-- Table 5.2.2.1-3: 4-bit CQI table 2, rows for CQI indices 9 to 12. -/
@[req "REQ-38214-5.2.2.1-063" "REQ-38214-5.2.2.1-064" "REQ-38214-5.2.2.1-065" "REQ-38214-5.2.2.1-066"]
def cqiRows2c : List CqiEntry :=
  [⟨6, 666, 39023⟩, ⟨6, 772, 45234⟩, ⟨6, 873, 51152⟩, ⟨8, 711, 55547⟩]

/-- Table 5.2.2.1-3: 4-bit CQI table 2, rows for CQI indices 13 to 15. -/
@[req "REQ-38214-5.2.2.1-067" "REQ-38214-5.2.2.1-068" "REQ-38214-5.2.2.1-069"]
def cqiRows2d : List CqiEntry :=
  [⟨8, 797, 62266⟩, ⟨8, 885, 69141⟩, ⟨8, 948, 74063⟩]

/-- Table 5.2.2.1-3: 4-bit CQI table 2. -/
def cqiRows2 : List CqiEntry :=
  cqiRows2a ++ cqiRows2b ++ cqiRows2c ++ cqiRows2d

/-- Table 5.2.2.1-4: 4-bit CQI table 3, rows for CQI indices 1 to 4. -/
@[req "REQ-38214-5.2.2.1-076" "REQ-38214-5.2.2.1-077" "REQ-38214-5.2.2.1-078" "REQ-38214-5.2.2.1-079"]
def cqiRows3a : List CqiEntry :=
  [⟨2, 30, 586⟩, ⟨2, 50, 977⟩, ⟨2, 78, 1523⟩, ⟨2, 120, 2344⟩]

/-- Table 5.2.2.1-4: 4-bit CQI table 3, rows for CQI indices 5 to 8. -/
@[req "REQ-38214-5.2.2.1-080" "REQ-38214-5.2.2.1-081" "REQ-38214-5.2.2.1-082" "REQ-38214-5.2.2.1-083"]
def cqiRows3b : List CqiEntry :=
  [⟨2, 193, 3770⟩, ⟨2, 308, 6016⟩, ⟨2, 449, 8770⟩, ⟨2, 602, 11758⟩]

/-- Table 5.2.2.1-4: 4-bit CQI table 3, rows for CQI indices 9 to 12. -/
@[req "REQ-38214-5.2.2.1-084" "REQ-38214-5.2.2.1-085" "REQ-38214-5.2.2.1-086" "REQ-38214-5.2.2.1-087"]
def cqiRows3c : List CqiEntry :=
  [⟨4, 378, 14766⟩, ⟨4, 490, 19141⟩, ⟨4, 616, 24063⟩, ⟨6, 466, 27305⟩]

/-- Table 5.2.2.1-4: 4-bit CQI table 3, rows for CQI indices 13 to 15. -/
@[req "REQ-38214-5.2.2.1-088" "REQ-38214-5.2.2.1-089" "REQ-38214-5.2.2.1-090"]
def cqiRows3d : List CqiEntry :=
  [⟨6, 567, 33223⟩, ⟨6, 666, 39023⟩, ⟨6, 772, 45234⟩]

/-- Table 5.2.2.1-4: 4-bit CQI table 3. -/
def cqiRows3 : List CqiEntry :=
  cqiRows3a ++ cqiRows3b ++ cqiRows3c ++ cqiRows3d

/-- Table 5.2.2.1-5: 4-bit CQI table 4 (the spec prints 0.377 and 0.877 for indices 2 and 3), rows for CQI indices 1 to 4. -/
@[req "REQ-38214-5.2.2.1-097" "REQ-38214-5.2.2.1-098" "REQ-38214-5.2.2.1-099" "REQ-38214-5.2.2.1-100"]
def cqiRows4a : List CqiEntry :=
  [⟨2, 78, 1523⟩, ⟨2, 193, 3770⟩, ⟨2, 449, 8770⟩, ⟨4, 378, 14766⟩]

/-- Table 5.2.2.1-5: 4-bit CQI table 4 (the spec prints 0.377 and 0.877 for indices 2 and 3), rows for CQI indices 5 to 8. -/
@[req "REQ-38214-5.2.2.1-101" "REQ-38214-5.2.2.1-102" "REQ-38214-5.2.2.1-103" "REQ-38214-5.2.2.1-104"]
def cqiRows4b : List CqiEntry :=
  [⟨4, 616, 24063⟩, ⟨6, 567, 33223⟩, ⟨6, 666, 39023⟩, ⟨6, 772, 45234⟩]

/-- Table 5.2.2.1-5: 4-bit CQI table 4 (the spec prints 0.377 and 0.877 for indices 2 and 3), rows for CQI indices 9 to 12. -/
@[req "REQ-38214-5.2.2.1-105" "REQ-38214-5.2.2.1-106" "REQ-38214-5.2.2.1-107" "REQ-38214-5.2.2.1-108"]
def cqiRows4c : List CqiEntry :=
  [⟨6, 873, 51152⟩, ⟨8, 711, 55547⟩, ⟨8, 797, 62266⟩, ⟨8, 885, 69141⟩]

/-- Table 5.2.2.1-5: 4-bit CQI table 4 (the spec prints 0.377 and 0.877 for indices 2 and 3), rows for CQI indices 13 to 15. -/
@[req "REQ-38214-5.2.2.1-109" "REQ-38214-5.2.2.1-110" "REQ-38214-5.2.2.1-111"]
def cqiRows4d : List CqiEntry :=
  [⟨8, 948, 74063⟩, ⟨10, 853, 83301⟩, ⟨10, 948, 92578⟩]

/-- Table 5.2.2.1-5: 4-bit CQI table 4 (the spec prints 0.377 and 0.877 for indices 2 and 3). -/
def cqiRows4 : List CqiEntry :=
  cqiRows4a ++ cqiRows4b ++ cqiRows4c ++ cqiRows4d

/-- Rows (CQI indices 1 to 15) of the table selected by `cqi-Table`. -/
@[req "REQ-38214-5.2.2.1-001" "REQ-38214-5.2.2.1-002" "REQ-38214-5.2.2.1-003"]
def CqiTable.rows : CqiTable → List CqiEntry
  | .table1 => cqiRows1
  | .table2 => cqiRows2
  | .table3 => cqiRows3
  | .table4 => cqiRows4

/-- The row of a CQI index; `none` for index 0 ("out of range") and for indices above 15. -/
@[req "REQ-38214-5.2.2.1-033" "REQ-38214-5.2.2.1-054" "REQ-38214-5.2.2.1-075" "REQ-38214-5.2.2.1-096"]
def CqiTable.entry (t : CqiTable) (i : Nat) : Option CqiEntry :=
  if i = 0 then none else t.rows[i - 1]?

/-- Target transport block error probability of the CQI derivation as a fraction `(num, den)`:
0.1 for `table1`, `table2` and `table4-r17`, 0.00001 for `table3`. -/
@[req "REQ-38214-5.2.2.1-006" "REQ-38214-5.2.2.1-007"]
def CqiTable.blerTarget : CqiTable → Nat × Nat
  | .table1 => (1, 10)
  | .table2 => (1, 10)
  | .table3 => (1, 100000)
  | .table4 => (1, 10)

/-! ### CQI index selection -/

/-- Largest index `≤ n` (and `≥ 1`) satisfying `ok`, or 0 if there is none. -/
def cqiSelectAux (ok : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if ok (n + 1) then n + 1 else cqiSelectAux ok n

/-- The CQI index to report: the highest of the 15 indices for which the combination of
modulation scheme, target code rate and transport block size "could be received" (predicate
`ok`, implementation dependent) with a block error probability not above the target of the
table; 0 ("out of range") if no index qualifies. -/
@[req "REQ-38214-5.2.2.1-004"]
def cqiSelect (ok : Nat → Bool) : Nat := cqiSelectAux ok 15

/-- The CQI index to report when `blockError i` is the transport block error probability, as a
fraction `(num, den)`, with which the combination of CQI index `i` would be received: the highest
index whose probability does not exceed the target of the configured table. -/
@[req "REQ-38214-5.2.2.1-005"]
def cqiReport (table : CqiTable) (blockError : Nat → Nat × Nat) : Nat :=
  cqiSelect fun i =>
    decide ((blockError i).1 * table.blerTarget.2 ≤ table.blerTarget.1 * (blockError i).2)

theorem cqiSelectAux_le (ok : Nat → Bool) (n : Nat) : cqiSelectAux ok n ≤ n := by
  induction n with
  | zero => simp [cqiSelectAux]
  | succ n ih =>
    unfold cqiSelectAux
    split <;> omega

theorem cqiSelectAux_ok (ok : Nat → Bool) (n : Nat) (h : 0 < cqiSelectAux ok n) :
    ok (cqiSelectAux ok n) = true := by
  induction n with
  | zero => simp [cqiSelectAux] at h
  | succ n ih =>
    by_cases hn : ok (n + 1) = true
    · simp [cqiSelectAux, hn]
    · have e : cqiSelectAux ok (n + 1) = cqiSelectAux ok n := by simp [cqiSelectAux, hn]
      rw [e] at h ⊢
      exact ih h

theorem cqiSelectAux_max (ok : Nat → Bool) (n j : Nat) (h1 : cqiSelectAux ok n < j)
    (h2 : j ≤ n) : ok j = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : ok (n + 1) = true
    · have e : cqiSelectAux ok (n + 1) = n + 1 := by simp [cqiSelectAux, hn]
      omega
    · have e : cqiSelectAux ok (n + 1) = cqiSelectAux ok n := by simp [cqiSelectAux, hn]
      rw [e] at h1
      by_cases hj : j = n + 1
      · subst hj
        simpa using hn
      · exact ih h1 (by omega)

/-- The reported CQI index is at most 15. -/
theorem cqiSelect_le (ok : Nat → Bool) : cqiSelect ok ≤ 15 := cqiSelectAux_le ok 15

/-- A non-zero reported CQI index satisfies the block error condition. -/
theorem cqiSelect_ok (ok : Nat → Bool) (h : 0 < cqiSelect ok) : ok (cqiSelect ok) = true :=
  cqiSelectAux_ok ok 15 h

/-- The reported CQI index is the highest one that satisfies the condition. -/
theorem cqiSelect_max (ok : Nat → Bool) (j : Nat) (h1 : cqiSelect ok < j) (h2 : j ≤ 15) :
    ok j = false := cqiSelectAux_max ok 15 j h1 h2

/-- Index 0 is reported only if no index from 1 to 15 qualifies. -/
theorem cqiSelect_zero (ok : Nat → Bool) (h : cqiSelect ok = 0) (j : Nat) (h1 : 1 ≤ j)
    (h2 : j ≤ 15) : ok j = false := cqiSelect_max ok j (by omega) h2

/-- If the predicate is downward closed in the sense that a rate that is received reliably keeps
being received reliably at every lower index, the selected index is the threshold of `ok`. -/
theorem cqiSelect_eq_of_threshold (ok : Nat → Bool) (m : Nat) (hm : m ≤ 15)
    (hok : ∀ i, 1 ≤ i → i ≤ 15 → (ok i = true ↔ i ≤ m)) : cqiSelect ok = m := by
  have hle := cqiSelect_le ok
  by_cases h0 : cqiSelect ok = 0
  · by_cases hm0 : m = 0
    · omega
    · have := cqiSelect_zero ok h0 m (by omega) hm
      have := (hok m (by omega) hm).2 (Nat.le_refl m)
      simp_all
  · have h1 := cqiSelect_ok ok (by omega)
    have h2 := (hok _ (by omega) hle).1 h1
    by_cases hne : cqiSelect ok = m
    · exact hne
    · have h3 := cqiSelect_max ok m (by omega) hm
      by_cases hm0 : m = 0
      · omega
      · have := (hok m (by omega) hm).2 (Nat.le_refl m)
        simp_all

/-! ### Table 5.2.2.1-1: sub-band differential CQI -/

/-- The offset level of a 2-bit sub-band differential CQI value (Table 5.2.2.1-1). -/
inductive CqiOffsetLevel where
  /-- Value 0: offset 0. -/
  | zero
  /-- Value 1: offset 1. -/
  | one
  /-- Value 2: offset 2 or more. -/
  | geTwo
  /-- Value 3: offset -1 or less. -/
  | leMinusOne
  deriving DecidableEq, Repr

/-- Table 5.2.2.1-1. -/
@[req "REQ-38214-5.2.2.1-017" "REQ-38214-5.2.2.1-018" "REQ-38214-5.2.2.1-019" "REQ-38214-5.2.2.1-020"]
def cqiOffsetLevel : Fin 4 → CqiOffsetLevel
  | 0 => .zero
  | 1 => .one
  | 2 => .geTwo
  | 3 => .leMinusOne

/-- Whether an actual offset (sub-band CQI index minus wideband CQI index) lies in a level. -/
def CqiOffsetLevel.contains : CqiOffsetLevel → Int → Bool
  | .zero, d => d = 0
  | .one, d => d = 1
  | .geTwo, d => 2 ≤ d
  | .leMinusOne, d => d ≤ -1

/-- Encoder of the 2-bit sub-band differential CQI: offset level `s − w` with `s` the sub-band
CQI index and `w` the wideband CQI index. -/
@[req "REQ-38214-5.2.2.1-013"]
def cqiDiffEncode (wideband sub : Nat) : Fin 4 :=
  if sub = wideband then 0
  else if sub = wideband + 1 then 1
  else if wideband + 2 ≤ sub then 2
  else 3

/-- The encoded value stands for a level that contains the real offset. -/
theorem cqiDiffEncode_sound (w s : Nat) :
    (cqiOffsetLevel (cqiDiffEncode w s)).contains ((s : Int) - w) = true := by
  unfold cqiDiffEncode
  split
  · simp [cqiOffsetLevel, CqiOffsetLevel.contains]; omega
  · split
    · simp [cqiOffsetLevel, CqiOffsetLevel.contains]; omega
    · split
      · simp [cqiOffsetLevel, CqiOffsetLevel.contains]; omega
      · simp [cqiOffsetLevel, CqiOffsetLevel.contains]; omega

/-- The four levels are disjoint: an offset lies in at most one level. -/
theorem cqiOffsetLevel_unique (d : Int) (v w : Fin 4)
    (hv : (cqiOffsetLevel v).contains d = true) (hw : (cqiOffsetLevel w).contains d = true) :
    v = w := by
  have h4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases h4 v with rfl | rfl | rfl | rfl <;> rcases h4 w with rfl | rfl | rfl | rfl <;>
    first | rfl | (simp [cqiOffsetLevel, CqiOffsetLevel.contains] at hv hw; omega)

/-- What is reported for one sub-band. -/
inductive SubbandCqi where
  /-- The 2-bit sub-band differential CQI. -/
  | differential (value : Fin 4)
  /-- A CQI index of the table selected by `cqi-Table`. -/
  | index (table : CqiTable) (value : Fin 16)
  deriving DecidableEq, Repr

/-- The report for one sub-band with CQI index `sub`: the 4-bit index itself when
`cqi-BitsPerSubband` is configured, otherwise the 2-bit differential to the wideband index. -/
@[req "REQ-38214-5.2.2.1-012" "REQ-38214-5.2.2.1-021" "REQ-38214-5.2.2.1-022"]
def subbandReport (bitsPerSubbandConfigured : Bool) (table : CqiTable) (wideband : Nat)
    (sub : Fin 16) : SubbandCqi :=
  if bitsPerSubbandConfigured then .index table sub
  else .differential (cqiDiffEncode wideband sub.val)

end FiveGLean.TS38214
