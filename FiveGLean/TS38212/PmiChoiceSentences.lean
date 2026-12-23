/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.PmiChoice

/-!
# TS 38.212 clauses 7.3.1.1.2 and 7.3.1.1.3: the field description, sentence by sentence

Each theorem is one "N bits according to Table X" sentence: under its conditions the model of
`PmiChoice.lean` picks that table and needs the stated number of bits. A theorem with the
format flag `f` also covers format 0_2, with its `-DCI-0-2` parameters.
-/

namespace FiveGLean.TS38212.PmiChoice

/-! ## First field, 4 and 2 antenna ports -/

@[req "REQ-38212-7.3.1.1.2-127" "REQ-38212-7.3.1.1.3-104"]
theorem first_table2 (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp ≠ .mode1) (htp : c.tp = false) (hlo : 2 ≤ (c.params f).firstRank) (hhi : (c.params f).firstRank ≤ 4) :
    (firstTable c f 4 = some (pmi2, col3 (c.params f).subset)) ∧
      firstBits c f 4 = some (match (c.params f).subset with | .fully => 6 | .partialNon => 5 | .nonCoherent => 4) := by
  have ht : firstTable c f 4 = some (pmi2, col3 (c.params f).subset) := by
    have hr : (c.params f).firstRank = 2 ∨ (c.params f).firstRank = 3 ∨ (c.params f).firstRank = 4 := by omega
    rcases hr with hr | hr | hr <;>
      simp [firstTable, choose4, oneLayer, hr, hfp, htp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-128" "REQ-38212-7.3.1.1.3-105"]
theorem first_table2A (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp = .mode1) (htp : c.tp = false) (hr : (c.params f).firstRank = 2) (hs : (c.params f).subset ≠ .fully) :
    (firstTable c f 4 = some (pmi2A, if (c.params f).subset = .partialNon then 0 else 1)) ∧
      firstBits c f 4 = some (if (c.params f).subset = .partialNon then 5 else 4) := by
  have ht : firstTable c f 4 = some (pmi2A, if (c.params f).subset = .partialNon then 0 else 1) := by
    cases h : (c.params f).subset <;> simp_all [firstTable, choose4, oneLayer, colPN]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-129" "REQ-38212-7.3.1.1.3-106"]
theorem first_table2B (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp = .mode1) (htp : c.tp = false) (hlo : 3 ≤ (c.params f).maxRank) (hr4 : (c.params f).firstRank ≤ 4) (hs : (c.params f).subset ≠ .fully) :
    (firstTable c f 4 = some (pmi2B, if (c.params f).subset = .partialNon then 0 else 1)) ∧
      firstBits c f 4 = some (if (c.params f).subset = .partialNon then 6 else 4) := by
  have ht : firstTable c f 4 = some (pmi2B, if (c.params f).subset = .partialNon then 0 else 1) := by
    have hge : (c.params f).maxRank ≤ (c.params f).firstRank := RankParams.maxRank_le_firstRank _
    have hr : (c.params f).firstRank = 3 ∨ (c.params f).firstRank = 4 := by omega
    cases h : (c.params f).subset <;> rcases hr with hr | hr <;>
      simp_all [firstTable, choose4, oneLayer, colPN]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-130" "REQ-38212-7.3.1.1.3-107"]
theorem first_table3 (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp ≠ .mode1) (h1 : c.tp = true ∨ (c.params f).firstRank = 1) :
    (firstTable c f 4 = some (pmi3, col3 (c.params f).subset)) ∧
      firstBits c f 4 = some (match (c.params f).subset with | .fully => 5 | .partialNon => 4 | .nonCoherent => 2) := by
  have ht : firstTable c f 4 = some (pmi3, col3 (c.params f).subset) := by
    have ho : oneLayer c.tp (c.params f).firstRank = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    simp [firstTable, choose4, ho, hfp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-131" "REQ-38212-7.3.1.1.3-108"]
theorem first_table3A (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp = .mode1) (h1 : c.tp = true ∨ (c.params f).firstRank = 1) (hs : (c.params f).subset ≠ .fully) :
    (firstTable c f 4 = some (pmi3A, if (c.params f).subset = .partialNon then 0 else 1)) ∧
      firstBits c f 4 = some (if (c.params f).subset = .partialNon then 4 else 3) := by
  have ht : firstTable c f 4 = some (pmi3A, if (c.params f).subset = .partialNon then 0 else 1) := by
    have ho : oneLayer c.tp (c.params f).firstRank = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    cases h : (c.params f).subset <;> simp_all [firstTable, choose4, colPN]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-132" "REQ-38212-7.3.1.1.3-109"]
theorem first_table4 (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp ≠ .mode1) (htp : c.tp = false) (hr : (c.params f).firstRank = 2) (hs : (c.params f).subset ≠ .partialNon) :
    (firstTable c f 2 = some (pmi4, if (c.params f).subset = .fully then 0 else 1)) ∧
      firstBits c f 2 = some (if (c.params f).subset = .fully then 4 else 2) := by
  have ht : firstTable c f 2 = some (pmi4, if (c.params f).subset = .fully then 0 else 1) := by
    cases h : (c.params f).subset <;> simp_all [firstTable, choose2, oneLayer, colFN]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-133" "REQ-38212-7.3.1.1.3-110"]
theorem first_table4A (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp = .mode1) (htp : c.tp = false) (hr : (c.params f).firstRank = 2) (hs : (c.params f).subset = .nonCoherent) :
    (firstTable c f 2 = some (pmi4A, 0)) ∧
      firstBits c f 2 = some (2) := by
  have ht : firstTable c f 2 = some (pmi4A, 0) := by
    simp [firstTable, choose2, oneLayer, colN, hfp, htp, hr, hs]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  decide +kernel

@[req "REQ-38212-7.3.1.1.2-134" "REQ-38212-7.3.1.1.3-111"]
theorem first_table5 (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp ≠ .mode1) (h1 : c.tp = true ∨ (c.params f).firstRank = 1) (hs : (c.params f).subset ≠ .partialNon) :
    (firstTable c f 2 = some (pmi5, if (c.params f).subset = .fully then 0 else 1)) ∧
      firstBits c f 2 = some (if (c.params f).subset = .fully then 3 else 1) := by
  have ht : firstTable c f 2 = some (pmi5, if (c.params f).subset = .fully then 0 else 1) := by
    have ho : oneLayer c.tp (c.params f).firstRank = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    cases h : (c.params f).subset <;> simp_all [firstTable, choose2, colFN]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-135" "REQ-38212-7.3.1.1.3-112"]
theorem first_table5A (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp = .mode1) (h1 : c.tp = true ∨ (c.params f).firstRank = 1) (hs : (c.params f).subset = .nonCoherent) :
    (firstTable c f 2 = some (pmi5A, 0)) ∧
      firstBits c f 2 = some (2) := by
  have ht : firstTable c f 2 = some (pmi5A, 0) := by
    have ho : oneLayer c.tp (c.params f).firstRank = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    simp [firstTable, choose2, colN, ho, hfp, hs]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  decide +kernel

/-! ## First field, 3 antenna ports -/

@[req "REQ-38212-7.3.1.1.2-154" "REQ-38212-7.3.1.1.3-123"]
theorem first_table5T (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp = .absent ∨ c.fp = .fullpower) (htp : c.tp = false) (hlo : 2 ≤ (c.params f).maxRank) (hhi : (c.params f).maxRank ≤ 3) :
    (firstTable c f 3 = some (pmi5T, 0)) ∧
      firstBits c f 3 = some (3) := by
  have ht : firstTable c f 3 = some (pmi5T, 0) := by
    have hr : (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 := by omega
    rcases hfp with hfp | hfp <;> rcases hr with hr | hr <;>
      simp [firstTable, choose3, oneLayer, hfp, htp, hr]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  decide +kernel

@[req "REQ-38212-7.3.1.1.2-155" "REQ-38212-7.3.1.1.3-124"]
theorem first_table5U (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hfp : c.fp = .absent ∨ c.fp = .fullpower) (h1 : c.tp = true ∨ (c.params f).maxRank = 1) :
    (firstTable c f 3 = some (pmi5U, 0)) ∧
      firstBits c f 3 = some (2) := by
  have ht : firstTable c f 3 = some (pmi5U, 0) := by
    have ho : oneLayer c.tp (c.params f).maxRank = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    rcases hfp with hfp | hfp <;> simp [firstTable, choose3, ho, hfp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  decide +kernel

/-! ## First field, 8 antenna ports -/

@[req "REQ-38212-7.3.1.1.2-136"]
theorem first_table5B (c : Config)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook1) (htp : c.tp = false) (hr : (c.params false).maxRank = 8) :
    (firstTable c false 8 = some (pmi5B, (if c.ng1n4n1 then 0 else 1))) ∧
      firstBits c false 8 = some (7) := by
  have ht : firstTable c false 8 = some (pmi5B, (if c.ng1n4n1 then 0 else 1)) := by
    simp [firstTable, choose8, hk, htp, hr]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  cases c.ng1n4n1 <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-137"]
theorem first_table5C (c : Config)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook1) (htp : c.tp = false) (hr : (c.params false).maxRank = 7) :
    (firstTable c false 8 = some (pmi5C, (if c.ng1n4n1 then 0 else 1))) ∧
      firstBits c false 8 = some (7) := by
  have ht : firstTable c false 8 = some (pmi5C, (if c.ng1n4n1 then 0 else 1)) := by
    simp [firstTable, choose8, hk, htp, hr]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  cases c.ng1n4n1 <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-138" "REQ-38212-7.3.1.1.3-113"]
theorem first_table5D (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook1) (htp : c.tp = false) (hlo : 4 ≤ (c.params f).maxRank) (hhi : (c.params f).maxRank ≤ 6) :
    (firstTable c f 8 = some (pmi5D, (c.params f).maxRank - 4)) ∧
      firstBits c f 8 = some (7) := by
  have ht : firstTable c f 8 = some (pmi5D, (c.params f).maxRank - 4) := by
    have hr : (c.params f).maxRank = 4 ∨ (c.params f).maxRank = 5 ∨ (c.params f).maxRank = 6 := by omega
    rcases hr with hr | hr | hr <;>
      simp [firstTable, choose8, hr, hk, htp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  have hr : (c.params f).maxRank = 4 ∨ (c.params f).maxRank = 5 ∨ (c.params f).maxRank = 6 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-139" "REQ-38212-7.3.1.1.3-114"]
theorem first_table5E (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook1) (h : c.tp = true ∨ (1 ≤ (c.params f).maxRank ∧ (c.params f).maxRank ≤ 3)) :
    (firstTable c f 8 = some (pmi5E, if c.tp then 0 else (c.params f).maxRank - 1)) ∧
      firstBits c f 8 = some (if c.tp = true ∨ (c.params f).maxRank = 1 then 4 else if (c.params f).maxRank = 2 then 6 else 7) := by
  have ht : firstTable c f 8 = some (pmi5E, if c.tp then 0 else (c.params f).maxRank - 1) := by
    rcases h with h | ⟨hlo, hhi⟩
    · simp [firstTable, choose8, h, hk]
    · have hr : (c.params f).maxRank = 1 ∨ (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 := by omega
      cases htp : c.tp <;> rcases hr with hr | hr | hr <;>
        simp [firstTable, choose8, htp, hr, hk]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  rcases h with h | ⟨hlo, hhi⟩
  · simp only [h, ite_true, true_or]
    decide +kernel
  · have hr : (c.params f).maxRank = 1 ∨ (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 := by omega
    cases c.tp <;> rcases hr with hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-140"]
theorem first_table5F (c : Config)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook4) (hfp : c.fp ≠ .mode1) (htp : c.tp = false) (hlo : 5 ≤ (c.params false).maxRank) (hhi : (c.params false).maxRank ≤ 8) :
    (firstTable c false 8 = some (pmi5F, (c.params false).maxRank - 5)) ∧
      firstBits c false 8 = some (8) := by
  have ht : firstTable c false 8 = some (pmi5F, (c.params false).maxRank - 5) := by
    have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
    rcases hr with hr | hr | hr | hr <;>
      simp [firstTable, choose8, hr, hk, hfp, htp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-141" "REQ-38212-7.3.1.1.3-115"]
theorem first_table5G (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook4) (hfp : c.fp ≠ .mode1) (htp : c.tp = false) (hlo : 2 ≤ (c.params f).maxRank) (hhi : (c.params f).maxRank ≤ 4) :
    (firstTable c f 8 = some (pmi5G, (c.params f).maxRank - 2)) ∧
      firstBits c f 8 = some ((c.params f).maxRank + 4) := by
  have ht : firstTable c f 8 = some (pmi5G, (c.params f).maxRank - 2) := by
    have hr : (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
    rcases hr with hr | hr | hr <;>
      simp [firstTable, choose8, hr, hk, hfp, htp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  have hr : (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-142" "REQ-38212-7.3.1.1.3-116"]
theorem first_table5H (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook4) (hfp : c.fp ≠ .mode1) (h : c.tp = true ∨ (c.params f).maxRank = 1) :
    (firstTable c f 8 = some (pmi5H, 0)) ∧
      firstBits c f 8 = some (3) := by
  have ht : firstTable c f 8 = some (pmi5H, 0) := by
    rcases h with h | h
    · simp [firstTable, choose8, oneLayer, h, hk, hfp]
    · cases htp : c.tp <;> simp [firstTable, choose8, oneLayer, htp, h, hk, hfp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  decide +kernel

@[req "REQ-38212-7.3.1.1.2-143"]
theorem first_table5I (c : Config)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook2) (hfp : c.fp ≠ .mode1) (htp : c.tp = false) (hlo : 5 ≤ (c.params false).maxRank) (hhi : (c.params false).maxRank ≤ 8) :
    (firstTable c false 8 = some (pmi5I, (c.params false).maxRank - 5)) ∧
      firstBits c false 8 = some (10) := by
  have ht : firstTable c false 8 = some (pmi5I, (c.params false).maxRank - 5) := by
    have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
    rcases hr with hr | hr | hr | hr <;>
      simp [firstTable, choose8, hr, hk, hfp, htp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-144" "REQ-38212-7.3.1.1.3-117"]
theorem first_table5J (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook2) (hfp : c.fp ≠ .mode1) (h : c.tp = true ∨ (1 ≤ (c.params f).maxRank ∧ (c.params f).maxRank ≤ 4)) :
    (firstTable c f 8 = some (pmi5J, if c.tp then 0 else (c.params f).maxRank - 1)) ∧
      firstBits c f 8 = some (if c.tp = true ∨ (c.params f).maxRank = 1 then 5 else if (c.params f).maxRank = 2 then 9 else 10) := by
  have ht : firstTable c f 8 = some (pmi5J, if c.tp then 0 else (c.params f).maxRank - 1) := by
    rcases h with h | ⟨hlo, hhi⟩
    · simp [firstTable, choose8, h, hk, hfp]
    · have hr : (c.params f).maxRank = 1 ∨ (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
      cases htp : c.tp <;> rcases hr with hr | hr | hr | hr <;>
        simp [firstTable, choose8, htp, hr, hk, hfp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  rcases h with h | ⟨hlo, hhi⟩
  · simp only [h, ite_true, true_or]
    decide +kernel
  · have hr : (c.params f).maxRank = 1 ∨ (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
    cases c.tp <;> rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-145"]
theorem first_table5K (c : Config)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook3) (hfp : c.fp ≠ .mode1) (htp : c.tp = false) (hlo : 5 ≤ (c.params false).maxRank) (hhi : (c.params false).maxRank ≤ 8) :
    (firstTable c false 8 = some (pmi5K, (c.params false).maxRank - 5)) ∧
      firstBits c false 8 = some (10) := by
  have ht : firstTable c false 8 = some (pmi5K, (c.params false).maxRank - 5) := by
    have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
    rcases hr with hr | hr | hr | hr <;>
      simp [firstTable, choose8, hr, hk, hfp, htp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide +kernel

/-- Table 7.3.1.1.2-5L needs 11 bits at rank 4, where the sentence states at most 10
(F38212-3), so it is not linked. -/
theorem first_table5L (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook3) (hfp : c.fp ≠ .mode1) (h : c.tp = true ∨ (1 ≤ (c.params f).maxRank ∧ (c.params f).maxRank ≤ 4)) :
    (firstTable c f 8 = some (pmi5L, if c.tp then 0 else (c.params f).maxRank - 1)) ∧
      firstBits c f 8 = some (if c.tp = true ∨ (c.params f).maxRank = 1 then 4 else if (c.params f).maxRank = 2 then 7
        else if (c.params f).maxRank = 3 then 9 else 11) := by
  have ht : firstTable c f 8 = some (pmi5L, if c.tp then 0 else (c.params f).maxRank - 1) := by
    rcases h with h | ⟨hlo, hhi⟩
    · simp [firstTable, choose8, h, hk, hfp]
    · have hr : (c.params f).maxRank = 1 ∨ (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
      cases htp : c.tp <;> rcases hr with hr | hr | hr | hr <;>
        simp [firstTable, choose8, htp, hr, hk, hfp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  rcases h with h | ⟨hlo, hhi⟩
  · simp only [h, ite_true, true_or]
    decide +kernel
  · have hr : (c.params f).maxRank = 1 ∨ (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
    cases c.tp <;> rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-147" "REQ-38212-7.3.1.1.3-119"]
theorem first_table5M (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook4) (hfp : c.fp = .mode1) (htp : c.tp = false) (hlo : 2 ≤ (c.params f).maxRank) (hhi : (c.params f).maxRank ≤ 4) :
    (firstTable c f 8 = some (pmi5M, (c.params f).maxRank - 2)) ∧
      firstBits c f 8 = some ((c.params f).maxRank + 4) := by
  have ht : firstTable c f 8 = some (pmi5M, (c.params f).maxRank - 2) := by
    have hr : (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
    rcases hr with hr | hr | hr <;>
      simp [firstTable, choose8, hr, hk, hfp, htp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  have hr : (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-148" "REQ-38212-7.3.1.1.3-120"]
theorem first_table5N (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook4) (hfp : c.fp = .mode1) (h : c.tp = true ∨ (c.params f).maxRank = 1) :
    (firstTable c f 8 = some (pmi5N, 0)) ∧
      firstBits c f 8 = some (4) := by
  have ht : firstTable c f 8 = some (pmi5N, 0) := by
    rcases h with h | h
    · simp [firstTable, choose8, oneLayer, h, hk, hfp]
    · cases htp : c.tp <;> simp [firstTable, choose8, oneLayer, htp, h, hk, hfp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  decide +kernel

@[req "REQ-38212-7.3.1.1.2-149" "REQ-38212-7.3.1.1.3-121"]
theorem first_table5O (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook2) (hfp : c.fp = .mode1) (h : c.tp = true ∨ (1 ≤ (c.params f).maxRank ∧ (c.params f).maxRank ≤ 4)) :
    (firstTable c f 8 = some (pmi5O, if c.tp then 0 else (c.params f).maxRank - 1)) ∧
      firstBits c f 8 = some (if c.tp = true ∨ (c.params f).maxRank = 1 then 6 else if (c.params f).maxRank = 2 then 9 else 10) := by
  have ht : firstTable c f 8 = some (pmi5O, if c.tp then 0 else (c.params f).maxRank - 1) := by
    rcases h with h | ⟨hlo, hhi⟩
    · simp [firstTable, choose8, h, hk, hfp]
    · have hr : (c.params f).maxRank = 1 ∨ (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
      cases htp : c.tp <;> rcases hr with hr | hr | hr | hr <;>
        simp [firstTable, choose8, htp, hr, hk, hfp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  rcases h with h | ⟨hlo, hhi⟩
  · simp only [h, ite_true, true_or]
    decide +kernel
  · have hr : (c.params f).maxRank = 1 ∨ (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
    cases c.tp <;> rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-150" "REQ-38212-7.3.1.1.3-122"]
theorem first_table5P (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook3) (hfp : c.fp = .mode1) (h : c.tp = true ∨ (1 ≤ (c.params f).maxRank ∧ (c.params f).maxRank ≤ 4)) :
    (firstTable c f 8 = some (pmi5P, if c.tp then 0 else (c.params f).maxRank - 1)) ∧
      firstBits c f 8 = some (if c.tp = true ∨ (c.params f).maxRank = 1 then 5 else if (c.params f).maxRank = 2 then 7
        else if (c.params f).maxRank = 3 then 9 else 10) := by
  have ht : firstTable c f 8 = some (pmi5P, if c.tp then 0 else (c.params f).maxRank - 1) := by
    rcases h with h | ⟨hlo, hhi⟩
    · simp [firstTable, choose8, h, hk, hfp]
    · have hr : (c.params f).maxRank = 1 ∨ (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
      cases htp : c.tp <;> rcases hr with hr | hr | hr | hr <;>
        simp [firstTable, choose8, htp, hr, hk, hfp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  rcases h with h | ⟨hlo, hhi⟩
  · simp only [h, ite_true, true_or]
    decide +kernel
  · have hr : (c.params f).maxRank = 1 ∨ (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
    cases c.tp <;> rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-151"]
theorem first_table5Q (c : Config)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook4) (hfp : c.fp = .mode1) (htp : c.tp = false) (hlo : 5 ≤ (c.params false).maxRank) (hhi : (c.params false).maxRank ≤ 8) :
    (firstTable c false 8 = some (pmi5Q, (c.params false).maxRank - 5)) ∧
      firstBits c false 8 = some (if (c.params false).maxRank ≤ 6 then 8 else 9) := by
  have ht : firstTable c false 8 = some (pmi5Q, (c.params false).maxRank - 5) := by
    have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
    rcases hr with hr | hr | hr | hr <;>
      simp [firstTable, choose8, hr, hk, hfp, htp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-152"]
theorem first_table5R (c : Config)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook2) (hfp : c.fp = .mode1) (htp : c.tp = false) (hlo : 5 ≤ (c.params false).maxRank) (hhi : (c.params false).maxRank ≤ 8) :
    (firstTable c false 8 = some (pmi5R, (c.params false).maxRank - 5)) ∧
      firstBits c false 8 = some (10) := by
  have ht : firstTable c false 8 = some (pmi5R, (c.params false).maxRank - 5) := by
    have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
    rcases hr with hr | hr | hr | hr <;>
      simp [firstTable, choose8, hr, hk, hfp, htp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-153"]
theorem first_table5S (c : Config)
    (hc : c.nonCodebook = false) (hk : c.codebook = .codebook3) (hfp : c.fp = .mode1) (htp : c.tp = false) (hlo : 5 ≤ (c.params false).maxRank) (hhi : (c.params false).maxRank ≤ 8) :
    (firstTable c false 8 = some (pmi5S, (c.params false).maxRank - 5)) ∧
      firstBits c false 8 = some (10) := by
  have ht : firstTable c false 8 = some (pmi5S, (c.params false).maxRank - 5) := by
    have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
    rcases hr with hr | hr | hr | hr <;>
      simp [firstTable, choose8, hr, hk, hfp, htp]
  refine ⟨ht, ?_⟩
  rw [firstBits_of ht hc (by decide)]
  have hr : (c.params false).maxRank = 5 ∨ (c.params false).maxRank = 6 ∨ (c.params false).maxRank = 7 ∨ (c.params false).maxRank = 8 := by omega
  rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide +kernel

/-! ## Second field -/

@[req "REQ-38212-7.3.1.1.2-166" "REQ-38212-7.3.1.1.3-134"]
theorem second_table2C (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp ≠ .mode1) (htp : c.tp = false) (hlo : 2 ≤ (c.params f).secondRank) (hhi : (c.params f).secondRank ≤ 4) :
    (secondTable c f 4 = some (pmi2C, col3 (c.params f).subset) ∧
      SameLayers (pmi2C, col3 (c.params f).subset)) ∧
      secondBits c f true 4 = some (match (c.params f).subset with | .fully => 5 | .partialNon => 4 | .nonCoherent => 3) := by
  have ht : secondTable c f 4 = some (pmi2C, col3 (c.params f).subset) := by
    have hr : (c.params f).secondRank = 2 ∨ (c.params f).secondRank = 3 ∨ (c.params f).secondRank = 4 := by omega
    rcases hr with hr | hr | hr <;>
      simp [secondTable, oneLayer, hr, hfp, htp, hm]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-167" "REQ-38212-7.3.1.1.3-135"]
theorem second_table2D (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp = .mode1) (htp : c.tp = false) (hr : (c.params f).secondRank = 2) (hs : (c.params f).subset ≠ .fully) :
    (secondTable c f 4 = some (pmi2D, if (c.params f).subset = .partialNon then 0 else 1) ∧
      SameLayers (pmi2D, if (c.params f).subset = .partialNon then 0 else 1)) ∧
      secondBits c f true 4 = some (if (c.params f).subset = .partialNon then 4 else 3) := by
  have ht : secondTable c f 4 = some (pmi2D, if (c.params f).subset = .partialNon then 0 else 1) := by
    cases h : (c.params f).subset <;> simp_all [secondTable, oneLayer, colPN]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-168" "REQ-38212-7.3.1.1.3-136"]
theorem second_table2E (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp = .mode1) (htp : c.tp = false) (hsf : (c.params f).sfn = none) (hlo : 3 ≤ (c.params f).maxRank) (hhi : (c.params f).maxRank ≤ 4) (hs : (c.params f).subset ≠ .fully) :
    (secondTable c f 4 = some (pmi2E, if (c.params f).subset = .partialNon then 0 else 1) ∧
      SameLayers (pmi2E, if (c.params f).subset = .partialNon then 0 else 1)) ∧
      secondBits c f true 4 = some (if (c.params f).subset = .partialNon then 4 else 3) := by
  have ht : secondTable c f 4 = some (pmi2E, if (c.params f).subset = .partialNon then 0 else 1) := by
    have hr : (c.params f).maxRank = 3 ∨ (c.params f).maxRank = 4 := by omega
    cases h : (c.params f).subset <;> rcases hr with hr | hr <;>
      simp_all [secondTable, oneLayer, colPN, RankParams.secondRank]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-169" "REQ-38212-7.3.1.1.3-137"]
theorem second_table3 (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp ≠ .mode1) (h1 : c.tp = true ∨ (c.params f).secondRank = 1) :
    (secondTable c f 4 = some (pmi3, col3 (c.params f).subset) ∧
      SameLayers (pmi3, col3 (c.params f).subset)) ∧
      secondBits c f true 4 = some (match (c.params f).subset with | .fully => 5 | .partialNon => 4 | .nonCoherent => 2) := by
  have ht : secondTable c f 4 = some (pmi3, col3 (c.params f).subset) := by
    have ho : oneLayer c.tp (c.params f).secondRank = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    simp [secondTable, ho, hfp, hm]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-170" "REQ-38212-7.3.1.1.3-138"]
theorem second_table3A (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp = .mode1) (h1 : c.tp = true ∨ (c.params f).secondRank = 1) (hs : (c.params f).subset ≠ .fully) :
    (secondTable c f 4 = some (pmi3A, if (c.params f).subset = .partialNon then 0 else 1) ∧
      SameLayers (pmi3A, if (c.params f).subset = .partialNon then 0 else 1)) ∧
      secondBits c f true 4 = some (if (c.params f).subset = .partialNon then 4 else 3) := by
  have ht : secondTable c f 4 = some (pmi3A, if (c.params f).subset = .partialNon then 0 else 1) := by
    have ho : oneLayer c.tp (c.params f).secondRank = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    cases h : (c.params f).subset <;> simp_all [secondTable, colPN]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-171" "REQ-38212-7.3.1.1.3-139"]
theorem second_table4B (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp ≠ .mode1) (htp : c.tp = false) (hr : (c.params f).secondRank = 2) (hs : (c.params f).subset ≠ .partialNon) :
    (secondTable c f 2 = some (pmi4B, if (c.params f).subset = .fully then 0 else 1) ∧
      SameLayers (pmi4B, if (c.params f).subset = .fully then 0 else 1)) ∧
      secondBits c f true 2 = some (if (c.params f).subset = .fully then 3 else 1) := by
  have ht : secondTable c f 2 = some (pmi4B, if (c.params f).subset = .fully then 0 else 1) := by
    cases h : (c.params f).subset <;> simp_all [secondTable, oneLayer, colFN]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-172" "REQ-38212-7.3.1.1.3-140"]
theorem second_table4C (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp = .mode1) (htp : c.tp = false) (hr : (c.params f).secondRank = 2) (hs : (c.params f).subset = .nonCoherent) :
    (secondTable c f 2 = some (pmi4C, 0) ∧
      SameLayers (pmi4C, 0)) ∧
      secondBits c f true 2 = some (2) := by
  have ht : secondTable c f 2 = some (pmi4C, 0) := by
    simp [secondTable, oneLayer, colN, hfp, htp, hr, hs, hm]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  decide +kernel

@[req "REQ-38212-7.3.1.1.2-173" "REQ-38212-7.3.1.1.3-141"]
theorem second_table5 (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp ≠ .mode1) (h1 : c.tp = true ∨ (c.params f).secondRank = 1) (hs : (c.params f).subset ≠ .partialNon) :
    (secondTable c f 2 = some (pmi5, if (c.params f).subset = .fully then 0 else 1) ∧
      SameLayers (pmi5, if (c.params f).subset = .fully then 0 else 1)) ∧
      secondBits c f true 2 = some (if (c.params f).subset = .fully then 3 else 1) := by
  have ht : secondTable c f 2 = some (pmi5, if (c.params f).subset = .fully then 0 else 1) := by
    have ho : oneLayer c.tp (c.params f).secondRank = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    cases h : (c.params f).subset <;> simp_all [secondTable, colFN]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params f).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-174" "REQ-38212-7.3.1.1.3-142"]
theorem second_table5A (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp = .mode1) (h1 : c.tp = true ∨ (c.params f).secondRank = 1) (hs : (c.params f).subset = .nonCoherent) :
    (secondTable c f 2 = some (pmi5A, 0) ∧
      SameLayers (pmi5A, 0)) ∧
      secondBits c f true 2 = some (2) := by
  have ht : secondTable c f 2 = some (pmi5A, 0) := by
    have ho : oneLayer c.tp (c.params f).secondRank = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    simp [secondTable, colN, ho, hfp, hm, hs]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  decide +kernel

@[req "REQ-38212-7.3.1.1.2-175" "REQ-38212-7.3.1.1.3-143"]
theorem second_table5V (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp = .absent ∨ c.fp = .fullpower) (htp : c.tp = false) (hlo : 2 ≤ (c.params f).maxRank) (hhi : (c.params f).maxRank ≤ 3) :
    (secondTable c f 3 = some (pmi5V, 0) ∧
      SameLayers (pmi5V, 0)) ∧
      secondBits c f true 3 = some (2) := by
  have ht : secondTable c f 3 = some (pmi5V, 0) := by
    have hr : (c.params f).maxRank = 2 ∨ (c.params f).maxRank = 3 := by omega
    rcases hfp with hfp | hfp <;> rcases hr with hr | hr <;>
      simp [secondTable, oneLayer, hfp, htp, hr, hm]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  decide +kernel

@[req "REQ-38212-7.3.1.1.2-176" "REQ-38212-7.3.1.1.3-144"]
theorem second_table5U (c : Config) (f : Bool)
    (hc : c.nonCodebook = false) (hm : (c.params f).sdm = none) (hfp : c.fp = .absent ∨ c.fp = .fullpower) (h1 : c.tp = true ∨ (c.params f).maxRank = 1) :
    (secondTable c f 3 = some (pmi5U, 0) ∧
      SameLayers (pmi5U, 0)) ∧
      secondBits c f true 3 = some (2) := by
  have ht : secondTable c f 3 = some (pmi5U, 0) := by
    have ho : oneLayer c.tp (c.params f).maxRank = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    rcases hfp with hfp | hfp <;> simp [secondTable, ho, hfp, hm]
  refine ⟨⟨ht, sameLayers _⟩, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  decide +kernel

/-! ## Second field with `multipanelSchemeSDM` (format 0_1) -/

@[req "REQ-38212-7.3.1.1.2-177"]
theorem sdm_table2 (c : Config) (r : Nat)
    (hc : c.nonCodebook = false) (hm : (c.params false).sdm = some r) (hfp : c.fp ≠ .mode1) (htp : c.tp = false) (hr : r = 2) :
    (secondTable c false 4 = some (pmi2, col3 (c.params false).subset)) ∧
      secondBits c false true 4 = some (match (c.params false).subset with | .fully => 6 | .partialNon => 5 | .nonCoherent => 4) := by
  have ht : secondTable c false 4 = some (pmi2, col3 (c.params false).subset) := by
    subst hr
    simp [secondTable, choose4, oneLayer, hm, hfp, htp]
  refine ⟨ht, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params false).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-178"]
theorem sdm_table2A (c : Config) (r : Nat)
    (hc : c.nonCodebook = false) (hm : (c.params false).sdm = some r) (hfp : c.fp = .mode1) (htp : c.tp = false) (hr : r = 2) (hs : (c.params false).subset ≠ .fully) :
    (secondTable c false 4 = some (pmi2A, if (c.params false).subset = .partialNon then 0 else 1)) ∧
      secondBits c false true 4 = some (if (c.params false).subset = .partialNon then 5 else 4) := by
  have ht : secondTable c false 4 = some (pmi2A, if (c.params false).subset = .partialNon then 0 else 1) := by
    subst hr
    cases h : (c.params false).subset <;> simp_all [secondTable, choose4, oneLayer, colPN]
  refine ⟨ht, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params false).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-179"]
theorem sdm_table3 (c : Config) (r : Nat)
    (hc : c.nonCodebook = false) (hm : (c.params false).sdm = some r) (hfp : c.fp ≠ .mode1) (hr : r = 1 ∨ r = 2) (h1 : c.tp = true ∨ r = 1) :
    (secondTable c false 4 = some (pmi3, col3 (c.params false).subset)) ∧
      secondBits c false true 4 = some (match (c.params false).subset with | .fully => 5 | .partialNon => 4 | .nonCoherent => 2) := by
  have ht : secondTable c false 4 = some (pmi3, col3 (c.params false).subset) := by
    have ho : oneLayer c.tp r = true := by
      rcases h1 with h | h <;> simp [oneLayer, h]
    rcases hr with hr | hr <;> subst hr <;>
    simp [secondTable, choose4, hm, ho, hfp]
  refine ⟨ht, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params false).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-180"]
theorem sdm_table3A (c : Config) (r : Nat)
    (hc : c.nonCodebook = false) (hm : (c.params false).sdm = some r) (hfp : c.fp = .mode1) (hr : r = 1) (hs : (c.params false).subset ≠ .fully) :
    (secondTable c false 4 = some (pmi3A, if (c.params false).subset = .partialNon then 0 else 1)) ∧
      secondBits c false true 4 = some (if (c.params false).subset = .partialNon then 4 else 3) := by
  have ht : secondTable c false 4 = some (pmi3A, if (c.params false).subset = .partialNon then 0 else 1) := by
    subst hr
    cases h : (c.params false).subset <;> simp_all [secondTable, choose4, oneLayer, colPN]
  refine ⟨ht, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params false).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-181"]
theorem sdm_table4 (c : Config) (r : Nat)
    (hc : c.nonCodebook = false) (hm : (c.params false).sdm = some r) (hfp : c.fp ≠ .mode1) (htp : c.tp = false) (hr : r = 2) (hs : (c.params false).subset ≠ .partialNon) :
    (secondTable c false 2 = some (pmi4, if (c.params false).subset = .fully then 0 else 1)) ∧
      secondBits c false true 2 = some (if (c.params false).subset = .fully then 4 else 2) := by
  have ht : secondTable c false 2 = some (pmi4, if (c.params false).subset = .fully then 0 else 1) := by
    subst hr
    cases h : (c.params false).subset <;> simp_all [secondTable, choose2, oneLayer, colFN]
  refine ⟨ht, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params false).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-182"]
theorem sdm_table4A (c : Config) (r : Nat)
    (hc : c.nonCodebook = false) (hm : (c.params false).sdm = some r) (hfp : c.fp = .mode1) (htp : c.tp = false) (hr : r = 2) (hs : (c.params false).subset = .nonCoherent) :
    (secondTable c false 2 = some (pmi4A, 0)) ∧
      secondBits c false true 2 = some (2) := by
  have ht : secondTable c false 2 = some (pmi4A, 0) := by
    subst hr
    simp [secondTable, choose2, oneLayer, colN, hm, hfp, htp, hs]
  refine ⟨ht, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  decide +kernel

@[req "REQ-38212-7.3.1.1.2-183"]
theorem sdm_table5 (c : Config) (r : Nat)
    (hc : c.nonCodebook = false) (hm : (c.params false).sdm = some r) (hfp : c.fp ≠ .mode1) (hr : r = 1) (hs : (c.params false).subset ≠ .partialNon) :
    (secondTable c false 2 = some (pmi5, if (c.params false).subset = .fully then 0 else 1)) ∧
      secondBits c false true 2 = some (if (c.params false).subset = .fully then 3 else 1) := by
  have ht : secondTable c false 2 = some (pmi5, if (c.params false).subset = .fully then 0 else 1) := by
    subst hr
    cases h : (c.params false).subset <;> simp_all [secondTable, choose2, oneLayer, colFN]
  refine ⟨ht, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  generalize (c.params false).subset = s
  cases s <;> decide +kernel

@[req "REQ-38212-7.3.1.1.2-184"]
theorem sdm_table5A (c : Config) (r : Nat)
    (hc : c.nonCodebook = false) (hm : (c.params false).sdm = some r) (hfp : c.fp = .mode1) (hr : r = 1) (hs : (c.params false).subset = .nonCoherent) :
    (secondTable c false 2 = some (pmi5A, 0)) ∧
      secondBits c false true 2 = some (2) := by
  have ht : secondTable c false 2 = some (pmi5A, 0) := by
    subst hr
    simp [secondTable, choose2, oneLayer, colN, hm, hfp, hs]
  refine ⟨ht, ?_⟩
  rw [secondBits_of ht hc (by decide)]
  decide +kernel

end FiveGLean.TS38212.PmiChoice
