/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38212.Sch
import FiveGLean.TS38212.Bch
import FiveGLean.TS38212.Dci
import FiveGLean.TS38212.UciPusch
import FiveGLean.Core.Spec

/-!
# TS 38.212: requirement links and case theorems

Each declaration carries at most four requirement ids, those of sentences that it encodes.
Where a rule of the specification has several cases, the cases are stated as theorems, so
that each sentence group is tied to a checked statement. Table rows are in `TableRows.lean`.
-/

namespace FiveGLean.TS38212

/-! ## 5.1 CRC -/

attribute [req "REQ-38212-5.1-003"] gCRC24A
attribute [req "REQ-38212-5.1-004"] gCRC24B
attribute [req "REQ-38212-5.1-005"] gCRC24C
attribute [req "REQ-38212-5.1-006"] gCRC16
attribute [req "REQ-38212-5.1-007"] gCRC11
attribute [req "REQ-38212-5.1-008"] gCRC6
attribute [req "REQ-38212-5.1-002"] crcParity
attribute [req "REQ-38212-5.1-013"] crcAttach
attribute [req "REQ-38212-5.1-009" "REQ-38212-5.1-011"] crc_residue_zero

/-! ## 5.2 Code block segmentation -/

attribute [req "REQ-38212-5.2.1-007" "REQ-38212-5.2.1-009" "REQ-38212-5.2.1-012"
  "REQ-38212-5.2.1-017"] segmentPolar

/-- Clause 5.2.1: two code blocks when `I_seg = 1`, one otherwise. -/
@[req "REQ-38212-5.2.1-002" "REQ-38212-5.2.1-003" "REQ-38212-5.2.1-004" "REQ-38212-5.2.1-005"]
theorem segmentPolar_length (g : Bits) (Iseg : Bool) (a : Bits) :
    (segmentPolar g Iseg a).length = if Iseg then 2 else 1 := by
  simp [segmentPolar]

/-- Clause 5.2.2: maximum code block size of base graph 1. -/
@[req "REQ-38212-5.2.2-003" "REQ-38212-5.2.2-004"]
theorem kcb_bg1 : Kcb .bg1 = 8448 := rfl

/-- Clause 5.2.2: maximum code block size of base graph 2. -/
@[req "REQ-38212-5.2.2-005" "REQ-38212-5.2.2-006"]
theorem kcb_bg2 : Kcb .bg2 = 3840 := rfl

/-- Clause 5.2.2: `K_b = 22` for base graph 1. -/
@[req "REQ-38212-5.2.2-024" "REQ-38212-5.2.2-025"]
theorem kb_bg1 (B : Nat) : Kb .bg1 B = 22 := rfl

/-- Clause 5.2.2: `K_b` of base graph 2 above 560 bits. -/
@[req "REQ-38212-5.2.2-027" "REQ-38212-5.2.2-028" "REQ-38212-5.2.2-029" "REQ-38212-5.2.2-030"]
theorem kb_bg2_large (B : Nat) (h : 560 < B) : Kb .bg2 B = if 640 < B then 10 else 9 := by
  unfold Kb
  by_cases h' : 640 < B <;> simp [h', h]

/-- Clause 5.2.2: `K_b` of base graph 2 up to 560 bits. -/
@[req "REQ-38212-5.2.2-031" "REQ-38212-5.2.2-032" "REQ-38212-5.2.2-033" "REQ-38212-5.2.2-034"]
theorem kb_bg2_small (B : Nat) (h : B ≤ 560) : Kb .bg2 B = if 192 < B then 8 else 6 := by
  unfold Kb
  have h1 : ¬ 640 < B := by omega
  have h2 : ¬ 560 < B := by omega
  simp [h1, h2]

attribute [req "REQ-38212-5.2.2-002" "REQ-38212-5.2.2-023" "REQ-38212-5.2.2-036"
  "REQ-38212-5.2.2-051"] segmentLdpc

/-! ## 5.3.1 and 5.4.1 Polar coding -/

attribute [req "REQ-38212-5.3.1-004" "REQ-38212-5.3.1-005" "REQ-38212-5.3.1-007"
  "REQ-38212-5.3.1-010"] polarN

/-- Clause 5.3.1: `n` is never below `n_min = 5`. -/
@[req "REQ-38212-5.3.1-013"]
theorem five_le_polarN (p : PolarParams) : 5 ≤ polarN p := by
  unfold polarN
  exact Nat.le_max_right _ _

attribute [req "REQ-38212-5.3.1.1-009" "REQ-38212-5.3.1.1-010" "REQ-38212-5.3.1.1-011"
  "REQ-38212-5.3.1.1-015"] polarInterleave

/-- Clause 5.3.1.1: without input interleaving (`I_IL = 0`) the bits are unchanged. -/
@[req "REQ-38212-5.3.1.1-004"]
theorem polarInterleave_off (c : Bits) : polarInterleave false c = c := by
  simp [polarInterleave]

attribute [req "REQ-38212-5.3.1.2-003" "REQ-38212-5.3.1.2-005"] polarSeqN
attribute [req "REQ-38212-5.3.1.2-009" "REQ-38212-5.3.1.2-010" "REQ-38212-5.3.1.2-011"] polarQPC
attribute [req "REQ-38212-5.3.1.2-006" "REQ-38212-5.3.1.2-041"] polarTransform
attribute [req "REQ-38212-5.3.1.2-012" "REQ-38212-5.3.1.2-017" "REQ-38212-5.3.1.2-020"
  "REQ-38212-5.3.1.2-024"] polarEncodeCore
attribute [req "REQ-38212-5.3.1.2-040"] polarEncode

attribute [req "REQ-38212-5.4.1.1-005" "REQ-38212-5.4.1.1-006"] subBlockJ
attribute [req "REQ-38212-5.4.1.1-004" "REQ-38212-5.4.1.1-007" "REQ-38212-5.4.1.1-009"]
  subBlockInterleave
attribute [req "REQ-38212-5.4.1.1-048" "REQ-38212-5.4.1.1-067" "REQ-38212-5.4.1.1-068"
  "REQ-38212-5.4.1.1-069"] polarQI

/-- Clause 5.4.1.2, repetition (`E ≥ N`). -/
@[req "REQ-38212-5.4.1.2-003" "REQ-38212-5.4.1.2-004" "REQ-38212-5.4.1.2-005"]
theorem polarBitSelect_repeat (K E : Nat) (y : Bits) (h : y.length ≤ E) :
    polarBitSelect K E y = (List.range E).map fun k => y.getD (k % y.length) false := by
  simp [polarBitSelect, h]

/-- Clause 5.4.1.2, puncturing (`E < N`, `K / E ≤ 7/16`). -/
@[req "REQ-38212-5.4.1.2-008" "REQ-38212-5.4.1.2-009" "REQ-38212-5.4.1.2-010"]
theorem polarBitSelect_puncture (K E : Nat) (y : Bits) (h : E < y.length) (hk : 16 * K ≤ 7 * E) :
    polarBitSelect K E y = (List.range E).map fun k => y.getD (k + y.length - E) false := by
  have h' : ¬ y.length ≤ E := by omega
  simp [polarBitSelect, h', hk]

/-- Clause 5.4.1.2, shortening (`E < N`, `K / E > 7/16`). -/
@[req "REQ-38212-5.4.1.2-012" "REQ-38212-5.4.1.2-013" "REQ-38212-5.4.1.2-014"]
theorem polarBitSelect_shorten (K E : Nat) (y : Bits) (h : E < y.length) (hk : 7 * E < 16 * K) :
    polarBitSelect K E y = y.take E := by
  have h' : ¬ y.length ≤ E := by omega
  have hk' : ¬ 16 * K ≤ 7 * E := by omega
  simp [polarBitSelect, h', hk']

attribute [req "REQ-38212-5.4.1.3-002" "REQ-38212-5.4.1.3-003" "REQ-38212-5.4.1.3-008"
  "REQ-38212-5.4.1.3-019"] polarBitInterleave

/-- Clause 5.4.1.3: without channel interleaving (`I_BIL = 0`) the bits are unchanged. -/
@[req "REQ-38212-5.4.1.3-025" "REQ-38212-5.4.1.3-027"]
theorem polarBitInterleave_off (e : Bits) : polarBitInterleave false e = e := by
  simp [polarBitInterleave]

attribute [req "REQ-38212-5.4.1-001"] polarRateMatch

/-! ## 5.3.2 LDPC coding -/

attribute [req "REQ-38212-5.3.2-005" "REQ-38212-5.3.2-006" "REQ-38212-5.3.2-007"
  "REQ-38212-5.3.2-010"] ldpcEncode
attribute [req "REQ-38212-5.3.2-013" "REQ-38212-5.3.2-016" "REQ-38212-5.3.2-017"] ldpcSolve
attribute [req "REQ-38212-5.3.2-020" "REQ-38212-5.3.2-021" "REQ-38212-5.3.2-024"
  "REQ-38212-5.3.2-025"] bgEntries
attribute [req "REQ-38212-5.3.2-023"] rotBlock
attribute [req "REQ-38212-5.3.2-004"] liftingSetIndex

/-! ## 5.3.3 and 5.4.3 Small block lengths -/

attribute [req "REQ-38212-5.3.3.1-001" "REQ-38212-5.3.3.2-001" "REQ-38212-5.3.3.3-001"
  "REQ-38212-5.3.3.1-022"] smallEncode
attribute [req "REQ-38212-5.4.3-004" "REQ-38212-5.4.3-005"] smallRateMatch

/-! ## 5.4.2 and 5.5 LDPC rate matching and concatenation -/

attribute [req "REQ-38212-5.4.2-001"] ldpcRateMatch
attribute [req "REQ-38212-5.4.2.1-002"] ldpcNcb
attribute [req "REQ-38212-5.4.2.1-068" "REQ-38212-5.4.2.1-069" "REQ-38212-5.4.2.1-070"
  "REQ-38212-5.4.2.1-071"] ldpcBitSelect
attribute [req "REQ-38212-5.4.2.1-048" "REQ-38212-5.4.2.1-050" "REQ-38212-5.4.2.1-053"
  "REQ-38212-5.4.2.1-055"] ldpcEr

/-- Table 5.4.2.1-2, base graph 1: starting positions of redundancy versions 1 to 3. -/
@[req "REQ-38212-5.4.2.1-080" "REQ-38212-5.4.2.1-082" "REQ-38212-5.4.2.1-084"]
theorem ldpcK0_bg1 (Zc Ncb : Nat) :
    ldpcK0 .bg1 Zc Ncb 1 = 17 * Ncb / (66 * Zc) * Zc ∧
    ldpcK0 .bg1 Zc Ncb 2 = 33 * Ncb / (66 * Zc) * Zc ∧
    ldpcK0 .bg1 Zc Ncb 3 = 56 * Ncb / (66 * Zc) * Zc := ⟨rfl, rfl, rfl⟩

/-- Table 5.4.2.1-2, base graph 2: starting positions of redundancy versions 1 to 3. -/
@[req "REQ-38212-5.4.2.1-081" "REQ-38212-5.4.2.1-083" "REQ-38212-5.4.2.1-085"]
theorem ldpcK0_bg2 (Zc Ncb : Nat) :
    ldpcK0 .bg2 Zc Ncb 1 = 13 * Ncb / (50 * Zc) * Zc ∧
    ldpcK0 .bg2 Zc Ncb 2 = 25 * Ncb / (50 * Zc) * Zc ∧
    ldpcK0 .bg2 Zc Ncb 3 = 43 * Ncb / (50 * Zc) * Zc := ⟨rfl, rfl, rfl⟩

attribute [req "REQ-38212-5.4.2.2-002" "REQ-38212-5.4.2.2-003" "REQ-38212-5.4.2.2-004"]
  ldpcBitInterleave
attribute [req "REQ-38212-5.5-003" "REQ-38212-5.5-005" "REQ-38212-5.5-006" "REQ-38212-5.5-007"]
  concatBlocks

/-! ## 6.2 and 7.2 Transport channels -/

attribute [req "REQ-38212-6.2.1-001" "REQ-38212-6.2.1-002" "REQ-38212-6.2.1-005"
  "REQ-38212-7.2.1-005"] tbCrcAttach
attribute [req "REQ-38212-6.2.2-001" "REQ-38212-6.2.2-003" "REQ-38212-7.2.2-001"
  "REQ-38212-7.2.2-003"] selectBaseGraph
attribute [req "REQ-38212-6.2.3-002" "REQ-38212-6.2.4-001" "REQ-38212-6.2.5-002"
  "REQ-38212-6.2.6-002"] schEncode
attribute [req "REQ-38212-7.2.3-002" "REQ-38212-7.2.4-001" "REQ-38212-7.2.5-002"
  "REQ-38212-7.2.6-002"] dlSchEncode

/-! ## 7.1 Broadcast channel -/

attribute [req "REQ-38212-7.1.1-020" "REQ-38212-7.1.1-023" "REQ-38212-7.1.1-029"
  "REQ-38212-7.1.1-032"] pbchPayload
attribute [req "REQ-38212-7.1.2-004" "REQ-38212-7.1.2-005" "REQ-38212-7.1.2-006"
  "REQ-38212-7.1.2-008"] pbchScramble
attribute [req "REQ-38212-7.1.3-001" "REQ-38212-7.1.4-001" "REQ-38212-7.1.5-002"
  "REQ-38212-7.1.5-003"] bchEncode

/-! ## 7.3 Downlink control information -/

attribute [req "REQ-38212-7.3.2-001" "REQ-38212-7.3.2-002" "REQ-38212-7.3.2-012"
  "REQ-38212-7.3.2-013"] dciCrcAttach
attribute [req "REQ-38212-7.3.3-001" "REQ-38212-7.3.4-002"] dciEncode

/-! ## 6.3.1 Uplink control information on PUCCH -/

attribute [req "REQ-38212-6.3.1.1.1-001"] uciBitSeq
attribute [req "REQ-38212-6.3.1.2.1-002"] uciIseg
attribute [req "REQ-38212-6.3.1.3.1-004" "REQ-38212-6.3.1.3.1-005"] uciPolarParams
attribute [req "REQ-38212-6.3.1.2.1-001" "REQ-38212-6.3.1.3.1-003" "REQ-38212-6.3.1.5-002"
  "REQ-38212-6.3.1.5-004"] uciPolarEncode
attribute [req "REQ-38212-6.3.1.2.2-001" "REQ-38212-6.3.1.3.2-003"] uciSmallEncode
attribute [req "REQ-38212-6.3.1.4-007" "REQ-38212-6.3.1.4-010" "REQ-38212-6.3.1.4-013"
  "REQ-38212-6.3.1.4-014"] eTot

/-- Table 6.3.1.4.1-1, UCI of a single part: `E_UCI = E_tot`. -/
@[req "REQ-38212-6.3.1.4.1-008" "REQ-38212-6.3.1.4.1-011" "REQ-38212-6.3.1.4.1-015"
  "REQ-38212-6.3.1.4.1-019"]
theorem eUciSingle_eq (Etot : Nat) : eUciSingle Etot = Etot := rfl

/-- Table 6.3.1.4.1-1, two parts: the two lengths share `E_tot`. -/
@[req "REQ-38212-6.3.1.4.1-029" "REQ-38212-6.3.1.4.1-035" "REQ-38212-6.3.1.4.1-041"]
theorem eUciPart1_add_part2 (Etot Qm rNum rDen O A : Nat) :
    eUciPart1 Etot Qm rNum rDen O A + eUciPart2 Etot Qm rNum rDen O A = Etot := by
  unfold eUciPart2 eUciPart1 ePart1Raw
  omega

attribute [req "REQ-38212-6.3.1.4.1-027" "REQ-38212-6.3.1.4.1-033" "REQ-38212-6.3.1.4.1-047"
  "REQ-38212-6.3.1.4.1-049"] eUciPart1
attribute [req "REQ-38212-6.3.1.4.3-001" "REQ-38212-6.3.1.4.3-022"] eUciPrio1
attribute [req "REQ-38212-6.3.1.6-026" "REQ-38212-6.3.1.6-028" "REQ-38212-6.3.1.6-031"
  "REQ-38212-6.3.1.6-032"] pucchMuxF34

/-! ## 6.3.2 Uplink control information on PUSCH -/

attribute [req "REQ-38212-6.3.2.4.1.1-004" "REQ-38212-6.3.2.4.1.1-007"
  "REQ-38212-6.3.2.4.1.1-011" "REQ-38212-6.3.2.4.1.1-017"] qAck
attribute [req "REQ-38212-6.3.2.4.1.2-004" "REQ-38212-6.3.2.4.1.2-007"
  "REQ-38212-6.3.2.4.1.2-011"] qCsi1
attribute [req "REQ-38212-6.3.2.4.1.3-004" "REQ-38212-6.3.2.4.1.3-007"
  "REQ-38212-6.3.2.4.1.3-016"] qCsi2
attribute [req "REQ-38212-6.3.2.4.1.2-041" "REQ-38212-6.3.2.4.1.2-042"
  "REQ-38212-6.3.2.4.1.2-056" "REQ-38212-6.3.2.4.1.2-057"] qCsi1NoUlsch
attribute [req "REQ-38212-6.3.2.4.1.1-005" "REQ-38212-6.3.2.4.1.2-005"
  "REQ-38212-6.3.2.4.1.3-005"] puschUciCrcLen
attribute [req "REQ-38212-6.3.2.4.1.1-057" "REQ-38212-6.3.2.4.1.2-063"
  "REQ-38212-6.3.2.4.1.3-057"] eUciPusch
attribute [req "REQ-38212-6.3.2.4.1.1-053" "REQ-38212-6.3.2.4.1.1-054"
  "REQ-38212-6.3.2.4.1.2-059"] uciPuschPolarEncode

end FiveGLean.TS38212
