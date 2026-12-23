/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38211.Sequences

/-!
# TS 38.211 DM-RS sequence initialisation and resource element mapping (PDSCH, PUSCH)

Clauses 7.4.1.1.1 and 6.4.1.1.3. The pseudo-random initialisation is
`c_init = (2^17 (N_symb^slot n_s + l + 1)(2 N_ID + 1) + 2^17 ⌊λ̄/2⌋ + 2 N_ID + n_SCID) mod 2^31`,
checked against the locally converted text with equations. The mapping is
`k = 4n + 2k' + Δ` (type 1) and `k = 6n + k' + Δ` (type 2), `k' ∈ {0,1}`.
See `docs/FROM_MEMORY.md`.
-/

namespace FiveGLean.TS38211.Dmrs

/-- DM-RS sequence initialisation (clause 7.4.1.1.1). `nId` is `N_ID^{n_SCID}`. -/
@[req "REQ-38211-7.4.1.1.1-003"]
def cinit (nSymbSlot ns l nId nScid lambdaBar : Nat) : Nat :=
  (2 ^ 17 * (nSymbSlot * ns + l + 1) * (2 * nId + 1) + 2 ^ 17 * (lambdaBar / 2)
    + 2 * nId + nScid) % 2 ^ 31

theorem cinit_lt (a b c d e f : Nat) : cinit a b c d e f < 2 ^ 31 :=
  Nat.mod_lt _ (by decide)

/-- Subcarrier of the `n`-th DM-RS RE, configuration type 1 or 2, with `k' ∈ {0,1}` and
CDM-group offset `Δ`. -/
def subcarrier (cfgType n k' delta : Nat) : Nat :=
  if cfgType = 1 then 4 * n + 2 * k' + delta else 6 * n + k' + delta

/-- Type 1 occupies even (Δ = 0) or odd (Δ = 1) subcarriers only. -/
theorem type1_parity (n k' : Nat) (_hk : k' < 2) :
    subcarrier 1 n k' 0 % 2 = 0 ∧ subcarrier 1 n k' 1 % 2 = 1 := by
  unfold subcarrier; simp; omega

/-- DM-RS generation uses the Gold sequence of clause 5.2.1 with this initialisation. -/
@[req "REQ-38211-7.4.1.1.1-002"]
def sequenceBits (c len : Nat) : List Nat := Sequences.gold c len

/-- The DM-RS sequence `r(n) = 1/√2 (1 - 2c(2n)) + j 1/√2 (1 - 2c(2n + 1))` for `n < len`,
as the QPSK point. -/
@[req "REQ-38211-7.4.1.1.1-001"]
def dmrsSeq (cInit len : Nat) : List Modulation.Pt :=
  let c := sequenceBits cInit (2 * len)
  (List.range len).map fun n => Modulation.qpsk c[2 * n]! c[2 * n + 1]!

theorem dmrsSeq_length (cInit len : Nat) : (dmrsSeq cInit len).length = len := by
  simp [dmrsSeq]

end FiveGLean.TS38211.Dmrs
