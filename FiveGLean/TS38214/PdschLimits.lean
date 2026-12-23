/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.1.3: what a UE need not decode

The effective code rate limit, the circular buffer (LBRM) processing limit over 14 symbols and
the data rate limits over the carriers of a frequency range and on one carrier.

All comparisons are exact: fractions are cross multiplied.
-/

namespace FiveGLean.TS38214.PdschLimits

/-! ### Effective code rate -/

/-- The UE may skip an initial transmission whose effective code rate, information bits (with
CRC) over physical channel bits, is higher than 0.95. -/
@[req "REQ-38214-5.1.3-006"]
def maySkip (initial : Bool) (infoBits channelBits : Nat) : Bool :=
  initial && decide (19 * channelBits < 20 * infoBits)

/-- A skipped transport block is reported as not decoded. -/
@[req "REQ-38214-5.1.3-028"]
def decodedIndication (skipped crcOk : Bool) : Bool := !skipped && crcOk

theorem decodedIndication_skipped (c : Bool) : decodedIndication true c = false := rfl

/-- A retransmission is never skipped on this ground. -/
theorem maySkip_retransmission (a b : Nat) : maySkip false a b = false := rfl

/-! ### The LBRM processing limit -/

/-- A transport block in the window of 14 symbols (12 for extended CP): scheduled code blocks
`C'`, symbols of its PDSCH `L`, symbols of it inside the window `x`, and the buffer use `F`. -/
structure WindowTb where
  codeBlocks : Nat
  symbols : Nat
  inWindow : Nat
  bufferPerBlock : Nat
  deriving Repr

/-- `F` is the largest position reached in the circular buffer over the transmissions, each
`min(k0 + E, N_cb)`. -/
@[req "REQ-38214-5.1.3-017" "REQ-38214-5.1.3-018" "REQ-38214-5.1.3-019"
  "REQ-38214-5.1.3-020"]
def bufferUse (ncb : Nat) (transmissions : List (Nat × Nat)) : Nat :=
  transmissions.foldl (fun m t => max m (min (t.1 + t.2) ncb)) 0

theorem bufferUse_le (ncb : Nat) (l : List (Nat × Nat)) : bufferUse ncb l ≤ ncb := by
  unfold bufferUse
  suffices h : ∀ m ≤ ncb, l.foldl (fun m t => max m (min (t.1 + t.2) ncb)) m ≤ ncb from
    h 0 (Nat.zero_le _)
  induction l with
  | nil => intro m hm; exact hm
  | cons t ts ih =>
    intro m hm
    rw [List.foldl_cons]
    apply ih
    omega

/-- `μ'` is the subcarrier spacing of the widest configured BWP, the largest one on a tie. -/
@[req "REQ-38214-5.1.3-022" "REQ-38214-5.1.3-023" "REQ-38214-5.1.3-024"]
def widestMu (bwps : List (Nat × Nat)) : Nat :=
  (bwps.foldl (fun (best : Nat × Nat) b =>
    if best.1 < b.1 ∨ (best.1 = b.1 ∧ best.2 < b.2) then b else best) (0, 0)).2

/-- `2^max(0,μ-μ') · Σ ⌊C'/L⌋ · x · F > ⌈X/4⌉ · TBS_LBRM / R_LBRM` with `R_LBRM = 2/3`: the UE
need not handle the transport blocks. -/
@[req "REQ-38214-5.1.3-008" "REQ-38214-5.1.3-012" "REQ-38214-5.1.3-025"
  "REQ-38214-5.1.3-026"]
def overLbrmLimit (mu muWide maxLayers tbsLbrm : Nat) (tbs : List WindowTb) : Bool :=
  let used := (tbs.map fun t => t.codeBlocks / t.symbols * t.inWindow * t.bufferPerBlock).sum
  decide ((maxLayers + 3) / 4 * tbsLbrm * 3 < 2 ^ (mu - muWide) * used * 2)

/-- A larger reference transport block size never makes an accepted load excessive. -/
theorem overLbrmLimit_mono (mu muWide x a b : Nat) (tbs : List WindowTb) (h : a ≤ b)
    (e : overLbrmLimit mu muWide x a tbs = false) : overLbrmLimit mu muWide x b tbs = false := by
  simp only [overLbrmLimit, decide_eq_false_iff_not, Nat.not_lt] at e ⊢
  exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))

/-! ### Data rate limits -/

/-- A transport block of `A` bits in `C` code blocks of which `C'` are scheduled counts
`C' · ⌊A/C⌋` bits. -/
@[req "REQ-38214-5.1.3-039" "REQ-38214-5.1.3-040" "REQ-38214-5.1.3-041"
  "REQ-38214-5.1.3-042"]
def scheduledBits (a c cScheduled : Nat) : Nat := cScheduled * (a / c)

/-- Scheduling all code blocks never counts more than the transport block. -/
theorem scheduledBits_le (a c c' : Nat) (h : c' ≤ c) : scheduledBits a c c' ≤ a :=
  Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.mul_div_le a c)

/-- The bits of one serving cell in its slot, with the numerology of that PDSCH. -/
structure CellSlot where
  mu : Nat
  tbBits : List Nat
  deriving Repr

/-- `Σ_j (Σ_m V_{j,m}) / T_slot(j) ≤ DataRate` in Mbit/s, with `T_slot = 10^-3 / 2^μ` seconds.
Two occasions of one transport block are listed twice. -/
@[req "REQ-38214-5.1.3-029" "REQ-38214-5.1.3-037" "REQ-38214-5.1.3-038"
  "REQ-38214-5.1.3-043"]
def withinDataRate (cells : List CellSlot) (rateMbps : Nat) : Bool :=
  decide ((cells.map fun c => c.tbBits.sum * 2 ^ c.mu).sum ≤ rateMbps * 1000)

/-- The per cell condition applies with `processingType2Enabled`, an MCS index above `W`, or
frequency multiplexed unicast and MBS. `W` is 28 for MCS tables 1 and 3, 27 for table 2 and 26
for table 4. -/
@[req "REQ-38214-5.1.3-044"]
def perCellApplies (processingType2 fdmMbs : Bool) (mcsTable : Fin 4) (mcs : Nat) : Bool :=
  let w := match mcsTable with
    | 0 => 28
    | 1 => 27
    | 2 => 28
    | 3 => 26
  processingType2 || fdmMbs || decide (w < mcs)

/-- `(Σ_m V_m) / (L · T_s) ≤ DataRateCC` with `T_s = 10^-3 / (2^μ · 14)`. -/
@[req "REQ-38214-5.1.3-048" "REQ-38214-5.1.3-052" "REQ-38214-5.1.3-053"
  "REQ-38214-5.1.3-057"]
def withinCellRate (mu symbols : Nat) (tbBits : List Nat) (rateMbps : Nat) : Bool :=
  decide (tbBits.sum * (2 ^ mu * 14) ≤ rateMbps * 1000 * symbols)

/-- A longer allocation of the same bits stays within the rate. -/
theorem withinCellRate_mono (mu l l' : Nat) (b : List Nat) (r : Nat) (h : l ≤ l')
    (e : withinCellRate mu l b r = true) : withinCellRate mu l' b r = true := by
  simp only [withinCellRate, decide_eq_true_eq] at e ⊢
  exact Nat.le_trans e (Nat.mul_le_mul_left _ h)

/-- `L` of two time multiplexed occasions is the length of one of them; with frequency
multiplexed unicast and MBS it is the number of symbols of their union. -/
@[req "REQ-38214-5.1.3-049" "REQ-38214-5.1.3-050"]
def limitSymbols (occasionSymbols : Nat) (fdmUnion : Option Nat) : Nat :=
  fdmUnion.getD occasionSymbols

/-! ### Tests -/

example : maySkip true 96 100 = true := by decide
example : maySkip true 95 100 = false := by decide
example : bufferUse 100 [(0, 60), (80, 40)] = 100 := by decide
example : withinDataRate [⟨1, [1000000]⟩] 2000 = true := by decide
example : perCellApplies false false 1 28 = true := by decide

end FiveGLean.TS38214.PdschLimits
