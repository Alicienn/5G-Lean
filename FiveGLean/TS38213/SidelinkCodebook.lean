/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqAck

/-!
# TS 38.213 clause 16.5: sidelink HARQ-ACK codebooks

The semi-static codebook (occasions of the set `M_A`), the dynamic codebook with the counter
sidelink assignment indicator, and the interworking of clauses 16.6 and 16.7. HARQ-ACK
values are `true` for ACK.
-/

namespace FiveGLean.TS38213.Sidelink

open FiveGLean.TS38213.HarqAck

/-! ### Semi-static codebook (clause 16.5.1.1) -/

/-- Whether UL slot `nU - k1` is an anchor slot when the UL has the larger numerology:
`(n_U − K_1 + 1) mod max(2^(μ_UL − μ_SL), 1) = 0`. -/
@[req "REQ-38213-16.5.1.1-014"]
def anchorSlot (nU k1 muUl muSl : Nat) : Bool := (nU - k1 + 1) % 2 ^ (muUl - muSl) == 0

/-- The sidelink slot `n_S` within the UL slot `n_U − K_1`. -/
def slSlot (nU k1 muUl muSl nS : Nat) : Nat := (nU - k1) * 2 ^ (muSl - muUl) / 2 ^ (muUl - muSl) + nS

/-- The pool slots with PSFCH behind one slot timing value: `N_PSFCH` occasions each. -/
@[req "REQ-38213-16.5.1.1-016" "REQ-38213-16.5.1.1-020" "REQ-38213-16.5.1.1-022"
  "REQ-38213-16.5.1.1-025"]
def occasionsOfK1 (nU k1 muUl muSl nPsfch : Nat) (psfchPoolSlot : Nat → Bool) : Nat :=
  if anchorSlot nU k1 muUl muSl then
    ((List.range (2 ^ (muSl - muUl))).filter fun nS =>
      psfchPoolSlot (slSlot nU k1 muUl muSl nS)).length * nPsfch
  else 0

/-- The size of `M_A`: the sum over the slot timing values, taken in descending order. -/
@[req "REQ-38213-16.5.1.1-007" "REQ-38213-16.5.1.1-011" "REQ-38213-16.5.1.1-013"
  "REQ-38213-16.5.1.1-034"]
def mA (nU muUl muSl nPsfch : Nat) (psfchPoolSlot : Nat → Bool) (k1s : List Nat) : Nat :=
  ((k1s.mergeSort fun a b => decide (b ≤ a)).map fun k1 =>
    occasionsOfK1 nU k1 muUl muSl nPsfch psfchPoolSlot).sum

/-- With equal numerologies each timing value with a PSFCH pool slot gives `N_PSFCH`. -/
theorem occasionsOfK1_equal (nU k1 mu n : Nat) (s : Nat → Bool)
    (h : s ((nU - k1) * 1 / 1 + 0) = true) : occasionsOfK1 nU k1 mu mu n s = n := by
  unfold occasionsOfK1 anchorSlot slSlot
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mod_one, BEq.rfl, ite_true]
  have e : List.range 1 = [0] := rfl
  rw [e]
  simp only [Nat.mul_one, Nat.div_one, Nat.add_zero] at h
  simp [h]

/-- One bit per candidate occasion, NACK for those without a detected DCI. -/
@[req "REQ-38213-16.5.1.1-036" "REQ-38213-16.5.1.1-037"]
def semiStaticBits (m : Nat) (received : Nat → Option Bool) : List Bool :=
  (List.range m).map fun j => (received j).getD false

theorem semiStaticBits_length (m : Nat) (r : Nat → Option Bool) :
    (semiStaticBits m r).length = m := by simp [semiStaticBits]

/-- The number of HARQ-ACK bits for PUCCH power control: the received ones. -/
@[req "REQ-38213-16.5.1.1-038"]
def semiStaticPowerBits (received : List Nat) : Nat := received.sum

/-! ### Semi-static codebook on PUSCH (clause 16.5.1.2) -/

/-- `V_T-SAI^UL` of the SAI field: 0 or 1. -/
@[req "REQ-38213-16.5.1.2-016"]
def vSaiSemiStatic (field : Bool) : Nat := if field then 1 else 0

/-- Whether the semi-static codebook is multiplexed in a PUSCH scheduled with a SAI field. -/
@[req "REQ-38213-16.5.1.2-011" "REQ-38213-16.5.1.2-012" "REQ-38213-16.5.1.2-013"
  "REQ-38213-16.5.1.2-014"]
def puschCodebook (vSai : Nat) (onlyConfiguredOrFirstSai : Bool) : Bool :=
  vSai == 1 || onlyConfiguredOrFirstSai

/-- PSSCH scheduled after the DCI that triggered the multiplexing gives NACK. -/
@[req "REQ-38213-16.5.1.2-010"]
def lateBit (afterTriggerOccasion bit : Bool) : Bool := !afterTriggerOccasion && bit

/-! ### Dynamic codebook (clause 16.5.2) -/

/-- Table 16.5.2.1-1 and 16.5.2.2-1: the SAI value of `Y` monitoring occasions. -/
@[req "REQ-38213-16.5.2.1-054" "REQ-38213-16.5.2.1-055" "REQ-38213-16.5.2.1-056"
  "REQ-38213-16.5.2.1-057"]
def saiValue (y : Nat) : Nat := (y - 1) % 4 + 1

theorem saiValue_range (y : Nat) : 1 ≤ saiValue y ∧ saiValue y ≤ 4 := by
  unfold saiValue; omega

/-- Table 16.5.2.2-1 uses the same values. -/
@[req "REQ-38213-16.5.2.2-019" "REQ-38213-16.5.2.2-020" "REQ-38213-16.5.2.2-021"
  "REQ-38213-16.5.2.2-022"]
theorem saiValue_periodic (y : Nat) (h : 1 ≤ y) : saiValue (y + 4) = saiValue y := by
  unfold saiValue; omega

/-- The pseudo-code over the monitoring occasions: each detected counter SAI (field 0 to 3)
takes position `4 j + V − 1`, `j` increasing when the counter wraps. -/
@[req "REQ-38213-16.5.2.1-019" "REQ-38213-16.5.2.1-024" "REQ-38213-16.5.2.1-028"
  "REQ-38213-16.5.2.1-033"]
def slRun (ds : List (Fin 4 × Bool)) : T2State :=
  ds.foldl (fun s d => t2Step 1 s ⟨d.1, none, [d.2]⟩) {}

/-- `O_ACK = 4 j + V_temp`, plus one bit for a configured grant. -/
@[req "REQ-38213-16.5.2.1-034" "REQ-38213-16.5.2.1-036" "REQ-38213-16.5.2.1-037"
  "REQ-38213-16.5.2.1-038"]
def slSize (s : T2State) (cg : Bool) : Nat := 4 * s.j + s.vTemp + (if cg then 1 else 0)

/-- With the SAI field of the PUSCH grant: `j` increases when `V_temp > V_T-SAI`. -/
@[req "REQ-38213-16.5.2.2-007" "REQ-38213-16.5.2.2-008"]
def puschAdjust (j vTemp vSai : Nat) : Nat × Nat := (if vSai < vTemp then j + 1 else j, vSai)

/-- The adjustment never shrinks the size. -/
theorem puschAdjust_size (j v s : Nat) (hv : v ≤ 4) (hs : 1 ≤ s) :
    4 * j + v ≤ 4 * (puschAdjust j v s).1 + (puschAdjust j v s).2 := by
  unfold puschAdjust
  split <;> simp <;> omega

/-- The HARQ-ACK bits are dropped when the SAI is 4 and nothing was received. -/
@[req "REQ-38213-16.5.2.2-009" "REQ-38213-16.5.2.2-010" "REQ-38213-16.5.2.2-011"
  "REQ-38213-16.5.2.2-013"]
def puschSkips (vSai : Nat) (anyMonitoringDci anyConfigured : Bool) : Bool :=
  vSai == 4 && !anyMonitoringDci && !anyConfigured

/-- `n_HARQ-ACK = (V_last − U_SAI) mod 4 + Σ N_received + N_CG`. -/
@[req "REQ-38213-16.5.2.1-044" "REQ-38213-16.5.2.1-045" "REQ-38213-16.5.2.1-046"
  "REQ-38213-16.5.2.1-048"]
def slNHarq (vLast uSai : Nat) (received : List Nat) (nCg : Nat) : Nat :=
  (((vLast : Int) - uSai) % 4).toNat + received.sum + nCg

theorem slNHarq_complete (v u : Nat) (r : List Nat) (cg : Nat) (h : v % 4 = u % 4) :
    slNHarq v u r cg = r.sum + cg := by
  have h0 : ((v : Int) - u) % 4 = 0 := by omega
  unfold slNHarq
  rw [h0]
  simp

/-! ### E-UTRA sidelink scheduled by NR (clauses 16.6 and 16.7) -/

/-- The E-UTRA transmission activated by DCI format 3_1 starts no earlier than `4 + m` ms (plus
`X`) after the DCI, with half the timing advance removed; in µs. -/
@[req "REQ-38213-16.6-001" "REQ-38213-16.6-002"]
def earliestLteStart (tDci halfTa x m : Nat) : Nat := tDci - halfTa + x + (4 + m) * 1000

/-- With time division multiplexed E-UTRA and NR, subframe boundaries are aligned: the NR
boundary takes the E-UTRA one. -/
@[req "REQ-38213-16.7-001" "REQ-38213-16.7-002" "REQ-38213-16.7-003" "REQ-38213-16.7-004"]
def alignedBoundary (tdmKnown : Bool) (lte nr : Nat) : Nat := if tdmKnown then lte else nr

end FiveGLean.TS38213.Sidelink
