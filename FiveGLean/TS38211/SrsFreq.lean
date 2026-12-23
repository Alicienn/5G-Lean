/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38211.SrsBandwidth

/-!
# TS 38.211 SRS frequency position and transmission counter (clause 6.4.1.4.3)

Transcribed from the converted text, which contains these equations: the frequency position
index `n_b` (without and with frequency hopping, with `F_b`), the SRS counter `n_SRS` for
aperiodic and periodic or semi-persistent resources, and the frequency offsets
`n_offset^FH` and `n_offset^RPFS`.
-/

namespace FiveGLean.TS38211.SrsFreq

open FiveGLean.TS38211.SrsBandwidth

/-- `N_b` for the hopping product: `N_{b_hop} = 1` regardless of the table. -/
def nb (c bhop b : Nat) : Nat := if b = bhop then 1 else nBranch c b

/-- `Π_{b' = lo}^{hi} N_{b'}` with `N_{b_hop} = 1`; the empty product (`hi < lo`) is 1. -/
def prodN (c bhop lo hi : Nat) : Nat :=
  (List.range' lo (hi + 1 - lo)).foldl (fun p b => p * nb c bhop b) 1

/-- `F_b(n_SRS)`. -/
def fb (c bhop b nSrs : Nat) : Nat :=
  let nBv := nBranch c b
  let pHi := prodN c bhop bhop b
  let pLo := prodN c bhop bhop (b - 1)
  if nBv % 2 = 0 then
    (nBv / 2) * ((nSrs % pHi) / pLo) + (nSrs % pHi) / (2 * pLo)
  else (nBv / 2) * (nSrs / pLo)

/-- `n_b` (clause 6.4.1.4.3): constant when `b_hop ≥ B_SRS`, hopping otherwise. -/
@[req "REQ-38211-6.4.1.4.3-077" "REQ-38211-6.4.1.4.3-083" "REQ-38211-6.4.1.4.3-084"]
def nIdx (c bSrs bhop nrrc b nSrs : Nat) : Nat :=
  let base := 4 * nrrc / mSrs c b
  if bhop ≥ bSrs ∨ b ≤ bhop then base % nBranch c b
  else (fb c bhop b nSrs + base) % nBranch c b

theorem nIdx_lt (c bSrs bhop nrrc b nSrs : Nat) (h : 0 < nBranch c b) :
    nIdx c bSrs bhop nrrc b nSrs < nBranch c b := by
  unfold nIdx; split <;> exact Nat.mod_lt _ h

/-- `n_offset^FH = Σ_{b=0}^{B_SRS} m_{SRS,b} N_sc^RB n_b`. -/
def offsetFh (c bSrs bhop nrrc nSrs : Nat) : Nat :=
  (List.range (bSrs + 1)).foldl
    (fun s b => s + mSrs c b * 12 * nIdx c bSrs bhop nrrc b nSrs) 0

/-- `n_offset^RPFS = N_sc^RB m_{SRS,B} ((k_F + k_hop) mod P_F) / P_F`. -/
def offsetRpfs (m kF khop pf : Nat) : Nat := 12 * (m * ((kF + khop) % pf)) / pf

/-- `n_SRS` of an aperiodic resource: `⌊l' / (s R)⌋`. -/
@[req "REQ-38211-6.4.1.4.3-087"]
def nSrsAperiodic (l' s r : Nat) : Nat := l' / (s * r)

/-- `n_SRS` of a periodic or semi-persistent resource, defined for the slots with
`(N_slot^frame n_f + n_s - T_offset) mod T_SRS = 0`. `slotAbs` is `N_slot^frame n_f + n_s`. -/
@[req "REQ-38211-6.4.1.4.3-087" "REQ-38211-6.4.1.4.3-094"]
def nSrsPeriodic (slotAbs toff tsrs nsymb s r l' : Nat) : Option Nat :=
  if toff ≤ slotAbs ∧ (slotAbs - toff) % tsrs = 0 then
    some (((slotAbs - toff) / tsrs) * (nsymb / (s * r)) + l' / (s * r))
  else none

/-- Consecutive SRS transmissions in a periodic resource with `R = N_symb^SRS` count
`0, 1, 2, ...`: the counter advances by one per period. -/
theorem periodic_step (toff tsrs nsymb l' k : Nat) (h : 0 < tsrs) (hn : 0 < nsymb) :
    nSrsPeriodic (toff + (k + 1) * tsrs) toff tsrs nsymb 1 nsymb l'
      = (nSrsPeriodic (toff + k * tsrs) toff tsrs nsymb 1 nsymb l').map (· + 1) := by
  unfold nSrsPeriodic
  have e1 : toff + (k + 1) * tsrs - toff = (k + 1) * tsrs := by omega
  have e2 : toff + k * tsrs - toff = k * tsrs := by omega
  rw [e1, e2, Nat.mul_div_cancel _ h, Nat.mul_div_cancel _ h, Nat.mul_mod_left,
    Nat.mul_mod_left, ite_eq_left ⟨by omega, rfl⟩, ite_eq_left ⟨by omega, rfl⟩]
  simp [Nat.div_self hn]
  omega

example : nSrsPeriodic 25 5 10 1 1 1 0 = some 2 ∧ nSrsPeriodic 26 5 10 1 1 1 0 = none := by
  decide

-- C_SRS = 1 (m_1 = 4, N_1 = 2) with b_hop = 0, B_SRS = 1, n_RRC = 0: the position alternates.
example : (List.range 6).map (fun n => nIdx 1 1 0 0 1 n) = [0, 1, 0, 1, 0, 1] := by decide

end FiveGLean.TS38211.SrsFreq
