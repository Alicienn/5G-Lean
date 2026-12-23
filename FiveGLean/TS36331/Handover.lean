/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.5.4: reconfiguration with mobility

The target cell, the basis of the new `KeNB`, the algorithms used to derive the
RRC and user plane keys, and the timers stopped at handover.

Not modelled: the key derivation functions, DAPS, and the radio configuration
(see `RadioConfig.lean`). The rest of the procedure is in `UE.lean`.
-/

namespace FiveGLean.TS36331.Handover

/-- A cell: carrier frequency and physical cell identity. -/
structure Cell where
  freq : Nat
  pci : Nat
  deriving Repr, DecidableEq

/-- The target PCell: on `carrierFreq` when included, else on the source
frequency. -/
@[req "REQ-36331-5.3.5.4-011" "REQ-36331-5.3.5.4-012"]
def target (source : Cell) (carrierFreq : Option Nat) (pci : Nat) : Cell :=
  ⟨carrierFreq.getD source.freq, pci⟩

/-- What the new `KeNB` is derived from, towards EPC or 5GC. -/
@[req "REQ-36331-5.3.5.4-055" "REQ-36331-5.3.5.4-056"]
inductive KeyBasis
  /-- The `KASME` (EPC) or `KAMF` (5GC) in use since the latest NAS SMC. -/
  | nasKey
  /-- The current `KeNB` or the NH, chained with the given count. -/
  | chaining (ncc : Nat)
  deriving Repr, DecidableEq

/-- `securityConfigHO`. -/
structure SecurityHo where
  keyChange : Bool
  ncc : Nat
  /-- The algorithms, when `securityAlgorithmConfig` is included. -/
  algorithms : Option (Nat × Nat) := none
  deriving Repr, DecidableEq

/-- The key state: stored chaining count and the algorithms in use
(integrity, ciphering). The count is stored for both core networks. -/
@[req "REQ-36331-5.3.5.4-057"]
structure Keys where
  ncc : Nat
  algorithms : Nat × Nat
  deriving Repr, DecidableEq

/-- Basis of the new key, stored count and algorithms. -/
@[req "REQ-36331-5.3.5.4-045" "REQ-36331-5.3.5.4-046" "REQ-36331-5.3.5.4-047"]
def rekey (k : Keys) (c : SecurityHo) : KeyBasis × Keys :=
  (if c.keyChange then .nasKey else .chaining c.ncc,
    { ncc := c.ncc, algorithms := c.algorithms.getD k.algorithms })

/-- Without `securityAlgorithmConfig` the current algorithms are kept. -/
theorem algorithms_kept (k : Keys) (c : SecurityHo) (h : c.algorithms = none) :
    (rekey k c).2.algorithms = k.algorithms := by
  simp [rekey, h]

/-- Timers stopped at handover, besides T310 and T316. -/
@[req "REQ-36331-5.3.5.4-007" "REQ-36331-5.3.5.4-008" "REQ-36331-5.3.5.4-010"
  "REQ-36331-5.3.5.4-013"]
def stoppedTimers : List Nat := [312, 317, 370, 309]

/-- The timers left running after the start of a handover, with T304 started. -/
def startTimers (running : List Nat) : List Nat :=
  (running.filter fun t => !stoppedTimers.contains t) ++ [304]

theorem t304_running (r : List Nat) : 304 ∈ startTimers r := by
  simp [startTimers]

/-- After the random access succeeds: stop T304 and the source T310, release
`rach-Skip`. -/
@[req "REQ-36331-5.3.5.4-098" "REQ-36331-5.3.5.4-099" "REQ-36331-5.3.5.4-100"]
def complete (running : List Nat) (_rachSkip : Bool) : List Nat × Bool :=
  (running.filter fun t => t != 304 && t != 310, false)

theorem complete_stops (r : List Nat) (b : Bool) :
    304 ∉ (complete r b).1 ∧ 310 ∉ (complete r b).1 := by
  constructor <;> simp [complete]

/-- A CSI or SRS configuration that needs the SFN of the target PCell is only
applied once the SFN is known. -/
@[req "REQ-36331-5.3.5.4-101" "REQ-36331-5.3.5.4-102"]
def applicable (parts : List (Nat × Bool)) (sfnKnown : Bool) : List Nat :=
  (parts.filter fun p => !p.2 || sfnKnown).map (·.1)

theorem all_applied (parts : List (Nat × Bool)) :
    applicable parts true = parts.map (·.1) := by
  simp only [applicable, Bool.or_true]
  rw [List.filter_eq_self.mpr fun _ _ => rfl]

end FiveGLean.TS36331.Handover
