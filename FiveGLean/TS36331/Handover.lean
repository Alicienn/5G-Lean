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

/-- What the new `KeNB` is derived from. -/
inductive KeyBasis
  /-- The `KASME` in use since the latest NAS SMC (EPC). -/
  | kasme
  /-- The `KAMF` (5GC). -/
  | kamf
  /-- The current `KeNB` or the NH, chained with the given count. -/
  | chaining (ncc : Nat)

/-- `securityConfigHO`, plain for EPC or `-v1530` for 5GC. -/
structure SecurityHo where
  v1530 : Bool
  keyChange : Bool
  ncc : Nat
  /-- The algorithms, when `securityAlgorithmConfig` is included. -/
  algorithms : Option (Nat × Nat) := none

/-- The key state: stored chaining count and the algorithms in use
(integrity, ciphering). The count is stored for both core networks. -/
structure Keys where
  ncc : Nat
  algorithms : Nat × Nat

/-- A key change indicator selects the NAS key, otherwise the key is chained. -/
@[req "REQ-36331-5.3.5.4-045" "REQ-36331-5.3.5.4-046" "REQ-36331-5.3.5.4-055"
  "REQ-36331-5.3.5.4-056"]
def keyBasis (c : SecurityHo) : KeyBasis :=
  if c.keyChange then (if c.v1530 then .kamf else .kasme) else .chaining c.ncc

/-- Basis of the new key, stored count and algorithms. -/
@[req "REQ-36331-5.3.5.4-047" "REQ-36331-5.3.5.4-057"]
def rekey (k : Keys) (c : SecurityHo) : KeyBasis × Keys :=
  (keyBasis c, { ncc := c.ncc, algorithms := c.algorithms.getD k.algorithms })

/-- Without `securityAlgorithmConfig` the current algorithms are kept. -/
theorem algorithms_kept (k : Keys) (c : SecurityHo) (h : c.algorithms = none) :
    (rekey k c).2.algorithms = k.algorithms := by
  simp [rekey, h]

/-- Timers stopped at handover, besides T310 and T316. -/
def stoppedTimers : List Nat := [312, 317, 370, 309]

/-- The timers left running after the start of a handover, with T304 started. -/
@[req "REQ-36331-5.3.5.4-007" "REQ-36331-5.3.5.4-008" "REQ-36331-5.3.5.4-010"
  "REQ-36331-5.3.5.4-013"]
def startTimers (running : List Nat) : List Nat :=
  (running.filter fun t => !stoppedTimers.contains t) ++ [304]

theorem t304_running (r : List Nat) : 304 ∈ startTimers r := by
  simp [startTimers]

/-- What the completion of the handover acts on: the running timers and whether
`rach-Skip` is configured. -/
structure Completion where
  running : List Nat
  rachSkip : Bool
  deriving Repr, DecidableEq

/-- The successful random access (or the first PDCCH with `rach-Skip`): stop
T304, with DAPS the source T310, and release `rach-Skip`. -/
@[req "REQ-36331-5.3.5.4-098" "REQ-36331-5.3.5.4-099" "REQ-36331-5.3.5.4-100"]
def complete (raCompleted rachSkipReception daps : Bool) (s : Completion) : Completion :=
  if raCompleted || rachSkipReception then
    { running := s.running.filter fun t => t != 304 && !(daps && t == 310), rachSkip := false }
  else s

theorem complete_stops (r : List Nat) (k : Bool) :
    304 ∉ (complete true false true ⟨r, k⟩).running ∧
      310 ∉ (complete true false true ⟨r, k⟩).running := by
  constructor <;> simp [complete]

/-- A CSI or SRS configuration that needs the SFN of the target PCell is only
applied once the SFN is known. -/
@[req "REQ-36331-5.3.5.4-101" "REQ-36331-5.3.5.4-102"]
def applicable (parts : List (Nat × Bool)) (raCompleted rachSkipReception sfnKnown : Bool) :
    List Nat :=
  if !(raCompleted || rachSkipReception) then []
  else (parts.filter fun p => !p.2 || sfnKnown).map (·.1)

theorem all_applied (parts : List (Nat × Bool)) :
    applicable parts true false true = parts.map (·.1) := by
  simp [applicable]
  rw [List.filter_eq_self.mpr fun _ _ => rfl]

end FiveGLean.TS36331.Handover
