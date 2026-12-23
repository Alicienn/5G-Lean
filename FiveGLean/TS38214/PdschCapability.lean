/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.1: decoding capability and quasi co-location of common PDSCHs

Which reference signal the DM-RS of a PDSCH is quasi co-located with when it is scheduled with a
common RNTI, how many PDSCHs a UE must decode, and the HARQ-ACK ordering of two PDSCHs.
-/

namespace FiveGLean.TS38214.PdschCapability

/-! ### Quasi co-location -/

/-- The RNTI of a PDSCH that is not scheduled with a dedicated TCI state. -/
inductive Rnti where
  | si | paging | mcch | gBroadcast | multicastMcch | gMulticastInactive
  | ra | msgB
  deriving DecidableEq, Repr

/-- The source of the DM-RS quasi co-location assumption. -/
inductive Source where
  /-- The associated SS/PBCH block. -/
  | associatedSsb
  /-- The SS/PBCH block or CSI-RS the UE used for random access. -/
  | rachAssociation
  deriving DecidableEq, Repr

@[req "REQ-38214-5.1-018" "REQ-38214-5.1-019"]
def qclSource : Rnti → Source
  | .ra | .msgB => .rachAssociation
  | _ => .associatedSsb

theorem qclSource_rach (r : Rnti) : qclSource r = .rachAssociation ↔ r = .ra ∨ r = .msgB := by
  cases r <;> simp [qclSource]

/-! ### Decoding capability -/

/-- In idle and inactive state two PDSCHs with SI-, P-, RA- or TC-RNTI in non-overlapping PRBs
are decoded; a `supportOfERedCap` UE only with a TC-RNTI one of at most 25 PRBs at 15 kHz or 12
at 30 kHz. -/
@[req "REQ-38214-5.1-029"]
def twoCommonDecodable (eRedCap tcRnti : Bool) (mu prbs : Nat) : Bool :=
  !(eRedCap && tcRnti) || decide ((mu = 0 ∧ prbs ≤ 25) ∨ (mu = 1 ∧ prbs ≤ 12))

/-- A PDSCH overlapping with PBCH in the PCell in other PRBs: decoded with MCCH-RNTI, not
expected with G-RNTI. -/
@[req "REQ-38214-5.1-031" "REQ-38214-5.1-032" "REQ-38214-5.1-033"]
def decodedWithPbch (mcch : Bool) : Bool := mcch

/-- In inactive state a UE able to time multiplex decodes one unicast and one multicast PDSCH
per slot and carrier. -/
@[req "REQ-38214-5.1-039"]
def inactivePerSlot (tdmCapability : Bool) : Nat × Nat := (1, if tdmCapability then 1 else 0)

/-- In connected state the number per slot of unicast together with multicast and broadcast
PDSCHs is the unicast capability. -/
@[req "REQ-38214-5.1-038"]
def connectedPerSlot (unicastCapability unicast groupcast : Nat) : Bool :=
  decide (unicast + groupcast ≤ unicastCapability)

/-- A C-RNTI PDSCH is decoded during autonomous SI acquisition. -/
@[req "REQ-38214-5.1-037"]
def decodedDuringAutonomousSi (cRnti : Bool) : Bool := cRnti

/-! ### HARQ-ACK order -/

/-- The HARQ-ACK resource of a PDSCH: its slot, its first and last symbol, and the priority of
its codebook. -/
structure Ack where
  slot : Nat
  first : Nat
  last : Nat
  priority : Nat
  deriving Repr

/-- A later PDSCH does not have its HARQ-ACK end before the one of an earlier PDSCH starts, when
the two are in different slots (same priority) or have different priorities. Different
`coresetPoolIndex` values with the capability are exempt. -/
@[req "REQ-38214-5.1-013" "REQ-38214-5.1-014"]
def ackOrderAllowed (exempt : Bool) (earlier later : Ack) : Bool :=
  exempt || !decide (later.last < earlier.first ∧
    (later.slot ≠ earlier.slot ∨ later.priority ≠ earlier.priority))

/-- An acknowledgment that does not end before the earlier one starts is always allowed. -/
theorem ackOrderAllowed_later (e l : Ack) (h : e.first ≤ l.last) :
    ackOrderAllowed false e l = true := by
  simp only [ackOrderAllowed, Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-! ### Scheduling of several PDSCHs -/

/-- PDSCHs scheduled at once keep one active BWP and one subcarrier spacing. -/
@[req "REQ-38214-5.1-063"]
def sameBwp (scheduled : List (Nat × Nat)) : Bool :=
  scheduled.all fun a => scheduled.all (a == ·)

/-- The CORESETs of one `coresetPoolIndex` use the serving cell identity, those of the other may
use another one. -/
@[req "REQ-38214-5.1-062"]
def pciValid (servingPci : Nat) (pool0 pool1 : List Nat) : Bool :=
  pool0.all (· == servingPci) || pool1.all (· == servingPci)

/-- Broadcast PDSCH parameters of MCCH come from `pdsch-ConfigMCCH`. -/
@[req "REQ-38214-5.1-090"]
def configOf {α : Type} (mcch : Bool) (configMcch other : α) : α :=
  if mcch then configMcch else other

/-- A repeated `searchSpaceZero` PDCCH implies PDSCH repetitions in the same slots with the same
redundancy version. -/
@[req "REQ-38214-5.1-101"]
def broadcastRepetition (pdcchSlots : List Nat) (rv : Nat) : List (Nat × Nat) :=
  pdcchSlots.map fun s => (s, rv)

/-! ### Tests -/

example : twoCommonDecodable true true 1 13 = false := by decide
example : ackOrderAllowed false ⟨5, 0, 3, 0⟩ ⟨4, 0, 3, 0⟩ = true := by decide
example : ackOrderAllowed false ⟨5, 8, 11, 0⟩ ⟨4, 0, 3, 0⟩ = false := by decide

end FiveGLean.TS38214.PdschCapability
