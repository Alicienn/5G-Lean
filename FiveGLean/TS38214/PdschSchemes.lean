/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.1: overlapping PDSCHs, parameter sources and transmission schemes

Which of two overlapping PDSCHs a UE decodes, where the parameters of an MBS PDSCH come from,
what `sfnSchemeA` on the PDCCH requires of the PDSCH, and the out of order reception allowed
across two `coresetPoolIndex` values.
-/

namespace FiveGLean.TS38214.PdschSchemes

/-! ### Overlap with a random access response -/

/-- `N_PRB` above which an eRedCap UE cannot process an RAR PDSCH in the narrow baseband:
25 at 15 kHz, 12 at 30 kHz. -/
def eRedCapPrbLimit (mu : Nat) : Nat := if mu = 0 then 25 else 12

/-- Another C-RNTI (or group, MCCH or CS) PDSCH is dropped when it overlaps an RA-RNTI or
MSGB-RNTI PDSCH; an eRedCap UE without the wide baseband also drops one in the same or next
slot of a wide one. -/
@[req "REQ-38214-5.1-026" "REQ-38214-5.1-028"]
def droppedForRar (overlaps narrowERedCap : Bool) (mu rarPrbs slotsAfter : Nat) : Bool :=
  overlaps ||
    (narrowERedCap && decide (slotsAfter ≤ 1) && decide (eRedCapPrbLimit mu < rarPrbs))

/-! ### System information acquisition -/

/-- An eRedCap UE without the wide baseband may skip the unicast PDSCH when both exceed the
limit. -/
@[req "REQ-38214-5.1-036"]
def maySkipUnicast (narrowERedCap : Bool) (mu totalPrbs : Nat) : Bool :=
  narrowERedCap && decide (eRedCapPrbLimit mu < totalPrbs)

/-! ### FDM of unicast and MBS -/

/-- A UE with the FDM capability decodes a unicast PDSCH and a multicast or broadcast PDSCH in
non-overlapping PRBs. -/
@[req "REQ-38214-5.1-040" "REQ-38214-5.1-041"]
def decodesBoth (fdmCapability nonOverlappingPrbs : Bool) : Bool :=
  fdmCapability && nonOverlappingPrbs

/-- Without the capability, PDSCHs of one HARQ process do not overlap in time. -/
@[req "REQ-38214-5.1-009"]
def overlapExpected (fdmCapability : Bool) (firstEnd secondStart : Nat) : Bool :=
  fdmCapability || decide (firstEnd < secondStart)

/-! ### Parameters of MBS PDSCHs -/

/-- The kinds of MBS PDSCH that have their own parameter source. -/
inductive MbsKind where
  | mcchBroadcast | broadcast | mcchMulticast | multicastInactive
  deriving DecidableEq, Repr

/-- The configurations that can provide the parameters. -/
structure MbsConfigs (α : Type) where
  mcch : α
  mtch : Option α
  mcchMulticast : α
  mtchR18 : Option α

/-- G-RNTI broadcast takes `pdsch-ConfigMTCH` when configured, else that of MCCH; multicast
MCCH and inactive multicast use the multicast configurations. -/
@[req "REQ-38214-5.1-091" "REQ-38214-5.1-092" "REQ-38214-5.1-093"]
def configFor {α : Type} (c : MbsConfigs α) : MbsKind → α
  | .mcchBroadcast => c.mcch
  | .broadcast => c.mtch.getD c.mcch
  | .mcchMulticast => c.mcchMulticast
  | .multicastInactive => c.mtchR18.getD c.mcchMulticast

/-- Without the MTCH configurations only the MCCH ones are used. -/
theorem configFor_noMtch {α : Type} (mcch mc : α) :
    configFor ⟨mcch, none, mc, none⟩ .broadcast = mcch ∧
      configFor ⟨mcch, none, mc, none⟩ .multicastInactive = mc := ⟨rfl, rfl⟩

/-! ### `sfnSchemeA` on the PDCCH -/

/-- A PDCCH in `sfnSchemeA` with two TCI states, from a UE without the PDCCH-only capability:
the PDSCH of DCI 1_1/1_2 is then `sfnSchemeA` with two TCI states too. -/
@[req "REQ-38214-5.1-085" "REQ-38214-5.1-086"]
def sfnAValid (pdcchSfnA pdcchTwoTci pdcchOnly dci11or12 pdschSfnA pdschTwoTci : Bool) :
    Bool :=
  !(pdcchSfnA && pdcchTwoTci && !pdcchOnly && dci11or12) || (pdschSfnA && pdschTwoTci)

/-- With the capability nothing is required of the PDSCH. -/
theorem sfnAValid_capable (a b d e f : Bool) : sfnAValid a b true d e f = true := by
  cases a <;> cases b <;> rfl

/-! ### Out of order reception across two CORESET pools -/

/-- A scheduled PDSCH: the pool of its PDCCH, the last symbol of the PDCCH, the first and last
symbols of the PDSCH and the slot of its HARQ-ACK. -/
structure Scheduled where
  pool : Nat
  pdcchEnd : Nat
  start : Nat
  stop : Nat
  ackSlot : Nat
  deriving DecidableEq, Repr

/-- `b` is scheduled later than `a` but starts before `a` ends. -/
def outOfOrderStart (a b : Scheduled) : Bool :=
  decide (a.pdcchEnd < b.pdcchEnd ∧ b.start < a.stop)

/-- `b` starts later than `a` but is acknowledged in an earlier slot. -/
def outOfOrderAck (a b : Scheduled) : Bool :=
  decide (a.start < b.start ∧ b.ackSlot < a.ackSlot)

/-- Either kind of reordering needs the capability and two different pools. -/
@[req "REQ-38214-5.1-065" "REQ-38214-5.1-067"]
def pairAllowed (capability : Bool) (a b : Scheduled) : Bool :=
  (!outOfOrderStart a b && !outOfOrderAck a b) || (capability && a.pool != b.pool)

/-- Within one pool the order is kept. -/
theorem pairAllowed_samePool (c : Bool) (a b : Scheduled) (h : a.pool = b.pool)
    (ok : pairAllowed c a b = true) : outOfOrderStart a b = false ∧ outOfOrderAck a b = false := by
  simp [pairAllowed, h] at ok
  exact ok

/-! ### Tests -/

example : droppedForRar false true 0 30 1 = true := by decide
example : droppedForRar false true 1 12 0 = false := by decide
example : pairAllowed true ⟨0, 1, 4, 10, 5⟩ ⟨1, 2, 6, 8, 4⟩ = true := by decide
example : pairAllowed true ⟨0, 1, 4, 10, 5⟩ ⟨0, 2, 6, 8, 4⟩ = false := by decide

end FiveGLean.TS38214.PdschSchemes
