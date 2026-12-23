/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.HarqType1

/-!
# TS 38.213 clause 9.1.2: general rules of the semi-static codebook and the SPS part

The occasions are in `Type1Occasions` and the loop over them in `Type1Loop`.
-/

namespace FiveGLean.TS38213.Type1General

/-- The clause applies with `pdsch-HARQ-ACK-Codebook = semi-static`. With semi-static for only
one of unicast or multicast, only that configuration is considered. -/
@[req "REQ-38213-9.1.2-001" "REQ-38213-9.1.2-002"]
def configsFor {α : Type} (unicastSemiStatic multicastSemiStatic : Bool) (unicast multicast : List α) :
    List α :=
  (if unicastSemiStatic then unicast else []) ++ (if multicastSemiStatic then multicast else [])

/-- No codebook when every bit would belong to a process with disabled feedback. -/
@[req "REQ-38213-9.1.2-003"]
def provided (processDisabled : List Bool) : Bool := !processDisabled.all id

/-- A disabled process reports NACK (its CBGs too, and they are not counted as received). -/
@[req "REQ-38213-9.1.2-004" "REQ-38213-9.1.2-005"]
def bits (disabled : Bool) (decoded : List Bool) : List Bool :=
  if disabled then decoded.map fun _ => false else decoded

theorem bits_disabled (l : List Bool) : bits true l = List.replicate l.length false := by
  simp [bits, List.map_const']

/-- With `harq-feedbackEnablingforSPSactive` the first SPS PDSCH after activation has enabled
feedback. -/
@[req "REQ-38213-9.1.2-006"]
def spsDisabled (processDisabled enablingForActive firstAfterActivation : Bool) : Bool :=
  processDisabled && !(enablingForActive && firstAfterActivation)

/-- For multicast with disabled feedback the reported value is a UE choice. -/
@[req "REQ-38213-9.1.2-007"]
def multicastDisabledValues : List Bool := [false, true]

/-- A bit is reported only in the codebook of the slot indicated by the timing field, else
NACK. -/
@[req "REQ-38213-9.1.2-008" "REQ-38213-9.1.2-009"]
def reported (indicatedSlot codebookSlot : Nat) (ack : Bool) : Bool :=
  indicatedSlot == codebookSlot && ack

theorem reported_other (i c : Nat) (a : Bool) (h : i ≠ c) : reported i c a = false := by
  simp [reported, h]

/-- Without one-shot feedback the UE is not scheduled with an inapplicable timing value. -/
@[req "REQ-38213-9.1.2-010"]
def timingAllowed (oneShot inapplicable : Bool) : Bool := oneShot || !inapplicable

/-- The UL slot that carries the feedback of the PDSCH of DL slot `n_D` is the one overlapping
its end with sub-slots, else the last one overlapping the DL slot; it is on the primary cell
with `pucch-sSCellPattern`, else on the PUCCH cell. -/
@[req "REQ-38213-9.1.2-012" "REQ-38213-9.1.2-017" "REQ-38213-9.1.2-018" "REQ-38213-9.1.2-019"]
def ulSlot (subslots : Bool) (endOverlap lastOverlap : Nat) : Nat :=
  if subslots then endOverlap else lastOverlap

@[req "REQ-38213-9.1.2-015" "REQ-38213-9.1.2-020"]
def ulCell (sscellPattern : Bool) (primary pucchCell : Nat) : Nat :=
  if sscellPattern then primary else pucchCell

/-- `k` is indicated by the timing field, else configured. -/
@[req "REQ-38213-9.1.2-021"]
def timing (field : Option Nat) (configured : Nat) : Nat := field.getD configured

/-- With only one SPS release, only one PDSCH (both with counter DAI 1) or only SPS PDSCHs in
the occasions, the DCI counter DAI follows
Table 9.1.3-1 and the SPS bits follow the order of the pseudo-code. -/
@[req "REQ-38213-9.1.2-027"]
def onlyOne (nSps nRelease nPdsch : Nat) : Bool :=
  (nSps == 0 && nRelease + nPdsch == 1) || (0 < nSps && nRelease + nPdsch == 0)

/-- The loop counts: serving cells, SPS configurations of a cell and DL slots with feedback on
the PUCCH. -/
@[req "REQ-38213-9.1.2-029" "REQ-38213-9.1.2-030" "REQ-38213-9.1.2-031"]
def counts (cells : List (List (List (Option Bool)))) : Nat × List Nat :=
  (cells.length, cells.map (·.length))

/-- A slot enters the SPS codebook when SPS PDSCHs are configured up to it, it is not dropped
for overlaps, uplink or cell DTX, and the feedback is on this PUCCH. -/
@[req "REQ-38213-9.1.2-039" "REQ-38213-9.1.2-041" "REQ-38213-9.1.2-042" "REQ-38213-9.1.2-044"]
def slotCounts (configured uplink dtx onThisPucch : Bool) : Bool :=
  configured && !uplink && !dtx && onThisPucch

end FiveGLean.TS38213.Type1General
