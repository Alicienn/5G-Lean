/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 9.2.2: spatial setting and format options of a PUCCH transmission
-/

namespace FiveGLean.TS38213.PucchSpatial

/-- Where the spatial setting of a PUCCH comes from. -/
inductive Source
  | indicatedTci
  | singleRelationInfo
  | macSelectedRelationInfo
  | defaultCoreset
  | unspecified
  deriving Repr, DecidableEq

structure Config where
  indicatedTci : Bool
  relationInfos : Nat
  pathlossRsProvided : Bool
  defaultBeamEnabled : Bool
  someCoresetPool1 : Bool
  allCoresetPool1 : Bool
  twoStateCodepoint : Bool
  deriving Repr

/-- No pathloss reference RS, default beam enabled, no relation info, and either no CORESET or
every CORESET with pool index 1, without a TCI codepoint of two states. -/
@[req "REQ-38213-9.2.2-035" "REQ-38213-9.2.2-036" "REQ-38213-9.2.2-037" "REQ-38213-9.2.2-038"]
def defaultBeamApplies (c : Config) : Bool :=
  !c.pathlossRsProvided && c.defaultBeamEnabled && c.relationInfos == 0 &&
    (!c.someCoresetPool1 || c.allCoresetPool1) && !c.twoStateCodepoint

/-- The source of the spatial setting: an indicated TCI state, else the single relation info,
else the one activated by MAC among several, else the default rule. -/
@[req "REQ-38213-9.2.2-019" "REQ-38213-9.2.2-020" "REQ-38213-9.2.2-021" "REQ-38213-9.2.2-022"]
def source (c : Config) : Source :=
  if c.indicatedTci then .indicatedTci
  else if c.relationInfos = 1 then .singleRelationInfo
  else if 1 < c.relationInfos then .macSelectedRelationInfo
  else if defaultBeamApplies c then .defaultCoreset
  else .unspecified

theorem source_indicated (c : Config) (h : c.indicatedTci = true) : source c = .indicatedTci := by
  unfold source; simp [h]

/-- With the default rule, the PUCCH takes the setting of the lowest-ID CORESET of the PCell,
and its first TCI state if it has two. -/
@[req "REQ-38213-9.2.2-039" "REQ-38213-9.2.2-040"]
def defaultState {State : Type} (lowestCoresetStates : List State) : Option State :=
  lowestCoresetStates.head?

/-- A new MAC selection applies from the first slot after `k + 3 * N_slot`, `k` being the slot
of the ACK for the PDSCH that carried it. -/
@[req "REQ-38213-9.2.2-023"]
def applySlot (k nSlotPerSubframe : Nat) : Nat := k + 3 * nSlotPerSubframe + 1

theorem applySlot_after (k n : Nat) : k + 3 * n < applySlot k n := by unfold applySlot; omega

/-- The reference of the spatial filter: an SS/PBCH block, a CSI-RS or an SRS. -/
inductive Reference
  | ssb (index : Nat)
  | csiRs (index : Nat)
  | srs (resource servingCell bwp : Nat)
  deriving Repr, DecidableEq

/-- The filter used: the reception filter of the SS/PBCH block or CSI-RS, or the transmission
filter of the SRS. -/
@[req "REQ-38213-9.2.2-024" "REQ-38213-9.2.2-025" "REQ-38213-9.2.2-026"]
def usesReceptionFilter : Reference → Bool
  | .ssb _ | .csiRs _ => true
  | .srs .. => false

/-- The filters used with `applyIndicatedTCI-State`: the first, the second or both. -/
@[req "REQ-38213-9.2.2-027" "REQ-38213-9.2.2-028" "REQ-38213-9.2.2-029" "REQ-38213-9.2.2-030"]
def filters {State : Type} (apply : Nat) (first second : State) : List State :=
  if apply = 1 then [first] else if apply = 2 then [second] else [first, second]

/-- With coreset pool index 0 (or none) and 1, the two indicated states are specific to the two
CORESET groups. -/
@[req "REQ-38213-9.2.2-031" "REQ-38213-9.2.2-032" "REQ-38213-9.2.2-033" "REQ-38213-9.2.2-034"]
def stateOfPool {State : Type} (first second : State) (pool : Option Nat) : State :=
  if pool = some 1 then second else first

theorem stateOfPool_none {State : Type} (a b : State) : stateOfPool a b none = a := rfl

/-- The same spatial setting applies to every slot of a repeated PUCCH. -/
@[req "REQ-38213-9.2.2-041"]
def settingPerSlot {State : Type} (s : State) (slots : Nat) : List State :=
  List.replicate slots s

/-- The number of DMRS symbols of formats 3 and 4 follows `additionalDMRS`. -/
@[req "REQ-38213-9.2.2-042"]
def additionalDmrs (configured : Bool) : Bool := configured

/-- Formats 3 and 4 use π/2-BPSK instead of QPSK when `pi2BPSK` indicates it. -/
@[req "REQ-38213-9.2.2-043"]
def modulationOrder (format : Nat) (pi2bpsk : Bool) : Nat :=
  if (format = 3 ∨ format = 4) ∧ pi2bpsk then 1 else 2

/-- With `beamCorrespondenceWithoutUL-BeamSweeping`, the filter for channel access before a
PUCCH is that of the reference signal of the single or activated relation info. -/
@[req "REQ-38213-9.2.2-044" "REQ-38213-9.2.2-045" "REQ-38213-9.2.2-046"]
def accessFilter {Filter : Type} (supported : Bool) (infos : Nat) (single activated : Filter) :
    Option Filter :=
  if supported then some (if infos ≤ 1 then single else activated) else none

end FiveGLean.TS38213.PucchSpatial
