/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 10.1: quasi co-location assumed for PDCCH receptions

Which reference signals the DM-RS antenna port of a PDCCH reception is quasi co-located
with. Reference signals are abstract identifiers.
-/

namespace FiveGLean.TS38213.CoresetQcl

/-- Sources of QCL information a UE may have for a CORESET. -/
structure Sources (R : Type) where
  indicated : Option R
  followUnified : Bool
  first : Option R
  second : Option R
  macCe : Option R
  ltmCandidate : Option R
  lastRachSsb : Option R
  deriving Repr

inductive Apply | first | second | both | none
  deriving DecidableEq, Repr

variable {R : Type}

/-- Fallback of the activation command, the LTM cell switch command and the block found
during the last random access procedure. -/
@[req "REQ-38213-10.1-101" "REQ-38213-10.1-102" "REQ-38213-10.1-103" "REQ-38213-10.1-104"]
def fallback (s : Sources R) : List R :=
  ((s.macCe.or s.ltmCandidate).or s.lastRachSsb).toList

/-- `applyIndicatedTCI-State` with first and second indicated TCI states. -/
@[req "REQ-38213-10.1-097" "REQ-38213-10.1-098" "REQ-38213-10.1-099" "REQ-38213-10.1-100"]
def applyIndicated (a : Apply) (s : Sources R) : List R :=
  match a with
  | .first => s.first.toList
  | .second => s.second.toList
  | .both => s.first.toList ++ s.second.toList
  | .none => s.macCe.toList

/-- CORESET 0: an indicated TCI state with `followUnifiedTCI-State` wins; else the applied
first or second indicated state (never both for Type0/0A/2 with search space set 0); else
the fallback. -/
@[req "REQ-38213-10.1-090" "REQ-38213-10.1-091" "REQ-38213-10.1-092" "REQ-38213-10.1-096"]
def coreset0 (type0SsZero : Bool) (apply : Option Apply) (s : Sources R) : List R :=
  match s.followUnified, s.indicated with
  | true, some r => [r]
  | _, _ =>
    match apply with
    | some a => applyIndicated (if type0SsZero && a == .both then .none else a) s
    | none => fallback s

/-- For Type0/0A/2 with search space set 0 the first, second or `none` of the values apply
to the MAC CE state. -/
@[req "REQ-38213-10.1-093" "REQ-38213-10.1-094" "REQ-38213-10.1-095"]
theorem coreset0_type0 (s : Sources R) (h : s.followUnified = false) :
    coreset0 true (some .first) s = s.first.toList ∧
      coreset0 true (some .second) s = s.second.toList ∧
      coreset0 true (some .none) s = s.macCe.toList := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coreset0, h, applyIndicated]

theorem coreset0_indicated (b : Bool) (a : Option Apply) (s : Sources R) (r : R)
    (h : s.followUnified = true) (hr : s.indicated = some r) : coreset0 b a s = [r] := by
  simp [coreset0, h, hr]

/-- A CORESET other than 0 with no TCI state configured, or several configured and none
activated yet, is assumed quasi co-located with the block of the initial access; with one
configured state, or an activated one, with that state. -/
@[req "REQ-38213-10.1-084" "REQ-38213-10.1-085" "REQ-38213-10.1-087" "REQ-38213-10.1-105"]
def otherCoreset (configured : List R) (activated : List R) (initialSsb : R) : List R :=
  match activated, configured with
  | [], [r] => [r]
  | [], _ => [initialSsb]
  | a, _ => a

/-- After a reconfiguration with sync and before any activation command, the signal
identified during that random access is used; an LTM candidate state applies when the LTM
command indicated it. -/
@[req "REQ-38213-10.1-086" "REQ-38213-10.1-088"]
def afterSync (activated ltm : Option R) (rach : R) : R := (activated.or ltm).getD rach

/-- A CORESET associated only with USS and Type3 CSS sets uses `TCI-State` of the unified
list, as do CORESETs with other CSS sets when `followUnifiedTCI-State` is provided. -/
@[req "REQ-38213-10.1-108" "REQ-38213-10.1-109"]
def unifiedApplies (onlyUssType3 followUnified hasIndicated : Bool) : Bool :=
  hasIndicated && (onlyUssType3 || followUnified)

/-- The same choice by `applyIndicatedTCI-State` for CORESETs other than 0; `none` only
with common search sets other than Type3. -/
@[req "REQ-38213-10.1-110" "REQ-38213-10.1-111" "REQ-38213-10.1-115" "REQ-38213-10.1-119"]
def otherApplied (onlyUssType3 : Bool) (a : Apply) (s : Sources R) : Option (List R) :=
  if onlyUssType3 && a == .none then none else some (applyIndicated a s)

@[req "REQ-38213-10.1-112" "REQ-38213-10.1-113" "REQ-38213-10.1-114"]
theorem otherApplied_uss (s : Sources R) :
    otherApplied true .first s = some s.first.toList ∧
      otherApplied true .second s = some s.second.toList ∧
      otherApplied true .both s = some (s.first.toList ++ s.second.toList) := by
  simp [otherApplied, applyIndicated]

@[req "REQ-38213-10.1-116" "REQ-38213-10.1-117" "REQ-38213-10.1-118"]
theorem otherApplied_css (s : Sources R) :
    otherApplied false .first s = some s.first.toList ∧
      otherApplied false .second s = some s.second.toList ∧
      otherApplied false .both s = some (s.first.toList ++ s.second.toList) := by
  simp [otherApplied, applyIndicated]

/-- With two `coresetPoolIndex` values each pool follows its own indicated state. -/
@[req "REQ-38213-10.1-120" "REQ-38213-10.1-122" "REQ-38213-10.1-123" "REQ-38213-10.1-125"]
def byPool (pool : Nat) (first second : R) : R := if pool = 1 then second else first

/-- With `SSB_MTC_AdditionalPCI` the activated states of at most one pool may use another
physical cell. -/
@[req "REQ-38213-10.1-127" "REQ-38213-10.1-128"]
def additionalPciOk (otherPciPool0 otherPciPool1 : Bool) : Bool := !(otherPciPool0 && otherPciPool1)

/-- A state activated for one cell of a simultaneous update list applies to every cell of
the list. -/
@[req "REQ-38213-10.1-129"]
def simultaneousUpdate (list : List Nat) (cell : Nat) (state : R) : List (Nat × R) :=
  if list.contains cell then list.map (·, state) else [(cell, state)]

theorem simultaneousUpdate_mem (list : List Nat) (cell : Nat) (state : R) :
    (cell, state) ∈ simultaneousUpdate list cell state := by
  unfold simultaneousUpdate
  split
  case isTrue h => exact List.mem_map.2 ⟨cell, List.contains_iff_mem.1 h, rfl⟩
  case isFalse => exact List.mem_singleton.2 rfl

/-- A MAC CE activation applies in the first slot after `k + 3 N_slot + 2^mu k_mac`, `k` the
slot of the HARQ-ACK. -/
@[req "REQ-38213-10.1-107"]
def activationSlot (k mu kMac : Nat) : Nat := k + 3 * 2 ^ mu + 2 ^ mu * kMac + 1

/-- A CSI-RS of `typeD` QCL indicated by MAC CE for CORESET 0 comes from an SS/PBCH
block. -/
@[req "REQ-38213-10.1-106"]
def coreset0TypeDOk (typeD fromSsb : Bool) : Bool := !typeD || fromSsb

end FiveGLean.TS38213.CoresetQcl
