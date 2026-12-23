/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38104.ChannelRaster

/-!
# TS 38.104: BS types, classes, reference points and units

Decibel quantities (dB, dBm) are integers in tenths (`ddB`). Powers that are added up are natural
numbers in a linear unit, so that `10 log10 N` becomes a factor `N`.
-/

namespace FiveGLean.TS38104

open FiveGLean.Spec

/-- The BS types (clause 4.3): conducted (1-C), hybrid (1-H), radiated FR1 (1-O) and FR2 (2-O). -/
inductive BsType where
  | c1 | h1 | o1 | o2
  deriving DecidableEq, Repr

/-- The BS classes (clause 4.4). -/
inductive BsClass where
  | wideArea | mediumRange | localArea
  deriving DecidableEq, Repr

/-- The point where a requirement applies: antenna connector, TAB connector or radiated interface
boundary (RIB). -/
inductive RefPoint where
  | antennaConnector | tabConnector | rib
  deriving DecidableEq, Repr

/-- Conducted requirements apply at the antenna connector of BS type 1-C and at the TAB connector of
BS type 1-H; BS types 1-O and 2-O are specified over the air at the RIB. -/
def BsType.refPoint : BsType → RefPoint
  | .c1 => .antennaConnector
  | .h1 => .tabConnector
  | .o1 | .o2 => .rib

/-- A BS type whose requirements are conducted. -/
def BsType.Conducted (t : BsType) : Prop := t = .c1 ∨ t = .h1

instance (t : BsType) : Decidable t.Conducted := by unfold BsType.Conducted; infer_instance

/-- A measured level `x` is within `tol` of the reference `ref` (all in tenths of dB). -/
def WithinTol (x ref tol : Int) : Prop := ref - tol ≤ x ∧ x ≤ ref + tol

instance (x ref tol : Int) : Decidable (WithinTol x ref tol) := by unfold WithinTol; infer_instance

/-- A tighter tolerance implies a looser one. -/
theorem WithinTol.mono {x ref tol tol' : Int} (h : WithinTol x ref tol) (ht : tol ≤ tol') :
    WithinTol x ref tol' := by
  unfold WithinTol at *; omega

/-- Normal or extreme environmental conditions (annex of TS 38.141-1). -/
inductive Conditions where
  | normal | extreme
  deriving DecidableEq, Repr

/-- The throughput criterion of the receiver requirements: at least `pct` percent of the maximum
throughput of the reference measurement channel. -/
def ThroughputAtLeast (pct maxThroughput throughput : Nat) : Prop :=
  pct * maxThroughput ≤ 100 * throughput

instance (p m t : Nat) : Decidable (ThroughputAtLeast p m t) := by
  unfold ThroughputAtLeast; infer_instance

/-- A higher throughput target implies a lower one. -/
theorem ThroughputAtLeast.mono {p q m t : Nat} (h : ThroughputAtLeast p m t) (hq : q ≤ p) :
    ThroughputAtLeast q m t :=
  Nat.le_trans (Nat.mul_le_mul_right _ hq) h

/-- A probability, as counts of events among trials, does not exceed `perThousand` / 1000. -/
def RateAtMost (perThousand events trials : Nat) : Prop := 1000 * events ≤ perThousand * trials

instance (p e t : Nat) : Decidable (RateAtMost p e t) := by unfold RateAtMost; infer_instance

end FiveGLean.TS38104
