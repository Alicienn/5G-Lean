/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 5.2.1.4.2: reports on CSI-RS resource pairs

With two resource groups and `N` resource pairs: port limits, the CSI-RS and CSI-IM resources a
reported CRI stands for, and what is reported for them.
-/

namespace FiveGLean.TS38214.CsiPairReport

/-- The largest number of ports of each resource, by the larger group size. -/
@[req "REQ-38214-5.2.1.4.2-120" "REQ-38214-5.2.1.4.2-121"]
def maxPorts (k1 k2 : Nat) : Option Nat :=
  let k := max k1 k2
  if k = 1 then some 32 else if k = 2 then some 16 else if 2 < k ∧ k < 8 then some 8 else none

/-- Larger groups never allow more ports. -/
theorem maxPorts_antitone (a b p q : Nat) (h : a ≤ b) (hp : maxPorts a 0 = some p)
    (hq : maxPorts b 0 = some q) : q ≤ p := by
  simp only [maxPorts, Nat.max_zero] at hp hq
  repeat' split at hp
  all_goals repeat' split at hq
  all_goals cases hp <;> cases hq <;> omega

/-- `M1` single resources of group 1, `M2` of group 2 and `N` pairs. -/
structure Layout where
  m1 : Nat
  m2 : Nat
  n : Nat
  deriving Repr

/-- The number of CRI values: `M + N` with `M = M1 + M2`. -/
@[req "REQ-38214-5.2.1.4.2-122" "REQ-38214-5.2.1.4.2-123"]
def Layout.criValues (l : Layout) : Nat := l.m1 + l.m2 + l.n

/-- With CSI-IM, `M + N` resources are configured in the CSI-IM resource set. -/
@[req "REQ-38214-5.2.1.4.2-128"]
def csiImSetSizeValid (l : Layout) (csiImResources : Nat) : Bool :=
  csiImResources == l.criValues

/-- What one reported CRI of mode 1 stands for: a pair, or a single resource of a group. -/
inductive Cri where
  | pair (k : Nat)
  | single (k : Nat)
  | group1 (k : Nat)
  | group2 (k : Nat)
  deriving DecidableEq, Repr

/-- The CRIs of a mode 1 report with `X ∈ {0, 1, 2}`: always a pair, then nothing, one single
resource, or one of each group. -/
@[req "REQ-38214-5.2.1.4.2-135"]
def mode1Cris (x k1 k2 k3 : Nat) : Option (List Cri) :=
  match x with
  | 0 => some [.pair k1]
  | 1 => some [.pair k1, .single k2]
  | 2 => some [.pair k1, .group1 k2, .group2 k3]
  | _ => none

/-- The CSI-IM entry (counted from 0) of a reported CRI. -/
@[req "REQ-38214-5.2.1.4.2-136" "REQ-38214-5.2.1.4.2-138" "REQ-38214-5.2.1.4.2-140"]
def csiImEntry (l : Layout) : Cri → Option Nat
  | .pair k => if k < l.n then some (l.m1 + l.m2 + k) else none
  | .single k => if k < l.m1 + l.m2 then some k else none
  | .group1 k => if k < l.m1 then some k else none
  | .group2 k => if k < l.m2 then some (l.m1 + k) else none

/-- Every CSI-IM entry used is one of the `M + N` configured ones. -/
theorem csiImEntry_lt (l : Layout) (c : Cri) (e : Nat) (h : csiImEntry l c = some e) :
    e < l.criValues := by
  unfold Layout.criValues
  cases c <;> simp only [csiImEntry] at h <;> split at h <;> cases h <;> omega

/-- A pair and a single resource never share a CSI-IM resource. -/
theorem csiImEntry_pair_ne_single (l : Layout) (a b e : Nat)
    (h : csiImEntry l (.pair a) = some e) : csiImEntry l (.single b) ≠ some e := by
  intro h'
  simp only [csiImEntry] at h h'
  split at h
  · cases h
    split at h'
    · simp only [Option.some.injEq] at h'
      omega
    · cases h'
  · cases h

/-- A pair is reported with two RIs, two PMIs, two LIs and one CQI; a single resource with one
of each and one or two CQIs (two when two codewords are used). -/
structure Fields where
  ri : Nat
  pmi : Nat
  li : Nat
  cqi : Nat
  deriving DecidableEq, Repr

@[req "REQ-38214-5.2.1.4.2-137" "REQ-38214-5.2.1.4.2-139" "REQ-38214-5.2.1.4.2-141"]
def fields (liConfigured : Bool) (codewords : Nat) : Cri → Fields
  | .pair _ => ⟨2, 2, if liConfigured then 2 else 0, 1⟩
  | _ => ⟨1, 1, if liConfigured then 1 else 0, codewords⟩

/-- A UE is not configured with other NZP CSI-RS for interference measurement than the channel
measurement resources configured in the `N` resource pairs, and uses `typeI-SinglePanel`. -/
@[req "REQ-38214-5.2.1.4.2-133"]
def pairConfigValid (typeISinglePanel : Bool) (pairResources interference : List Nat) : Bool :=
  typeISinglePanel && interference.all pairResources.contains

/-- The mode 2 report of CRI `k`: for `k < M` one resource with one RI, PMI, LI and one or two
CQIs; otherwise resource pair `k - M` (second component) with two RIs, PMIs, LIs and one CQI. -/
@[req "REQ-38214-5.2.1.4.2-145"]
def mode2Report (liConfigured : Bool) (codewords m n k : Nat) : Option (Fields × Option Nat) :=
  if k < m then some (fields liConfigured codewords (.single k), none)
  else if k < m + n then some (fields liConfigured codewords (.pair (k - m)), some (k - m))
  else none

/-- The NZP CSI-RS resources for interference measurement are among the channel measurement
resources configured in the `N` resource pairs. -/
@[req "REQ-38214-5.2.1.4.2-132"]
def pairInterferenceValid (pairResources interference : List Nat) : Bool :=
  interference.all pairResources.contains

/-! ### Tests -/

example : maxPorts 2 1 = some 16 := by decide
example : mode1Cris 2 0 1 2 = some [.pair 0, .group1 1, .group2 2] := by decide
example : csiImEntry ⟨2, 3, 4⟩ (.group2 1) = some 3 := by decide
example : csiImEntry ⟨2, 3, 4⟩ (.pair 1) = some 6 := by decide

end FiveGLean.TS38214.CsiPairReport
