/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38101FR2.Types

/-!
# TS 38.101-2 clauses 6.2.3 and 6.2A.3: additional maximum power reduction

A cell may signal additional emission requirements, mainly to protect the
passive band below 24 GHz. To meet them the UE may reduce its power further
(A-MPR). The reduction depends on the power class, the signalled value and, for
some values, on how close the channel is to 24 GHz.
-/

namespace FiveGLean.TS38101FR2

/-! ## Network signalling values -/

/-- Network signalling labels of single carrier operation (Table 6.2.3.1-1). -/
inductive NsValue
  | ns200 | ns201 | ns202 | ns203 | ns204 | ns205
  deriving DecidableEq, Repr, Inhabited

/-- Bands in which a label is used (Table 6.2.3.1-1); `NS_200` in every band. -/
def NsValue.allowedIn : NsValue → Band → Bool
  | .ns200, _ => true
  | .ns201, b | .ns203, b => b == .n258
  | .ns202, b | .ns205, b => b == .n257 || b == .n258
  | .ns204, b => b == .n263

/-- The label indicated by a band number and `additionalSpectrumEmission`
(Table 6.2.3.1-2). -/
def nsOfSignalling : Band → Nat → Option NsValue
  | _, 0 => some .ns200
  | .n257, 1 => some .ns202
  | .n257, 2 => some .ns205
  | .n258, 1 => some .ns201
  | .n258, 2 => some .ns202
  | .n258, 3 => some .ns203
  | .n258, 4 => some .ns205
  | .n263, 1 => some .ns204
  | _, _ => none

/-- Signalling only ever indicates a label of the band. -/
theorem nsOfSignalling_allowed (b : Band) (v : Nat) (ns : NsValue)
    (h : nsOfSignalling b v = some ns) : ns.allowedIn b = true := by
  unfold nsOfSignalling at h
  split at h <;> cases h <;> first | rfl | (cases b <;> rfl)

/-! ## Single carrier -/

/-- Lower edge of the protected frequency range boundary, 24 GHz, in kHz. -/
def protectedEdgeKhz : Nat := 24000000

/-- The offset frequency: from 24.0 GHz to the lower edge of the channel, in kHz. -/
def offsetKhz (lowerEdge : Nat) : Nat := lowerEdge - protectedEdgeKhz

/-- A-MPR of single carrier operation, for an offset and a channel bandwidth in
kHz. Power classes 2 and 4 to 7 use the values of power class 3. -/
def aMpr (pc : PowerClass) (ns : NsValue) (offset bw : Nat) : Db :=
  match pc, ns with
  | .pc1, .ns202 => 110
  | .pc1, .ns203 => if offset < bw then 30 else 0
  | .pc1, .ns205 => if offset < bw then 70 else 60
  | _, .ns202 => 20
  | .pc1, _ => 0
  | _, .ns205 => if offset < bw then 20 else 0
  | _, _ => 0

/-- Without a label that states a reduction, no additional reduction is
allowed. -/
@[req "REQ-38101-2-6.2.3.1-001"]
theorem aMpr_default (pc : PowerClass) (ns : NsValue) (offset bw : Nat)
    (h : ns = .ns200 ∨ ns = .ns201 ∨ ns = .ns204) : aMpr pc ns offset bw = 0 := by
  rcases h with rfl | rfl | rfl <;> cases pc <;> rfl

@[req "REQ-38101-2-6.2.3.3.1-001"]
theorem aMpr_pc1_ns202 (offset bw : Nat) : aMpr .pc1 .ns202 offset bw = 110 := rfl

@[req "REQ-38101-2-6.2.3.3.3-001"]
theorem aMpr_pc3_ns202 (offset bw : Nat) : aMpr .pc3 .ns202 offset bw = 20 := rfl

@[req "REQ-38101-2-6.2.3.4.1-001"]
theorem aMpr_pc1_ns203 (offset bw : Nat) :
    aMpr .pc1 .ns203 offset bw = if offset < bw then 30 else 0 := rfl

@[req "REQ-38101-2-6.2.3.4.3-001"]
theorem aMpr_pc3_ns203 (offset bw : Nat) : aMpr .pc3 .ns203 offset bw = 0 := rfl

@[req "REQ-38101-2-6.2.3.6.1-001"]
theorem aMpr_pc1_ns205 (offset bw : Nat) :
    aMpr .pc1 .ns205 offset bw = if offset < bw then 70 else 60 := rfl

@[req "REQ-38101-2-6.2.3.6.3-001"]
theorem aMpr_pc3_ns205 (offset bw : Nat) :
    aMpr .pc3 .ns205 offset bw = if offset < bw then 20 else 0 := rfl

/-- A channel further from 24 GHz never gets more reduction. -/
theorem aMpr_antitone (pc : PowerClass) (ns : NsValue) (o1 o2 bw : Nat) (h : o1 ≤ o2) :
    aMpr pc ns o2 bw ≤ aMpr pc ns o1 bw := by
  cases pc <;> cases ns <;> simp only [aMpr] <;> (try split) <;> (try split) <;> omega

/-- Power class 1 is never allowed less reduction than power class 3. -/
theorem aMpr_pc3_le_pc1 (ns : NsValue) (offset bw : Nat) :
    aMpr .pc3 ns offset bw ≤ aMpr .pc1 ns offset bw := by
  cases ns <;> simp only [aMpr] <;> (try split) <;> (try split) <;> omega

/-! ## Carrier aggregation -/

/-- Network signalling labels of uplink carrier aggregation
(Table 6.2A.3.1-1). -/
inductive CaNsValue
  | caNs200 | caNs201 | caNs202 | caNs203 | caNs205
  deriving DecidableEq, Repr, Inhabited

/-- The allocation cases that the CA clauses distinguish. -/
inductive CaAllocation
  /-- Contiguous carriers, one contiguous resource block allocation. -/
  | contiguous
  /-- Contiguous carriers, non-contiguous resource block allocation. -/
  | nonContiguousRb
  /-- Non-contiguous uplink carrier aggregation. -/
  | nonContiguousCa
  deriving DecidableEq, Repr, Inhabited

/-- A-MPR of uplink carrier aggregation. `offset` is from 24 GHz to the lower edge
of the aggregate, `bw` the aggregated bandwidth (`BW_intraCA`, AMB-3810205), in
kHz. `CA_NS_203` is only defined for contiguous aggregation. -/
def caAMpr (pc : PowerClass) (ns : CaNsValue) (a : CaAllocation) (offset bw : Nat) :
    Option Db :=
  let near : Bool := decide (offset < bw)
  match pc, ns, a with
  | _, .caNs200, _ | _, .caNs201, _ => some 0
  | .pc1, .caNs202, .contiguous => some 110
  | .pc1, .caNs202, _ => some (if near then 130 else 110)
  | _, .caNs202, .contiguous => some (if near then 50 else 20)
  | _, .caNs202, _ => some (if near then 80 else 20)
  | _, .caNs203, .nonContiguousCa => none
  | .pc1, .caNs203, _ => some (if near then 65 else 0)
  | _, .caNs203, _ => some (if near then 25 else 0)
  | .pc1, .caNs205, .contiguous => some (if near then 90 else 60)
  | .pc1, .caNs205, _ => some (if near then 130 else 60)
  | _, .caNs205, .contiguous => some (if near then 50 else 0)
  | _, .caNs205, _ => some (if near then 80 else 0)

/-- Without a label that states a reduction, none is allowed in CA either. -/
@[req "REQ-38101-2-6.2A.3.1-001"]
theorem caAMpr_default (pc : PowerClass) (a : CaAllocation) (offset bw : Nat) :
    caAMpr pc .caNs200 a offset bw = some 0 := by
  cases pc <;> cases a <;> rfl

@[req "REQ-38101-2-6.2A.3.3.1-001" "REQ-38101-2-6.2A.3.3.1-002"]
theorem caAMpr_pc1_ns202 (a : CaAllocation) (offset bw : Nat) :
    caAMpr .pc1 .caNs202 a offset bw =
      some (if a ≠ .contiguous ∧ offset < bw then 130 else 110) := by
  cases a <;> simp [caAMpr]

@[req "REQ-38101-2-6.2A.3.3.3-001" "REQ-38101-2-6.2A.3.3.3-002"]
theorem caAMpr_pc3_ns202 (a : CaAllocation) (offset bw : Nat) :
    caAMpr .pc3 .caNs202 a offset bw =
      some (if offset < bw then (if a = .contiguous then 50 else 80) else 20) := by
  cases a <;> simp [caAMpr]

@[req "REQ-38101-2-6.2A.3.4.1-001" "REQ-38101-2-6.2A.3.4.3-001"]
theorem caAMpr_ns203 (offset bw : Nat) :
    caAMpr .pc1 .caNs203 .contiguous offset bw = some (if offset < bw then 65 else 0) ∧
      caAMpr .pc3 .caNs203 .contiguous offset bw =
        some (if offset < bw then 25 else 0) := by
  simp [caAMpr]

@[req "REQ-38101-2-6.2A.3.6.1-001" "REQ-38101-2-6.2A.3.6.1-002"]
theorem caAMpr_pc1_ns205 (a : CaAllocation) (offset bw : Nat) :
    caAMpr .pc1 .caNs205 a offset bw =
      some (if offset < bw then (if a = .contiguous then 90 else 130) else 60) := by
  cases a <;> simp [caAMpr]

@[req "REQ-38101-2-6.2A.3.6.3-001" "REQ-38101-2-6.2A.3.6.3-002"]
theorem caAMpr_pc3_ns205 (a : CaAllocation) (offset bw : Nat) :
    caAMpr .pc3 .caNs205 a offset bw =
      some (if offset < bw then (if a = .contiguous then 50 else 80) else 0) := by
  cases a <;> simp [caAMpr]

/-- A non-contiguous allocation is never allowed less reduction than a contiguous
one. -/
theorem caAMpr_contiguous_le (pc : PowerClass) (ns : CaNsValue) (a : CaAllocation)
    (offset bw : Nat) (x y : Int) (hx : caAMpr pc ns .contiguous offset bw = some x)
    (hy : caAMpr pc ns a offset bw = some y) : x ≤ y := by
  unfold caAMpr at hx hy
  cases h : decide (offset < bw) <;> simp only [h] at hx hy <;>
    cases pc <;> cases ns <;> cases a <;>
    simp at hx hy <;> omega

end FiveGLean.TS38101FR2
