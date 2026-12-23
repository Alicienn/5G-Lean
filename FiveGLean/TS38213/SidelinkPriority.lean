/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 16.2.4 and 16.2.5: prioritisation of sidelink transmissions

Priority values are as signalled: a smaller value is a higher priority.
-/

namespace FiveGLean.TS38213.Sidelink

/-! ### SL and UL (clause 16.2.4.3) -/

/-- The kind of an UL transmission for SL/UL prioritisation. -/
inductive UlKind
  /-- PRACH, RAR PUSCH, Type-2 random access PUSCH, HARQ-ACK for successRAR. -/
  | randomAccess
  /-- PUCCH with a sidelink HARQ-ACK information report, with its priority value. -/
  | slHarqPucch (priority : Nat)
  /-- Any other PUSCH or PUCCH; `high` for priority index 1. -/
  | other (high : Bool)
  deriving DecidableEq, Repr

/-- Whether an SL transmission or reception with priority `sl` has higher priority than an UL
transmission. `thr` is `sl-PriorityThreshold`, `urllc` the threshold for priority index 1. -/
@[req "REQ-38213-16.2.4.3.1-005" "REQ-38213-16.2.4.3.1-008" "REQ-38213-16.2.4.3.1-012"
  "REQ-38213-16.2.4.3.1-013"]
def slHigher (ul : UlKind) (sl thr : Nat) (urllc : Option Nat) : Bool :=
  match ul with
  | .randomAccess => false
  | .slHarqPucch p => decide (sl < p)
  | .other true => match urllc with
    | some t => decide (sl < t)
    | none => false
  | .other false => decide (sl < thr)

/-- Without the URLLC threshold the UL transmission of priority index 1 wins. -/
@[req "REQ-38213-16.2.4.3.1-009" "REQ-38213-16.2.4.3.1-010"]
theorem slHigher_high_unconfigured (sl thr : Nat) : slHigher (.other true) sl thr none = false :=
  rfl

/-- A random access transmission is never preempted by the sidelink. -/
theorem slHigher_randomAccess (sl thr : Nat) (u : Option Nat) :
    slHigher .randomAccess sl thr u = false := rfl

/-- A sidelink HARQ-ACK report on PUCCH wins when its priority value is smaller. -/
@[req "REQ-38213-16.2.4.3.1-014" "REQ-38213-16.2.4.3.1-016" "REQ-38213-16.2.4.3.1-017"
  "REQ-38213-16.2.4.3.1-018"]
theorem slHigher_harqPucch (p sl thr : Nat) (u : Option Nat) :
    (p < sl → slHigher (.slHarqPucch p) sl thr u = false) ∧
      (sl < p → slHigher (.slHarqPucch p) sl thr u = true) := by
  constructor <;> intro h <;> simp [slHigher] <;> omega

/-- SL transmissions are performed when one of them is prioritised over all overlapping UL
transmissions. -/
@[req "REQ-38213-16.2.4.3.1-019" "REQ-38213-16.2.4.3.1-021"]
def slPerformed {S U : Type} (higher : S → U → Bool) (sls : List S) (uls : List U) : Bool :=
  sls.any fun s => uls.all (higher s)

/-- UL transmissions are performed when one of them is prioritised over all overlapping SL
transmissions. -/
@[req "REQ-38213-16.2.4.3.1-020" "REQ-38213-16.2.4.3.1-022"]
def ulPerformed {S U : Type} (higher : S → U → Bool) (sls : List S) (uls : List U) : Bool :=
  uls.any fun u => sls.all fun s => !higher s u

/-- With one SL transmission exactly one of the two sides is performed. -/
theorem single_sl {S U : Type} (higher : S → U → Bool) (s : S) (uls : List U) :
    ulPerformed higher [s] uls = !slPerformed higher [s] uls := by
  unfold ulPerformed slPerformed
  induction uls with
  | nil => rfl
  | cons u t ih =>
    simp only [List.any_cons, List.all_cons, List.any_nil, List.all_nil, Bool.and_true,
      Bool.or_false] at ih ⊢
    rw [ih, Bool.not_and]

/-- The two links of a UE. -/
inductive Link | ul | sl
  deriving DecidableEq, Repr

/-- A UE that cannot transmit both transmits on the link with the higher priority. -/
@[req "REQ-38213-16.2.4.3-004" "REQ-38213-16.2.4.3-008"]
def linkKept (slHasPriority : Bool) : Link := if slHasPriority then .sl else .ul

/-- Over the common period the lower priority link reduces its power so that the total stays
under `P_CMAX`; powers are linear. Returns `(ul, sl)`. -/
@[req "REQ-38213-16.2.4.3-013" "REQ-38213-16.2.4.3-015" "REQ-38213-16.2.4.3-016"]
def reducePair (pcmax ul sl : Nat) (slHasPriority : Bool) : Nat × Nat :=
  if slHasPriority then (min ul (pcmax - min sl pcmax), min sl pcmax)
  else (min ul pcmax, min sl (pcmax - min ul pcmax))

theorem reducePair_total (pcmax ul sl : Nat) (h : Bool) :
    (reducePair pcmax ul sl h).1 + (reducePair pcmax ul sl h).2 ≤ pcmax := by
  unfold reducePair
  cases h <;> simp <;> omega

/-! ### PSFCH priorities (clauses 16.2.4.2 and 16.2.4.3.1) -/

/-- A PSFCH: whether it carries HARQ-ACK information, and its priority value. -/
structure Psfch where
  harq : Bool
  priority : Nat
  deriving DecidableEq, Repr

/-- The priority of a PSFCH with conflict information is the smallest priority among the SCI
formats of the conflicting resources. -/
@[req "REQ-38213-16.2.4.2-001" "REQ-38213-16.2.4.2-002" "REQ-38213-16.2.4.2-003"]
def psfchPriority (sciPriorities : List Nat) : Option Nat := sciPriorities.min?

/-- The smallest priority value of the HARQ-ACK PSFCHs, or of the conflict ones when none
carries HARQ-ACK information. -/
@[req "REQ-38213-16.2.4.2-007" "REQ-38213-16.2.4.2-008"]
def setPriority (anyHarq : Bool) (s : List Psfch) : Option Nat :=
  ((s.filter (·.harq == anyHarq)).map (·.priority)).min?

/-- Whether the UE transmits (rather than receives) when both sets overlap. -/
@[req "REQ-38213-16.2.4.2-004" "REQ-38213-16.2.4.2-005" "REQ-38213-16.2.4.2-006"]
def transmitPsfch (tx rx : List Psfch) : Bool :=
  let h := (tx ++ rx).any (·.harq)
  match setPriority h tx, setPriority h rx with
  | some a, some b => decide (a ≤ b)
  | some _, none => true
  | none, _ => false

/-- The HARQ-ACK PSFCHs of the smallest priority values first, then the conflict ones. -/
@[req "REQ-38213-16.2.4.2-009" "REQ-38213-16.2.4.2-010" "REQ-38213-16.2.4.2-015"]
def psfchOrder (s : List Psfch) : List Psfch :=
  let le := fun a b : Psfch => decide (a.priority ≤ b.priority)
  (s.filter (·.harq)).mergeSort le ++ (s.filter (!·.harq)).mergeSort le

theorem psfchOrder_length (s : List Psfch) : (psfchOrder s).length = s.length := by
  simp only [psfchOrder, List.length_append, List.length_mergeSort]
  induction s with
  | nil => rfl
  | cons a t ih => cases h : a.harq <;> simp [h] <;> omega

/-! ### Multiple carriers (clause 16.2.5) -/

/-- Carriers in increasing priority value order keep their power while the budget lasts, so
the power is reduced, down to dropping, from the largest priority value first. -/
def allocate (budget : Nat) : List Nat → List Nat
  | [] => []
  | p :: t => min p budget :: allocate (budget - min p budget) t

/-- Power reduction over the carriers: `powers` lists the PSCCH/PSSCH (or S-SS/PSBCH)
transmissions in increasing priority value order. -/
@[req "REQ-38213-16.2.5-003" "REQ-38213-16.2.5-005" "REQ-38213-16.2.5-007"]
def reduceCarriers (pcmax : Nat) (powers : List Nat) : List Nat := allocate pcmax powers

theorem allocate_sum_le (b : Nat) (l : List Nat) : (allocate b l).sum ≤ b := by
  induction l generalizing b with
  | nil => simp [allocate]
  | cons p t ih =>
    have := ih (b - min p b)
    simp only [allocate, List.sum_cons]
    omega

theorem reduceCarriers_le (pcmax : Nat) (l : List Nat) : (reduceCarriers pcmax l).sum ≤ pcmax :=
  allocate_sum_le _ _

/-- Under the budget no transmission loses power. -/
theorem allocate_eq (b : Nat) (l : List Nat) (h : l.sum ≤ b) : allocate b l = l := by
  induction l generalizing b with
  | nil => rfl
  | cons p t ih =>
    simp only [List.sum_cons] at h
    have hp : min p b = p := by omega
    simp only [allocate, hp]
    rw [ih (b - p) (by omega)]

end FiveGLean.TS38213.Sidelink
