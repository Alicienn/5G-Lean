/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clauses 6.1.4, 6.1.5 and 6.2.1.9 to 6.2.1.11: data rate limitation

The data rate of a network slice, of a UE in a slice and of a 5G VN group, limited by the
PCF. The accounting of clause 6.2.1.10.2 keeps in the UDR the remaining maximum data rate,
and the model proves that it stays equal to the maximum minus what is allocated.

Clause 6.2.1.10.2 returns only the Session-AMBR when the SM Policy Association ends, while
it also deducts the MBR of every GBR service data flow (see AMB-2350302): `terminateAsWritten`
keeps those deductions, `terminate` releases them as for removed rules.
-/

namespace FiveGLean.TS23503.DataRate

open FiveGLean.Spec

/-- One deduction from the remaining rate: the Session-AMBR of a session (no rule) or the
MBR of one of its GBR service data flows. -/
structure Entry where
  session : Nat
  rule : Option Nat := none
  amount : Nat
  deriving DecidableEq, Repr

/-- The policy control information of a slice (or group) in the UDR. -/
structure Pool where
  maximum : Int
  remaining : Int
  entries : List Entry := []
  deriving DecidableEq, Repr

/-- The sum of the deductions. -/
def total (es : List Entry) : Int := ((es.map (·.amount)).sum : Nat)

/-- The remaining rate is the maximum minus what is allocated. -/
def Pool.Balanced (p : Pool) : Prop := p.remaining + total p.entries = p.maximum

theorem total_cons (e : Entry) (es : List Entry) : total (e :: es) = e.amount + total es := by
  simp [total]

theorem total_split (es : List Entry) (q : Entry → Bool) :
    total (es.filter q) + total (es.filter fun e => !q e) = total es := by
  induction es with
  | nil => simp [total]
  | cons x xs ih =>
    cases h : q x <;> simp [h, total_cons] <;> omega

/-- Deduct an amount. -/
def Pool.deduct (p : Pool) (e : Entry) : Pool :=
  { p with remaining := p.remaining - e.amount, entries := e :: p.entries }

/-- Give back the deductions that satisfy a condition. -/
def Pool.release (p : Pool) (q : Entry → Bool) : Pool :=
  { p with remaining := p.remaining + total (p.entries.filter q),
           entries := p.entries.filter fun e => !q e }

theorem deduct_balanced (p : Pool) (e : Entry) (h : p.Balanced) : (p.deduct e).Balanced := by
  unfold Pool.Balanced Pool.deduct at *
  simp only [total_cons]
  omega

theorem release_balanced (p : Pool) (q : Entry → Bool) (h : p.Balanced) :
    (p.release q).Balanced := by
  have := total_split p.entries q
  unfold Pool.Balanced Pool.release at *
  simp only
  omega

/-! ## The operations of clause 6.2.1.10.2 -/

/-- At the establishment of an SM Policy Association the PCF checks the remaining rate
against the authorized Session-AMBR, deducts it, or rejects the establishment when the rate
is not sufficient (an equal rate is taken as sufficient, see AMB-2350303). -/
@[req "REQ-23503-6.2.1.10.2-001" "REQ-23503-6.2.1.10.2-002" "REQ-23503-6.2.1.10.2-003"
  "REQ-23503-6.2.1.10.2-004"]
-- see AMB-2350303
def establish (p : Pool) (session ambr : Nat) : Option Pool :=
  if (ambr : Int) ≤ p.remaining then some (p.deduct ⟨session, none, ambr⟩) else none

theorem establish_nonneg {p s a p'} (h : establish p s a = some p') : 0 ≤ p'.remaining := by
  unfold establish at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [Pool.deduct]
    omega
  · cases h

theorem establish_balanced {p s a p'} (h : establish p s a = some p') (hb : p.Balanced) :
    p'.Balanced := by
  unfold establish at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    exact deduct_balanced _ _ hb
  · cases h

/-- The PCF asks for the successful resource allocation report when a GBR rule is installed,
modified or activated, and deducts its MBR when the report comes. -/
@[req "REQ-23503-6.2.1.10.2-005" "REQ-23503-6.2.1.10.2-006"]
def onAllocated (p : Pool) (session rule mbr : Nat) : Pool :=
  p.deduct ⟨session, some rule, mbr⟩

/-- A change of the authorized Session-AMBR, or the removal or modification of a GBR rule,
updates the remaining rate. -/
@[req "REQ-23503-6.2.1.10.2-007"]
def onChange (p : Pool) (session : Nat) (rule : Option Nat) (new : Option Nat) : Pool :=
  let q := p.release fun e => e.session == session && e.rule == rule
  match new with
  | some a => q.deduct ⟨session, rule, a⟩
  | none => q

theorem onAllocated_balanced (p s r m) (h : p.Balanced) : (onAllocated p s r m).Balanced :=
  deduct_balanced _ _ h

theorem onChange_balanced (p s r n) (h : p.Balanced) : (onChange p s r n).Balanced := by
  cases n
  · exact release_balanced _ _ h
  · exact deduct_balanced _ _ (release_balanced _ _ h)

/-- The termination as clause 6.2.1.10.2 writes it: only the Session-AMBR is given back. -/
@[req "REQ-23503-6.2.1.10.2-010"]
-- see AMB-2350302
def terminateAsWritten (p : Pool) (session : Nat) : Pool :=
  p.release fun e => e.session == session && e.rule.isNone

/-- Termination releasing every deduction of the session, the rules being removed with it. -/
-- see AMB-2350302
def terminate (p : Pool) (session : Nat) : Pool := p.release fun e => e.session == session

theorem terminate_balanced (p s) (h : p.Balanced) : (terminate p s).Balanced :=
  release_balanced _ _ h

theorem terminate_clears (p : Pool) (s : Nat) : ∀ e ∈ (terminate p s).entries, e.session ≠ s := by
  intro e he
  have := (List.mem_filter.1 he).2
  simpa using this

/-- The text of the clause leaves the deduction of a GBR rule of the ended session. -/
theorem terminateAsWritten_keeps_rules (p : Pool) (s : Nat) (e : Entry) (he : e ∈ p.entries)
    (hr : e.rule.isSome = true) : e ∈ (terminateAsWritten p s).entries := by
  refine List.mem_filter.2 ⟨he, ?_⟩
  obtain ⟨r, h⟩ := Option.isSome_iff_exists.1 hr
  simp [h]

#guard (terminateAsWritten (onAllocated ((establish ⟨100, 100, []⟩ 1 40).getD ⟨100, 100, []⟩)
    1 7 30) 1).remaining == 70
#guard (terminate (onAllocated ((establish ⟨100, 100, []⟩ 1 40).getD ⟨100, 100, []⟩)
    1 7 30) 1).remaining == 100

/-! ## Restrictions from the remaining rate -/

/-- The restriction the PCF may apply or relax. -/
inductive Decision where
  | strengthen | relax | keep
  deriving DecidableEq, Repr

/-- Close to zero the PCF may strengthen restrictions, and relax them when the remaining
rate increases again. -/
@[req "REQ-23503-6.2.1.10.2-008" "REQ-23503-6.2.1.10.2-009" "REQ-23503-6.1.4.3-001"
  "REQ-23503-6.1.4.3-002"]
def fromRemaining (threshold previous current : Int) : Decision :=
  if current ≤ threshold then .strengthen
  else if previous ≤ threshold then .relax else .keep

/-- With the NWDAF, the utilized rate of the slice is compared with the maximum slice data
rate: getting close or exceeding it may strengthen restrictions, falling below may relax
them. -/
@[req "REQ-23503-6.1.4.2-001" "REQ-23503-6.1.4.2-002"]
def fromUtilization (maximum margin utilized : Nat) (restricted : Bool) : Decision :=
  if maximum ≤ utilized + margin then .strengthen
  else if restricted then .relax else .keep

theorem fromUtilization_exceeding (m g u : Nat) (r : Bool) (h : m ≤ u) :
    fromUtilization m g u r = .strengthen := by
  unfold fromUtilization
  have : m ≤ u + g := by omega
  simp [this]

/-! ## Data rate per slice for a UE (6.2.1.9) -/

/-- The PCF may watch the rate of a UE in a slice against a percentage of the subscribed
UE-Slice-MBR, restrict when it is reached and relax when the rate falls below again. -/
@[req "REQ-23503-6.2.1.9-001" "REQ-23503-6.2.1.9-002" "REQ-23503-6.2.1.9-003"]
def ueSliceDecision (subscribedMbr percent rate : Nat) (restricted : Bool) : Decision :=
  if percent * subscribedMbr ≤ 100 * rate then .strengthen
  else if restricted then .relax else .keep

theorem ueSliceDecision_relaxes (m p r : Nat) (h : 100 * r < p * m) :
    ueSliceDecision m p r true = .relax := by
  unfold ueSliceDecision
  have : ¬ p * m ≤ 100 * r := by omega
  simp [this]

/-! ## Groups (6.1.5 and 6.2.1.11.2) -/

/-- The data rate of a 5G VN group is handled like that of a slice, keyed by the DNN and
S-NSSAI of the group, and every session accessing the group counts. -/
@[req "REQ-23503-6.2.1.11.2-001" "REQ-23503-6.2.1.11.2-002" "REQ-23503-6.2.1.11.2-003"]
structure GroupKey where
  dnn : String
  snssai : Nat
  deriving DecidableEq, Repr

/-- The pool of a group. -/
abbrev Groups := List (GroupKey × Pool)

/-- A new value of the Maximum Group Data Rate in the 5G VN group data updates the policy
control information and adjusts the remaining rate by the difference. -/
@[req "REQ-23503-6.1.5-001" "REQ-23503-6.1.5-002"]
def updateMaximum (p : Pool) (maximum : Int) : Pool :=
  { p with maximum, remaining := p.remaining + (maximum - p.maximum) }

theorem updateMaximum_balanced (p : Pool) (m : Int) (h : p.Balanced) :
    (updateMaximum p m).Balanced := by
  unfold Pool.Balanced updateMaximum at *
  simp only
  omega

end FiveGLean.TS23503.DataRate
