/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Pdn

/-!
# TS 23.402 clauses 8 and 16.10.2: handover between accesses for several PDN connections

Each handover figure has a preparation part (attach and authentication in the
target access) that is skipped when the UE is already connected to it, and a
part that is run once per transferred PDN connection.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-- One executed step: a preparation step, or a step for the `pdn`-th connection. -/
structure HoStep where
  step : Nat
  pdn : Option Nat
  deriving DecidableEq, Repr

/-- The shape of a handover figure: the preparation steps `first`..`last` and the steps
repeated for each PDN connection. -/
structure Figure where
  first : Nat
  last : Nat
  repeated : List Nat
  deriving Repr

/-- The preparation steps of a figure. -/
def Figure.prep (f : Figure) : List HoStep :=
  (List.range' f.first (f.last + 1 - f.first)).map fun s => ⟨s, none⟩

/-- The per-connection steps for `n` connections. -/
def Figure.loop (f : Figure) (n : Nat) : List HoStep :=
  (List.range n).flatMap fun p => f.repeated.map fun s => ⟨s, some p⟩

/-- The steps executed to transfer `n` connections, given whether the UE is already
connected to the target access. -/
def Figure.plan (f : Figure) (attachedTarget : Bool) (n : Nat) : List HoStep :=
  (if attachedTarget then [] else f.prep) ++ f.loop n

theorem Figure.mem_loop (f : Figure) (n : Nat) (x : HoStep) :
    x ∈ f.loop n ↔ x.step ∈ f.repeated ∧ ∃ p, p < n ∧ x.pdn = some p := by
  simp only [Figure.loop, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨p, hp, s, hs, rfl⟩
    exact ⟨hs, p, hp, rfl⟩
  · rintro ⟨hs, p, hp, hx⟩
    exact ⟨p, hp, x.step, hs, by cases x; simp_all⟩

theorem Figure.mem_prep (f : Figure) (x : HoStep) (hf : f.first ≤ f.last) :
    x ∈ f.prep ↔ x.pdn = none ∧ f.first ≤ x.step ∧ x.step ≤ f.last := by
  simp only [Figure.prep, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨rfl, hs.1, by simp only; omega⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨x.step, ⟨h2, by omega⟩, by cases x; simp_all⟩

/-- A UE connected to both accesses runs no preparation step. -/
theorem Figure.skips_prep (f : Figure) (n : Nat) : ∀ x ∈ f.plan true n, x.pdn ≠ none := by
  intro x hx
  obtain ⟨_, p, _, hp⟩ := (f.mem_loop n x).1 (by simpa [Figure.plan] using hx)
  simp [hp]

/-- A UE connected only to the source access runs every preparation step. -/
theorem Figure.performs_prep (f : Figure) (n s : Nat) (h1 : f.first ≤ s) (h2 : s ≤ f.last) :
    (⟨s, none⟩ : HoStep) ∈ f.plan false n :=
  List.mem_append_left _ <|
    (f.mem_prep ⟨s, none⟩ (Nat.le_trans h1 h2)).2 ⟨rfl, h1, h2⟩

/-- Every repeated step runs once for each transferred connection, in both cases. -/
theorem Figure.repeats (f : Figure) (b : Bool) (n s p : Nat) (hs : s ∈ f.repeated)
    (hp : p < n) : (⟨s, some p⟩ : HoStep) ∈ f.plan b n :=
  List.mem_append_right _ <| (f.mem_loop n _).2 ⟨hs, p, hp, rfl⟩

/-- The number of repeated step executions is linear in the number of connections. -/
theorem Figure.loop_length (f : Figure) (n : Nat) : (f.loop n).length = n * f.repeated.length := by
  induction n with
  | zero => simp [Figure.loop]
  | succ k ih =>
    have : (f.loop (k + 1)).length = (f.loop k).length + f.repeated.length := by
      simp [Figure.loop, List.range_succ, List.flatMap_append]
    rw [this, ih, Nat.succ_mul]

/-! ## Non-3GPP to 3GPP (clause 8.2.1) -/

/-- E-UTRAN with GTP or PMIP on S5/S8 (figure 8.2.1.1-1): steps 2 to 16 prepare, steps 17
and 18 are per connection. -/
def fig8211 : Figure := ⟨2, 16, [17, 18]⟩

@[req "REQ-23402-8.2.1.1-001" "REQ-23402-8.2.1.1-002"]
theorem ho8211_prep (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 16) :
    (⟨s, none⟩ : HoStep) ∈ fig8211.plan false n ∧ ∀ x ∈ fig8211.plan true n, x.pdn ≠ none :=
  ⟨fig8211.performs_prep n s h1 h2, fig8211.skips_prep n⟩

@[req "REQ-23402-8.2.1.1-005" "REQ-23402-8.2.1.1-006"]
theorem ho8211_repeat (b : Bool) (n p : Nat) (h : p < n) :
    (⟨17, some p⟩ : HoStep) ∈ fig8211.plan b n ∧ (⟨18, some p⟩ : HoStep) ∈ fig8211.plan b n :=
  ⟨fig8211.repeats b n 17 p (by decide) h, fig8211.repeats b n 18 p (by decide) h⟩

/-- E-UTRAN with PMIP S5/S8 (figure 8.2.1.2-1): the preparation is steps 2 to 16 of figure
8.2.1.1-1, steps 18 and 19 are per connection. -/
def fig8212 : Figure := ⟨2, 16, [18, 19]⟩

@[req "REQ-23402-8.2.1.2-001" "REQ-23402-8.2.1.2-002"]
theorem ho8212_prep (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 16) :
    (⟨s, none⟩ : HoStep) ∈ fig8212.plan false n ∧ ∀ x ∈ fig8212.plan true n, x.pdn ≠ none :=
  ⟨fig8212.performs_prep n s h1 h2, fig8212.skips_prep n⟩

@[req "REQ-23402-8.2.1.2-004" "REQ-23402-8.2.1.2-005"]
theorem ho8212_repeat (b : Bool) (n p : Nat) (h : p < n) :
    (⟨18, some p⟩ : HoStep) ∈ fig8212.plan b n ∧ (⟨19, some p⟩ : HoStep) ∈ fig8212.plan b n :=
  ⟨fig8212.repeats b n 18 p (by decide) h, fig8212.repeats b n 19 p (by decide) h⟩

/-- UTRAN or GERAN with GTP on S5/S8 (figure 8.2.1.3-1): steps 2 to 6 prepare, the steps of
block (C) are per connection (written here as step 7). -/
def fig8213 : Figure := ⟨2, 6, [7]⟩

@[req "REQ-23402-8.2.1.3-001" "REQ-23402-8.2.1.3-002"]
theorem ho8213_prep (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 6) :
    (⟨s, none⟩ : HoStep) ∈ fig8213.plan false n ∧ ∀ x ∈ fig8213.plan true n, x.pdn ≠ none :=
  ⟨fig8213.performs_prep n s h1 h2, fig8213.skips_prep n⟩

@[req "REQ-23402-8.2.1.3-003" "REQ-23402-8.2.1.4-003"]
theorem ho8213_repeat (b : Bool) (n p : Nat) (h : p < n) :
    (⟨7, some p⟩ : HoStep) ∈ fig8213.plan b n := fig8213.repeats b n 7 p (by decide) h

/-- UTRAN or GERAN with PMIP on S5/S8 (figure 8.2.1.4-1): everything before step 7 of figure
8.2.1.3-1 prepares. -/
def fig8214 : Figure := ⟨1, 6, [7]⟩

@[req "REQ-23402-8.2.1.4-001" "REQ-23402-8.2.1.4-002"]
theorem ho8214_prep (n s : Nat) (h1 : 1 ≤ s) (h2 : s ≤ 6) :
    (⟨s, none⟩ : HoStep) ∈ fig8214.plan false n ∧ ∀ x ∈ fig8214.plan true n, x.pdn ≠ none :=
  ⟨fig8214.performs_prep n s h1 h2, fig8214.skips_prep n⟩

/-- Handover to 3GPP with GTP-based S2b (figure 8.2.6-1): what precedes step 18 of figure
8.2.1.2-1 prepares. -/
def fig826 : Figure := ⟨1, 17, [18]⟩

@[req "REQ-23402-8.2.6-001" "REQ-23402-8.2.6-002"]
theorem ho826_prep (n s : Nat) (h1 : 1 ≤ s) (h2 : s ≤ 17) :
    (⟨s, none⟩ : HoStep) ∈ fig826.plan false n ∧ ∀ x ∈ fig826.plan true n, x.pdn ≠ none :=
  ⟨fig826.performs_prep n s h1 h2, fig826.skips_prep n⟩

@[req "REQ-23402-8.2.6-004"]
theorem ho826_repeat (b : Bool) (n p : Nat) (h : p < n) :
    (⟨18, some p⟩ : HoStep) ∈ fig826.plan b n := fig826.repeats b n 18 p (by decide) h

/-- The 3GPP side of the same handover with GTP on S5/S8 (figure 8.2.1.4-1): steps 2 to 6
prepare and steps 7 to 16 are per connection. -/
def fig826b : Figure := ⟨2, 6, List.range' 7 10⟩

@[req "REQ-23402-8.2.6-005" "REQ-23402-8.2.6-006"]
theorem ho826b_prep (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 6) :
    (⟨s, none⟩ : HoStep) ∈ fig826b.plan false n ∧ ∀ x ∈ fig826b.plan true n, x.pdn ≠ none :=
  ⟨fig826b.performs_prep n s h1 h2, fig826b.skips_prep n⟩

@[req "REQ-23402-8.2.6-007"]
theorem ho826b_repeat (b : Bool) (n p s : Nat) (h : p < n) (h1 : 7 ≤ s) (h2 : s ≤ 16) :
    (⟨s, some p⟩ : HoStep) ∈ fig826b.plan b n :=
  fig826b.repeats b n s p (List.mem_range'_1.2 ⟨h1, by omega⟩) h

/-! ## 3GPP to non-3GPP (clauses 8.2.2, 8.2.3 and 8.2.7) -/

/-- To trusted non-3GPP access with PMIPv6 on S2a (figure 8.2.2-1): steps 2 to 10 prepare,
steps 11 and 12 are per connection. -/
def fig822 : Figure := ⟨2, 10, [11, 12]⟩

@[req "REQ-23402-8.2.2-002" "REQ-23402-8.2.2-003"]
theorem ho822_prep (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 10) :
    (⟨s, none⟩ : HoStep) ∈ fig822.plan false n ∧ ∀ x ∈ fig822.plan true n, x.pdn ≠ none :=
  ⟨fig822.performs_prep n s h1 h2, fig822.skips_prep n⟩

@[req "REQ-23402-8.2.2-005" "REQ-23402-8.2.2-006"]
theorem ho822_repeat (b : Bool) (n p : Nat) (h : p < n) :
    (⟨11, some p⟩ : HoStep) ∈ fig822.plan b n ∧ (⟨12, some p⟩ : HoStep) ∈ fig822.plan b n :=
  ⟨fig822.repeats b n 11 p (by decide) h, fig822.repeats b n 12 p (by decide) h⟩

/-- To untrusted non-3GPP access with PMIPv6 on S2b (figure 8.2.3-1): steps 2 to 9
prepare, steps 10 and 11 are per connection. -/
def fig823 : Figure := ⟨2, 9, [10, 11]⟩

@[req "REQ-23402-8.2.3-001" "REQ-23402-8.2.3-002"]
theorem ho823_prep (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 9) :
    (⟨s, none⟩ : HoStep) ∈ fig823.plan false n ∧ ∀ x ∈ fig823.plan true n, x.pdn ≠ none :=
  ⟨fig823.performs_prep n s h1 h2, fig823.skips_prep n⟩

@[req "REQ-23402-8.2.3-004" "REQ-23402-8.2.3-005"]
theorem ho823_repeat (b : Bool) (n p : Nat) (h : p < n) :
    (⟨10, some p⟩ : HoStep) ∈ fig823.plan b n ∧ (⟨11, some p⟩ : HoStep) ∈ fig823.plan b n :=
  ⟨fig823.repeats b n 10 p (by decide) h, fig823.repeats b n 11 p (by decide) h⟩

/-- To non-3GPP access with GTP on S2b (figure 8.2.7-1): steps 2 to 11 prepare, steps 12
and 13 are per connection. -/
def fig827 : Figure := ⟨2, 11, [12, 13]⟩

@[req "REQ-23402-8.2.7-001" "REQ-23402-8.2.7-002"]
theorem ho827_prep (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 11) :
    (⟨s, none⟩ : HoStep) ∈ fig827.plan false n ∧ ∀ x ∈ fig827.plan true n, x.pdn ≠ none :=
  ⟨fig827.performs_prep n s h1 h2, fig827.skips_prep n⟩

@[req "REQ-23402-8.2.7-004" "REQ-23402-8.2.7-005"]
theorem ho827_repeat (b : Bool) (n p : Nat) (h : p < n) :
    (⟨12, some p⟩ : HoStep) ∈ fig827.plan b n ∧ (⟨13, some p⟩ : HoStep) ∈ fig827.plan b n :=
  ⟨fig827.repeats b n 12 p (by decide) h, fig827.repeats b n 13 p (by decide) h⟩

/-! ## Trusted access with MIPv4 (clause 8.3) -/

/-- To trusted non-3GPP access with MIPv4 (figure 8.3-1): steps 2 to 5 prepare, steps 6 to
14 are per connection. -/
def fig831 : Figure := ⟨2, 5, List.range' 6 9⟩

@[req "REQ-23402-8.3-001" "REQ-23402-8.3-002"]
theorem ho831_prep (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 5) :
    (⟨s, none⟩ : HoStep) ∈ fig831.plan false n ∧ ∀ x ∈ fig831.plan true n, x.pdn ≠ none :=
  ⟨fig831.performs_prep n s h1 h2, fig831.skips_prep n⟩

@[req "REQ-23402-8.3-003"]
theorem ho831_repeat (b : Bool) (n p s : Nat) (h : p < n) (h1 : 6 ≤ s) (h2 : s ≤ 14) :
    (⟨s, some p⟩ : HoStep) ∈ fig831.plan b n :=
  fig831.repeats b n s p (List.mem_range'_1.2 ⟨h1, by omega⟩) h

/-- From MIPv4 trusted access back to 3GPP (figure 8.3b-1): the E-UTRAN part is steps 2 to
16 and step 17 of figure 8.2.1.1-1. -/
def fig83b : Figure := ⟨2, 16, [17]⟩

@[req "REQ-23402-8.3-012" "REQ-23402-8.3-013"]
theorem ho83b_prep (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 16) :
    (⟨s, none⟩ : HoStep) ∈ fig83b.plan false n ∧ ∀ x ∈ fig83b.plan true n, x.pdn ≠ none :=
  ⟨fig83b.performs_prep n s h1 h2, fig83b.skips_prep n⟩

@[req "REQ-23402-8.3-015" "REQ-23402-8.4.1-004"]
theorem ho83b_repeat (b : Bool) (n p : Nat) (h : p < n) :
    (⟨17, some p⟩ : HoStep) ∈ fig83b.plan b n := fig83b.repeats b n 17 p (by decide) h

/-- Steps 4 and 5 of figure 8.3b-1 are per connection. -/
@[req "REQ-23402-8.3-016"]
theorem ho83b_deregistration (b : Bool) (n p : Nat) (h : p < n) :
    let f : Figure := ⟨2, 3, [4, 5]⟩
    (⟨4, some p⟩ : HoStep) ∈ f.plan b n ∧ (⟨5, some p⟩ : HoStep) ∈ f.plan b n :=
  ⟨Figure.repeats _ b n 4 p (by decide) h, Figure.repeats _ b n 5 p (by decide) h⟩

/-! ## DSMIPv6 over S2c (clause 8.4) -/

/-- From DSMIPv6 non-3GPP access back to 3GPP (figure 8.4.1-1): the same preparation and
per-connection steps as figure 8.3b-1, with step 3 repeated per connection. -/
def fig841 : Figure := ⟨2, 16, [17]⟩

@[req "REQ-23402-8.4.1-001" "REQ-23402-8.4.1-002"]
theorem ho841_prep (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 16) :
    (⟨s, none⟩ : HoStep) ∈ fig841.plan false n ∧ ∀ x ∈ fig841.plan true n, x.pdn ≠ none :=
  ⟨fig841.performs_prep n s h1 h2, fig841.skips_prep n⟩

@[req "REQ-23402-8.4.1-005"]
theorem ho841_step3 (b : Bool) (n p : Nat) (h : p < n) :
    let f : Figure := ⟨2, 2, [3]⟩
    (⟨3, some p⟩ : HoStep) ∈ f.plan b n := Figure.repeats _ b n 3 p (by decide) h

/-- To trusted access with DSMIPv6 (figure 8.4.2-1): steps 2 to 5 prepare, steps 7 to 12
are per connection, and step 6 too when not done before the handover. -/
def fig842 (bootstrappedBefore : Bool) : Figure :=
  ⟨2, 5, (if bootstrappedBefore then [] else [6]) ++ List.range' 7 6⟩

@[req "REQ-23402-8.4.2-002" "REQ-23402-8.4.2-003"]
theorem ho842_prep (bb : Bool) (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 5) :
    (⟨s, none⟩ : HoStep) ∈ (fig842 bb).plan false n ∧
      ∀ x ∈ (fig842 bb).plan true n, x.pdn ≠ none :=
  ⟨(fig842 bb).performs_prep n s h1 h2, (fig842 bb).skips_prep n⟩

@[req "REQ-23402-8.4.2-004"]
theorem ho842_repeat (bb b : Bool) (n p s : Nat) (h : p < n) (h1 : 7 ≤ s) (h2 : s ≤ 12) :
    (⟨s, some p⟩ : HoStep) ∈ (fig842 bb).plan b n :=
  (fig842 bb).repeats b n s p (List.mem_append_right _ (List.mem_range'_1.2 ⟨h1, by omega⟩)) h

@[req "REQ-23402-8.4.2-005"]
theorem ho842_step6 (b : Bool) (n p : Nat) (h : p < n) :
    (⟨6, some p⟩ : HoStep) ∈ (fig842 false).plan b n :=
  (fig842 false).repeats b n 6 p (by decide) h

/-- To untrusted access with DSMIPv6 (figure 8.4.3-1): steps 2 to 4 prepare, steps 6 to 10
are per connection, and step 5 too when not done before the handover. -/
def fig843 (bootstrappedBefore : Bool) : Figure :=
  ⟨2, 4, (if bootstrappedBefore then [] else [5]) ++ List.range' 6 5⟩

@[req "REQ-23402-8.4.3-002" "REQ-23402-8.4.3-003"]
theorem ho843_prep (bb : Bool) (n s : Nat) (h1 : 2 ≤ s) (h2 : s ≤ 4) :
    (⟨s, none⟩ : HoStep) ∈ (fig843 bb).plan false n ∧
      ∀ x ∈ (fig843 bb).plan true n, x.pdn ≠ none :=
  ⟨(fig843 bb).performs_prep n s h1 h2, (fig843 bb).skips_prep n⟩

@[req "REQ-23402-8.4.3-004"]
theorem ho843_repeat (bb b : Bool) (n p s : Nat) (h : p < n) (h1 : 6 ≤ s) (h2 : s ≤ 10) :
    (⟨s, some p⟩ : HoStep) ∈ (fig843 bb).plan b n :=
  (fig843 bb).repeats b n s p (List.mem_append_right _ (List.mem_range'_1.2 ⟨h1, by omega⟩)) h

@[req "REQ-23402-8.4.3-005"]
theorem ho843_step5 (b : Bool) (n p : Nat) (h : p < n) :
    (⟨5, some p⟩ : HoStep) ∈ (fig843 false).plan b n :=
  (fig843 false).repeats b n 5 p (by decide) h

/-! ## Trusted WLAN (clause 16.10.2.1) -/

/-- Handover to trusted WLAN: steps 1 to 4 prepare, steps 5 and 6 are per connection. -/
def fig16102 : Figure := ⟨1, 4, [5, 6]⟩

@[req "REQ-23402-16.10.2.1-001" "REQ-23402-16.10.2.1-002"]
theorem ho16102_prep (n s : Nat) (h1 : 1 ≤ s) (h2 : s ≤ 4) :
    (⟨s, none⟩ : HoStep) ∈ fig16102.plan false n ∧ ∀ x ∈ fig16102.plan true n, x.pdn ≠ none :=
  ⟨fig16102.performs_prep n s h1 h2, fig16102.skips_prep n⟩

@[req "REQ-23402-16.10.2.1-003" "REQ-23402-16.10.2.1-004"]
theorem ho16102_repeat (b : Bool) (n p : Nat) (h : p < n) :
    (⟨5, some p⟩ : HoStep) ∈ fig16102.plan b n ∧ (⟨6, some p⟩ : HoStep) ∈ fig16102.plan b n :=
  ⟨fig16102.repeats b n 5 p (by decide) h, fig16102.repeats b n 6 p (by decide) h⟩

end FiveGLean.TS23402
