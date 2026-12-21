/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.Tx

/-!
# TS 38.323 clause 5.15: multiple entry delay status reporting

In plain words: with single entry delay status reporting PDCP tells MAC how much delay-critical
data is waiting. With multiple entry reporting MAC is configured with an ascending list of
`DSR-ReportingThreshold` values and PDCP tells it, for each threshold, how much data is waiting
whose time budget makes it relevant to that threshold. A packet is counted only for the
smallest threshold it is associated with as delay-reporting data; the PDCP Control PDUs and the
data to be retransmitted (AM DRBs) are counted for the first threshold only, by their own
bullets.

Which SDUs are delay-reporting or non-delay-reporting and with which threshold they are
associated is decided from the remaining delay budget by lower layers and the UE
implementation: it is the parameter `DsrAssoc`.
-/

namespace FiveGLean.TS38323

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-- The association of stored SDUs with the `DSR-ReportingThreshold` values `1 .. n`
(5.15). `delay e i`: `e` is a delay-reporting PDCP SDU associated with the i:th threshold;
`nonDelay e i`: it is a non-delay-reporting PDCP SDU associated with it, counted only if
`dsr-ReportNonDelayCriticalData` is configured (`reportNonDelay`); `retx e`: `e` is to be
retransmitted (AM DRBs, 5.1.2, 5.13, 5.5). -/
structure DsrAssoc where
  delay : TxEntry → Nat → Bool := fun _ _ => false
  nonDelay : TxEntry → Nat → Bool := fun _ _ => false
  reportNonDelay : Bool := false
  retx : TxEntry → Bool := fun _ => false

/-- The first `i` in `[start, start + fuel)` satisfying `p`. -/
def firstFrom (p : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i => if p i then some i else firstFrom p fuel (i + 1)

theorem firstFrom_spec (p : Nat → Bool) (fuel i j : Nat) (h : firstFrom p fuel i = some j) :
    i ≤ j ∧ p j = true ∧ ∀ k, i ≤ k → k < j → p k = false := by
  induction fuel generalizing i with
  | zero => simp [firstFrom] at h
  | succ f ih =>
    unfold firstFrom at h
    split at h
    · rename_i hp
      cases h
      exact ⟨Nat.le_refl _, hp, fun k h1 h2 => by omega⟩
    · rename_i hp
      obtain ⟨a, b, c⟩ := ih (i + 1) h
      refine ⟨by omega, b, fun k h1 h2 => ?_⟩
      by_cases hk : k = i
      · subst hk; simpa using hp
      · exact c k (by omega) h2

namespace DsrAssoc

/-- The threshold whose delay-reporting PDCP data volume an SDU belongs to as a delay-reporting
SDU or (if configured) non-delay-reporting SDU: the smallest one it is associated with (5.15:
"and are not considered ... associated with any of the k:th ... where k < i"). Data to be
retransmitted is counted by its own bullet (`DsrAssoc.retxCounted`), independently of this
association (AMB-7332). -/
def slot (a : DsrAssoc) (n : Nat) (e : TxEntry) : Option Nat :=
  firstFrom (fun i => a.delay e i || (a.reportNonDelay && a.nonDelay e i)) n 1

/-- The data to be retransmitted counted for the first threshold: for AM DRBs only (5.15: "if
i = 1, for AM DRBs, the PDCP SDUs to be retransmitted"). -/
def retxCounted (a : DsrAssoc) (kind : RbKind) (e : TxEntry) : Bool :=
  kind == .drb true && a.retx e

/-- An SDU is counted at its smallest associated threshold only. -/
theorem slot_lowest (a : DsrAssoc) (n : Nat) (e : TxEntry) (i k : Nat) (h : a.slot n e = some i)
    (hk : 1 ≤ k) (hki : k < i) : (a.delay e k || (a.reportNonDelay && a.nonDelay e k)) = false :=
  (firstFrom_spec _ _ _ _ h).2.2 k hk hki

end DsrAssoc

/-- Octets of a stored SDU still waiting for submission: its PDU if constructed, else the SDU. -/
def entryWaiting (e : TxEntry) : Nat :=
  if e.submitted then 0 else match e.pdu with
    | some p => p.length
    | none => e.sdu.data.length

/-- Delay-reporting PDCP data volume associated with the i:th `DSR-ReportingThreshold`
(5.15): the SDUs without a PDU yet and the PDUs not submitted whose slot is `i` (delay-reporting
SDUs, and non-delay-reporting ones if `dsr-ReportNonDelayCriticalData` is configured), and for
`i = 1` also the PDCP Control PDUs and (AM DRBs) the data to be retransmitted, which is counted
once for the threshold even if it is also associated with it as delay-reporting data. -/
def dsrVolume (a : DsrAssoc) (kind : RbKind) (n : Nat) (st : TxState) (i : Nat) : Nat :=
  (st.buf.map fun e =>
    if a.slot n e == some i || (i == 1 && a.retxCounted kind e) then entryWaiting e else 0).sum +
  (if i == 1 then controlVolume st else 0)

/-- The volumes for thresholds `1 .. n`, evaluated in ascending order. -/
@[req "REQ-38323-5.15-005"]
def dsrVolumes (a : DsrAssoc) (kind : RbKind) (n : Nat) (st : TxState) : List Nat :=
  (List.range n).map fun j => dsrVolume a kind n st (j + 1)

/-- If an SDU is associated with a threshold `k < i` as delay-reporting (or non-delay-reporting
when enabled), its `slot` is never `some i`. -/
theorem dsrSlot_not_higher (a : DsrAssoc) (n : Nat) (e : TxEntry) (k i : Nat)
    (hk : 1 ≤ k) (hki : k < i)
    (ha : (a.delay e k || (a.reportNonDelay && a.nonDelay e k)) = true) :
    a.slot n e ≠ some i := by
  intro hs
  have hfalse := a.slot_lowest n e i k hs hk hki
  rw [ha] at hfalse
  cases hfalse

/-- A delay-reporting SDU without a constructed PDU is counted at its lowest associated
threshold `i` (5.15). -/
@[req "REQ-38323-5.15-006"]
theorem dsrVolume_counts_delay_sdu (a : DsrAssoc) (kind : RbKind) (n : Nat) (e : TxEntry)
    (i : Nat) (hno : e.pdu = none) (hsub : e.submitted = false)
    (hs : a.slot n e = some i) (hi : i ≠ 1) :
    dsrVolume a kind n { txNext := 0, buf := [e] } i = e.sdu.data.length := by
  simp [dsrVolume, hs, hi, entryWaiting, hsub, hno]

/-- An unsubmitted PDCP Data PDU carrying a delay-reporting SDU is counted at its lowest
associated threshold `i` (5.15). -/
@[req "REQ-38323-5.15-007"]
theorem dsrVolume_counts_delay_pdu (a : DsrAssoc) (kind : RbKind) (n : Nat) (e : TxEntry)
    (p : Bytes) (i : Nat) (hp : e.pdu = some p) (hsub : e.submitted = false)
    (hs : a.slot n e = some i) (hi : i ≠ 1) :
    dsrVolume a kind n { txNext := 0, buf := [e] } i = p.length := by
  simp [dsrVolume, hs, hi, entryWaiting, hsub, hp]

private theorem firstFrom_false (fuel s : Nat) : firstFrom (fun _ => false) fuel s = none := by
  induction fuel generalizing s with
  | zero => rfl
  | succ f ih => simp [firstFrom, ih]

private theorem firstFrom_eq_some (p : Nat → Bool) (fuel s i : Nat) (h1 : s ≤ i)
    (h2 : i < s + fuel) (hp : p i = true) (hprev : ∀ k, s ≤ k → k < i → p k = false) :
    firstFrom p fuel s = some i := by
  induction fuel generalizing s with
  | zero => omega
  | succ f ih =>
    unfold firstFrom
    by_cases hsi : s = i
    · subst hsi; simp [hp]
    · have hlt : s < i := Nat.lt_of_le_of_ne h1 hsi
      simp only [hprev s (Nat.le_refl s) hlt, Bool.false_eq_true, ↓reduceIte]
      exact ih (s + 1) (by omega) (by omega) (fun k hk1 hk2 => hprev k (by omega) hk2)

/-- A non-delay-reporting SDU without a constructed PDU is excluded from `slot` when
`dsr-ReportNonDelayCriticalData` is disabled and included when it is enabled (5.15). -/
@[req "REQ-38323-5.15-008"]
theorem dsrVolume_nonDelay_sdu_gate (nd : TxEntry → Nat → Bool) (kind : RbKind) (n : Nat)
    (e : TxEntry) (i : Nat) (hno : e.pdu = none) (hsub : e.submitted = false) (hi : 1 ≤ i)
    (hin : i ≤ n) (hi1 : i ≠ 1) (hnd : nd e i = true)
    (hprev : ∀ k, 1 ≤ k → k < i → nd e k = false) :
    dsrVolume { nonDelay := nd, reportNonDelay := false } kind n { txNext := 0, buf := [e] } i = 0 ∧
    dsrVolume { nonDelay := nd, reportNonDelay := true } kind n { txNext := 0, buf := [e] } i =
      e.sdu.data.length := by
  have hslot_false : (DsrAssoc.mk (fun _ _ => false) nd false (fun _ => false)).slot n e = none := by
    simp [DsrAssoc.slot, firstFrom_false]
  have hslot_true : (DsrAssoc.mk (fun _ _ => false) nd true (fun _ => false)).slot n e = some i := by
    simp only [DsrAssoc.slot, Bool.false_or, Bool.true_and]
    exact firstFrom_eq_some (fun j => nd e j) n 1 i hi (by omega) hnd hprev
  constructor
  · simp [dsrVolume, hslot_false, hi1]
  · simp [dsrVolume, hslot_true, hi1, entryWaiting, hsub, hno]

/-- An unsubmitted PDCP Data PDU carrying a non-delay-reporting SDU is counted at its lowest
associated threshold only when `dsr-ReportNonDelayCriticalData` is enabled (5.15). -/
@[req "REQ-38323-5.15-009"]
theorem dsrVolume_nonDelay_pdu_gate (nd : TxEntry → Nat → Bool) (kind : RbKind) (n : Nat)
    (e : TxEntry) (p : Bytes) (i : Nat) (hp : e.pdu = some p) (hsub : e.submitted = false)
    (hi : 1 ≤ i) (hin : i ≤ n) (hi1 : i ≠ 1) (hnd : nd e i = true)
    (hprev : ∀ k, 1 ≤ k → k < i → nd e k = false) :
    dsrVolume { nonDelay := nd, reportNonDelay := false } kind n { txNext := 0, buf := [e] } i = 0 ∧
    dsrVolume { nonDelay := nd, reportNonDelay := true } kind n { txNext := 0, buf := [e] } i =
      p.length := by
  have hslot_false : (DsrAssoc.mk (fun _ _ => false) nd false (fun _ => false)).slot n e = none := by
    simp [DsrAssoc.slot, firstFrom_false]
  have hslot_true : (DsrAssoc.mk (fun _ _ => false) nd true (fun _ => false)).slot n e = some i := by
    simp only [DsrAssoc.slot, Bool.false_or, Bool.true_and]
    exact firstFrom_eq_some (fun j => nd e j) n 1 i hi (by omega) hnd hprev
  constructor
  · simp [dsrVolume, hslot_false, hi1]
  · simp [dsrVolume, hslot_true, hi1, entryWaiting, hsub, hp]

/-- What is indicated to the MAC entities for each threshold, with the routing rule of 5.15
(same as for single entry reporting). -/
def dsrIndications (rc : RoutingConfig) (ps : PathState) (a : DsrAssoc) (kind : RbKind) (n : Nat) (st : TxState)
    (rohcSrc totalSplit totalMp : Nat) : List (Nat × List (LowerPath × Nat)) :=
  (List.range n).map fun j =>
    (j + 1, volumeIndication rc ps (dsrVolume a kind n st (j + 1))
      (if j == 0 then controlVolume st else 0) rohcSrc totalSplit totalMp)

private theorem sum_map_le {α : Type} (l : List α) (f g : α → Nat) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons]; have := h a; omega

/-- The data volume of a threshold never exceeds what is waiting: an octet is counted at most
once for a threshold. -/
theorem dsrVolume_le (a : DsrAssoc) (kind : RbKind) (n : Nat) (st : TxState) (i : Nat) :
    dsrVolume a kind n st i ≤ dataVolume st := by
  unfold dsrVolume
  show _ + _ ≤ (st.buf.map entryWaiting).sum + controlVolume st
  have h1 := sum_map_le st.buf
    (fun e => if a.slot n e == some i || (i == 1 && a.retxCounted kind e) then entryWaiting e else 0)
    entryWaiting (fun e => by split <;> omega)
  have h2 : (if i == 1 then controlVolume st else 0) ≤ controlVolume st := by split <;> omega
  omega

end FiveGLean.TS38323
