/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38213.PowerControl

/-!
# TS 38.213 clause 7: closed loop power control adjustment states

The states `f` (PUSCH, clause 7.1.1), `g` (PUCCH, clause 7.2.1) and `h` (SRS,
clause 7.3.1):

* the accumulation window `D_i` of TPC commands and the previous occasion
  `i − i₀` (theorem: with non-decreasing window ends every TPC command is
  counted exactly once);
* the lengths `K(i)` of the windows and the postponement of a late command;
* the loop index `l`, two TPC values in one DCI format, the reset of a state on
  reconfiguration and the initial value after a random access.

Times are symbol indices, powers milli-dB.
-/

namespace FiveGLean.TS38213.Loop

/-! ### The accumulation window -/

/-- A TPC command: the symbol of the last symbol of the PDCCH that carried it and its value
in milli-dB. -/
structure Tpc where
  time : Nat
  delta : Int
  deriving Repr, DecidableEq

/-- The end of the window of an occasion: `K(i)` symbols before its first symbol. -/
def cutoff (start k : Nat) : Nat := start - k

/-- Membership in `D_i`: after the cut-off of occasion `i − i₀` and not after the cut-off of
occasion `i`. -/
def inWindow (lo hi t : Nat) : Bool := decide (lo < t) && decide (t ≤ hi)

/-- `Σ_{m < C(D_i)} δ(m, l)`: the sum of the commands of the window. -/
@[req "REQ-38213-7.1.1-189"]
def windowSum (cmds : List Tpc) (lo hi : Nat) : Int :=
  ((cmds.filter fun c => inWindow lo hi c.time).map (·.delta)).sum

/-- The same sum for the PUCCH set `C_i`. -/
@[req "REQ-38213-7.2.1-085"]
def pucchWindowSum (cmds : List Tpc) (lo hi : Nat) : Int := windowSum cmds lo hi

/-- The same sum for the SRS set `S_i`. -/
@[req "REQ-38213-7.3.1-031"]
def srsWindowSum (cmds : List Tpc) (lo hi : Nat) : Int := windowSum cmds lo hi

/-- `i₀`: the smallest positive offset for which the window of occasion `i − i₀` ends
earlier than that of occasion `i`. -/
def prevOffset (cut : Nat → Nat) (i : Nat) : Option Nat :=
  ((List.range i).find? fun k => decide (cut (i - (k + 1)) < cut i)).map (· + 1)

/-- `i₀` is positive, not larger than `i`, and its window ends strictly earlier. -/
theorem prevOffset_spec (cut : Nat → Nat) (i i0 : Nat) (h : prevOffset cut i = some i0) :
    0 < i0 ∧ i0 ≤ i ∧ cut (i - i0) < cut i := by
  unfold prevOffset at h
  cases hf : (List.range i).find? (fun k => decide (cut (i - (k + 1)) < cut i)) with
  | none => simp [hf] at h
  | some k =>
    have hk := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp [hf] at h
    subst h
    simp only [List.mem_range] at hk
    simp only [decide_eq_true_eq] at hp
    exact ⟨by omega, by omega, hp⟩

/-- Two consecutive windows add up to the window that spans both. -/
theorem windowSum_split (cmds : List Tpc) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    windowSum cmds a b + windowSum cmds b c = windowSum cmds a c := by
  induction cmds with
  | nil => simp [windowSum]
  | cons x xs ih =>
    have split : inWindow a c x.time = (inWindow a b x.time || inWindow b c x.time) := by
      unfold inWindow
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      omega
    have excl : ¬ (inWindow a b x.time = true ∧ inWindow b c x.time = true) := by
      unfold inWindow
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have step : ∀ lo hi, windowSum (x :: xs) lo hi =
        (if inWindow lo hi x.time then x.delta else 0) + windowSum xs lo hi := by
      intro lo hi
      unfold windowSum
      cases h : inWindow lo hi x.time <;> simp [h]
    rw [step a b, step b c, step a c, split]
    cases h1 : inWindow a b x.time <;> cases h2 : inWindow b c x.time <;> simp_all <;> omega

/-- Accumulation over the successive occasions whose windows end at `cuts`, starting after
the window that ended at `prev`. -/
@[req "REQ-38213-7.1.1-187"]
def accumulate (cmds : List Tpc) (f : Int) (prev : Nat) : List Nat → Int
  | [] => f
  | c :: cs => accumulate cmds (f + windowSum cmds prev c) c cs

/-- Window ends never go back. -/
def Ascending : Nat → List Nat → Prop
  | _, [] => True
  | prev, c :: cs => prev ≤ c ∧ Ascending c cs

/-- The end of the last window. -/
def lastEnd : Nat → List Nat → Nat
  | prev, [] => prev
  | _, c :: cs => lastEnd c cs

theorem le_lastEnd (cuts : List Nat) : ∀ prev, Ascending prev cuts → prev ≤ lastEnd prev cuts := by
  induction cuts with
  | nil => intro p _; exact Nat.le_refl p
  | cons c cs ih => intro p h; exact Nat.le_trans h.1 (ih c h.2)

/-- No command is lost or counted twice: accumulating window after window equals adding the
commands of one window spanning all of them. -/
theorem accumulate_eq (cmds : List Tpc) (cuts : List Nat) :
    ∀ (f : Int) (prev : Nat), Ascending prev cuts →
      accumulate cmds f prev cuts = f + windowSum cmds prev (lastEnd prev cuts) := by
  induction cuts with
  | nil =>
    intro f prev _
    have : windowSum cmds prev prev = 0 := by
      have h : ∀ c : Tpc, inWindow prev prev c.time = false := by
        intro c; unfold inWindow; simp
      have hnil : (cmds.filter fun c => inWindow prev prev c.time) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c _; simp [h]
      simp [windowSum, hnil]
    simp [accumulate, lastEnd, this]
  | cons c cs ih =>
    intro f prev h
    have h2 := le_lastEnd cs c h.2
    have h3 := windowSum_split cmds prev c (lastEnd c cs) h.1 h2
    simp only [accumulate, lastEnd]
    rw [ih _ c h.2]
    omega

/-! ### PUCCH and SRS states -/

/-- `g(i, l) = g(i − i₀, l) + Σ δ_PUCCH`, held when the UE is at maximum power and the sum is
not negative, or at minimum power and the sum is not positive. -/
@[req "REQ-38213-7.2.1-083" "REQ-38213-7.2.1-089" "REQ-38213-7.2.1-090"]
def pucchState (g : Int) (cmds : List Tpc) (lo hi : Nat) (atMax atMin : Bool) : Int :=
  adjState true g (pucchWindowSum cmds lo hi) atMax atMin

/-- `h(i, l)` in accumulation mode with a state separate from PUSCH. -/
@[req "REQ-38213-7.3.1-027" "REQ-38213-7.3.1-035" "REQ-38213-7.3.1-036"]
def srsAccumulated (h : Int) (cmds : List Tpc) (lo hi : Nat) (atMax atMin : Bool) : Int :=
  adjState true h (srsWindowSum cmds lo hi) atMax atMin

/-- Which state the SRS power uses: the PUSCH state `f` when
`srs-PowerControlAdjustmentStates` shares it, otherwise the SRS state `h`. -/
@[req "REQ-38213-7.3.1-026"]
def srsState (sameAsPusch : Bool) (f h : Int) : Int := if sameAsPusch then f else h

/-- With `tpc-Accumulation` (absolute mode) a separate SRS state is the indicated value. -/
@[req "REQ-38213-7.3.1-048"]
def srsAbsolute (puschConfigured sameAsPusch : Bool) (f delta : Int) : Int :=
  if !puschConfigured || !sameAsPusch then delta else f

/-- When the SRS state is updated within a resource set: at every SRS resource when shared
with PUSCH, otherwise only at the first transmitted resource. -/
@[req "REQ-38213-7.3.1-050"]
def srsUpdatesAt (sameAsPusch : Bool) (resourceIdx : Nat) : Bool :=
  sameAsPusch || resourceIdx == 0

/-! ### The window lengths `K(i)` -/

/-- `K(i)` of a transmission triggered by a DCI format: the symbols after the last PDCCH
symbol and before the first symbol of the transmission. -/
@[req "REQ-38213-7.1.1-190"]
def kDynamic (pdcchLast txFirst : Nat) : Nat := txFirst - pdcchLast - 1

/-- `K_min`: `N_symb^slot` times the smallest `k2` of `PUSCH-ConfigCommon`. -/
@[req "REQ-38213-7.1.1-191"]
def kConfigured (nSymbSlot : Nat) (k2 : List Nat) : Nat := nSymbSlot * k2.min?.getD 0

/-- PUCCH: dynamic `K` when the PUCCH answers a DCI format, `K_PUCCH,min` otherwise. -/
@[req "REQ-38213-7.2.1-086" "REQ-38213-7.2.1-087"]
def kPucch (dciPdcchLast : Option Nat) (txFirst nSymbSlot : Nat) (k2 : List Nat) : Nat :=
  match dciPdcchLast with
  | some l => kDynamic l txFirst
  | none => kConfigured nSymbSlot k2

/-- SRS: dynamic `K` for aperiodic SRS, `K_SRS,min` for semi-persistent or periodic. -/
@[req "REQ-38213-7.3.1-032" "REQ-38213-7.3.1-033"]
def kSrs (triggerLast : Option Nat) (txFirst nSymbSlot : Nat) (k2 : List Nat) : Nat :=
  kPucch triggerLast txFirst nSymbSlot k2

/-- The UE may postpone a TPC command when the occasion starts within `T_proc,2` after the
last PDCCH symbol. -/
@[req "REQ-38213-7.1.1-192" "REQ-38213-7.2.1-088" "REQ-38213-7.3.1-034"]
def mayPostpone (pdcchLast txFirst tProc2 : Nat) : Bool := decide (txFirst < pdcchLast + tProc2)

/-! ### The loop index `l` -/

/-- PUSCH: `l = 1` needs `twoPUSCH-PC-AdjustmentStates`; a RAR UL grant PUSCH uses `l = 0`. -/
@[req "REQ-38213-7.1.1-159"]
def puschLoopAllowed (twoStates rarGrant : Bool) (l : Nat) : Bool :=
  l == 0 || (l == 1 && twoStates && !rarGrant)

/-- PUCCH: `l = 1` needs two adjustment states and a spatial relation, or several sets of
power control parameters, and is never used for multicast HARQ-ACK only. -/
@[req "REQ-38213-7.2.1-073"]
def pucchLoopAllowed (twoStates spatialRelation multiSets multicastOnly : Bool) (l : Nat) : Bool :=
  l == 0 || (l == 1 && ((twoStates && spatialRelation) || multiSets) && !multicastOnly)

/-- SRS: `l = 0` without `enableTwoSeparatePowerControlAdjustmentStatesForSRS`, otherwise the
`closedLoopIndex` of the TCI state's `p0AlphaSetforSRS`. -/
@[req "REQ-38213-7.3.1-029" "REQ-38213-7.3.1-049"]
def srsLoop (twoSeparate : Bool) (closedLoopIndex : Nat) : Nat :=
  if twoSeparate then closedLoopIndex else 0

/-- PUSCH with `SRI-PUSCH-PowerControl`: the `sri-PUSCH-ClosedLoopIndex` mapped to the SRI
field value; 0 without an SRI field or without the configuration. -/
@[req "REQ-38213-7.1.1-184" "REQ-38213-7.1.1-185"]
def puschLoopFromSri (sri : Option Nat) (mapping : Option (Nat → Nat)) : Nat :=
  match sri, mapping with
  | some s, some m => m s
  | _, _ => 0

/-- A command of DCI format 2_2 takes `l` from its closed loop indicator field. -/
@[req "REQ-38213-7.1.1-186" "REQ-38213-7.2.1-077"]
def dci22Loop (closedLoopIndicator : Option Nat) : Nat := closedLoopIndicator.getD 0

/-- Two SRS resource sets and a DCI format without SRI field: with two adjustment states the
transmission of the first set uses `l = 0` and that of the second `l = 1`, otherwise 0. -/
@[req "REQ-38213-7.1.1-175" "REQ-38213-7.1.1-176" "REQ-38213-7.1.1-178"]
def loopBySrsSet (twoStates : Bool) (secondSet : Bool) : Nat :=
  if twoStates && secondSet then 1 else 0

/-! ### Two TPC command values -/

/-- The TPC command value applied for loop `l`: with two values, the first for `l = 0` and
the second for `l = 1`; a single value applies to every loop. -/
@[req "REQ-38213-7.1.1-180" "REQ-38213-7.1.1-181" "REQ-38213-7.1.1-182"
  "REQ-38213-7.1.1-183"]
def tpcForLoop (first : Int) (second : Option Int) (l : Nat) : Int :=
  match second with
  | some s => if l = 0 then first else s
  | none => first

/-- The same rule for a PUCCH resource. -/
@[req "REQ-38213-7.2.1-079" "REQ-38213-7.2.1-080" "REQ-38213-7.2.1-081"
  "REQ-38213-7.2.1-082"]
def pucchTpcForLoop (first : Int) (second : Option Int) (l : Nat) : Int :=
  tpcForLoop first second l

theorem tpcForLoop_single (v : Int) (l : Nat) : tpcForLoop v none l = v := rfl

/-! ### Reset and initial values -/

/-- A state is reset (`f(k, l) = 0` for `k = 0, …, i`) when higher layers provide a new
`P_O` or `α` value. -/
@[req "REQ-38213-7.1.1-195" "REQ-38213-7.1.1-196" "REQ-38213-7.1.1-197"]
def resetOnReconfig (p0Provided alphaProvided : Bool) (history : List Int) : List Int :=
  if p0Provided || alphaProvided then history.map fun _ => 0 else history

/-- PUCCH: reset when a `P_O_PUCCH(q_u)` value for the loop is provided. -/
@[req "REQ-38213-7.2.1-091" "REQ-38213-7.2.1-092"]
def pucchReset (p0Provided : Bool) (history : List Int) : List Int :=
  resetOnReconfig p0Provided false history

/-- SRS: reset when `P_O_SRS(q_s)` or `α_SRS(q_s)` is provided. -/
@[req "REQ-38213-7.3.1-037" "REQ-38213-7.3.1-038"]
def srsReset (p0Provided alphaProvided : Bool) (history : List Int) : List Int :=
  resetOnReconfig p0Provided alphaProvided history

theorem resetOnReconfig_length (p a : Bool) (h : List Int) :
    (resetOnReconfig p a h).length = h.length := by
  unfold resetOnReconfig; split <;> simp

/-- Which loop a reconfigured `P_O(j)` / `α(j)` belongs to, for `j ≠ 1`: with
`SRI-PUSCH-PowerControl` and `j > 1` the loop indexes of the SRI entries using set `j`,
otherwise 1 exactly when the values come from the second `P0-PUSCH-AlphaSet`. -/
@[req "REQ-38213-7.1.1-198" "REQ-38213-7.1.1-199" "REQ-38213-7.1.1-200"]
def resetLoops (j : Nat) (sriEntries : Option (List (Nat × Nat))) (fromSecondSet : Bool) :
    List Nat :=
  match sriEntries with
  | some es =>
    if 1 < j then (es.filter fun e => e.1 == j).map (·.2)
    else [if fromSecondSet then 1 else 0]
  | none => [if fromSecondSet then 1 else 0]

/-- For `j = 1` the loop is `powerControlLoopToUse` for values of `p0-PUSCH-Alpha` and
`powerControlLoopToUse2` for values of `p0-PUSCH-Alpha2`. -/
@[req "REQ-38213-7.1.1-201" "REQ-38213-7.1.1-202" "REQ-38213-7.1.1-203"]
def resetLoopConfigured (fromAlpha2 : Bool) (loopToUse loopToUse2 : Nat) : Nat :=
  if fromAlpha2 then loopToUse2 else loopToUse

/-- PUCCH: `l` from the `closedLoopIndex` tied to `q_u` through the spatial relation, else
from the activated sets of power control parameters, else 0. -/
@[req "REQ-38213-7.2.1-093" "REQ-38213-7.2.1-094" "REQ-38213-7.2.1-095"]
def pucchResetLoop (viaSpatialRelation viaActivatedSets : Option Nat) : Nat :=
  (viaSpatialRelation.or viaActivatedSets).getD 0

/-- The power ramp-up granted at the first transmission after random access: the room left
below `P_CMAX`, at most the ramp-up requested by higher layers. -/
def rampUp (pcmax power requested : Int) : Int := min (max 0 (pcmax - power)) requested

/-- The ramp-up never pushes a transmission above `P_CMAX`. -/
theorem rampUp_le_pcmax (pcmax power requested : Int) (h : power ≤ pcmax) :
    power + rampUp pcmax power requested ≤ pcmax := by
  unfold rampUp; omega

/-- PUSCH of a Type-2 random access procedure (clause 8.1A): `f(0, 0) = ΔP_rampup`. -/
@[req "REQ-38213-7.1.1-212" "REQ-38213-7.1.1-213" "REQ-38213-7.1.1-214"]
def msgaF0 (pcmax power requested : Int) : Int × Nat := (rampUp pcmax power requested, 0)

/-- PUCCH after random access: `g(0, 0) = ΔP_rampup + δ`, with `δ` inside the power that
limits the ramp-up when the UE transmits it with format dependent terms. -/
@[req "REQ-38213-7.2.1-097" "REQ-38213-7.2.1-101" "REQ-38213-7.2.1-102"]
def pucchG0 (pcmax power delta requested : Int) : Int :=
  rampUp pcmax (power + delta) requested + delta

/-- PUCCH otherwise: only `P_O + PL` limit the ramp-up. -/
@[req "REQ-38213-7.2.1-103" "REQ-38213-7.2.1-104"]
def pucchRampOnly (pcmax p0 pl requested : Int) : Int := rampUp pcmax (p0 + pl) requested

/-- Where the `δ` of the first PUCCH comes from. -/
inductive DeltaSource
  /-- TPC command of a random access response grant (Type-1 or fallbackRAR) -/
  | rarGrant
  /-- TPC command of a successRAR (Type-2) -/
  | successRar
  /-- TPC command of the first DCI format detected in `recoverySearchSpaceId` -/
  | recoveryDci
  deriving Repr, DecidableEq

/-- The source of `δ` for PUCCH: the recovery DCI for a first PUCCH more than 28 symbols after
its last symbol, otherwise the random access response. -/
@[req "REQ-38213-7.2.1-098" "REQ-38213-7.2.1-099" "REQ-38213-7.2.1-100"]
def pucchDeltaSource (successRar : Bool) (recoveryLast : Option Nat) (pucchFirst : Nat) :
    DeltaSource :=
  match recoveryLast with
  | some l => if l + 28 < pucchFirst then .recoveryDci
      else if successRar then .successRar else .rarGrant
  | none => if successRar then .successRar else .rarGrant

/-- SRS after random access: `h(0, 0) = ΔP_rampup + δ`, where the ramp-up is limited by
`P_O_SRS + 10 log₁₀(2^μ M_SRS) + α PL`. -/
@[req "REQ-38213-7.3.1-040" "REQ-38213-7.3.1-046" "REQ-38213-7.3.1-047"]
def srsH0 (pcmax p0 bw alphaTimesPl delta requested : Int) : Int :=
  rampUp pcmax (p0 + bw + alphaTimesPl) requested + delta

/-- The `δ` of the SRS initial state comes from the random access response grant or, for
Type-2, from the successRAR. -/
@[req "REQ-38213-7.3.1-042" "REQ-38213-7.3.1-043" "REQ-38213-7.3.1-044"]
def srsDeltaSource (successRar : Bool) : DeltaSource :=
  if successRar then .successRar else .rarGrant

/-- The response that carries the initial TPC command. -/
@[req "REQ-38213-7.1.1-208" "REQ-38213-7.1.1-209" "REQ-38213-7.1.1-210"]
def puschF0AfterRar (rampUp deltaMsg2 : Int) : Int × Nat := (rampUp + deltaMsg2, 0)

end FiveGLean.TS38213.Loop
