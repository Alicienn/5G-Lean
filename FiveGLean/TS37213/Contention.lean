/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37213.Access

/-!
# TS 37.213 clauses 4.1.4, 4.2.2 and 4.5.4: contention window adjustment

The contention window `CW_p` of each priority class is adjusted before step 1 of
the Type 1 procedure. Every variant of the clauses reduces to a decision to
reset (`CW_p := CW_min,p`), increase to the next allowed value, or keep, applied
to all four classes, plus the `K` rule that resets one class after `CW_max,p` was
used `K` times in a row.

Proofs: each adjustment keeps `CW_p` inside the allowed sizes, hence between
`CW_min,p` and `CW_max,p`, for any class table that is well formed.

The HARQ feedback values, the reference duration and the sensing results are
inputs. Ratios are compared with exact integer arithmetic.
-/

namespace FiveGLean.TS37213

/-! ## Allowed values and the common rules (4.1.4.3, 4.2.2.3, end of 4.5.4) -/

/-- The next higher allowed value; at `CW_max,p` (or above every size) it stays
at `CW_max,p`. -/
@[req "REQ-37213-4.1.4.3-002" "REQ-37213-4.2.2.3-002" "REQ-37213-4.5.4-020"]
def nextAllowed (r : CapcRow) (cw : Nat) : Nat :=
  (r.sizes.find? (fun s => decide (cw < s))).getD r.cwMax

/-- The set of values `K` may take. -/
def validK (k : Nat) : Bool := decide (1 ≤ k) && decide (k ≤ 8)

/-- The contention window of one class, with the number of consecutive draws of
`N_init` that used `CW_max,p`. -/
structure ClassCw where
  cw : Nat
  maxUses : Nat := 0
  deriving DecidableEq, Repr

/-- Draws `N_init` with the current window and applies the `K` rule: after
`CW_max,p` has been used `K` times in a row, the window of that class only is
reset to `CW_min,p`. -/
@[req "REQ-37213-4.1.4.3-003" "REQ-37213-4.2.2.3-003" "REQ-37213-4.5.4-021"]
def drawWithK (r : CapcRow) (k : Nat) (st : ClassCw) (random : Nat) : Nat × ClassCw :=
  let n := drawCounter st.cw random
  if st.cw = r.cwMax then
    if k ≤ st.maxUses + 1 then (n, ⟨r.cwMin, 0⟩)
    else (n, ⟨st.cw, st.maxUses + 1⟩)
  else (n, ⟨st.cw, 0⟩)

/-- Contention windows of the four classes. -/
abbrev CwVec := Capc → Nat

/-- Reset every class to `CW_min,p`. -/
@[req "REQ-37213-4.1.4.1-002" "REQ-37213-4.1.4.2-002" "REQ-37213-4.2.2.2-002" "REQ-37213-4.5.4-002"]
def resetAll (table : Capc → CapcRow) : CwVec := fun p => (table p).cwMin

/-- Increase every class to its next higher allowed value. -/
@[req "REQ-37213-4.1.4.2-008" "REQ-37213-4.2.2.2-008" "REQ-37213-4.5.4-012"]
def increaseAll (table : Capc → CapcRow) (v : CwVec) : CwVec :=
  fun p => nextAllowed (table p) (v p)

/-- Result of a contention window adjustment step. -/
inductive CwDecision
  | reset | increase | keep
  deriving DecidableEq, Repr

/-- Applies a decision to all four classes. -/
@[req "REQ-37213-4.1.4.2-009" "REQ-37213-4.2.2.2-009" "REQ-37213-4.5.4-013"]
def CwDecision.apply (d : CwDecision) (table : Capc → CapcRow) (v : CwVec) : CwVec :=
  match d with
  | .reset => resetAll table
  | .increase => increaseAll table v
  | .keep => v

/-! ### Invariant: windows stay allowed -/

/-- `CW_p` is one of the allowed sizes of its class, for every class. -/
def CwOk (table : Capc → CapcRow) (v : CwVec) : Prop := ∀ p, v p ∈ (table p).sizes

theorem cwMin_mem (r : CapcRow) (h : r.wellFormed = true) : r.cwMin ∈ r.sizes := by
  have : r.sizes.head? = some r.cwMin := by
    simp only [CapcRow.wellFormed, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1
  exact List.mem_of_head? this

theorem cwMax_mem (r : CapcRow) (h : r.wellFormed = true) : r.cwMax ∈ r.sizes := by
  have : r.sizes.getLast? = some r.cwMax := by
    simp only [CapcRow.wellFormed, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.2
  exact List.mem_of_getLast? this

theorem nextAllowed_mem (r : CapcRow) (h : r.wellFormed = true) (cw : Nat) :
    nextAllowed r cw ∈ r.sizes := by
  unfold nextAllowed
  cases hf : r.sizes.find? (fun s => decide (cw < s)) with
  | none => simpa using cwMax_mem r h
  | some s => simpa using List.mem_of_find?_eq_some hf

theorem resetAll_ok (table : Capc → CapcRow) (h : ∀ p, (table p).wellFormed = true) :
    CwOk table (resetAll table) := fun p => cwMin_mem _ (h p)

theorem decision_ok (table : Capc → CapcRow) (h : ∀ p, (table p).wellFormed = true)
    (d : CwDecision) (v : CwVec) (hv : CwOk table v) : CwOk table (d.apply table v) := by
  intro p
  cases d
  · exact cwMin_mem _ (h p)
  · exact nextAllowed_mem _ (h p) _
  · exact hv p

theorem drawWithK_ok (r : CapcRow) (h : r.wellFormed = true) (k : Nat) (st : ClassCw)
    (rnd : Nat) (hs : st.cw ∈ r.sizes) : (drawWithK r k st rnd).2.cw ∈ r.sizes := by
  unfold drawWithK
  split
  · split
    · exact cwMin_mem r h
    · exact hs
  · exact hs

/-- Repeated decisions, starting from `CW_min`, never leave the allowed sizes. -/
theorem decisions_ok (table : Capc → CapcRow) (h : ∀ p, (table p).wellFormed = true)
    (ds : List CwDecision) (v : CwVec) (hv : CwOk table v) :
    CwOk table (ds.foldl (fun w d => d.apply table w) v) := by
  induction ds generalizing v with
  | nil => exact hv
  | cons d ds ih => exact ih _ (decision_ok table h d v hv)

/-- From `CW_min`, the DL window only takes table values. -/
theorem dl_windows_allowed (ds : List CwDecision) :
    CwOk dlRow (ds.foldl (fun w d => d.apply dlRow w) (resetAll dlRow)) :=
  decisions_ok _ dlRow_wellFormed _ _ (resetAll_ok _ dlRow_wellFormed)

theorem ul_windows_allowed (ds : List CwDecision) :
    CwOk ulRow (ds.foldl (fun w d => d.apply ulRow w) (resetAll ulRow)) :=
  decisions_ok _ ulRow_wellFormed _ _ (resetAll_ok _ ulRow_wellFormed)

/-! ## DL by an eNB (clause 4.1.4.1) -/

/-- Raw HARQ-ACK state seen by the eNB for one transport block. -/
inductive HarqValue
  | ack | nack | dtx | nackDtx | anyState
  /-- No feedback was detected; with PUCCH format 1b with channel selection, the
  payload is the state that corresponds to "no transmission". -/
  | missing (noTxState : Option HarqValue)
  deriving Repr

/-- Where the PDCCH assigning the PDSCH was transmitted. -/
inductive AssignedOn
  | sameScell
  | otherCell (pucch1bCs : Bool)
  deriving DecidableEq, Repr

/-- Feedback for PDSCH assigned on the same LAA SCell: everything that is not an
ACK counts as NACK. -/
@[req "REQ-37213-4.1.4.1-008" "REQ-37213-4.1.4.1-009"]
def countSameCell : HarqValue → Bool
  | .ack => false
  | _ => true

/-- Feedback for PDSCH assigned from another serving cell. `some true` counts as
NACK, `some false` as ACK, `none` is ignored. -/
@[req "REQ-37213-4.1.4.1-010" "REQ-37213-4.1.4.1-011"]
def countOtherCellDetected : HarqValue → Option Bool
  | .ack => some false
  | .nack | .nackDtx | .anyState => some true
  | .dtx => none
  | .missing _ => none

/-- No feedback detected for a PDSCH assigned from another cell: only the PUCCH
format 1b with channel selection case yields a value. -/
@[req "REQ-37213-4.1.4.1-012" "REQ-37213-4.1.4.1-013" "REQ-37213-4.1.4.1-014"]
def countOtherCellMissing (pucch1bCs : Bool) (noTx : Option HarqValue) : Option Bool :=
  match pucch1bCs, noTx with
  | true, some .nackDtx => some true
  | _, _ => none

/-- Counts one HARQ value under the rules of the eNB. -/
def countValue : AssignedOn → HarqValue → Option Bool
  | .sameScell, v => some (countSameCell v)
  | .otherCell cs, .missing noTx => countOtherCellMissing cs noTx
  | .otherCell _, v => countOtherCellDetected v

/-- The feedback for one PDSCH: one value per codeword, or a bundle over `M`
subframes that counts as `M` responses. -/
@[req "REQ-37213-4.1.4.1-015" "REQ-37213-4.1.4.1-016"]
def responses (assigned : AssignedOn) (codewords : List HarqValue) (bundledOver : Nat) : List Bool :=
  codewords.flatMap (fun v =>
    match countValue assigned v with
    | some b => List.replicate (max 1 bundledOver) b
    | none => [])

/-- Is the fraction of NACK at least `Z = 80 %`? -/
def nackAtLeast80 (values : List Bool) : Bool :=
  decide (80 * values.length ≤ 100 * (values.filter id).length)

/-- Step 2 of the eNB procedure: increase all windows when at least 80 % of the
values of the reference subframe are NACK, otherwise go back to step 1. -/
@[req "REQ-37213-4.1.4.1-003"]
def enbHarqDecision (values : List Bool) : CwDecision :=
  if values.isEmpty then .keep
  else if nackAtLeast80 values then .increase else .reset

/-- Reference subframe `k`: the starting subframe of the most recent transmission
for which some HARQ-ACK feedback is expected. Transmissions are listed oldest
first as `(startSubframe, expectsFeedback)`. -/
@[req "REQ-37213-4.1.4.1-004"]
def enbRefSubframe (txs : List (Nat × Bool)) : Option Nat :=
  (txs.reverse.find? (·.2)).map (·.1)

/-- The subframes counted for `Z`: `k`, and also `k + 1` when the transmission
starts in the second slot of `k`. -/
@[req "REQ-37213-4.1.4.1-006" "REQ-37213-4.1.4.1-007"]
def enbZSubframes (k : Nat) (startsInSecondSlot : Bool) : List Nat :=
  if startsInSecondSlot then [k, k + 1] else [k]

/-- State of the eNB: the windows and the reference subframes already used. -/
structure EnbCw where
  cw : CwVec
  usedRefs : List Nat := []

/-- A reference subframe adjusts the windows only once. -/
@[req "REQ-37213-4.1.4.1-001" "REQ-37213-4.1.4.1-005" "REQ-37213-4.1.4-001"]
def enbAdjust (table : Capc → CapcRow) (st : EnbCw) (k : Nat) (values : List Bool) : EnbCw :=
  if k ∈ st.usedRefs then st
  else ⟨(enbHarqDecision values).apply table st.cw, k :: st.usedRefs⟩

theorem enbAdjust_once (table : Capc → CapcRow) (st : EnbCw) (k : Nat) (v w : List Bool)
    (h : k ∉ st.usedRefs) :
    enbAdjust table (enbAdjust table st k v) k w = enbAdjust table st k v := by
  simp [enbAdjust, h]

/-- Transmissions with UL grants only (DCI 0A/0B/4A/4B, no PDSCH): increase when
fewer than 10 % of the UL transport blocks scheduled with Type 2 access in
`[t0, t0 + T_CO]` were received. -/
@[req "REQ-37213-4.1.4.1-017" "REQ-37213-4.1.4.1-018" "REQ-37213-4.1.4.1-019" "REQ-37213-4.1.4.1-020"]
def enbUlOnlyDecision (t0 tco : Nat) (tbs : List (Nat × Bool)) : CwDecision :=
  let window := tbs.filter (fun b => decide (t0 ≤ b.1) && decide (b.1 ≤ t0 + tco))
  if window.isEmpty then .keep
  else if 100 * (window.filter (·.2)).length < 10 * window.length then .increase else .reset

/-! ## Procedures driven by HARQ-ACK (4.1.4.2 for the gNB, 4.2.2.2 for gNB UL) -/

/-- Feedback of the reference duration: TB based values and CBG values of the
CBGs transmitted at least partially on the channel. -/
structure RefFeedback where
  tb : List Bool := []
  cbg : List Bool := []
  deriving Repr

/-- At least one TB ACK, or at least 10 % of CBG ACKs. -/
@[req "REQ-37213-4.1.4.2-007" "REQ-37213-4.2.2.2-007"]
def RefFeedback.positive (f : RefFeedback) : Bool :=
  f.tb.any id || (!f.cbg.isEmpty && decide (10 * f.cbg.length ≤ 100 * (f.cbg.filter id).length))

/-- Inputs of one run of steps 2 to 5. -/
structure GnbRound where
  /-- Feedback of the latest occupancy that has feedback, if any arrived after
  the last update of `CW_p`. -/
  feedback : Option RefFeedback
  /-- The next transmission includes a retransmission. -/
  includesRetx : Bool := false
  /-- It is sent within `T_w` of the end of the reference duration of the
  earliest occupancy after the last update. -/
  withinTw : Bool := false
  deriving Repr

/-- Steps 2 to 5. -/
@[req "REQ-37213-4.1.4.2-003" "REQ-37213-4.1.4.2-004" "REQ-37213-4.1.4.2-005" "REQ-37213-4.1.4.2-006"]
def gnbDecision (r : GnbRound) : CwDecision :=
  match r.feedback with
  | some f => if f.positive then .reset else .increase
  | none => if !r.includesRetx || r.withinTw then .keep else .increase

/-- The gNB maintains the windows and adjusts them before step 1. -/
@[req "REQ-37213-4.1.4.2-001"]
def gnbAdjust (table : Capc → CapcRow) (v : CwVec) (r : GnbRound) : CwVec :=
  (gnbDecision r).apply table v

/-- The UE procedure for gNB scheduled or configured UL has the same steps. -/
@[req "REQ-37213-4.2.2.2-001" "REQ-37213-4.2.2.2-003" "REQ-37213-4.2.2.2-004" "REQ-37213-4.2.2.2-005"]
def gnbUlAdjust (v : CwVec) (r : GnbRound) : CwVec := gnbAdjust ulRow v r

theorem gnbAdjust_dl_ok (v : CwVec) (hv : CwOk dlRow v) (r : GnbRound) :
    CwOk dlRow (gnbAdjust dlRow v r) := decision_ok _ dlRow_wellFormed _ _ hv

/-! ### Reference duration and `T_w` -/

/-- A PDSCH or PUSCH of an occupancy initiated by the node. -/
structure Sched where
  /-- End of its first slot. -/
  slotEnd : Nat
  /-- End of the transmission burst that contains it. -/
  burstEnd : Nat
  /-- Transmitted over all the resources allocated for it. -/
  full : Bool
  /-- Unicast (only used for PDSCH). -/
  unicast : Bool := true
  deriving Repr

/-- The smallest element of a list. -/
def minOf : List Nat → Option Nat
  | [] => none
  | x :: xs => some (xs.foldl min x)

/-- The reference duration ends at the earlier of the end of the first slot or
of the first burst that carries a fully transmitted unicast PDSCH. -/
@[req "REQ-37213-4.1.4.2-010" "REQ-37213-4.1.4.2-011"]
def refDurationEnd (s : List Sched) : Option Nat :=
  let full := s.filter (fun x => x.unicast && x.full)
  minOf (full.map (·.slotEnd) ++ full.map (·.burstEnd))

/-- Without any fully transmitted one, it is the first burst that carries a
unicast PDSCH. -/
@[req "REQ-37213-4.1.4.2-012"]
def refDurationEndWithFallback (s : List Sched) : Option Nat :=
  (refDurationEnd s).orElse (fun _ => minOf ((s.filter (·.unicast)).map (·.burstEnd)))

/-- The UL reference duration (PUSCH, every PUSCH counts). -/
@[req "REQ-37213-4.2.2.2-010" "REQ-37213-4.2.2.2-015" "REQ-37213-4.2.2.2-016"]
def ulRefDurationEnd (s : List Sched) : Option Nat :=
  refDurationEndWithFallback (s.map (fun x => { x with unicast := true }))

/-- `T_w = max(T_A, T_B + 1 ms)` in milliseconds, `T_A = 5 ms` or `10 ms` when
the absence of other technologies is guaranteed. -/
@[req "REQ-37213-4.1.4.2-013" "REQ-37213-4.2.2.2-017"]
def twMs (noOtherTech : Bool) (tbMs : Nat) : Nat := max (if noOtherTech then 10 else 5) (tbMs + 1)

/-! ### Implicit HARQ-ACK for the UL (4.2.2.2) -/

/-- What the scheduling DCI says about a PUSCH. -/
inductive UlIndication
  | newTransmission
  | retransmissionTb
  /-- A CBG retransmission with its CBGTI bit. -/
  | retransmissionCbg (bit : Bool)
  deriving DecidableEq, Repr

/-- A new transmission means ACK, a retransmission NACK; with CBG the CBGTI bit
`0` means ACK and `1` NACK. -/
@[req "REQ-37213-4.2.2.2-011" "REQ-37213-4.2.2.2-012" "REQ-37213-4.2.2.2-013" "REQ-37213-4.2.2.2-014"]
def implicitAck : UlIndication → Bool
  | .newTransmission => true
  | .retransmissionTb => false
  | .retransmissionCbg bit => !bit

/-! ## Transmissions without explicit HARQ-ACK -/

/-- With no feedback associated, use the latest window of the class on the
channel, or `CW_min,p` if the class was never used. -/
@[req "REQ-37213-4.1.4.2-014" "REQ-37213-4.1.4.2-015" "REQ-37213-4.2.2.2-018" "REQ-37213-4.2.2.2-019"]
def noHarqWindow (row : CapcRow) (latest : Option Nat) : Nat := latest.getD row.cwMin

/-! ## UL scheduled or configured by an eNB (clause 4.2.2.1) -/

/-- Feedback for the reference process: NDI toggled for one of its HARQ
processes, or an ACK in the earliest AUL-DFI after `n_ref + 3`. -/
@[req "REQ-37213-4.2.2.1-002" "REQ-37213-4.2.2.1-003" "REQ-37213-4.2.2.1-004" "REQ-37213-4.2.2.1-005"]
def enbUlDecision (ndiToggled aulDfiAck : Bool) : CwDecision :=
  if ndiToggled || aulDfiAck then .reset else .increase

/-- The UE using Type 1 for UL-SCH maintains the windows. -/
@[req "REQ-37213-4.2.2.1-001" "REQ-37213-4.2.2-001"]
def enbUlAdjust (v : CwVec) (ndiToggled aulDfiAck : Bool) : CwVec :=
  (enbUlDecision ndiToggled aulDfiAck).apply ulRow v

/-- `N = max(timer, burst + 1)` subframes when `contentionWindowSizeTimer` is
positive, else zero. -/
def missingLimit (timer burstLen : Nat) : Nat := if 0 < timer then max timer (burstLen + 1) else 0

/-- A previous Type 1 transmission with neither grant nor AUL-DFI: once `N`
subframes have passed the windows increase, and only once; before that they are
unchanged. -/
@[req "REQ-37213-4.2.2.1-006" "REQ-37213-4.2.2.1-007" "REQ-37213-4.2.2.1-008"]
def missingFeedbackDecision (elapsed timer burstLen : Nat) (alreadyAdjusted : Bool) : CwDecision :=
  if missingLimit timer burstLen ≤ elapsed && !alreadyAdjusted then .increase else .keep

/-- Transmitting before `N` subframes elapsed leaves the windows unchanged. -/
@[req "REQ-37213-4.2.2.1-009" "REQ-37213-4.2.2.1-010" "REQ-37213-4.2.2.1-017" "REQ-37213-4.2.2.1-018"]
def beforeLimitDecision (elapsed timer burstLen : Nat) (feedbackSeen : Bool) : Option CwDecision :=
  if elapsed < missingLimit timer burstLen && !feedbackSeen then some .keep else none

/-- Late feedback: revert to the window used at `n_T0` and replay the
transmissions `T_0 .. T_n` in order, each with its NDI toggle / AUL-DFI ACK. -/
@[req "REQ-37213-4.2.2.1-011" "REQ-37213-4.2.2.1-012" "REQ-37213-4.2.2.1-013"]
def recompute (atT0 : CwVec) (replay : List Bool) : CwVec :=
  replay.foldl (fun v ack => (enbUlDecision ack false).apply ulRow v) atT0

/-- One replayed transmission: an ACK resets, otherwise increase. -/
@[req "REQ-37213-4.2.2.1-014" "REQ-37213-4.2.2.1-015" "REQ-37213-4.2.2.1-016"]
def replayStep (v : CwVec) (ndiToggledOrAck : Bool) : CwVec := recompute v [ndiToggledOrAck]

theorem recompute_ok (v : CwVec) (hv : CwOk ulRow v) (l : List Bool) :
    CwOk ulRow (recompute v l) := by
  unfold recompute
  induction l generalizing v with
  | nil => exact hv
  | cons a l ih => exact ih _ (decision_ok _ ulRow_wellFormed _ _ hv)

/-- `n_w`: the most recent subframe before `n_g - 3` with Type 1 UL-SCH. The
input subframes are listed oldest first. -/
@[req "REQ-37213-4.2.2.1-021"]
def recentUlSchSubframe (ng : Nat) (ulSch : List Nat) : Option Nat :=
  ulSch.reverse.find? (fun n => decide (n + 3 < ng))

/-- The reference subframe(s) `n_ref` of a gapless run from `n0` to `nw`. -/
@[req "REQ-37213-4.2.2.1-020" "REQ-37213-4.2.2.1-022" "REQ-37213-4.2.2.1-023" "REQ-37213-4.2.2.1-024"]
def refSubframes (n0 nw : Nat) (gapless mode1SecondSlot : Bool) : List Nat :=
  if gapless then (if mode1SecondSlot then [n0, n0 + 1] else [n0]) else [nw]

/-- HARQ process of the reference subframe: `HARQ_ID_ref`. -/
@[req "REQ-37213-4.2.2.1-019" "REQ-37213-4.2.2.1-025"]
def harqIdAt (ulSchProcess : Nat → Option Nat) (nRef : Nat) : Option Nat := ulSchProcess nRef

/-- `n_Ti` is the start subframe of a Type 1 transmission `T_i` whose `N`
subframes elapsed with no grant or AUL-DFI. -/
@[req "REQ-37213-4.2.2.1-026"]
def refSubframeOfMissing (start elapsed timer burstLen : Nat) (feedbackSeen : Bool) : Option Nat :=
  if missingLimit timer burstLen ≤ elapsed && !feedbackSeen then some start else none

/-- Spatial HARQ-ACK bundling for a non-AUL process: logical OR over the
codewords. -/
@[req "REQ-37213-4.2.2.1-027"]
def spatialBundle (codewordAcks : List Bool) : Bool := codewordAcks.any id

/-- A change of `CW_p` during an ongoing procedure draws a new counter. -/
@[req "REQ-37213-4.2.2.1-028"]
def redrawOnChange (oldCw newCw counter random : Nat) : Nat :=
  if oldCw = newCw then counter else drawCounter newCw random

/-- Cases where the UE may keep the window: a gapless run of subframes in which
it could not transmit any PUSCH, or a last scheduled transmission whose
reference subframe is also `n_ref`. -/
@[req "REQ-37213-4.2.2.1-029" "REQ-37213-4.2.2.1-030"]
def mayKeep (couldNotTransmitAny : Bool) (lastRef nRef : Nat) : Bool :=
  couldNotTransmitAny || lastRef == nRef

/-! ## Sidelink (clause 4.5.4) -/

/-- HARQ-ACK feedback of the reference duration of the latest occupancy. -/
inductive SlFeedback
  /-- Unicast: the received values. -/
  | unicast (values : List Bool)
  /-- Groupcast with the option 2 ratio: ACKs received and number of UEs
  expected to answer. -/
  | groupcastRatio (acks expected percent : Nat)
  /-- Groupcast otherwise: the received values. -/
  | groupcast (values : List Bool)
  | unavailable
  deriving Repr

/-- Steps 2 to 4: unicast resets only on ACKs alone, groupcast resets when the
ACK ratio reaches the configured one (or any ACK without it). -/
@[req "REQ-37213-4.5.4-003" "REQ-37213-4.5.4-004" "REQ-37213-4.5.4-005" "REQ-37213-4.5.4-011"]
def slDecision : SlFeedback → CwDecision
  | .unicast v => if v.isEmpty then .keep else if v.all id then .reset else .increase
  | .groupcastRatio a e pct =>
    if e = 0 then .keep else if pct * e ≤ 100 * a then .reset else .increase
  | .groupcast v => if v.isEmpty then .keep else if v.any id then .reset else .increase
  | .unavailable => .keep

/-- Groupcast HARQ option 2 with the configured ratio. -/
@[req "REQ-37213-4.5.4-006" "REQ-37213-4.5.4-007" "REQ-37213-4.5.4-008"]
def slGroupcastRatio (acks expected percent : Nat) : CwDecision :=
  slDecision (.groupcastRatio acks expected percent)

/-- Groupcast without the ratio: one ACK is enough. -/
@[req "REQ-37213-4.5.4-009" "REQ-37213-4.5.4-010"]
def slGroupcastAny (values : List Bool) : CwDecision := slDecision (.groupcast values)

/-- The UE adjusts the windows of a transmission with HARQ enabled PSSCH. -/
@[req "REQ-37213-4.5.4-001"]
def slAdjust (v : CwVec) (f : SlFeedback) : CwVec := (slDecision f).apply slRow v

theorem slAdjust_ok (v : CwVec) (hv : CwOk slRow v) (f : SlFeedback) :
    CwOk slRow (slAdjust v f) := decision_ok _ ulRow_wellFormed _ _ hv

/-- SL reference duration: from the start of the occupancy to the end of the
first slot with a PSSCH that has ACK/NACK feedback. The list gives
`(slotEnd, hasHarqFeedback)` in time order. -/
@[req "REQ-37213-4.5.4-014" "REQ-37213-4.5.4-015"]
def slRefDurationEnd (slots : List (Nat × Bool)) : Option Nat :=
  (slots.find? (·.2)).map (·.1)

/-- Without explicit feedback, use the latest window (or `CW_min,p`), raised when
a value below `CW_max,p` was used `X` times for `N_init`. -/
@[req "REQ-37213-4.5.4-016" "REQ-37213-4.5.4-017" "REQ-37213-4.5.4-018"]
def slNoHarqWindow (row : CapcRow) (latest : Option Nat) (uses x : Nat) : Nat :=
  let cw := noHarqWindow row latest
  if cw ≠ row.cwMax ∧ x ≤ uses then nextAllowed row cw else cw

end FiveGLean.TS37213
