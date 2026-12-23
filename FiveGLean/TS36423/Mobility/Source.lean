/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# The source eNB of an X2 handover (TS 36.423 clauses 8.2.1 and 8.2.3 to 8.2.6)

The preparation of immediate and conditional handovers towards one target over one
UE-associated signalling connection, with `TRELOCprep` and `TX2RELOCoverall`. Cells are
numbers. Timers are flags and their expiry is an input.
-/

namespace FiveGLean.TS36423.Mobility

/-- The source eNB's state for one UE. -/
structure SourceUe where
  /-- The UE context exists. -/
  context : Bool := true
  /-- Target cells whose preparation is not answered; `TRELOCprep` runs for each. -/
  preparing : List Nat := []
  /-- Prepared target cells. -/
  prepared : List Nat := []
  /-- The pending or prepared handovers are conditional. -/
  conditional : Bool := false
  /-- `Maximum Number of CHO Preparations` of the target. -/
  maxPreparations : Option Nat := none
  /-- `TX2RELOCoverall` runs. -/
  overall : Bool := false
  /-- A `CONDITIONAL HANDOVER CANCEL` was received. -/
  condCancelReceived : Bool := false
  /-- The UE is known to have executed the handover. -/
  executed : Bool := false
  deriving DecidableEq, Repr

/-- An input of the source eNB. -/
inductive SourceEvent where
  | prepare (cell : Nat) (conditional : Bool)
  | ack (cell : Nat) (maxPreparations : Option Nat)
  | failure (cell : Nat)
  | prepExpiry (cell : Nat)
  | overallExpiry
  | ueReturns
  /-- `UE CONTEXT RELEASE` from the target. -/
  | contextRelease
  | handoverSuccess (cell : Nat) (lateForwarding : Bool)
  | condCancel (cells : Option (List Nat))
  /-- The source gives up the pending and prepared handovers, for example because the UE came
  back. -/
  | cancel
  /-- The MME releases the UE context, as the source asked it to. -/
  | mmeRelease
  deriving DecidableEq, Repr

/-- An action of the source eNB. -/
inductive SourceAction where
  | sendRequest (cell : Nat)
  | startTrelocPrep (cell : Nat)
  | stopTrelocPrep (cell : Nat)
  | startOverall
  | stopOverall
  /-- `HANDOVER CANCEL` towards the target. -/
  | sendCancel (cells : List Nat)
  /-- `HANDOVER CANCEL` over other signalling connections or targets. -/
  | cancelElsewhere
  | releaseResources
  | requestMmeRelease
  | startForwarding (cell : Nat)
  | keepServing
  deriving DecidableEq, Repr

/-- Whether a conditional preparation of `cell` is within the target's maximum of candidate
cells. A replacement of an already prepared cell adds no candidate. -/
@[req "REQ-36423-8.2.1.2-056"]
def SourceUe.withinMaximum (s : SourceUe) (cell : Nat) : Bool :=
  s.prepared.contains cell ||
    s.maxPreparations.all (fun m => s.preparing.length + s.prepared.length < m)

/-- Whether a preparation may start: conditional handovers may run in parallel, one per target
cell, an immediate handover only alone. -/
def SourceUe.mayPrepare (s : SourceUe) (cell : Nat) (conditional : Bool) : Bool :=
  s.context && !s.preparing.contains cell &&
    (if conditional then (s.conditional || (s.preparing.isEmpty && s.prepared.isEmpty)) &&
      s.withinMaximum cell
    else s.preparing.isEmpty && s.prepared.isEmpty)

/-- Sending a request starts `TRELOCprep`. -/
@[req "REQ-36423-8.2.1.2-001"]
def SourceUe.onPrepare (s : SourceUe) (cell : Nat) (conditional : Bool) :
    SourceUe × List SourceAction :=
  if s.mayPrepare cell conditional then
    ({ s with preparing := cell :: s.preparing, conditional := conditional },
      [.sendRequest cell, .startTrelocPrep cell])
  else (s, [])

/-- An acknowledgement stops `TRELOCprep`; an immediate handover starts `TX2RELOCoverall` and is
a prepared handover. An acknowledgement of a preparation that was cancelled is ignored. -/
@[req "REQ-36423-8.2.1.2-016" "REQ-36423-8.2.1.2-017" "REQ-36423-8.2.1.3-006"]
def SourceUe.onAck (s : SourceUe) (cell : Nat) (maxPreparations : Option Nat) :
    SourceUe × List SourceAction :=
  if s.preparing.contains cell then
    let s := { s with preparing := s.preparing.erase cell, prepared := cell :: s.prepared.erase cell,
                      maxPreparations := maxPreparations.or s.maxPreparations }
    if s.conditional then (s, [.stopTrelocPrep cell])
    else ({ s with overall := true }, [.stopTrelocPrep cell, .startOverall])
  else (s, [])

/-- On `TRELOCprep` expiry the source cancels the preparation. The cancel names the cell, so the
target also drops an earlier preparation of it that the request was meant to replace. -/
@[req "REQ-36423-8.2.1.3-005"]
def SourceUe.onPrepExpiry (s : SourceUe) (cell : Nat) : SourceUe × List SourceAction :=
  if s.preparing.contains cell then
    ({ s with preparing := s.preparing.erase cell, prepared := s.prepared.erase cell },
      [.sendCancel [cell], .releaseResources])
  else (s, [])

/-- A failure ends the preparation. -/
def SourceUe.onFailure (s : SourceUe) (cell : Nat) : SourceUe × List SourceAction :=
  if s.preparing.contains cell then
    ({ s with preparing := s.preparing.erase cell }, [.stopTrelocPrep cell])
  else (s, [])

/-- On `TX2RELOCoverall` expiry without a release from the target, the MME is asked to release
the UE context. -/
@[req "REQ-36423-8.2.3.4-001"]
def SourceUe.onOverallExpiry (s : SourceUe) : SourceUe × List SourceAction :=
  if s.overall then ({ s with overall := false }, [.requestMmeRelease]) else (s, [])

/-- The UE returns before the release: stop the timer and serve it. -/
@[req "REQ-36423-8.2.3.4-002"]
def SourceUe.onUeReturns (s : SourceUe) : SourceUe × List SourceAction :=
  if s.overall && s.context then
    ({ s with overall := false, prepared := [] }, [.stopOverall, .keepServing])
  else (s, [])

/-- `UE CONTEXT RELEASE`: the source releases the resources of the UE context. Without a
prepared or executed handover there is nothing the target could release: in particular, after
the UE returned, the source goes on serving it (clause 8.2.3.4). -/
def SourceUe.onContextRelease (s : SourceUe) : SourceUe × List SourceAction :=
  if s.context && (!s.prepared.isEmpty || s.executed) then
    ({ s with context := false, prepared := [], preparing := [], overall := false },
      (if s.overall then [.stopOverall] else []) ++ s.preparing.map .stopTrelocPrep ++
        [.releaseResources])
  else (s, [])

/-- `HANDOVER SUCCESS`: forwarding to the successful cell starts, the other preparations of the
connection are cancelled, and a previous conditional handover cancel means that the UE
executed the handover. A message for an unknown context is ignored. -/
@[req "REQ-36423-8.2.5.2-001" "REQ-36423-8.2.5.2-002" "REQ-36423-8.2.5.2-003"
  "REQ-36423-8.2.5.4-001"]
def SourceUe.onSuccess (s : SourceUe) (cell : Nat) (lateForwarding : Bool) :
    SourceUe × List SourceAction :=
  if !s.context then (s, [])
  else if s.prepared.contains cell || s.condCancelReceived then
    ({ s with prepared := [cell], preparing := [], executed := true },
      (if lateForwarding then [.startForwarding cell] else []) ++ [.cancelElsewhere])
  else (s, [])

/-- `CONDITIONAL HANDOVER CANCEL`: the listed cells, or all of them, are about to be released;
cells that are not prepared on this connection, and unknown contexts, are ignored. -/
@[req "REQ-36423-8.2.6.2-003" "REQ-36423-8.2.6.2-004" "REQ-36423-8.2.6.4-001"
  "REQ-36423-8.2.6.4-002"]
def SourceUe.onCondCancel (s : SourceUe) (cells : Option (List Nat)) :
    SourceUe × List SourceAction :=
  if !s.context || !s.conditional then (s, [])
  else
    ({ s with
        prepared := match cells with
          | some l => s.prepared.filter (fun c => !l.contains c)
          | none => []
        condCancelReceived := true }, [])

/-- The source cancels an ongoing or an already prepared handover (clause 8.2.4.1) and serves
the UE on: `TRELOCprep` and `TX2RELOCoverall` stop and the target is told the cells. -/
@[req "REQ-36423-8.2.4.2-001"]
def SourceUe.onCancel (s : SourceUe) : SourceUe × List SourceAction :=
  if s.context && !(s.preparing.isEmpty && s.prepared.isEmpty) then
    ({ s with preparing := [], prepared := [], overall := false },
      s.preparing.map .stopTrelocPrep ++ (if s.overall then [.stopOverall] else []) ++
        [.sendCancel (s.preparing ++ s.prepared), .keepServing])
  else (s, [])

/-- The MME releases the UE context at the source (the answer to the request of clause 8.2.3.4):
every timer stops and the resources are released. -/
def SourceUe.onMmeRelease (s : SourceUe) : SourceUe × List SourceAction :=
  if s.context then
    ({ s with context := false, prepared := [], preparing := [], overall := false },
      (if s.overall then [.stopOverall] else []) ++ s.preparing.map .stopTrelocPrep ++
        [.releaseResources])
  else (s, [])

/-- One step of the source eNB. -/
def SourceUe.step (s : SourceUe) : SourceEvent → SourceUe × List SourceAction
  | .prepare c cho => s.onPrepare c cho
  | .ack c m => s.onAck c m
  | .failure c => s.onFailure c
  | .prepExpiry c => s.onPrepExpiry c
  | .overallExpiry => s.onOverallExpiry
  | .ueReturns => s.onUeReturns
  | .contextRelease => s.onContextRelease
  | .handoverSuccess c l => s.onSuccess c l
  | .condCancel l => s.onCondCancel l
  | .cancel => s.onCancel
  | .mmeRelease => s.onMmeRelease

/-- The state after a sequence of events. -/
def SourceUe.run (s : SourceUe) (l : List SourceEvent) : SourceUe :=
  l.foldl (fun s e => (s.step e).1) s

/-- After a preparation expires, a late acknowledgement for that cell has no effect. -/
theorem late_ack_ignored (s : SourceUe) (cell : Nat) (m : Option Nat)
    (h : s.preparing.Nodup) :
    ((s.step (.prepExpiry cell)).1.step (.ack cell m)).1 = (s.step (.prepExpiry cell)).1 := by
  have hn : cell ∉ (s.step (.prepExpiry cell)).1.preparing := by
    simp only [SourceUe.step, SourceUe.onPrepExpiry]
    split
    · exact h.not_mem_erase
    · rename_i hc
      simpa using hc
  simp only [SourceUe.step] at hn ⊢
  simp [SourceUe.onAck, hn]

/-- At the maximum number of preparations no preparation of a further cell starts. -/
theorem no_prepare_beyond_maximum (s : SourceUe) (cell m : Nat) (hm : s.maxPreparations = some m)
    (h : m ≤ s.preparing.length + s.prepared.length) (hn : cell ∉ s.prepared) :
    s.onPrepare cell true = (s, []) := by
  have : ¬s.preparing.length + s.prepared.length < m := by omega
  simp [SourceUe.onPrepare, SourceUe.mayPrepare, SourceUe.withinMaximum, hm, this, hn]

/-- Once the context is released, nothing is prepared and no timer runs. -/
theorem released_is_idle (s : SourceUe) (h : s.context = true) (hp : s.prepared ≠ []) :
    (s.step .contextRelease).1.context = false ∧
      (s.step .contextRelease).1.prepared = [] ∧ (s.step .contextRelease).1.overall = false := by
  simp [SourceUe.step, SourceUe.onContextRelease, h, hp]

/-! ## Every sequence of events -/

/-- What holds of the source at all times: a released context leaves nothing behind, each cell is
prepared at most once, and `TX2RELOCoverall` runs only for a prepared immediate handover. -/
structure SourceUe.Inv (s : SourceUe) : Prop where
  released : s.context = false → s.preparing = [] ∧ s.prepared = [] ∧ s.overall = false
  preparingOnce : s.preparing.Nodup
  preparedOnce : s.prepared.Nodup
  /-- An immediate handover is prepared towards one cell only. -/
  immediateAlone : s.conditional = false → s.preparing.length + s.prepared.length ≤ 1
  overall : s.overall = true → s.prepared ≠ [] ∧ s.preparing = [] ∧ s.conditional = false

theorem SourceUe.init_inv : ({} : SourceUe).Inv := ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem SourceUe.step_inv (s : SourceUe) (e : SourceEvent) (h : s.Inv) : (s.step e).1.Inv := by
  obtain ⟨hr, hpg, hpd, h1, ho⟩ := h
  cases e with
  | prepare c cho =>
    simp only [step, onPrepare]
    split
    · rename_i hm
      simp only [mayPrepare, Bool.and_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not] at hm
      obtain ⟨⟨hc, hn⟩, hx⟩ := hm
      refine ⟨by simp [hc], List.nodup_cons.mpr ⟨hn, hpg⟩, hpd, ?_, fun hov => ?_⟩
      · intro hcho
        cases cho <;> simp_all
      · obtain ⟨_, _, h3⟩ := ho hov
        cases cho <;> simp_all
    · exact ⟨hr, hpg, hpd, h1, ho⟩
  | ack c m =>
    simp only [step, onAck]
    split
    · rename_i hm
      have hc : s.context = true := by
        cases hh : s.context
        · simp [(hr hh).1] at hm
        · rfl
      have hcm : c ∈ s.preparing := by simpa using hm
      have hlen := List.length_erase_of_mem hcm
      have hpos := List.length_pos_of_mem hcm
      have hle : (s.prepared.erase c).length ≤ s.prepared.length := List.length_erase_le
      have hnd : (c :: s.prepared.erase c).Nodup :=
        List.nodup_cons.mpr ⟨hpd.not_mem_erase, hpd.erase c⟩
      have hal : s.conditional = false →
          (s.preparing.erase c).length + (c :: s.prepared.erase c).length ≤ 1 := by
        intro hcond
        have := h1 hcond
        simp only [List.length_cons]
        omega
      have hov : s.overall = false := by
        cases hov : s.overall
        · rfl
        · simp [(ho hov).2.1] at hm
      split
      · exact ⟨by simp [hc], hpg.erase c, hnd, hal, fun h => by simp [hov] at h⟩
      · rename_i hcond
        have hcf : s.conditional = false := by simpa using hcond
        refine ⟨by simp [hc], hpg.erase c, hnd, hal, fun _ => ⟨by simp, ?_, hcf⟩⟩
        have := hal hcf
        simp only [List.length_cons] at this
        change s.preparing.erase c = []
        exact List.eq_nil_of_length_eq_zero (by omega)
    · exact ⟨hr, hpg, hpd, h1, ho⟩
  | failure c =>
    simp only [step, onFailure]
    split
    · have hle : (s.preparing.erase c).length ≤ s.preparing.length := List.length_erase_le
      refine ⟨fun hh => by simp [hr hh], hpg.erase c, hpd, fun hcond => ?_,
        fun hov => by simp [ho hov]⟩
      have := h1 hcond
      simp only
      omega
    · exact ⟨hr, hpg, hpd, h1, ho⟩
  | prepExpiry c =>
    simp only [step, onPrepExpiry]
    split
    · rename_i hm
      have hle : (s.preparing.erase c).length ≤ s.preparing.length := List.length_erase_le
      have hle' : (s.prepared.erase c).length ≤ s.prepared.length := List.length_erase_le
      refine ⟨fun hh => by simp [hr hh], hpg.erase c, hpd.erase c, fun hcond => ?_,
        fun hov => ?_⟩
      · have := h1 hcond
        simp only
        omega
      · simp [(ho hov).2.1] at hm
    · exact ⟨hr, hpg, hpd, h1, ho⟩
  | overallExpiry =>
    simp only [step, onOverallExpiry]
    split
    · exact ⟨fun hh => by simp [hr hh], hpg, hpd, h1, by simp⟩
    · exact ⟨hr, hpg, hpd, h1, ho⟩
  | ueReturns =>
    simp only [step, onUeReturns]
    split
    · refine ⟨fun hh => by simp [hr hh], hpg, List.nodup_nil, fun hcond => ?_, by simp⟩
      have := h1 hcond
      simp only [List.length_nil]
      omega
    · exact ⟨hr, hpg, hpd, h1, ho⟩
  | contextRelease =>
    simp only [step, onContextRelease]
    split
    · exact ⟨by simp, List.nodup_nil, List.nodup_nil, by simp, by simp⟩
    · exact ⟨hr, hpg, hpd, h1, ho⟩
  | handoverSuccess c l =>
    simp only [step, onSuccess]
    split
    · exact ⟨hr, hpg, hpd, h1, ho⟩
    · rename_i hc
      split
      · exact ⟨by simp_all, List.nodup_nil, by simp, by simp,
          fun hov => ⟨by simp, rfl, (ho hov).2.2⟩⟩
      · exact ⟨hr, hpg, hpd, h1, ho⟩
  | condCancel cells =>
    simp only [step, onCondCancel]
    split
    · exact ⟨hr, hpg, hpd, h1, ho⟩
    · rename_i hc
      refine ⟨fun hh => ?_, hpg, ?_, fun hcond => ?_, fun hov => ?_⟩
      · change s.context = false at hh
        simp [hh] at hc
      · cases cells with
        | none => exact List.nodup_nil
        | some l => exact hpd.filter _
      · change s.conditional = false at hcond
        simp [hcond] at hc
      · simp [(ho hov).2.2] at hc
  | cancel =>
    simp only [step, onCancel]
    split
    · exact ⟨by simp, List.nodup_nil, List.nodup_nil, by simp, by simp⟩
    · exact ⟨hr, hpg, hpd, h1, ho⟩
  | mmeRelease =>
    simp only [step, onMmeRelease]
    split
    · exact ⟨by simp, List.nodup_nil, List.nodup_nil, by simp, by simp⟩
    · exact ⟨hr, hpg, hpd, h1, ho⟩

/-- The invariant holds after any sequence of events. -/
theorem SourceUe.run_inv (l : List SourceEvent) (s : SourceUe) (h : s.Inv) : (s.run l).Inv := by
  unfold run
  induction l generalizing s with
  | nil => exact h
  | cons e l ih => exact ih _ (step_inv s e h)

/-- A released UE context never comes back: whatever follows, no handover is prepared again and
no timer starts. -/
theorem SourceUe.released_forever (l : List SourceEvent) (s : SourceUe) (h : s.Inv)
    (hc : s.context = false) : (s.run l).context = false ∧ (s.run l).prepared = [] ∧
      (s.run l).preparing = [] ∧ (s.run l).overall = false := by
  have keep : ∀ (e : SourceEvent) (t : SourceUe), t.Inv → t.context = false →
      (t.step e).1.context = false := by
    intro e t ht htc
    have ⟨h1, h2, h3⟩ := ht.released htc
    cases e <;> simp [step, onPrepare, mayPrepare, onAck, onFailure, onPrepExpiry,
      onOverallExpiry, onUeReturns, onContextRelease, onSuccess, onCondCancel, onCancel,
      onMmeRelease, htc, h1, h3]
  have run : (s.run l).context = false := by
    unfold SourceUe.run
    induction l generalizing s with
    | nil => exact hc
    | cons e l ih => exact ih _ (step_inv s e h) (keep e s h hc)
  have r := (run_inv l s h).released run
  exact ⟨run, r.2.1, r.1, r.2.2⟩

/-! ## Cancelling -/

/-- `HANDOVER CANCEL`. -/
structure HandoverCancel where
  oldUeId : Nat
  /-- `New eNB UE X2AP ID`, once obtained from the target. -/
  newUeId : Option Nat := none
  cause : Nat
  /-- `Candidate Cells To Be Cancelled List`. -/
  candidateCells : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- The source builds a cancel with the reason and with the target's UE ID when it has it. -/
@[req "REQ-36423-8.2.4.2-001" "REQ-36423-8.2.4.2-003" "REQ-36423-8.2.5.2-004"]
def handoverCancel (oldUeId : Nat) (obtained : Option Nat) (cause : Nat)
    (cells : Option (List Nat)) : HandoverCancel :=
  { oldUeId := oldUeId, newUeId := obtained, cause := cause, candidateCells := cells }

/-- The DL forwarding IE goes with the E-RABs for which forwarding is proposed, and always for
a DAPS handover of the E-RAB. -/
@[req "REQ-36423-8.2.1.2-012"]
def dlForwardingIncluded (proposed daps : Bool) : Bool := proposed || daps

theorem dlForwarding_daps (p : Bool) : dlForwardingIncluded p true = true := by
  simp [dlForwardingIncluded]

end FiveGLean.TS36423.Mobility
