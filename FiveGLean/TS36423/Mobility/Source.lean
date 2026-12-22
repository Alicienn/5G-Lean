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

/-- Whether another conditional preparation is within the target's maximum. -/
@[req "REQ-36423-8.2.1.2-056"]
def SourceUe.withinMaximum (s : SourceUe) : Bool :=
  s.maxPreparations.all (fun m => s.preparing.length + s.prepared.length < m)

/-- Whether a preparation may start: conditional handovers may run in parallel, one per target
cell, an immediate handover only alone. -/
def SourceUe.mayPrepare (s : SourceUe) (cell : Nat) (conditional : Bool) : Bool :=
  s.context && !s.preparing.contains cell &&
    (if conditional then (s.conditional || (s.preparing.isEmpty && s.prepared.isEmpty)) &&
      s.withinMaximum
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
    let s := { s with preparing := s.preparing.erase cell, prepared := cell :: s.prepared,
                      maxPreparations := maxPreparations.or s.maxPreparations }
    if s.conditional then (s, [.stopTrelocPrep cell])
    else ({ s with overall := true }, [.stopTrelocPrep cell, .startOverall])
  else (s, [])

/-- On `TRELOCprep` expiry the source cancels the preparation. -/
@[req "REQ-36423-8.2.1.3-005"]
def SourceUe.onPrepExpiry (s : SourceUe) (cell : Nat) : SourceUe × List SourceAction :=
  if s.preparing.contains cell then
    ({ s with preparing := s.preparing.erase cell },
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

/-- `UE CONTEXT RELEASE`: the source releases the resources of the UE context. -/
def SourceUe.onContextRelease (s : SourceUe) : SourceUe × List SourceAction :=
  if s.context then
    ({ s with context := false, prepared := [], preparing := [], overall := false },
      (if s.overall then [.stopOverall] else []) ++ [.releaseResources])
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

/-- At the maximum number of preparations no further conditional preparation starts. -/
theorem no_prepare_beyond_maximum (s : SourceUe) (cell m : Nat) (hm : s.maxPreparations = some m)
    (h : m ≤ s.preparing.length + s.prepared.length) : s.onPrepare cell true = (s, []) := by
  have : ¬s.preparing.length + s.prepared.length < m := by omega
  simp [SourceUe.onPrepare, SourceUe.mayPrepare, SourceUe.withinMaximum, hm, this]

/-- Once the context is released, nothing is prepared and no timer runs. -/
theorem released_is_idle (s : SourceUe) (h : s.context = true) :
    (s.step .contextRelease).1.context = false ∧
      (s.step .contextRelease).1.prepared = [] ∧ (s.step .contextRelease).1.overall = false := by
  simp [SourceUe.step, SourceUe.onContextRelease, h]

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
