/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Xn handover preparation, cancellation and success (TS 38.423 clauses 8.2.1 to 8.2.10)

Two machines, one per side of the UE association between a source and a target NG-RAN node:

* `sourceStep`: the source node, with the timers TXnRELOCprep and TXnRELOCoverall,
  immediate and conditional handover (several candidate cells under one association),
  HANDOVER SUCCESS and CONDITIONAL HANDOVER CANCEL;
* `targetStep`: the target node, which admits or rejects a HANDOVER REQUEST (PDU sessions,
  slices, security algorithms, CHO replacement) and applies HANDOVER CANCEL.

The radio decisions (when to hand over, whether to admit) are inputs; the model states what
the protocol obliges once the decision is made.
-/

namespace FiveGLean.TS38423.Ho

/-- The kind of handover the request concerns. -/
inductive Kind where
  | immediate
  | conditional
  | ltm
  deriving DecidableEq, Repr, Inhabited

/-! ## Source node -/

/-- Where the source node is for this UE and this target. -/
inductive SrcPhase where
  | idle
  /-- HANDOVER REQUEST sent, TXnRELOCprep running. -/
  | preparing
  /-- Acknowledged conditional or LTM preparation: the UE is still served. -/
  | prepared
  /-- Acknowledged immediate handover (or successful execution), TXnRELOCoverall running. -/
  | executing
  /-- HANDOVER CANCEL sent. -/
  | cancelled
  /-- UE context released, or release requested from the AMF. -/
  | released
  deriving DecidableEq, Repr, Inhabited

/-- The state of the source node. -/
structure Source where
  phase : SrcPhase := .idle
  kind : Kind := .immediate
  /-- Candidate cells prepared under this UE association. -/
  cells : List Nat := []
  /-- Maximum Number of CHO Preparations the target announced. -/
  maxCho : Option Nat := none
  tPrep : Bool := false
  tOverall : Bool := false
  /-- A CONDITIONAL HANDOVER CANCEL was received. -/
  choCancelSeen : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What happens to the source node. -/
inductive SrcEvent where
  /-- The source decides to prepare a handover to `cell`. -/
  | request (cell : Nat) (kind : Kind)
  | acknowledge (cell : Nat) (maxCho : Option Nat)
  | prepFailure
  | prepExpiry
  | overallExpiry
  | ueReturns
  | contextRelease
  /-- HANDOVER SUCCESS for `cell`; `lateForwarding`: late data forwarding was configured. -/
  | success (cell : Nat) (lateForwarding : Bool)
  /-- CONDITIONAL HANDOVER CANCEL; `some cells`: only these candidate cells. -/
  | choCancel (cells : Option (List Nat))
  /-- The source decides to cancel. -/
  | cancel
  deriving DecidableEq, Repr, Inhabited

/-- What the source node does. -/
inductive SrcOutput where
  | handoverRequest (cell : Nat) (kind : Kind)
  | handoverCancel (cause : String)
  | snStatusTransfer
  /-- Start forwarding towards the tunnel of the successful cell. -/
  | startForwarding (cell : Nat)
  | requestAmfRelease
  | releaseContext
  | continueServing
  | ignored
  deriving DecidableEq, Repr, Inhabited

/-- Sending the request starts TXnRELOCprep. A further candidate cell is only prepared for a
conditional handover, and not beyond the announced maximum. -/
@[req "REQ-38423-8.2.1.2-001" "REQ-38423-8.2.1.2-090"]
def sourceRequest (s : Source) (cell : Nat) (kind : Kind) : Source × List SrcOutput :=
  match s.phase with
  | .idle =>
      ({ phase := .preparing, kind := kind, tPrep := true }, [.handoverRequest cell kind])
  | .prepared =>
      if kind == .conditional && s.kind == .conditional &&
          (s.maxCho.map (fun m => decide (s.cells.length < m))).getD true then
        ({ s with phase := .preparing, tPrep := true }, [.handoverRequest cell kind])
      else (s, [.ignored])
  | _ => (s, [.ignored])

/-- The acknowledge stops TXnRELOCprep and ends the preparation; an immediate handover then
starts TXnRELOCoverall. An acknowledge received after the source started a cancellation is
ignored. -/
@[req "REQ-38423-8.2.1.2-004" "REQ-38423-8.2.1.2-005" "REQ-38423-8.2.1.3-005"]
def sourceAck (s : Source) (cell : Nat) (maxCho : Option Nat) : Source × List SrcOutput :=
  match s.phase with
  | .preparing =>
      let s' := { s with tPrep := false, cells := s.cells ++ [cell], maxCho := maxCho.or s.maxCho }
      if s.kind == .immediate then
        ({ s' with phase := .executing, tOverall := true }, [.snStatusTransfer])
      else ({ s' with phase := .prepared }, [])
  | _ => (s, [.ignored])

/-- A HANDOVER PREPARATION FAILURE ends the preparation; after a cancellation it is
ignored. -/
@[req "REQ-38423-8.2.1.3-005"]
def sourceFailure (s : Source) : Source × List SrcOutput :=
  match s.phase with
  | .preparing =>
      if s.cells.isEmpty then ({}, []) else ({ s with phase := .prepared, tPrep := false }, [])
  | _ => (s, [.ignored])

/-- TXnRELOCprep expired: the source cancels the preparation with an appropriate cause and
removes the references to the association. -/
@[req "REQ-38423-8.2.1.3-004" "REQ-38423-8.2.1.3-005"]
def sourcePrepExpiry (s : Source) : Source × List SrcOutput :=
  match s.phase with
  | .preparing =>
      ({ s with phase := .cancelled, tPrep := false, cells := [] },
        [.handoverCancel "TXnRELOCprep Expiry"])
  | _ => (s, [.ignored])

/-- TXnRELOCoverall expired without any UE CONTEXT RELEASE: the source asks the AMF to
release the UE context. -/
@[req "REQ-38423-8.2.7.4-001"]
def sourceOverallExpiry (s : Source) : Source × List SrcOutput :=
  if s.tOverall then
    ({ s with phase := .released, tOverall := false }, [.requestAmfRelease])
  else (s, [.ignored])

/-- The UE came back before the release: stop TXnRELOCoverall and keep serving it. -/
@[req "REQ-38423-8.2.7.4-002"]
def sourceUeReturns (s : Source) : Source × List SrcOutput :=
  if s.phase == .executing then ({}, [.continueServing]) else (s, [.ignored])

/-- UE CONTEXT RELEASE from a prepared target: the source may release the context. -/
@[req "REQ-38423-8.2.7.2-001"]
def sourceRelease (s : Source) : Source × List SrcOutput :=
  match s.phase with
  | .executing | .prepared =>
      ({ s with phase := .released, tOverall := false, cells := [] }, [.releaseContext])
  | _ => (s, [.ignored])

/-- HANDOVER SUCCESS: all other candidate preparations of the same association are
considered cancelled, late data forwarding starts towards the successful cell, and a
CONDITIONAL HANDOVER CANCEL received before does not undo the success. A message about a
context that does not exist is ignored. -/
@[req "REQ-38423-8.2.8.2-001" "REQ-38423-8.2.8.2-002" "REQ-38423-8.2.8.2-003"
  "REQ-38423-8.2.8.4-001"]
def sourceSuccess (s : Source) (cell : Nat) (late : Bool) : Source × List SrcOutput :=
  if s.phase == .prepared || s.phase == .preparing || s.choCancelSeen then
    ({ s with phase := .executing, cells := [cell], tPrep := false, tOverall := true },
      (if late then [.startForwarding cell] else []) ++ [.snStatusTransfer])
  else (s, [.ignored])

/-- CONDITIONAL HANDOVER CANCEL from the target: the listed candidate cells (all of them
without a list) are released; cells not prepared on this association are ignored, and so is
a message about a context that does not exist. -/
@[req "REQ-38423-8.2.9.2-002" "REQ-38423-8.2.9.2-003" "REQ-38423-8.2.9.4-001"
  "REQ-38423-8.2.9.4-002"]
def sourceChoCancel (s : Source) (cells : Option (List Nat)) : Source × List SrcOutput :=
  if s.phase == .prepared then
    let remaining := s.cells.filter fun c => !(cells.map (·.contains c)).getD true
    let next : SrcPhase := if remaining.isEmpty then .idle else .prepared
    ({ s with cells := remaining, choCancelSeen := true, phase := next }, [])
  else (s, [.ignored])

/-- The source cancels the handover, stating why, and removes the references to it. -/
@[req "REQ-38423-8.2.3.2-001" "REQ-38423-8.2.1.3-005" "REQ-38423-8.2.8.2-004"]
def sourceCancel (s : Source) : Source × List SrcOutput :=
  match s.phase with
  | .preparing | .prepared =>
      ({ s with phase := .cancelled, tPrep := false, cells := [] },
        [.handoverCancel "Handover Cancelled"])
  | _ => (s, [.ignored])

/-- One step of the source node. -/
def sourceStep (s : Source) : SrcEvent → Source × List SrcOutput
  | .request c k => sourceRequest s c k
  | .acknowledge c m => sourceAck s c m
  | .prepFailure => sourceFailure s
  | .prepExpiry => sourcePrepExpiry s
  | .overallExpiry => sourceOverallExpiry s
  | .ueReturns => sourceUeReturns s
  | .contextRelease => sourceRelease s
  | .success c l => sourceSuccess s c l
  | .choCancel l => sourceChoCancel s l
  | .cancel => sourceCancel s

/-- The source after a sequence of events. -/
def sourceRun (s : Source) (evs : List SrcEvent) : Source :=
  evs.foldl (fun s e => (sourceStep s e).1) s

/-- The timers agree with the phase: TXnRELOCprep runs only while preparing, and
TXnRELOCoverall only while the handover executes. -/
def Source.wf (s : Source) : Prop :=
  (s.tPrep = true → s.phase = .preparing) ∧ (s.tOverall = true → s.phase = .executing)

theorem Source.wf_init : Source.wf {} := by simp [Source.wf]

theorem sourceStep_wf (s : Source) (h : s.wf) (e : SrcEvent) : (sourceStep s e).1.wf := by
  obtain ⟨hp, ho⟩ := h
  have hp' : s.phase ≠ .preparing → s.tPrep = false := by
    intro hn; cases hb : s.tPrep <;> simp_all
  have ho' : s.phase ≠ .executing → s.tOverall = false := by
    intro hn; cases hb : s.tOverall <;> simp_all
  cases e <;> simp only [sourceStep, sourceRequest, sourceAck, sourceFailure, sourcePrepExpiry,
    sourceOverallExpiry, sourceUeReturns, sourceRelease, sourceSuccess, sourceChoCancel,
    sourceCancel, Source.wf] <;> (repeat' split) <;> simp_all

theorem sourceRun_wf (evs : List SrcEvent) : (sourceRun {} evs).wf := by
  suffices ∀ s : Source, s.wf → (sourceRun s evs).wf from this _ Source.wf_init
  induction evs with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun s h => ih _ (sourceStep_wf s h e)

/-- Once cancelled, a late acknowledge or failure changes nothing. -/
theorem cancelled_ignores_late (s : Source) (h : s.phase = .cancelled) (cell : Nat)
    (m : Option Nat) :
    sourceStep s (.acknowledge cell m) = (s, [.ignored]) ∧
      sourceStep s .prepFailure = (s, [.ignored]) := by
  simp [sourceStep, sourceAck, sourceFailure, h]

/-- After HANDOVER SUCCESS the only remaining candidate is the successful cell. -/
theorem success_cancels_others (s : Source) (cell : Nat) (late : Bool)
    (h : s.phase = .prepared) : (sourceStep s (.success cell late)).1.cells = [cell] := by
  simp [sourceStep, sourceSuccess, h]

/-! ## Target node -/

/-- One PDU session resource of a HANDOVER REQUEST. -/
structure Session where
  id : Nat
  snssai : Nat
  /-- The Integrity Protection Indication is "required". -/
  integrityRequired : Bool := false
  /-- The Confidentiality Protection Indication is "required". -/
  cipheringRequired : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What a target node knows about itself. -/
structure TargetCfg where
  slices : List Nat
  /-- Configured allowed encryption algorithms (0 is NEA0 / EEA0). -/
  allowedEnc : List Nat
  /-- Configured allowed integrity algorithms (0 is NIA0 / EIA0). -/
  allowedInt : List Nat
  canIntegrityProtect : Bool := true
  canCipher : Bool := true
  deriving Repr, Inhabited

/-- A HANDOVER REQUEST, reduced to what the admission looks at. -/
structure Request where
  srcId : Nat
  cell : Nat
  kind : Kind
  /-- Target NG-RAN node UE XnAP ID of the CHO information: replace that preparation. -/
  replaces : Option Nat := none
  /-- UE security capabilities: supported algorithms besides the null ones. -/
  ueEnc : List Nat
  ueInt : List Nat
  sessions : List Session
  deriving Repr, Inhabited

/-- A prepared handover held by the target. -/
structure Ctx where
  srcId : Nat
  tgtId : Nat
  cell : Nat
  kind : Kind
  admitted : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- The target node. -/
structure Target where
  ctxs : List Ctx := []
  nextId : Nat := 0
  deriving Repr, Inhabited

/-- Why a preparation fails. -/
inductive Failure where
  | encryptionAlgorithms
  | integrityAlgorithms
  | noCho
  | noResources
  deriving DecidableEq, Repr, Inhabited

/-- What the target answers. -/
inductive TgtOutput where
  | acknowledge (tgtId : Nat) (admitted notAdmitted : List Nat)
  | failure (cause : Failure) (requestedCell : Option Nat)
  | ignored
  deriving DecidableEq, Repr, Inhabited

/-- The UE algorithms, with the mandatory null algorithm, meet the allowed list. -/
def algorithmsMatch (ue allowed : List Nat) : Bool := (0 :: ue).any (allowed.contains ·)

/-- A PDU session resource the target can set up: a supported slice and, when required, user
plane integrity protection and ciphering. -/
@[req "REQ-38423-8.2.1.2-024" "REQ-38423-8.2.1.2-043"]
def admissible (cfg : TargetCfg) (p : Session) : Bool :=
  cfg.slices.contains p.snssai && (!p.integrityRequired || cfg.canIntegrityProtect) &&
    (!p.cipheringRequired || cfg.canCipher)

/-- The failures that reject the whole procedure: no allowed algorithm, a CHO replacement
without a CHO prepared on this association, or no PDU session resource admitted. -/
@[req "REQ-38423-8.2.1.4-001" "REQ-38423-8.2.1.4-002" "REQ-38423-8.2.1.4-003"
  "REQ-38423-8.2.1.3-001"]
def rejection (cfg : TargetCfg) (t : Target) (r : Request) : Option Failure :=
  if !algorithmsMatch r.ueEnc cfg.allowedEnc then some .encryptionAlgorithms
  else if !algorithmsMatch r.ueInt cfg.allowedInt then some .integrityAlgorithms
  else if r.replaces.any (fun i =>
      !t.ctxs.any fun c => c.tgtId == i && c.srcId == r.srcId && c.cell == r.cell &&
        c.kind == .conditional) then some .noCho
  else if (r.sessions.filter (admissible cfg)).isEmpty then some .noResources
  else none

/-- The failure message carries a cause, and the requested cell for a conditional or LTM
request. -/
@[req "REQ-38423-8.2.1.3-002" "REQ-38423-8.2.1.3-003"]
def failureMessage (r : Request) (f : Failure) : TgtOutput :=
  .failure f (if r.kind == .immediate then none else some r.cell)

/-- The preparation replaced by the request, identified by the Target NG-RAN node UE XnAP ID
and the target cell. -/
@[req "REQ-38423-8.2.1.2-003"]
def removeReplaced (ctxs : List Ctx) (r : Request) : List Ctx :=
  ctxs.filter fun c => !(r.replaces == some c.tgtId && c.cell == r.cell)

/-- HANDOVER REQUEST. Admitted sessions are acknowledged and the others reported in the not
admitted list; a conditional request keeps the association identifier it replaces. -/
@[req "REQ-38423-8.2.1.2-010" "REQ-38423-8.2.1.2-025"]
def targetRequest (cfg : TargetCfg) (t : Target) (r : Request) : Target × TgtOutput :=
  match rejection cfg t r with
  | some f => (t, failureMessage r f)
  | none =>
      let admitted := (r.sessions.filter (admissible cfg)).map (·.id)
      let rest := (r.sessions.filter fun p => !admissible cfg p).map (·.id)
      let tgtId := r.replaces.getD t.nextId
      let ctx : Ctx := ⟨r.srcId, tgtId, r.cell, r.kind, admitted⟩
      ({ ctxs := ctx :: removeReplaced t.ctxs r, nextId := t.nextId + 1 },
        .acknowledge tgtId admitted rest)

/-- HANDOVER CANCEL: with a candidate cell list, only those cells of this association are
cancelled, and only for a conditional or LTM handover (otherwise the list is ignored and the
whole preparation is cancelled). Cells prepared under another association are not touched,
and a message for a context that does not exist changes nothing. -/
@[req "REQ-38423-8.2.3.2-002" "REQ-38423-8.2.3.2-003" "REQ-38423-8.2.3.4-001"
  "REQ-38423-8.2.3.4-004"]
def targetCancel (t : Target) (srcId : Nat) (cells : Option (List Nat)) : Target :=
  { t with ctxs := t.ctxs.filter fun c =>
      !(c.srcId == srcId && match cells with
        | some l => c.kind == .immediate || l.contains c.cell
        | none => true) }

/-- For a handover that is neither conditional nor LTM, the candidate cell list is
ignored. -/
@[req "REQ-38423-8.2.3.4-002" "REQ-38423-8.2.3.4-003"]
theorem targetCancel_ignores_list (t : Target) (srcId : Nat) (l : List Nat)
    (h : ∀ c ∈ t.ctxs, c.srcId = srcId → c.kind = .immediate) :
    targetCancel t srcId (some l) = targetCancel t srcId none := by
  unfold targetCancel
  congr 1
  apply List.filter_congr
  intro c hc
  by_cases hs : c.srcId = srcId
  · simp [hs, h c hc hs]
  · simp [hs]

/-- A rejected request leaves the target unchanged. -/
theorem rejected_unchanged (cfg : TargetCfg) (t : Target) (r : Request) (f : Failure)
    (h : rejection cfg t r = some f) : (targetRequest cfg t r).1 = t := by
  simp [targetRequest, h]

/-- Every requested PDU session is reported, either admitted or not admitted. -/
theorem acknowledge_reports_all (cfg : TargetCfg) (t : Target) (r : Request) (i : Nat)
    (adm rest : List Nat) (t' : Target)
    (h : targetRequest cfg t r = (t', .acknowledge i adm rest)) :
    ∀ p ∈ r.sessions, p.id ∈ adm ∨ p.id ∈ rest := by
  unfold targetRequest at h
  split at h
  · simp [failureMessage] at h
  · simp only [Prod.mk.injEq, TgtOutput.acknowledge.injEq] at h
    obtain ⟨-, -, rfl, rfl⟩ := h
    intro p hp
    by_cases ha : admissible cfg p = true
    · exact .inl (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, ha⟩, rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simpa using ha⟩, rfl⟩)

/-- A session of a slice the target does not support is never admitted. -/
theorem unsupported_slice_not_admitted (cfg : TargetCfg) (p : Session)
    (h : p.snssai ∉ cfg.slices) : admissible cfg p = false := by
  simp [admissible, h]

/-- After a cancellation without a list, nothing is left of the association. -/
theorem cancel_removes (t : Target) (srcId : Nat) :
    ∀ c ∈ (targetCancel t srcId none).ctxs, c.srcId ≠ srcId := by
  intro c hc
  simp only [targetCancel, List.mem_filter, Bool.and_true, Bool.not_eq_eq_eq_not,
    Bool.not_true, beq_eq_false_iff_ne] at hc
  exact hc.2

/-- CONDITIONAL HANDOVER CANCEL from the target: a cause says why, and with a list of
reconfigurations only the listed cells are released, the others stay prepared. -/
@[req "REQ-38423-8.2.9.2-001" "REQ-38423-8.2.9.2-004"]
def targetChoCancel (t : Target) (srcId : Nat) (cells : Option (List Nat)) (cause : String) :
    Target × List Nat × String :=
  let released := (t.ctxs.filter fun c => c.srcId == srcId && c.kind == .conditional &&
    (cells.map (·.contains c.cell)).getD true).map (·.cell)
  ({ t with ctxs := t.ctxs.filter fun c => !(c.srcId == srcId && released.contains c.cell) },
    released, cause)

/-! ## Messages about a handover that was not prepared -/

/-- SN STATUS TRANSFER is applied only for a prepared handover. -/
@[req "REQ-38423-8.2.2.4-001"]
def acceptsSnStatus (t : Target) (srcId : Nat) : Bool := t.ctxs.any (·.srcId == srcId)

/-- EARLY STATUS TRANSFER is applied only for a prepared DAPS, conditional or LTM
handover. -/
@[req "REQ-38423-8.2.10.4-001"]
def acceptsEarlyStatus (t : Target) (srcId : Nat) (daps : Bool) : Bool :=
  t.ctxs.any fun c => c.srcId == srcId && (daps || c.kind != .immediate)

/-- After a cancellation the target ignores the status transfers of that handover. -/
theorem cancel_then_status_ignored (t : Target) (srcId : Nat) :
    acceptsSnStatus (targetCancel t srcId none) srcId = false := by
  simp only [acceptsSnStatus, List.any_eq_false, beq_iff_eq]
  exact cancel_removes t srcId

end FiveGLean.TS38423.Ho
