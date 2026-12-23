/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Messages

/-!
# The en-gNB side of one UE's EN-DC procedures (TS 36.423 clause 8.7)

`SnUe.step` is the reaction of the en-gNB to a message of the MeNB, to the expiry of
`TDCoverall`, or to a local decision (starting a modification, a change or a release). What
is implementation dependent is the `SnPolicy` and the local events.
-/

namespace FiveGLean.TS36423.EnDc

/-- What `TDCoverall` supervises. -/
inductive Supervision where
  /-- An addition waiting for `SGNB RECONFIGURATION COMPLETE`. -/
  | addition
  /-- A MeNB initiated modification waiting for `SGNB RECONFIGURATION COMPLETE`. -/
  | modification
  /-- An SgNB initiated modification waiting for the confirm or refusal. -/
  | snModification
  /-- An SgNB change waiting for the confirm or refusal. -/
  | snChange
  deriving DecidableEq, Repr

/-- The en-gNB's state for one UE. -/
structure SnUe where
  context : Option SnContext := none
  /-- Admitted E-RABs with their resource configuration. -/
  erabs : List (ErabId × ResourceConfig) := []
  tdcOverall : Option Supervision := none
  /-- The en-gNB provides user data to the UE. -/
  userData : Bool := false
  /-- A `SGNB RELEASE REQUEST` or `REQUIRED` exchange is done; the context waits to be
  released. -/
  releasing : Bool := false
  /-- A SgNB initiated modification was abandoned: a refusal is expected. -/
  awaitingRefusal : Bool := false
  /-- E-RABs whose SgNB initiated modification offered a secondary SgNB tunnel. -/
  secondaryPending : List ErabId := []
  /-- E-RABs for which a secondary SgNB tunnel was offered without a secondary MeNB
  tunnel: the MeNB has to provide one before `SGNB RECONFIGURATION COMPLETE`. -/
  awaitingMeNbTunnel : List ErabId := []
  /-- The `SGNB MODIFICATION REQUIRED` that the MeNB has not yet confirmed or refused. -/
  pendingRequired : Option ModificationRequired := none
  deriving DecidableEq, Repr

/-- An input of the en-gNB. -/
inductive SnEvent where
  | rx (m : MnToSn)
  | tdcOverallExpiry
  | startModification (q : ModificationRequired)
  | startChange (q : ChangeRequired)
  | startRelease (r : ReleaseRequired)
  | startCounterCheck
  | reportActivity (ue : Option Bool) (erabs : List (ErabId × Bool))
  deriving DecidableEq, Repr

/-- An action of the en-gNB. -/
inductive SnOutput where
  | send (m : SnToMn)
  | startTdcOverall
  | stopTdcOverall
  /-- The resources of the UE are released. -/
  | releaseResources
  /-- Only the UE-associated signalling connection is released. -/
  | releaseSignalling
  | stopUserData
  | startForwarding (erabs : List ErabId)
  | pdcpRecovery
  /-- Forward the MeNB resource coordination information to the lower layers. -/
  | toLowerLayers (ul dl : Option Nat)
  /-- Start collecting the SCG information of the UE. -/
  | collectScgInformation
  /-- The requested modification or change is regarded as failed. -/
  | procedureFailed
  /-- The secondary X2-U bearer of an E-RAB is regarded as not set up. -/
  | secondaryBearerFailed (i : ErabId)
  /-- The reconfiguration requested by the en-gNB is regarded as not applied by the UE. -/
  | reconfigurationNotApplied
  | scgActivated (activate : Bool)
  | lowerLayerStatus (c : LowerLayerChange)
  | cpcExecuted
  | releaseErab (i : ErabId)
  /-- Use the PSCell history retrieval request (TS 37.340). -/
  | retrievePscellHistory
  /-- Take the list of PSCells prepared at the target en-gNB into account. -/
  | noteCpcList (l : Nat)
  deriving DecidableEq, Repr

/-- The result of a step. -/
abbrev SnReaction := SnUe × List SnOutput

/-- `TDCoverall` is stopped. -/
def SnUe.stopTimer (s : SnUe) : SnReaction :=
  match s.tdcOverall with
  | some _ => ({ s with tdcOverall := none }, [.stopTdcOverall])
  | none => (s, [])

/-- The E-RABs for which a secondary SgNB tunnel was offered without the MeNB tunnel. -/
def unsolicited (requested : List ErabToAdd) (admitted : List ErabAdmitted) : List ErabId :=
  (admitted.filter fun a => a.secondarySgNbDl.isSome &&
    requested.any (fun e => e.id == a.id && e.secondaryMeNbUl.isNone)).map (·.id)

/-- Resource coordination information is forwarded to the lower layers. -/
@[req "REQ-36423-8.7.4.2-006" "REQ-36423-8.7.6.2-021" "REQ-36423-8.7.7.2-015"]
def coordinationActions (ies : ContextIes) : List SnOutput :=
  if ies.ulCoordination.isSome || ies.dlCoordination.isSome then
    [.toLowerLayers ies.ulCoordination ies.dlCoordination]
  else []

/-- Receiving an addition request: admit it or reject it. `TDCoverall` starts with the
acknowledgement, except for a conditional configuration. -/
@[req "REQ-36423-8.7.4.2-073" "REQ-36423-8.7.4.2-062" "REQ-36423-8.7.4.2-036"]
def SnUe.onAddition (p : SnPolicy) (s : SnUe) (r : AdditionRequest) : SnReaction :=
  if s.context.isSome then (s, [])
  else match handleAddition p r with
    | .error c => (s, [.send (.additionReject c)])
    | .ok a =>
      let ctx : SnContext :=
        { ies := storeIes p.supports r.ies {}, ciphering := some a.ciphering,
          integrity := some a.integrity,
          sgnbUeId := stored (p.supports .sgnbUeId) r.sgnbUeId none }
      let timer := if r.conditional then none else some .addition
      ({ s with
          context := some ctx
          erabs := a.admitted.map (fun e => (e.id, e.config))
          tdcOverall := timer
          userData := true
          awaitingMeNbTunnel := unsolicited r.erabs a.admitted },
        (if p.supports .scgInformation then [.collectScgInformation] else []) ++
        (if timer.isSome then [.startTdcOverall] else []) ++
        (match a.scgActivationStatus with | some v => [.scgActivated v] | none => []) ++
        coordinationActions r.ies ++
        [.send (.additionAck (r.sgnbUeId.getD 0) a)])

/-- The E-RABs after an acknowledged modification. -/
def erabsAfter (erabs : List (ErabId × ResourceConfig)) (a : ModificationAck) :
    List (ErabId × ResourceConfig) :=
  let touched := a.released ++ a.modified.map (·.id) ++ a.added.map (·.id)
  erabs.filter (fun e => !touched.contains e.1) ++
    a.modified.map (fun m => (m.id, m.config)) ++ a.added.map (fun m => (m.id, m.config))

/-- Whether a modification request only carries what may follow a pending SgNB initiated
modification: a security key, forwarding addresses, measurement gap information, release and
add of the same bearer, or "SN triggered". -/
@[req "REQ-36423-8.7.7.2-036" "REQ-36423-8.7.7.2-037" "REQ-36423-8.7.7.2-038"
  "REQ-36423-8.7.7.2-039"]
def followsSnModification (r : ModificationRequest) : Bool :=
  r.snTriggered ||
    (r.toModify.isEmpty && r.toAdd.all (fun e => r.toRelease.contains e.id) &&
      r.capabilities.isNone && r.splitSrbs.isNone && r.releaseSplitSrbs.isNone &&
      !r.scgConfigQuery && r.lowerLayers.isNone && r.scgActivation.isNone &&
      r.cpcUpdate.isNone)

/-- An SN triggered modification request after an SgNB initiated modification. -/
@[req "REQ-36423-8.7.7.2-040"]
theorem snTriggered_follows (r : ModificationRequest) (h : r.snTriggered = true) :
    followsSnModification r = true := by
  simp [followsSnModification, h]

/-- "Release", "re-establish", "suspend" and "resume lower layers" are passed on (the actions
are those of TS 37.340). -/
@[req "REQ-36423-8.7.6.2-067" "REQ-36423-8.7.6.2-068" "REQ-36423-8.7.6.2-069"
  "REQ-36423-8.7.6.2-070"]
def lowerLayerActions (c : Option LowerLayerChange) : List SnOutput :=
  match c with
  | some c => [.lowerLayerStatus c]
  | none => []

/-- PSCell history retrieval, the CPC list update and the forwarding requested for released
E-RABs. -/
@[req "REQ-36423-8.7.6.2-032" "REQ-36423-8.7.6.2-077" "REQ-36423-8.7.6.2-082"]
def requestActions (supports : Feature → Bool) (r : ModificationRequest) : List SnOutput :=
  (if r.releaseForwarding.isEmpty then [] else [.startForwarding r.releaseForwarding]) ++
  (if r.pscellHistoryRetrieve && supports .ueHistoryFromUe then [.retrievePscellHistory]
    else []) ++
  (match r.cpcUpdate with
    | some l => if supports .cpac then [.noteCpcList l] else []
    | none => [])

/-- The actions that accompany an acknowledged modification; an `RLC Status` lets the en-gNB
trigger PDCP data recovery. -/
@[req "REQ-36423-8.7.6.2-059"]
def modificationActions (r : ModificationRequest) (a : ModificationAck) : List SnOutput :=
  (if r.rlcStatus then [.pdcpRecovery] else []) ++
  lowerLayerActions r.lowerLayers ++
  (match a.scgActivationStatus with | some v => [.scgActivated v] | none => [])

/-- The reaction to a modification request once no SgNB initiated modification stands in the
way. -/
@[req "REQ-36423-8.7.6.2-090"]
def SnUe.applyModification (p : SnPolicy) (s : SnUe) (ctx : SnContext)
    (r : ModificationRequest) : SnReaction :=
  match handleModification p r with
  | .error c => (s, [.send (.modificationReject c)])
  | .ok a =>
    let ctx' : SnContext :=
      { ies := storeIes p.supports r.ies ctx.ies,
        ciphering := (a.algorithms.map (·.1)).or ctx.ciphering,
        integrity := (a.algorithms.map (·.2)).or ctx.integrity,
        sgnbUeId := ctx.sgnbUeId }
    let report :=
      a.container && s.tdcOverall.isNone &&
        !(r.ies.choInformation.isSome || r.ies.cpacRequest.isSome)
    let s' :=
      { s with
        context := some ctx'
        erabs := erabsAfter s.erabs a
        tdcOverall := if report then some .modification else s.tdcOverall
        awaitingMeNbTunnel :=
          (s.awaitingMeNbTunnel.filter fun i =>
            !(r.toModify.any fun e => e.id == i && e.secondaryMeNbUl.isSome)) ++
          unsolicited r.toAdd a.added }
    (s', modificationActions r a ++ requestActions p.supports r ++ coordinationActions r.ies ++
      (if report then [.startTdcOverall] else []) ++ [.send (.modificationAck a)])

/-- A modification request: while an SgNB initiated modification is pending, anything other
than what may follow it makes that procedure fail, and the en-gNB continues with the MeNB
initiated modification. -/
@[req "REQ-36423-8.7.7.4-004"]
def SnUe.onModification (p : SnPolicy) (s : SnUe) (r : ModificationRequest) : SnReaction :=
  match s.context with
  | none => (s, [])
  | some ctx =>
    if s.releasing then
      (s, [.send (.modificationReject .messageNotCompatibleWithReceiverState)])
    else if s.tdcOverall = some .snModification ∧ followsSnModification r = false then
      let s' := { s with tdcOverall := none, awaitingRefusal := true, pendingRequired := none }
      let res := s'.applyModification p ctx r
      (res.1, .stopTdcOverall :: .procedureFailed :: res.2)
    else s.applyModification p ctx r

/-- An E-RAB offered for duplication whose MeNB tunnel never came is released when the
reconfiguration completes. -/
@[req "REQ-36423-8.7.4.4-007" "REQ-36423-8.7.6.4-008"]
def releaseUnanswered (s : SnUe) : SnReaction :=
  ({ s with erabs := s.erabs.filter (fun e => !s.awaitingMeNbTunnel.contains e.1)
            awaitingMeNbTunnel := [] },
    s.awaitingMeNbTunnel.map .releaseErab)

/-- `SGNB RECONFIGURATION COMPLETE` stops `TDCoverall` if it runs. -/
@[req "REQ-36423-8.7.4.2-074" "REQ-36423-8.7.5.2-004" "REQ-36423-8.7.6.2-091"]
def SnUe.onReconfigurationComplete (s : SnUe) : SnReaction :=
  let t := s.stopTimer
  let r := releaseUnanswered t.1
  (r.1, t.2 ++ r.2)

/-- The E-RABs for which the confirm lacks the secondary MeNB tunnel that the en-gNB needs. -/
@[req "REQ-36423-8.7.7.4-003"]
def missingSecondary (pending : List ErabId) (items : List ConfirmedModification) :
    List ErabId :=
  pending.filter fun i => !(items.any fun c => c.id == i && c.secondaryMeNbUl.isSome)

/-- The coordination information of a confirm updates the UE context. -/
@[req "REQ-36423-8.7.7.2-016" "REQ-36423-8.7.7.2-017" "REQ-36423-8.7.7.2-018"]
def confirmContext (p : SnPolicy) (ies : ContextIes) (ctx : SnContext) : SnContext :=
  { ctx with
    ies := { ctx.ies with
      ulCoordination := (coordinationValue ies ctx.ies).1
      dlCoordination := (coordinationValue ies ctx.ies).2
      coordinationAssistance := coordinationAssistanceValue p.supports ies ctx.ies } }

/-- `SGNB MODIFICATION CONFIRM` stops `TDCoverall`, and the en-gNB applies the modification it
asked for, as the MeNB did. -/
@[req "REQ-36423-8.7.7.2-014"]
def SnUe.onConfirm (p : SnPolicy) (s : SnUe) (items : List ConfirmedModification)
    (ies : ContextIes) : SnReaction :=
  if s.tdcOverall = some .snModification then
    ({ s with context := s.context.map (confirmContext p ies)
              erabs := (s.pendingRequired.map (requiredErabs s.erabs)).getD s.erabs
              pendingRequired := none
              tdcOverall := none, secondaryPending := [] },
      .stopTdcOverall ::
        (missingSecondary s.secondaryPending items).map .secondaryBearerFailed ++
        coordinationActions ies)
  else (s, [])

/-- A refusal ends the supervision of an SgNB initiated modification or change. -/
def SnUe.onRefuse (s : SnUe) (kind : Supervision) : SnReaction :=
  if s.tdcOverall = some kind then
    ({ s with tdcOverall := none, secondaryPending := [], pendingRequired := none },
      [.stopTdcOverall])
  else if s.awaitingRefusal ∧ kind = .snModification then
    ({ s with awaitingRefusal := false, pendingRequired := none }, [])
  else (s, [])

/-- `SGNB CHANGE CONFIRM`: stop the timer, stop providing user data and start forwarding. -/
@[req "REQ-36423-8.7.8.2-005"]
def SnUe.onChangeConfirm (s : SnUe) (c : ChangeConfirm) : SnReaction :=
  if s.tdcOverall = some .snChange then
    ({ s with tdcOverall := none, userData := false, releasing := true },
      .stopTdcOverall :: .stopUserData ::
        (if c.forwarding.isEmpty then [] else [.startForwarding c.forwarding]))
  else (s, [])

/-- A release request: ignored without a context, rejected if the en-gNB cannot confirm it,
otherwise user data stops and the request is acknowledged. -/
@[req "REQ-36423-8.7.9.2-001" "REQ-36423-8.7.9.2-005" "REQ-36423-8.7.9.3-001"
  "REQ-36423-8.7.9.4-001"]
def SnUe.onReleaseRequest (p : SnPolicy) (s : SnUe) (r : ReleaseRequest) : SnReaction :=
  match s.context with
  | none => (s, [])
  | some _ =>
    if !p.confirmsRelease then
      (s, [.send (.releaseRequestReject .unspecified r.sgnbUeId)])
    else
      let snStatus :=
        if r.contextKept && p.supports .snStatus then r.transferredToMeNB else []
      let release : SnOutput :=
        if r.contextKept && p.supports .contextKept then .releaseSignalling
        else .releaseResources
      let outputs :=
        [.stopUserData, release] ++
        (if r.forwarding.isEmpty then [] else [.startForwarding r.forwarding]) ++
        (if p.cpcTriggered then [.cpcExecuted] else []) ++
        [.send (.releaseRequestAck
          { sgnbUeId := r.sgnbUeId, snStatus, scgHistory := p.hasScgHistory })]
      ({ s with tdcOverall := none, userData := false, releasing := true,
                pendingRequired := none },
        (if s.tdcOverall.isSome then [.stopTdcOverall] else []) ++ outputs)

/-- The `UE CONTEXT RELEASE` releases the UE context at once, also right after a release
request. -/
@[req "REQ-36423-8.7.9.4-004"]
def SnUe.onContextRelease (s : SnUe) : SnReaction :=
  match s.context with
  | none => (s, [])
  | some _ => ({}, (if s.tdcOverall.isSome then [.stopTdcOverall] else []) ++ [.releaseResources])

/-- `SGNB RELEASE CONFIRM`: the en-gNB may forward data and stop providing user data. -/
@[req "REQ-36423-8.7.10.2-003"]
def SnUe.onReleaseConfirm (s : SnUe) (forwarding : List ErabId) : SnReaction :=
  if s.releasing then
    ({ s with userData := false },
      .stopUserData :: (if forwarding.isEmpty then [] else [.startForwarding forwarding]))
  else (s, [])

/-- Expiry of `TDCoverall`. After an addition or modification the reconfiguration is taken as
not applied and the SgNB initiated release starts; after an SgNB initiated modification or
change the procedure is failed and the en-gNB may release. -/
@[req "REQ-36423-8.7.4.4-008" "REQ-36423-8.7.6.4-009" "REQ-36423-8.7.7.4-001"
  "REQ-36423-8.7.8.4-001"]
def SnUe.onExpiry (p : SnPolicy) (s : SnUe) : SnReaction :=
  let release : SnOutput := .send (.releaseRequired { cause := .tDcOverallExpiry })
  match s.tdcOverall with
  | none => (s, [])
  | some .addition | some .modification =>
    ({ s with tdcOverall := none, releasing := true }, [.reconfigurationNotApplied, release])
  | some .snModification | some .snChange =>
    ({ s with tdcOverall := none, releasing := p.releasesOnFailure, secondaryPending := [],
              pendingRequired := none },
      .procedureFailed :: (if p.releasesOnFailure then [release] else []))

/-- The en-gNB starts a modification: `SGNB MODIFICATION REQUIRED` and `TDCoverall`. -/
@[req "REQ-36423-8.7.7.2-001"]
def SnUe.requireModification (p : SnPolicy) (s : SnUe) (q : ModificationRequired) :
    SnReaction :=
  let q := { q with rrcConfigIndication := q.rrcConfigIndication.or (appliedConfigIndication p) }
  if s.context.isSome && s.tdcOverall.isNone && !s.releasing then
    ({ s with tdcOverall := some .snModification,
              secondaryPending := (q.toModify.filter (·.secondarySgNbDl.isSome)).map (·.id),
              pendingRequired := some q },
      [.startTdcOverall, .send (.modificationRequired q)])
  else (s, [])

/-- The en-gNB asks for a change of SgNB: `SGNB CHANGE REQUIRED` and `TDCoverall`. -/
@[req "REQ-36423-8.7.8.2-001"]
def SnUe.requireChange (s : SnUe) (q : ChangeRequired) : SnReaction :=
  if s.context.isSome && s.tdcOverall.isNone && !s.releasing then
    ({ s with tdcOverall := some .snChange },
      [.startTdcOverall, .send (.changeRequired q)])
  else (s, [])

/-- The en-gNB starts a release: `SGNB RELEASE REQUIRED`. -/
def SnUe.requireRelease (s : SnUe) (r : ReleaseRequired) : SnReaction :=
  if s.context.isSome && !s.releasing then
    let t := s.stopTimer
    ({ t.1 with releasing := true, pendingRequired := none },
      t.2 ++ [.send (.releaseRequired r)])
  else (s, [])

/-- One step of the en-gNB. -/
def SnUe.step (p : SnPolicy) (s : SnUe) : SnEvent → SnReaction
  | .rx (.additionRequest r) => s.onAddition p r
  | .rx (.reconfigurationComplete _) => s.onReconfigurationComplete
  | .rx (.modificationRequest r) => s.onModification p r
  | .rx (.modificationConfirm items ies) => s.onConfirm p items ies
  | .rx (.modificationRefuse _) => s.onRefuse .snModification
  | .rx (.changeConfirm c) => s.onChangeConfirm c
  | .rx (.changeRefuse _) => s.onRefuse .snChange
  | .rx (.releaseRequest r) => s.onReleaseRequest p r
  | .rx (.releaseConfirm f) => s.onReleaseConfirm f
  | .rx .ueContextRelease => s.onContextRelease
  | .tdcOverallExpiry => s.onExpiry p
  | .startModification q => s.requireModification p q
  | .startChange q => s.requireChange q
  | .startRelease r => s.requireRelease r
  | .startCounterCheck =>
    (s, if s.context.isSome then [.send .counterCheckRequest] else [])
  | .reportActivity ue erabs =>
    (s, if s.context.isSome then [.send (.activityNotification ue erabs)] else [])

/-- The state reached from `s` by a sequence of events. -/
def SnUe.run (p : SnPolicy) (s : SnUe) (es : List SnEvent) : SnUe :=
  es.foldl (fun s e => (s.step p e).1) s

/-! ## Properties -/

/-- `TDCoverall` runs only while there is a UE context. -/
def SnUe.Inv (s : SnUe) : Prop := s.tdcOverall.isSome = true → s.context.isSome = true

theorem SnUe.init_inv : ({} : SnUe).Inv := by simp [SnUe.Inv]

theorem SnUe.inv_of_none (s : SnUe) (h : s.tdcOverall = none) : s.Inv := by
  simp [SnUe.Inv, h]

theorem SnUe.inv_of_context (s : SnUe) (h : s.context.isSome = true) : s.Inv := fun _ => h

theorem SnUe.stopTimer_inv (s : SnUe) (h : s.Inv) : s.stopTimer.1.Inv := by
  unfold stopTimer
  split
  · exact inv_of_none _ rfl
  · exact h

theorem SnUe.applyModification_inv (p : SnPolicy) (s : SnUe) (ctx : SnContext)
    (r : ModificationRequest) (h : s.context.isSome = true) :
    (s.applyModification p ctx r).1.Inv := by
  unfold applyModification
  split
  · exact inv_of_context _ h
  · exact inv_of_context _ rfl

/-- Every step keeps the invariant. -/
theorem SnUe.step_inv (p : SnPolicy) (s : SnUe) (e : SnEvent) (h : s.Inv) : (s.step p e).1.Inv := by
  cases e with
  | rx m =>
    cases m with
    | additionRequest r =>
      simp only [step, onAddition]
      split
      · exact h
      · split
        · exact h
        · exact inv_of_context _ rfl
    | reconfigurationComplete f =>
      have ht := stopTimer_inv s h
      intro hr
      exact ht hr
    | modificationRequest r =>
      simp only [step, onModification]
      split
      · exact h
      · rename_i ctx hc
        split
        · exact h
        · split
          · exact applyModification_inv p _ ctx r (by simp [hc])
          · exact applyModification_inv p _ ctx r (by simp [hc])
    | modificationConfirm items ies =>
      simp only [step, onConfirm]
      split
      · exact inv_of_none _ rfl
      · exact h
    | modificationRefuse c | changeRefuse c =>
      simp only [step, onRefuse]
      split
      · exact inv_of_none _ rfl
      · split
        · exact h
        · exact h
    | changeConfirm c =>
      simp only [step, onChangeConfirm]
      split
      · exact inv_of_none _ rfl
      · exact h
    | releaseRequest r =>
      simp only [step, onReleaseRequest]
      split
      · exact h
      · split
        · exact h
        · exact inv_of_none _ rfl
    | releaseConfirm f =>
      simp only [step, onReleaseConfirm]
      split
      · exact h
      · exact h
    | ueContextRelease =>
      simp only [step, onContextRelease]
      split
      · exact h
      · exact init_inv
  | tdcOverallExpiry =>
    simp only [step, onExpiry]
    split
    · exact h
    all_goals exact inv_of_none _ rfl
  | startModification q =>
    simp only [step, requireModification]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact inv_of_context _ hc.1.1
    · exact h
  | startChange q =>
    simp only [step, requireChange]
    split
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact inv_of_context _ hc.1.1
    · exact h
  | startRelease r =>
    simp only [step, requireRelease]
    split
    · refine fun ht => ?_
      unfold stopTimer at ht ⊢
      split at ht
      · cases ht
      · rename_i hn
        simp [hn] at ht
    · exact h
  | startCounterCheck => exact h
  | reportActivity ue erabs => exact h

/-- After any sequence of events, `TDCoverall` runs only while there is a UE context. -/
theorem SnUe.run_inv (p : SnPolicy) (es : List SnEvent) (s : SnUe) (h : s.Inv) :
    (s.run p es).Inv := by
  unfold run
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (step_inv p s e h)

/-- Without a UE context nothing but a new addition request gives the en-gNB one: after the UE
context is released, late messages and local events are ignored. -/
theorem SnUe.released_stays (p : SnPolicy) (s : SnUe) (e : SnEvent) (hi : s.Inv)
    (h : s.context = none) (he : ∀ r, e ≠ .rx (.additionRequest r)) :
    (s.step p e).1.context = none := by
  have ht : s.tdcOverall = none := by
    cases ht : s.tdcOverall with
    | none => rfl
    | some k =>
      have := hi (by simp [ht])
      simp [h] at this
  cases e with
  | rx m =>
    cases m with
    | additionRequest r => exact absurd rfl (he r)
    | reconfigurationComplete f =>
      simp [step, onReconfigurationComplete, releaseUnanswered, stopTimer, ht, h]
    | modificationRequest r => simp [step, onModification, h]
    | modificationConfirm items ies => simp [step, onConfirm, ht, h]
    | modificationRefuse c | changeRefuse c =>
      simp only [step, onRefuse, ht, reduceCtorEq, ite_false]
      split
      all_goals exact h
    | changeConfirm c => simp [step, onChangeConfirm, ht, h]
    | releaseRequest r => simp [step, onReleaseRequest, h]
    | releaseConfirm f =>
      simp only [step, onReleaseConfirm]
      split
      all_goals exact h
    | ueContextRelease => simp [step, onContextRelease, h]
  | tdcOverallExpiry => simp [step, onExpiry, ht, h]
  | startModification q => simp [step, requireModification, h]
  | startChange q => simp [step, requireChange, h]
  | startRelease r => simp [step, requireRelease, h]
  | startCounterCheck => exact h
  | reportActivity ue erabs => exact h

/-- The same for any sequence of events without an addition request. -/
theorem SnUe.released_forever (p : SnPolicy) (es : List SnEvent) (s : SnUe) (hi : s.Inv)
    (h : s.context = none) (he : ∀ r, .rx (.additionRequest r) ∉ es) :
    (s.run p es).context = none := by
  unfold run
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    refine ih _ (step_inv p s e hi) (released_stays p s e hi h fun r hr => ?_) fun r hr => ?_
    · exact he r (by simp [hr])
    · exact he r (List.mem_cons_of_mem _ hr)

/-- A release request for a context that does not exist is ignored. -/
@[req "REQ-36423-8.7.9.4-001"]
theorem release_without_context (p : SnPolicy) (s : SnUe) (r : ReleaseRequest)
    (h : s.context = none) : s.step p (.rx (.releaseRequest r)) = (s, []) := by
  simp [SnUe.step, SnUe.onReleaseRequest, h]

/-- After a confirmed release request the en-gNB provides no user data. -/
@[req "REQ-36423-8.7.9.2-001"]
theorem release_stops_data (p : SnPolicy) (s : SnUe) (r : ReleaseRequest) (ctx : SnContext)
    (h : s.context = some ctx) (hc : p.confirmsRelease = true) :
    (s.step p (.rx (.releaseRequest r))).1.userData = false ∧
      .stopUserData ∈ (s.step p (.rx (.releaseRequest r))).2 := by
  simp [SnUe.step, SnUe.onReleaseRequest, h, hc]

/-- Forwarding tunnels in the release request make the en-gNB forward the data. -/
@[req "REQ-36423-8.7.9.2-003"]
theorem release_forwards (p : SnPolicy) (s : SnUe) (r : ReleaseRequest) (ctx : SnContext)
    (h : s.context = some ctx) (hc : p.confirmsRelease = true) (hf : r.forwarding ≠ []) :
    .startForwarding r.forwarding ∈ (s.step p (.rx (.releaseRequest r))).2 := by
  simp [SnUe.step, SnUe.onReleaseRequest, h, hc, hf]

/-- With "UE context kept" the en-gNB releases only the signalling connection and reports the
SN status of the E-RABs transferred to the MeNB; a triggered CPC is taken as executed. -/
@[req "REQ-36423-8.7.9.2-004" "REQ-36423-8.7.9.2-009" "REQ-36423-8.7.9.2-010"]
theorem release_context_kept (p : SnPolicy) (s : SnUe) (r : ReleaseRequest) (ctx : SnContext)
    (h : s.context = some ctx) (hc : p.confirmsRelease = true) (hk : r.contextKept = true)
    (hs : p.supports .contextKept = true) (hn : p.supports .snStatus = true)
    (hcpc : p.cpcTriggered = true) :
    .releaseSignalling ∈ (s.step p (.rx (.releaseRequest r))).2 ∧
      .cpcExecuted ∈ (s.step p (.rx (.releaseRequest r))).2 ∧
      .send (.releaseRequestAck
        { sgnbUeId := r.sgnbUeId, snStatus := r.transferredToMeNB,
          scgHistory := p.hasScgHistory }) ∈ (s.step p (.rx (.releaseRequest r))).2 := by
  simp [SnUe.step, SnUe.onReleaseRequest, h, hc, hk, hs, hn, hcpc]

/-- `SGNB RECONFIGURATION COMPLETE` leaves no `TDCoverall` running. -/
theorem complete_stops_timer (p : SnPolicy) (s : SnUe) (f : Option Cause) :
    (s.step p (.rx (.reconfigurationComplete f))).1.tdcOverall = none := by
  cases h : s.tdcOverall <;>
    simp [SnUe.step, SnUe.onReconfigurationComplete, releaseUnanswered, SnUe.stopTimer, h]

end FiveGLean.TS36423.EnDc
