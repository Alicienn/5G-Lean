/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.SgNB

/-!
# The MeNB side of one UE's EN-DC procedures (TS 36.423 clause 8.7)

`MnUe.step` is the reaction of the MeNB to a message of the en-gNB, to the expiry of
`TDCprep`, to the outcome of the RRC reconfiguration of the UE, or to its own decisions
(adding, modifying or releasing the SgNB, starting a handover). What is implementation
dependent is the `MnPolicy` and the local events.
-/

namespace FiveGLean.TS36423.EnDc

/-- The choices of a MeNB that the specification leaves open. -/
structure MnPolicy where
  supports : Feature → Bool := fun _ => true
  /-- The MeNB can perform the modification the en-gNB requires. -/
  canPerform : ModificationRequired → Bool := fun _ => true
  /-- The modification the MeNB sends when it needs to give further information. -/
  furtherInformation : ModificationRequired → Option ModificationRequest := fun _ => none
  canChange : ChangeRequired → Bool := fun _ => true
  changeForwarding : ChangeRequired → List ErabId := fun _ => []
  secondaryTunnel : ErabId → Tunnel := fun i => i.val
  performsCounterCheck : Bool := true
  /-- Release the SgNB when its procedure fails (`TDCprep` of a modification, a failed
  required modification). -/
  releasesOnFailure : Bool := true
  /-- Trigger the UE context release when a release request gets no confirmation. -/
  releasesContextOnReject : Bool := false

/-- The MeNB's state for one UE. -/
structure MnUe where
  /-- `SgNB UE X2AP ID`, once obtained from the en-gNB. -/
  sgnbUeId : Option Nat := none
  /-- The SgNB has been added. -/
  added : Bool := false
  /-- E-RABs whose configuration the en-gNB acknowledged. -/
  erabs : List (ErabId × ResourceConfig) := []
  /-- The E-RABs of the pending request, for the duplication rules. -/
  requested : List ErabToAdd := []
  /-- The procedure `TDCprep` supervises. -/
  tdcPrep : Option Supervision := none
  /-- "Prepared SgNB Modification". -/
  prepared : Bool := false
  /-- The MeNB has initiated a handover. -/
  handover : Bool := false
  /-- A release was requested and not yet confirmed. -/
  releasing : Bool := false
  /-- Counting the time since the secondary node release. -/
  releaseClock : Bool := false
  coordination : SnCoordination := {}
  location : Option Nat := none
  sourceForwardingIp : Option Nat := none
  deriving DecidableEq, Repr

/-- An input of the MeNB. -/
inductive MnEvent where
  | addSn (r : AdditionRequest)
  | modifySn (r : ModificationRequest)
  | rx (m : SnToMn)
  | tdcPrepExpiry
  /-- The outcome of the RRC connection reconfiguration of the UE. -/
  | reconfigurationResult (failure : Option Cause)
  | releaseSn (r : ReleaseRequest)
  | releaseUeContext
  | handoverStarted
  | handoverEnded
  deriving DecidableEq, Repr

/-- An action of the MeNB. -/
inductive MnOutput where
  | send (m : MnToSn)
  | startTdcPrep
  | stopTdcPrep
  /-- Reconfigure the UE with the container of the en-gNB (RRC connection
  reconfiguration). -/
  | reconfigureUe
  | releaseDuplication (i : ErabId)
  /-- Use the tunnel of the en-gNB as the UL X2-U address of an E-RAB. -/
  | useUlX2U (i : ErabId) (t : Tunnel)
  /-- Set DSCP and flow label of downlink packets of an E-RAB. -/
  | setMarking (i : ErabId) (v : Nat)
  | pdcpRecovery
  | rrcCounterCheck
  | startReleaseClock
  /-- Use the SgNB to MeNB container for a delta configuration. -/
  | deltaConfiguration
  | updatePscellHistory (h : Nat)
  /-- The SCG resources are removed. -/
  | scgRemoved
  /-- The SCG configuration of the container has already been applied in the UE and must not
  be forwarded to it. -/
  | doNotForwardContainer
  | noteScgReconfiguration (activate : Bool)
  | noteCpacInformation
  | noteCgCandidates
  /-- MCG link failure detected at the UE (fast MCG recovery). -/
  | mcgFailureDetected
  | procedureFailed
  /-- The resources of the UE at the en-gNB are regarded as released. -/
  | resourcesReleased
  | ueContextRelease
  /-- The target en-gNB(s) of a change are released. -/
  | releaseTargets
  | forwardToTarget (p : Nat)
  /-- Apply a new MCG UL configuration, assign a new DRB ID, take an LCID into account. -/
  | applyUlConfiguration (i : ErabId) (v : Nat)
  | assignDrbId (i : ErabId)
  | useLcid (i : ErabId) (v : Nat)
  deriving DecidableEq, Repr

/-- The result of a step. -/
abbrev MnReaction := MnUe × List MnOutput

/-! ## The content of the request messages -/

/-- What the MeNB knows of the UE and puts into the request. -/
structure MnUeContext where
  traceActivation : Option Nat := none
  managementMdtAllowed : Option Bool := none
  managementMdtPlmnList : Option Nat := none
  deriving DecidableEq, Repr

/-- The IEs that the MeNB includes because they are in its UE context. -/
@[req "REQ-36423-8.7.4.2-043" "REQ-36423-8.7.4.2-047"]
def contextIesOfMeNB (supportsMdt : Bool) (c : MnUeContext) (ies : ContextIes) : ContextIes :=
  { ies with
    traceActivation := c.traceActivation.or ies.traceActivation
    managementMdtAllowed :=
      if supportsMdt then c.managementMdtAllowed.or ies.managementMdtAllowed
      else ies.managementMdtAllowed
    managementMdtPlmnList :=
      if supportsMdt then c.managementMdtPlmnList.or ies.managementMdtPlmnList
      else ies.managementMdtPlmnList }

/-- A previously received trace activation is in the request. -/
@[req "REQ-36423-8.7.4.2-043"]
theorem trace_included (s : Bool) (c : MnUeContext) (ies : ContextIes) (t : Nat)
    (h : c.traceActivation = some t) :
    (contextIesOfMeNB s c ies).traceActivation = some t := by
  simp [contextIesOfMeNB, h]

/-! ## PDCP duplication -/

/-- E-RABs for which the MeNB asked for duplication and the en-gNB gave no secondary tunnel:
duplication was not configured and its resources are released. -/
@[req "REQ-36423-8.7.4.4-006" "REQ-36423-8.7.6.4-007"]
def unconfiguredDuplication (requested : List ErabToAdd) (admitted : List ErabAdmitted) :
    List ErabId :=
  (requested.filter fun e => e.secondaryMeNbUl.isSome &&
    !(admitted.any fun a => a.id == e.id && a.secondarySgNbDl.isSome)).map (·.id)

/-- E-RABs for which the en-gNB offered a secondary tunnel that the MeNB did not ask for: the
MeNB has to run the SgNB modification to give its secondary tunnel. -/
@[req "REQ-36423-8.7.4.2-072" "REQ-36423-8.7.6.2-089"]
def missingMeNbTunnel (requested : List ErabToAdd) (admitted : List ErabAdmitted) :
    List ErabId :=
  unsolicited requested admitted

/-- The modification request that provides the secondary MeNB tunnels. -/
def duplicationModification (p : MnPolicy) (admitted : List ErabAdmitted)
    (ids : List ErabId) : ModificationRequest :=
  { toModify := (admitted.filter fun a => ids.contains a.id).map fun a =>
      { id := a.id, config := a.config, secondaryMeNbUl := some (p.secondaryTunnel a.id) } }

/-! ## Acknowledgements -/

/-- Coordination information received from the en-gNB stays valid until a new update. -/
@[req "REQ-36423-8.7.4.2-033" "REQ-36423-8.7.4.2-034" "REQ-36423-8.7.6.2-049"
  "REQ-36423-8.7.6.2-050"]
def mergeCoordination (new : Option SnCoordination) (old : SnCoordination) : SnCoordination :=
  match new with
  | none => old
  | some n =>
    { ul := newer n.ul old.ul, dl := newer n.dl old.dl,
      assistance := newer n.assistance old.assistance }

/-- The coordination information and, if supported, the coordination assistance information
of an en-gNB are used for resource coordination. -/
@[req "REQ-36423-8.7.4.2-032" "REQ-36423-8.7.4.2-035" "REQ-36423-8.7.6.2-048"
  "REQ-36423-8.7.6.2-051"]
def usedCoordination (p : MnPolicy) (new : Option SnCoordination) (old : SnCoordination) :
    SnCoordination :=
  mergeCoordination
    (new.map fun c =>
      { c with assistance := if p.supports .coordinationAssistance then c.assistance else none })
    old

/-- The MeNB uses the SgNB tunnel at PDCP as the UL X2-U address. -/
@[req "REQ-36423-8.7.4.2-024" "REQ-36423-8.7.4.2-053" "REQ-36423-8.7.6.2-076"]
def tunnelActions (admitted : List ErabAdmitted) : List MnOutput :=
  admitted.flatMap fun a =>
    (match a.sgNbUlAtPdcp with | some t => [.useUlX2U a.id t] | none => []) ++
    (match a.qosMapping with | some v => [.setMarking a.id v] | none => [])

/-- The location information and the source DL forwarding IP address of an acknowledgement
are stored. -/
@[req "REQ-36423-8.7.4.2-042" "REQ-36423-8.7.4.2-061" "REQ-36423-8.7.6.2-066"
  "REQ-36423-8.7.6.2-088"]
def storeAcknowledged (p : MnPolicy) (location forwardingIp : Option Nat) (s : MnUe) : MnUe :=
  { s with
    location := newer location s.location
    sourceForwardingIp :=
      stored (p.supports .sourceDlForwardingIp) forwardingIp s.sourceForwardingIp }

/-- The `CG-CandidateList` of the container is used for CPAC if supported. -/
@[req "REQ-36423-8.7.4.2-070" "REQ-36423-8.7.6.2-085" "REQ-36423-8.7.7.2-029"]
def cgCandidateActions (p : MnPolicy) (included : Bool) : List MnOutput :=
  if included && p.supports .cpac then [.noteCgCandidates] else []

/-- After an acknowledgement, the secondary MeNB tunnels that the en-gNB needs are sent with
a MeNB initiated SgNB modification, which starts `TDCprep`. -/
def provideTunnels (p : MnPolicy) (admitted : List ErabAdmitted) (s : MnUe) : MnReaction :=
  let ids := missingMeNbTunnel s.requested admitted
  if ids.isEmpty then (s, [])
  else
    ({ s with tdcPrep := some .modification, requested := [] },
      [.startTdcPrep, .send (.modificationRequest (duplicationModification p admitted ids))])

/-! ## Reactions -/

/-- A release ends whatever preparation is pending: `TDCprep` is stopped and a late answer of
the en-gNB is not taken. -/
def MnUe.abortPreparation (s : MnUe) : MnReaction :=
  match s.tdcPrep with
  | some _ => ({ s with tdcPrep := none, requested := [] }, [.stopTdcPrep])
  | none => (s, [])

/-- Adding an SgNB: `SGNB ADDITION REQUEST` and `TDCprep`. -/
@[req "REQ-36423-8.7.4.2-001"]
def MnUe.onAdd (s : MnUe) (r : AdditionRequest) : MnReaction :=
  if !s.added && s.tdcPrep.isNone then
    ({ s with tdcPrep := some .addition, requested := r.erabs, releasing := false,
              sgnbUeId := none, erabs := [], prepared := false },
      [.startTdcPrep, .send (.additionRequest r)])
  else (s, [])

/-- Modifying the SgNB: `SGNB MODIFICATION REQUEST` and `TDCprep`. -/
@[req "REQ-36423-8.7.6.2-001"]
def MnUe.onModify (s : MnUe) (r : ModificationRequest) : MnReaction :=
  if s.added && s.tdcPrep.isNone && !s.releasing then
    ({ s with tdcPrep := some .modification, requested := r.toAdd },
      [.startTdcPrep, .send (.modificationRequest r)])
  else (s, [])

/-- The E-RAB configurations of an addition acknowledgement. -/
def additionConfigs (a : AdditionAck) : List (ErabId × ResourceConfig) :=
  a.admitted.map fun e => (e.id, e.config)

/-- `SGNB ADDITION REQUEST ACKNOWLEDGE`: stop `TDCprep`, keep the en-gNB's information,
handle the duplication rules and reconfigure the UE. -/
@[req "REQ-36423-8.7.4.2-031"]
def MnUe.onAdditionAck (p : MnPolicy) (s : MnUe) (id : Nat) (a : AdditionAck) : MnReaction :=
  if s.tdcPrep = some .addition then
    let s' := storeAcknowledged p a.locationInformation a.sourceForwardingIp
      { s with
        sgnbUeId := some id
        added := true
        tdcPrep := none
        erabs := additionConfigs a
        coordination := usedCoordination p a.coordination s.coordination }
    let t := provideTunnels p a.admitted s'
    (t.1, [.stopTdcPrep] ++ tunnelActions a.admitted ++
      (unconfiguredDuplication s.requested a.admitted).map .releaseDuplication ++
      cgCandidateActions p a.cgCandidateList ++ [.reconfigureUe] ++ t.2)
  else (s, [])

/-- A rejected addition ends the preparation. -/
def MnUe.onAdditionReject (s : MnUe) : MnReaction :=
  if s.tdcPrep = some .addition then
    ({ s with tdcPrep := none, requested := [] }, [.stopTdcPrep, .procedureFailed])
  else (s, [])

/-- The E-RABs after an acknowledged modification. -/
def mnErabsAfter (s : MnUe) (a : ModificationAck) : List (ErabId × ResourceConfig) :=
  erabsAfter s.erabs a

/-- `SGNB MODIFICATION REQUEST ACKNOWLEDGE`: stop `TDCprep`; with a container the MeNB has a
Prepared SgNB Modification and reconfigures the UE; `RLC Status` allows PDCP data
recovery. -/
@[req "REQ-36423-8.7.6.2-052" "REQ-36423-8.7.6.2-063"]
def MnUe.onModificationAck (p : MnPolicy) (s : MnUe) (a : ModificationAck) : MnReaction :=
  if s.tdcPrep = some .modification then
    let s' := storeAcknowledged p a.locationInformation a.sourceForwardingIp
      { s with
        tdcPrep := none
        prepared := a.container
        erabs := mnErabsAfter s a
        coordination := usedCoordination p a.coordination s.coordination }
    let t := provideTunnels p a.added s'
    (t.1, [.stopTdcPrep] ++ tunnelActions a.added ++
      (unconfiguredDuplication s.requested a.added).map .releaseDuplication ++
      cgCandidateActions p a.cgCandidateList ++
      (if a.rlcStatus then [.pdcpRecovery] else []) ++
      (if a.container then [.reconfigureUe] else []) ++ t.2)
  else (s, [])

/-- A rejected modification ends the preparation. -/
def MnUe.onModificationReject (s : MnUe) : MnReaction :=
  if s.tdcPrep = some .modification then
    ({ s with tdcPrep := none, requested := [] }, [.stopTdcPrep, .procedureFailed])
  else (s, [])

/-! ## The SgNB initiated procedures -/

/-- Why the MeNB refuses an SgNB initiated modification before looking at its content. A MeNB
that has released the SgNB, or is releasing it, has nothing left to modify. -/
def refusalBeforeContent (s : MnUe) : Option Cause :=
  if s.tdcPrep.isSome then some .messageNotCompatibleWithReceiverState
  else if s.prepared then some .messageNotCompatibleWithReceiverState
  else if s.handover then some .procedureCancelled
  else if !s.added || s.releasing then some .messageNotCompatibleWithReceiverState
  else none

/-- A pending or prepared MeNB initiated modification, or a handover, refuses the SgNB
initiated modification. -/
@[req "REQ-36423-8.7.6.4-010" "REQ-36423-8.7.6.4-011" "REQ-36423-8.7.7.4-005"]
theorem refusalBeforeContent_isSome (s : MnUe) :
    (refusalBeforeContent s).isSome =
      (s.tdcPrep.isSome || s.prepared || s.handover || !s.added || s.releasing) := by
  unfold refusalBeforeContent
  cases s.tdcPrep <;> cases s.prepared <;> cases s.handover <;> cases s.added <;>
    cases s.releasing <;> simp

/-- Whether an E-RAB to be released is not known at the MeNB. -/
@[req "REQ-36423-8.7.7.4-002"]
def releasesUnknown (s : MnUe) (q : ModificationRequired) : Bool :=
  q.toRelease.any fun i => !(s.erabs.any fun e => e.1 == i)

/-- The `E-RABs Admitted To Be Modified List` of the confirm: only the E-RABs for which the
MeNB gives its secondary tunnel, each with the `EN-DC Resource Configuration` of the required
message. -/
@[req "REQ-36423-8.7.7.2-012" "REQ-36423-8.7.7.2-019" "REQ-36423-8.7.7.2-022"
  "REQ-36423-8.7.7.2-023"]
def confirmedItems (p : MnPolicy) (q : ModificationRequired) : List ConfirmedModification :=
  (q.toModify.filter (·.secondarySgNbDl.isSome)).map fun m =>
    { id := m.id, config := m.config, secondaryMeNbUl := some (p.secondaryTunnel m.id) }

/-- With no SCG resources on any E-RAB of the UE the SCG resources are removed. -/
@[req "REQ-36423-8.7.7.2-013"]
def scgResourcesRemoved (erabs : List (ErabId × ResourceConfig)) : Bool :=
  erabs.all fun e => !e.2.scgResources

/-- The location and the coordination information of a required modification are stored. -/
@[req "REQ-36423-8.7.7.2-024" "REQ-36423-8.7.7.2-008" "REQ-36423-8.7.7.2-009"
  "REQ-36423-8.7.7.2-007"]
def storeRequired (p : MnPolicy) (q : ModificationRequired) (s : MnUe) : MnUe :=
  { s with
    location := newer q.location s.location
    coordination := usedCoordination p q.coordination s.coordination }

/-- A new MCG UL configuration, a request for a new DRB ID and an LCID of a required
modification. -/
@[req "REQ-36423-8.7.7.2-003" "REQ-36423-8.7.7.2-004" "REQ-36423-8.7.7.2-020"]
def requiredBearerActions (q : ModificationRequired) : List MnOutput :=
  q.toModify.flatMap fun m =>
    (match m.ulConfiguration with | some v => [.applyUlConfiguration m.id v] | none => []) ++
    (if m.newDrbIdRequest then [.assignDrbId m.id] else []) ++
    (match m.lcid with | some v => [.useLcid m.id v] | none => [])

/-- What the MeNB does with the information of a required modification: RLC status, QoS
mapping, PSCell history and SCG activation request. -/
@[req "REQ-36423-8.7.7.2-021" "REQ-36423-8.7.7.2-025" "REQ-36423-8.7.7.2-026"
  "REQ-36423-8.7.7.2-027"]
def requiredActions (p : MnPolicy) (q : ModificationRequired) : List MnOutput :=
  (if q.rlcStatus then [.pdcpRecovery] else []) ++
  (q.toModify.flatMap fun m =>
    match m.qosMapping with | some v => [.setMarking m.id v] | none => []) ++
  (match q.scgHistory with
    | some h => if p.supports .ueHistoryFromUe then [.updatePscellHistory h] else []
    | none => []) ++
  (match q.scgActivation with
    | some a => if p.supports .scgActivation then [.noteScgReconfiguration a] else []
    | none => [])

/-- The `SCG Reconfiguration Notification`: whether the container may still be forwarded to
the UE. -/
@[req "REQ-36423-8.7.7.2-031" "REQ-36423-8.7.7.2-032" "REQ-36423-8.7.7.2-033"
  "REQ-36423-8.7.7.2-034"]
def alreadyApplied (n : Option ScgReconfigurationNotification) (container : Bool) : Bool :=
  container && (n == some .executed || n == some .executedDeleted)

/-- A "deleted" notification: the container still has to be delivered to the UE. -/
@[req "REQ-36423-8.7.7.2-035" "REQ-36423-8.7.7.2-030"]
theorem deleted_is_forwarded (c : Bool) : alreadyApplied (some .deleted) c = false := by
  cases c <;> rfl

/-- The container handling and the CPAC information of a confirmed modification. -/
@[req "REQ-36423-8.7.7.2-028"]
def containerActions (p : MnPolicy) (q : ModificationRequired) : List MnOutput :=
  (if alreadyApplied q.notification q.container then [.doNotForwardContainer]
    else if q.container then [.reconfigureUe] else []) ++
  (if q.cpacInformation && p.supports .cpac then [.noteCpacInformation] else []) ++
  cgCandidateActions p q.cgCandidateList

/-- The reaction to `SGNB MODIFICATION REQUIRED`: refuse, ask for more with a modification
request, or confirm. -/
@[req "REQ-36423-8.7.7.2-005" "REQ-36423-8.7.7.3-001" "REQ-36423-8.7.6.2-093"]
def MnUe.onRequired (p : MnPolicy) (s : MnUe) (q : ModificationRequired) : MnReaction :=
  let s := storeRequired p q s
  match refusalBeforeContent s with
  | some c => (s, [.send (.modificationRefuse c)])
  | none =>
    if releasesUnknown s q then
      ({ s with releasing := p.releasesOnFailure },
        [.send (.modificationRefuse .unspecified), .procedureFailed] ++
          (if p.releasesOnFailure then
            [.send (.releaseRequest { sgnbUeId := s.sgnbUeId })] else []))
    else if !p.canPerform q then (s, [.send (.modificationRefuse .unspecified)])
    else match p.furtherInformation q with
      | some r => ({ s with tdcPrep := some .modification, requested := r.toAdd },
          [.startTdcPrep, .send (.modificationRequest r)])
      | none =>
        let erabs := requiredErabs s.erabs q
        ({ s with erabs := erabs },
          (if scgResourcesRemoved erabs then [.scgRemoved] else []) ++
          requiredActions p q ++ requiredBearerActions q ++ containerActions p q ++
          [.send (.modificationConfirm (confirmedItems p q) {})])

/-- What the MeNB does with the SCG history and the estimated arrival probability of a change
that it accepts, and with a cancellation of all the prepared PSCells. -/
@[req "REQ-36423-8.7.8.2-006" "REQ-36423-8.7.8.2-007" "REQ-36423-8.7.8.2-009"]
def changeActions (p : MnPolicy) (q : ChangeRequired) : List MnOutput :=
  (match q.scgHistory with
    | some h => if p.supports .ueHistoryFromUe then [.updatePscellHistory h] else []
    | none => []) ++
  (match q.estimatedArrivalProbability with
    | some v => if p.supports .cpac then [.forwardToTarget v] else []
    | none => [])

/-- The content of the confirm: forwarding, the CPAC confirmation and, with several target
en-gNBs, their additional forwarding tunnels. -/
@[req "REQ-36423-8.7.8.2-004" "REQ-36423-8.7.8.2-008" "REQ-36423-8.7.8.2-010"]
def changeConfirmContent (p : MnPolicy) (q : ChangeRequired) : ChangeConfirm :=
  { forwarding := p.changeForwarding q, cpcConfirm := q.cpcRequired,
    additionalForwarding := q.multipleTargets }

/-- The reaction to `SGNB CHANGE REQUIRED`: refuse during a handover or when the change cannot
be done, otherwise confirm; a cancellation of all prepared PSCells releases the targets. -/
@[req "REQ-36423-8.7.8.2-003" "REQ-36423-8.7.8.3-001" "REQ-36423-8.7.8.4-002"
  "REQ-36423-8.7.8.2-011"]
def MnUe.onChangeRequired (p : MnPolicy) (s : MnUe) (q : ChangeRequired) : MnReaction :=
  if s.handover then (s, [.send (.changeRefuse .procedureCancelled)])
  else if !s.added || s.releasing then
    (s, [.send (.changeRefuse .messageNotCompatibleWithReceiverState)])
  else if !p.canChange q then (s, [.send (.changeRefuse .unspecified)])
  else
    let t := s.abortPreparation
    ({ t.1 with added := false, erabs := [], prepared := false, sgnbUeId := none,
                releaseClock := true },
      t.2 ++ changeActions p q ++
      (if q.cancelsPrepared && p.supports .cpac then [.releaseTargets] else []) ++
      [.send (.changeConfirm (changeConfirmContent p q))])

/-- The answer to `SGNB RELEASE REQUIRED`: confirm, have the UE release the SCG
(TS 37.340 clause 10.4.1), use the container for a delta
configuration, start counting the time since the release and keep the PSCell history. -/
@[req "REQ-36423-8.7.10.2-001" "REQ-36423-8.7.10.2-002" "REQ-36423-8.7.10.2-004"
  "REQ-36423-8.7.10.2-005"]
def MnUe.onReleaseRequired (p : MnPolicy) (s : MnUe) (r : ReleaseRequired) : MnReaction :=
  let t := s.abortPreparation
  ({ t.1 with added := false, erabs := [], prepared := false, releasing := false,
              sgnbUeId := none, releaseClock := true },
    t.2 ++ (if r.container then [.deltaConfiguration] else []) ++
    (if r.scgHistory && p.supports .ueHistoryFromUe then [.updatePscellHistory 0] else []) ++
    (if s.added then [.reconfigureUe] else []) ++
    [.startReleaseClock, .send (.releaseConfirm (s.erabs.map (·.1))), .send .ueContextRelease])

/-- A release request: the `SgNB UE X2AP ID` is included when it has been obtained; without it
the resources at the en-gNB are regarded as released. -/
@[req "REQ-36423-8.7.9.2-002" "REQ-36423-8.7.9.4-002"]
def MnUe.onReleaseSn (s : MnUe) (r : ReleaseRequest) : MnReaction :=
  let r := { r with sgnbUeId := s.sgnbUeId }
  let t := s.abortPreparation
  ({ t.1 with releasing := true, prepared := false },
    t.2 ++ [.send (.releaseRequest r)] ++
      (if s.sgnbUeId.isNone then [.resourcesReleased] else []))

/-- A release acknowledgement: without an `SgNB UE X2AP ID` in the request the received one is
ignored; the MeNB starts counting the time since the release and, if the SgNB had been added,
has the UE release the SCG (TS 37.340 clause 10.4.1). -/
@[req "REQ-36423-8.7.9.2-006" "REQ-36423-8.7.9.2-007" "REQ-36423-8.7.9.2-008"]
def MnUe.onReleaseAck (p : MnPolicy) (s : MnUe) (a : ReleaseRequestAck) : MnReaction :=
  if s.releasing then
    ({ s with releasing := false, added := false, erabs := [], sgnbUeId := none,
              releaseClock := true },
      (if a.scgHistory && p.supports .ueHistoryFromUe then [.updatePscellHistory 0] else []) ++
      (if s.added then [.reconfigureUe] else []) ++
      [.startReleaseClock, .resourcesReleased, .send .ueContextRelease])
  else (s, [])

/-- A release rejection: the received ID is ignored if none was sent, and the MeNB may trigger
the UE context release. -/
@[req "REQ-36423-8.7.9.3-002" "REQ-36423-8.7.9.4-003"]
def MnUe.onReleaseReject (p : MnPolicy) (s : MnUe) : MnReaction :=
  if !s.releasing then (s, [])
  else if p.releasesContextOnReject then
    ({ s with releasing := false, added := false, erabs := [], prepared := false,
              sgnbUeId := none },
      (if s.added then [.reconfigureUe] else []) ++
        [.ueContextRelease, .send .ueContextRelease])
  else ({ s with releasing := false }, [])

/-- The MeNB releases the UE context at the en-gNB after a failed preparation. -/
def releaseAfterFailure (s : MnUe) : List MnOutput :=
  [.send (.releaseRequest { cause := .tDcPrepExpiry, sgnbUeId := s.sgnbUeId })]

/-- Expiry of `TDCprep`: the preparation has failed. After an addition the MeNB triggers the
release; after a modification it releases the UE context at the en-gNB. -/
@[req "REQ-36423-8.7.4.4-009" "REQ-36423-8.7.6.4-006" "REQ-36423-8.7.6.4-012"]
def MnUe.onTdcPrepExpiry (s : MnUe) : MnReaction :=
  match s.tdcPrep with
  | none => (s, [])
  | some _ =>
    ({ s with tdcPrep := none, requested := [], releasing := true },
      .procedureFailed :: releaseAfterFailure s)

/-- The MeNB tells the en-gNB the outcome of the reconfiguration, with a cause when it failed. -/
@[req "REQ-36423-8.7.5.2-003"]
def MnUe.onReconfigurationResult (s : MnUe) (failure : Option Cause) : MnReaction :=
  if s.added then ({ s with prepared := false }, [.send (.reconfigurationComplete failure)])
  else (s, [])

/-- The counter check of the en-gNB: the MeNB may run the RRC counter check procedure. -/
@[req "REQ-36423-8.7.11.2-001"]
def MnUe.onCounterCheck (p : MnPolicy) (s : MnUe) : MnReaction :=
  (s, if p.performsCounterCheck && s.added then [.rrcCounterCheck] else [])

/-- One step of the MeNB. -/
def MnUe.step (p : MnPolicy) (s : MnUe) : MnEvent → MnReaction
  | .addSn r => s.onAdd r
  | .modifySn r => s.onModify r
  | .rx (.additionAck id a) => s.onAdditionAck p id a
  | .rx (.additionReject _) => s.onAdditionReject
  | .rx (.modificationAck a) => s.onModificationAck p a
  | .rx (.modificationReject _) => s.onModificationReject
  | .rx (.modificationRequired q) => s.onRequired p q
  | .rx (.changeRequired q) => s.onChangeRequired p q
  | .rx (.releaseRequestAck a) => s.onReleaseAck p a
  | .rx (.releaseRequestReject _ _) => s.onReleaseReject p
  | .rx (.releaseRequired r) => s.onReleaseRequired p r
  | .rx .counterCheckRequest => s.onCounterCheck p
  | .rx (.activityNotification _ _) => (s, [])
  | .tdcPrepExpiry => s.onTdcPrepExpiry
  | .reconfigurationResult f => s.onReconfigurationResult f
  | .releaseSn r => s.onReleaseSn r
  | .releaseUeContext =>
    let t := s.abortPreparation
    ({ t.1 with added := false, erabs := [], prepared := false, releasing := false,
                sgnbUeId := none },
      t.2 ++ [.send .ueContextRelease])
  | .handoverStarted => ({ s with handover := true }, [])
  | .handoverEnded => ({ s with handover := false }, [])

/-- The state reached from `s` by a sequence of events. -/
def MnUe.run (p : MnPolicy) (s : MnUe) (es : List MnEvent) : MnUe :=
  es.foldl (fun s e => (s.step p e).1) s

/-! ## Properties -/

/-! ### Every sequence of events -/

/-- What holds of the MeNB at all times: no preparation is pending while a release is, a
modification is prepared only for an added SgNB and an addition only without one, and only an
added SgNB has E-RABs. -/
structure MnUe.Inv (s : MnUe) : Prop where
  releasing : s.releasing = true → s.tdcPrep = none
  modification : s.tdcPrep = some .modification → s.added = true
  addition : s.tdcPrep = some .addition → s.added = false
  erabs : s.added = false → s.erabs = []

theorem MnUe.init_inv : ({} : MnUe).Inv := ⟨by simp, by simp, by simp, by simp⟩

theorem MnUe.abort_idle (s : MnUe) : s.abortPreparation.1.tdcPrep = none := by
  unfold abortPreparation
  split
  · rfl
  · rename_i h
    exact h

theorem MnUe.abort_added (s : MnUe) : s.abortPreparation.1.added = s.added := by
  unfold abortPreparation
  split <;> rfl

theorem MnUe.inv_of_idle (s : MnUe) (ht : s.tdcPrep = none)
    (he : s.added = false → s.erabs = []) : s.Inv :=
  ⟨fun _ => ht, by simp [ht], by simp [ht], he⟩

theorem MnUe.provideTunnels_inv (p : MnPolicy) (a : List ErabAdmitted) (s : MnUe) (h : s.Inv)
    (ha : s.added = true) (hr : s.releasing = false) : (provideTunnels p a s).1.Inv := by
  unfold provideTunnels
  dsimp only
  split
  · exact h
  · exact ⟨by simp [hr], fun _ => ha, by simp, h.erabs⟩

theorem MnUe.step_inv (p : MnPolicy) (s : MnUe) (e : MnEvent) (h : s.Inv) :
    (s.step p e).1.Inv := by
  obtain ⟨hr, hm, ha, he⟩ := h
  have h : s.Inv := ⟨hr, hm, ha, he⟩
  cases e with
  | addSn r =>
    simp only [step, onAdd]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨by simp, by simp, fun _ => hc.1, fun _ => rfl⟩
    · exact h
  | modifySn r =>
    simp only [step, onModify]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨by simp [hc.2], fun _ => hc.1.1, by simp, he⟩
    · exact h
  | rx m =>
    cases m with
    | additionAck id a =>
      simp only [step, onAdditionAck]
      split
      · rename_i ht
        have hrf : s.releasing = false := by
          cases hh : s.releasing
          · rfl
          · simp [hr hh] at ht
        refine provideTunnels_inv p _ _ (inv_of_idle _ rfl ?_) rfl hrf
        simp [storeAcknowledged]
      · exact h
    | additionReject c =>
      simp only [step, onAdditionReject]
      split
      · exact inv_of_idle _ rfl he
      · exact h
    | modificationAck a =>
      simp only [step, onModificationAck]
      split
      · rename_i ht
        have hadd := hm ht
        have hrf : s.releasing = false := by
          cases hh : s.releasing
          · rfl
          · simp [hr hh] at ht
        refine provideTunnels_inv p _ _ (inv_of_idle _ rfl ?_) hadd hrf
        simp [storeAcknowledged, hadd]
      · exact h
    | modificationReject c =>
      simp only [step, onModificationReject]
      split
      · exact inv_of_idle _ rfl he
      · exact h
    | modificationRequired q =>
      have hs : (storeRequired p q s).Inv := ⟨hr, hm, ha, he⟩
      simp only [step, onRequired]
      split
      · exact hs
      · rename_i hn
        have hn' : (refusalBeforeContent (storeRequired p q s)).isSome = false := by simp [hn]
        rw [refusalBeforeContent_isSome] at hn'
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Option.isSome_eq_false_iff,
          Option.isNone_iff_eq_none] at hn'
        obtain ⟨⟨⟨⟨ht, _⟩, _⟩, hadd⟩, hrel⟩ := hn'
        split
        · exact ⟨fun _ => ht, by simp [ht], by simp [ht], hs.erabs⟩
        · split
          · exact hs
          · split
            · exact ⟨by simp [hrel], fun _ => hadd, by simp, hs.erabs⟩
            · refine inv_of_idle _ ht fun hf => ?_
              simp [hadd] at hf
    | changeRequired q =>
      simp only [step, onChangeRequired]
      split
      · exact h
      · split
        · exact h
        · split
          · exact h
          · exact inv_of_idle _ (abort_idle s) fun _ => rfl
    | releaseRequestAck a =>
      simp only [step, onReleaseAck]
      split
      · rename_i hrel
        exact inv_of_idle _ (hr hrel) fun _ => rfl
      · exact h
    | releaseRequestReject c i =>
      simp only [step, onReleaseReject]
      split
      · exact h
      · rename_i hrel
        have ht := hr (by simpa using hrel)
        split
        · exact inv_of_idle _ ht fun _ => rfl
        · exact inv_of_idle _ ht he
    | releaseRequired r => exact inv_of_idle _ (abort_idle s) fun _ => rfl
    | counterCheckRequest => exact h
    | activityNotification ue erabs => exact h
  | tdcPrepExpiry =>
    simp only [step, onTdcPrepExpiry]
    split
    · exact h
    · exact inv_of_idle _ rfl he
  | reconfigurationResult f =>
    simp only [step, onReconfigurationResult]
    split
    · exact ⟨hr, hm, ha, he⟩
    · exact h
  | releaseSn r =>
    have ht := abort_idle s
    refine ⟨fun _ => ht, by simp [step, onReleaseSn, ht], by simp [step, onReleaseSn, ht], ?_⟩
    simp only [step, onReleaseSn]
    unfold abortPreparation
    split <;> exact he
  | releaseUeContext => exact inv_of_idle _ (abort_idle s) fun _ => rfl
  | handoverStarted => exact ⟨hr, hm, ha, he⟩
  | handoverEnded => exact ⟨hr, hm, ha, he⟩

/-- The invariant holds after any sequence of events. -/
theorem MnUe.run_inv (p : MnPolicy) (es : List MnEvent) (s : MnUe) (h : s.Inv) :
    (s.run p es).Inv := by
  unfold run
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (step_inv p s e h)

/-- No SgNB and nothing being prepared. -/
def MnUe.Idle (s : MnUe) : Prop := s.added = false ∧ s.tdcPrep = none

/-- An idle MeNB stays idle and does not reconfigure the UE, whatever arrives, until it adds an
SgNB again: late acknowledgements of the en-gNB have no effect. -/
theorem MnUe.idle_step (p : MnPolicy) (s : MnUe) (e : MnEvent) (h : s.Idle)
    (he : ∀ r, e ≠ .addSn r) :
    (s.step p e).1.Idle ∧ MnOutput.reconfigureUe ∉ (s.step p e).2 := by
  obtain ⟨ha, ht⟩ := h
  have hab : s.abortPreparation = (s, []) := by simp [abortPreparation, ht]
  unfold Idle
  cases e with
  | addSn r => exact absurd rfl (he r)
  | modifySn r => simp [step, onModify, ha, ht]
  | rx m =>
    cases m with
    | additionAck id a => simp [step, onAdditionAck, ha, ht]
    | additionReject c => simp [step, onAdditionReject, ha, ht]
    | modificationAck a => simp [step, onModificationAck, ha, ht]
    | modificationReject c => simp [step, onModificationReject, ha, ht]
    | modificationRequired q =>
      have : (refusalBeforeContent (storeRequired p q s)).isSome = true := by
        rw [refusalBeforeContent_isSome]
        simp [storeRequired, ha]
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp this
      simp only [step, onRequired, hc]
      exact ⟨⟨ha, ht⟩, by simp⟩
    | changeRequired q =>
      simp only [step, onChangeRequired, ha, Bool.not_false, Bool.true_or, ite_true]
      split <;> exact ⟨⟨ha, ht⟩, by simp⟩
    | releaseRequestAck a =>
      simp only [step, onReleaseAck]
      split
      · refine ⟨⟨rfl, ht⟩, ?_⟩
        simp only [ha, Bool.false_eq_true, ite_false, List.append_nil, List.mem_append,
          List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, or_false]
        split <;> simp
      · exact ⟨⟨ha, ht⟩, by simp⟩
    | releaseRequestReject c i =>
      simp only [step, onReleaseReject]
      split
      · exact ⟨⟨ha, ht⟩, by simp⟩
      · split
        · exact ⟨⟨rfl, ht⟩, by simp [ha]⟩
        · exact ⟨⟨ha, ht⟩, by simp⟩
    | releaseRequired r =>
      simp only [step, onReleaseRequired, hab, List.nil_append]
      refine ⟨⟨by simp, ht⟩, ?_⟩
      simp only [ha, Bool.false_eq_true, ite_false, List.append_nil, List.mem_append, List.mem_cons,
        reduceCtorEq, List.not_mem_nil, or_self, or_false, not_or]
      constructor <;> split <;> simp
    | counterCheckRequest => simp [step, onCounterCheck, ha, ht]
    | activityNotification ue erabs => simp [step, ha, ht]
  | tdcPrepExpiry => simp [step, onTdcPrepExpiry, ha, ht]
  | reconfigurationResult f => simp [step, onReconfigurationResult, ha, ht]
  | releaseSn r =>
    simp only [step, onReleaseSn, hab, List.nil_append]
    refine ⟨⟨ha, ht⟩, ?_⟩
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self, false_or]
    split <;> simp
  | releaseUeContext =>
    simp only [step, hab]
    exact ⟨⟨by simp, ht⟩, by simp⟩
  | handoverStarted => exact ⟨⟨ha, ht⟩, by simp [step]⟩
  | handoverEnded => exact ⟨⟨ha, ht⟩, by simp [step]⟩

/-- The same for any sequence of events without an addition. -/
theorem MnUe.idle_run (p : MnPolicy) (es : List MnEvent) (s : MnUe) (h : s.Idle)
    (he : ∀ r, .addSn r ∉ es) : (s.run p es).Idle := by
  unfold run
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    refine ih _ (idle_step p s e h fun r hr => ?_).1 fun r hr => ?_
    · exact he r (by simp [hr])
    · exact he r (List.mem_cons_of_mem _ hr)

/-- A release ends the pending preparation, so a late acknowledgement is not taken. -/
theorem MnUe.release_aborts (p : MnPolicy) (s : MnUe) (r : ReleaseRequest) (id : Nat)
    (a : AdditionAck) (m : ModificationAck) :
    let s' := (s.step p (.releaseSn r)).1
    s'.tdcPrep = none ∧ s'.step p (.rx (.additionAck id a)) = (s', []) ∧
      s'.step p (.rx (.modificationAck m)) = (s', []) := by
  have h : (s.step p (.releaseSn r)).1.tdcPrep = none := abort_idle s
  refine ⟨h, ?_, ?_⟩
  · change MnUe.onAdditionAck p _ id a = _
    simp [onAdditionAck, h]
  · change MnUe.onModificationAck p _ m = _
    simp [onModificationAck, h]

/-- An SgNB initiated modification that the MeNB confirms leaves both nodes with the same
E-RABs. -/
theorem snModification_consistent (mp : MnPolicy) (sp : SnPolicy) (mn : MnUe) (sn : SnUe)
    (q : ModificationRequired) (ies : ContextIes) (same : sn.erabs = mn.erabs)
    (ready : refusalBeforeContent (storeRequired mp q mn) = none)
    (known : releasesUnknown (storeRequired mp q mn) q = false) (can : mp.canPerform q = true)
    (direct : mp.furtherInformation q = none) (idle : sn.context.isSome = true)
    (free : sn.tdcOverall = none) (kept : sn.releasing = false) :
    ((sn.step sp (.startModification q)).1.step sp
        (.rx (.modificationConfirm (confirmedItems mp q) ies))).1.erabs =
      (mn.step mp (.rx (.modificationRequired q))).1.erabs := by
  have hm : (mn.step mp (.rx (.modificationRequired q))).1.erabs = requiredErabs mn.erabs q := by
    change (MnUe.onRequired mp mn q).1.erabs = _
    simp only [MnUe.onRequired, ready, known, can, direct, Bool.not_true,
      Bool.false_eq_true, ite_false]
    rfl
  rw [hm, ← same]
  simp [SnUe.step, SnUe.requireModification, SnUe.onConfirm, idle, free, kept, requiredErabs]

/-- While a preparation is pending, prepared, a handover runs, or the SgNB is released or being
released, an SgNB initiated modification is refused and nothing else is confirmed. -/
@[req "REQ-36423-8.7.6.4-010"]
theorem required_refused (p : MnPolicy) (s : MnUe) (q : ModificationRequired)
    (h : (s.tdcPrep.isSome || s.prepared || s.handover || !s.added || s.releasing) = true) :
    ∃ c, (s.step p (.rx (.modificationRequired q))).2 = [.send (.modificationRefuse c)] := by
  have hs : (refusalBeforeContent (storeRequired p q s)).isSome = true := by
    rw [refusalBeforeContent_isSome]
    exact h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨c, by simp [MnUe.step, MnUe.onRequired, hc]⟩

/-- Without support, the coordination assistance information of the en-gNB is not taken. -/
@[req "REQ-36423-8.7.7.2-010"]
theorem unsupported_assistance (p : MnPolicy) (c old : SnCoordination)
    (h : p.supports .coordinationAssistance = false) :
    (usedCoordination p (some c) old).assistance = old.assistance := by
  simp [usedCoordination, mergeCoordination, h, newer]

/-- During a handover an SgNB change is refused. -/
@[req "REQ-36423-8.7.8.4-002"]
theorem change_refused_in_handover (p : MnPolicy) (s : MnUe) (q : ChangeRequired)
    (h : s.handover = true) :
    (s.step p (.rx (.changeRequired q))).2 = [.send (.changeRefuse .procedureCancelled)] := by
  simp [MnUe.step, MnUe.onChangeRequired, h]

/-- After `TDCprep` expires no preparation is pending and the en-gNB is told to release. -/
@[req "REQ-36423-8.7.4.4-009"]
theorem expiry_releases (p : MnPolicy) (s : MnUe) (h : s.tdcPrep.isSome = true) :
    (s.step p .tdcPrepExpiry).1.tdcPrep = none ∧
      .send (.releaseRequest { cause := .tDcPrepExpiry, sgnbUeId := s.sgnbUeId }) ∈
        (s.step p .tdcPrepExpiry).2 := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
  simp [MnUe.step, MnUe.onTdcPrepExpiry, hk, releaseAfterFailure]

end FiveGLean.TS36423.EnDc
