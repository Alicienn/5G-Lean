/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.SeNB.Admission

/-!
# LTE dual connectivity: the SeNB and MeNB state for one UE (TS 36.423 clause 8.6)

`TDcoverall` runs at the SeNB and `TDcprep` at the MeNB; their expiry is an input. Containers
to TS 36.331 are opaque.
-/

namespace FiveGLean.TS36423.SeNB

open FiveGLean.TS36423.EnDc (ErabId Tunnel)

/-! ## The SeNB -/

/-- What `TDcoverall` supervises. -/
inductive Supervision where
  | addition
  | modification
  | senbModification
  deriving DecidableEq, Repr

/-- The SeNB's state for one UE. -/
structure SeNbUe where
  context : Bool := false
  tdcOverall : Option Supervision := none
  userData : Bool := false
  /-- Only the UE-associated signalling connection is released, the context is kept. -/
  signallingReleased : Bool := false
  deriving DecidableEq, Repr

/-- An input of the SeNB. -/
inductive SeNbEvent where
  /-- An addition was accepted with at least one E-RAB admitted. -/
  | additionAccepted
  /-- A modification was accepted; `report` says that the MeNB must report on the RRC
  reconfiguration. -/
  | modificationAccepted (report : Bool)
  | reconfigurationComplete
  | overallExpiry
  | startModification
  | modificationConfirm
  | modificationRefuse
  | releaseRequest (contextKept makeBeforeBreak : Bool)
  | releaseConfirm
  deriving DecidableEq, Repr

/-- An action of the SeNB. -/
inductive SeNbAction where
  | startTdcOverall
  | stopTdcOverall
  /-- The RRC reconfiguration was not applied by the UE. -/
  | reconfigurationNotApplied
  | startRelease
  /-- The requested modification is regarded as failed. -/
  | modificationFailed
  | stopUserData
  | releaseResources
  | releaseSignalling
  | makeBeforeBreak
  | startForwarding
  deriving DecidableEq, Repr

/-- Accepting an addition starts `TDcoverall`. -/
@[req "REQ-36423-8.6.1.2-023"]
def SeNbUe.onAdditionAccepted (s : SeNbUe) : SeNbUe × List SeNbAction :=
  ({ s with context := true, userData := true, tdcOverall := some .addition },
    [.startTdcOverall])

/-- A modification that needs a report starts `TDcoverall`. -/
@[req "REQ-36423-8.6.3.2-033"]
def SeNbUe.onModificationAccepted (s : SeNbUe) (report : Bool) : SeNbUe × List SeNbAction :=
  if !s.context then (s, [])
  else if report then ({ s with tdcOverall := some .modification }, [.startTdcOverall])
  else (s, [])

/-- `SENB RECONFIGURATION COMPLETE` stops `TDcoverall`. -/
@[req "REQ-36423-8.6.1.2-024" "REQ-36423-8.6.2.2-005" "REQ-36423-8.6.3.2-034"]
def SeNbUe.onReconfigurationComplete (s : SeNbUe) : SeNbUe × List SeNbAction :=
  if s.tdcOverall.isSome then ({ s with tdcOverall := none }, [.stopTdcOverall]) else (s, [])

/-- On `TDcoverall` expiry an unreported reconfiguration was not applied and the SeNB releases;
an unanswered SeNB initiated modification failed. -/
@[req "REQ-36423-8.6.1.4-007" "REQ-36423-8.6.3.4-007" "REQ-36423-8.6.4.4-001"]
def SeNbUe.onOverallExpiry (s : SeNbUe) : SeNbUe × List SeNbAction :=
  match s.tdcOverall with
  | some .addition | some .modification =>
    ({ s with tdcOverall := none }, [.reconfigurationNotApplied, .startRelease])
  | some .senbModification =>
    ({ s with tdcOverall := none }, [.modificationFailed, .startRelease])
  | none => (s, [])

/-- The SeNB initiated modification starts `TDcoverall`. -/
@[req "REQ-36423-8.6.4.2-001"]
def SeNbUe.onStartModification (s : SeNbUe) : SeNbUe × List SeNbAction :=
  if s.context then ({ s with tdcOverall := some .senbModification }, [.startTdcOverall])
  else (s, [])

/-- A confirm (or refuse) stops `TDcoverall` for the SeNB initiated modification. -/
@[req "REQ-36423-8.6.4.2-006"]
def SeNbUe.onModificationAnswer (s : SeNbUe) : SeNbUe × List SeNbAction :=
  if s.tdcOverall == some .senbModification then
    ({ s with tdcOverall := none }, [.stopTdcOverall])
  else (s, [])

/-- `SENB RELEASE REQUEST`: user data stops; with the context kept indicator only the signalling
connection is released; an unknown context is ignored. -/
@[req "REQ-36423-8.6.5.2-001" "REQ-36423-8.6.5.2-006" "REQ-36423-8.6.5.2-007"
  "REQ-36423-8.6.5.4-001"]
def SeNbUe.onReleaseRequest (s : SeNbUe) (contextKept makeBeforeBreak : Bool) :
    SeNbUe × List SeNbAction :=
  if !s.context then (s, [])
  else if contextKept then
    ({ s with signallingReleased := true, userData := false, tdcOverall := none },
      [.stopUserData, .releaseSignalling])
  else
    ({ s with context := false, userData := false, tdcOverall := none },
      [.stopUserData] ++ (if makeBeforeBreak then [.makeBeforeBreak] else []) ++
        [.releaseResources])

/-- `SENB RELEASE CONFIRM`: the SeNB may start forwarding and stops the user data. -/
@[req "REQ-36423-8.6.6.2-003"]
def SeNbUe.onReleaseConfirm (s : SeNbUe) : SeNbUe × List SeNbAction :=
  if s.context then ({ s with userData := false }, [.startForwarding, .stopUserData])
  else (s, [])

/-- One step of the SeNB. -/
def SeNbUe.step (s : SeNbUe) : SeNbEvent → SeNbUe × List SeNbAction
  | .additionAccepted => s.onAdditionAccepted
  | .modificationAccepted r => s.onModificationAccepted r
  | .reconfigurationComplete => s.onReconfigurationComplete
  | .overallExpiry => s.onOverallExpiry
  | .startModification => s.onStartModification
  | .modificationConfirm => s.onModificationAnswer
  | .modificationRefuse => s.onModificationAnswer
  | .releaseRequest k m => s.onReleaseRequest k m
  | .releaseConfirm => s.onReleaseConfirm

/-- `TDcoverall` runs only while the SeNB has a context. -/
def SeNbUe.Inv (s : SeNbUe) : Prop := s.tdcOverall.isSome → s.context = true

theorem SeNbUe.step_inv (s : SeNbUe) (e : SeNbEvent) (h : s.Inv) : (s.step e).1.Inv := by
  intro ht
  cases e <;> simp only [SeNbUe.step, SeNbUe.onAdditionAccepted, SeNbUe.onModificationAccepted,
    SeNbUe.onReconfigurationComplete, SeNbUe.onOverallExpiry, SeNbUe.onStartModification,
    SeNbUe.onModificationAnswer, SeNbUe.onReleaseRequest, SeNbUe.onReleaseConfirm] at ht ⊢
  all_goals
    repeat' split at ht
    all_goals
      repeat' split
      all_goals simp_all [SeNbUe.Inv]

/-- The invariant holds after any sequence of events. -/
theorem SeNbUe.run_inv (l : List SeNbEvent) :
    (l.foldl (fun s e => (s.step e).1) ({} : SeNbUe)).Inv := by
  have : ∀ s : SeNbUe, s.Inv → (l.foldl (fun s e => (s.step e).1) s).Inv := by
    induction l with
    | nil => exact fun _ h => h
    | cons e l ih => exact fun s h => ih _ (SeNbUe.step_inv s e h)
  exact this {} (fun h => by simp at h)

/-! ## The MeNB -/

/-- What `TDcprep` supervises. -/
inductive Preparation where
  | addition
  | modification
  deriving DecidableEq, Repr

/-- The MeNB's state for one UE. -/
structure MeNbUe where
  tdcPrep : Option Preparation := none
  /-- "Prepared SeNB Modification". -/
  prepared : Bool := false
  /-- The `SeNB UE X2AP ID`, once obtained. -/
  senbUeId : Option Nat := none
  erabs : List ErabId := []
  /-- The resources of the UE at the SeNB count as released. -/
  released : Bool := false
  deriving DecidableEq, Repr

/-- An action of the MeNB. -/
inductive MeNbAction where
  | startTdcPrep
  | stopTdcPrep
  | startRelease
  | releaseContextAtSenb
  | refuse
  | confirm
  deriving DecidableEq, Repr

/-- Sending an addition or modification request starts `TDcprep`. -/
@[req "REQ-36423-8.6.1.2-001" "REQ-36423-8.6.3.2-001"]
def MeNbUe.onRequest (s : MeNbUe) (p : Preparation) : MeNbUe × List MeNbAction :=
  ({ s with tdcPrep := some p }, [.startTdcPrep])

/-- An acknowledgement stops `TDcprep`. -/
@[req "REQ-36423-8.6.1.2-018" "REQ-36423-8.6.3.2-029"]
def MeNbUe.onAck (s : MeNbUe) (senbUeId : Nat) (erabs : List ErabId) :
    MeNbUe × List MeNbAction :=
  if s.tdcPrep.isSome then
    ({ s with tdcPrep := none, prepared := s.tdcPrep == some .modification,
              senbUeId := some senbUeId, erabs := erabs }, [.stopTdcPrep])
  else (s, [])

/-- On `TDcprep` expiry the preparation failed: an addition leads to a release, a modification
to the release of the context at the SeNB. -/
@[req "REQ-36423-8.6.1.4-008" "REQ-36423-8.6.3.4-005"]
def MeNbUe.onPrepExpiry (s : MeNbUe) : MeNbUe × List MeNbAction :=
  match s.tdcPrep with
  | some .addition => ({ s with tdcPrep := none }, [.startRelease])
  | some .modification => ({ s with tdcPrep := none }, [.releaseContextAtSenb])
  | none => (s, [])

/-- The MeNB refuses a SeNB initiated modification while its own preparation is pending or
prepared, when the SeNB lacks the latest MCG configuration, or when it cannot perform it; an
unknown E-RAB to release makes the procedure fail. -/
@[req "REQ-36423-8.6.3.4-008" "REQ-36423-8.6.3.4-009" "REQ-36423-8.6.4.2-004"
  "REQ-36423-8.6.4.3-001"]
def MeNbUe.onRequired (s : MeNbUe) (ableToPerform senbConfigStale : Bool)
    (toRelease : List ErabId) : MeNbUe × List MeNbAction :=
  if s.tdcPrep == some .modification || s.prepared then (s, [.refuse])
  else if toRelease.any (fun i => !s.erabs.contains i) then (s, [.startRelease])
  else if !ableToPerform || senbConfigStale then (s, [.refuse])
  else ({ s with erabs := s.erabs.filter (fun i => !toRelease.contains i) }, [.confirm])

/-- With an own preparation pending the MeNB refuses, whatever the SeNB asks. -/
theorem required_refused_when_pending (s : MeNbUe) (a c : Bool) (l : List ErabId)
    (h : s.tdcPrep = some .modification) : (s.onRequired a c l).2 = [.refuse] := by
  simp [MeNbUe.onRequired, h]

/-- An unknown E-RAB to release does not get confirmed. -/
@[req "REQ-36423-8.6.4.4-003" "REQ-36423-8.6.4.4-002"]
theorem required_unknown (s : MeNbUe) (a c : Bool) (l : List ErabId) (i : ErabId)
    (hi : i ∈ l) (hs : i ∉ s.erabs) : MeNbAction.confirm ∉ (s.onRequired a c l).2 := by
  have h : l.any (fun i => !s.erabs.contains i) = true :=
    List.any_eq_true.mpr ⟨i, hi, by simpa using hs⟩
  unfold MeNbUe.onRequired
  split
  · simp
  · simp

/-- Without the SeNB UE X2AP ID, the resources at the SeNB count as fully released. -/
@[req "REQ-36423-8.6.5.4-002" "REQ-36423-8.6.5.2-002"]
def MeNbUe.onStartRelease (s : MeNbUe) : MeNbUe × Option Nat :=
  ({ s with released := s.senbUeId.isNone }, s.senbUeId)

theorem release_without_id (s : MeNbUe) (h : s.senbUeId = none) :
    (s.onStartRelease).1.released = true := by
  simp [MeNbUe.onStartRelease, h]

/-! ## Forwarding at release and counter check -/

/-- The forwarding tunnels the MeNB gives for a released bearer: uplink and downlink for an SCG
bearer, downlink only for a split bearer. -/
@[req "REQ-36423-8.6.5.2-004" "REQ-36423-8.6.5.2-005" "REQ-36423-8.6.6.2-001"
  "REQ-36423-8.6.6.2-002"]
def releaseTunnels (splitBearer : Bool) (ul dl : Option Tunnel) :
    Option Tunnel × Option Tunnel :=
  (if splitBearer then none else ul, dl)

/-- The MeNB may perform the RRC counter check after `SENB COUNTER CHECK REQUEST`. -/
@[req "REQ-36423-8.6.7.2-001"]
def counterCheck (performs connected : Bool) : Bool := performs && connected

/-! ## Informative content and the release cause -/

/-- The optional information of the reconfiguration complete message: the MeNB to SeNB
container and, for a failure, a precise cause. -/
structure ReconfigurationComplete where
  failureCause : Option Nat := none
  container : Option Nat := none
  deriving DecidableEq, Repr

/-- The MeNB reports an unsuccessful reconfiguration with its cause, and may add its
configuration. -/
@[req "REQ-36423-8.6.2.2-001" "REQ-36423-8.6.2.2-002" "REQ-36423-8.6.2.2-003"
  "REQ-36423-8.6.2.2-004"]
def reconfigurationComplete (success : Bool) (cause : Nat) (container : Option Nat) :
    ReconfigurationComplete :=
  { failureCause := if success then none else some cause, container := container }

theorem reconfigurationComplete_cause (c : Nat) (x : Option Nat) :
    (reconfigurationComplete false c x).failureCause = some c := rfl

/-- The optional containers and causes of the modification exchange. -/
@[req "REQ-36423-8.6.3.2-002" "REQ-36423-8.6.4.2-002" "REQ-36423-8.6.4.2-005"
  "REQ-36423-8.6.4.3-002"]
def withContainer (container : Option Nat) (cause : Nat) : Nat × Option Nat := (cause, container)

@[req "REQ-36423-8.6.5.2-003"]
def releaseCause (cause : Option Nat) : Option Nat := cause

/-- After its own `SENB MODIFICATION REQUIRED`, the SeNB may receive a modification request that
carries only a security key, forwarding addresses or the SCG Change Indication; anything else
makes it consider the modification failed. -/
@[req "REQ-36423-8.6.4.2-007" "REQ-36423-8.6.4.2-008" "REQ-36423-8.6.4.2-009"
  "REQ-36423-8.6.4.4-004"]
def acceptableWhileModifying (securityKey forwarding scgChange otherIes : Bool) : Bool :=
  !otherIes && (securityKey || forwarding || scgChange)

theorem acceptable_needs_no_other (k f c : Bool) : acceptableWhileModifying k f c true = false :=
  rfl

/-- On `SENB MODIFICATION REQUIRED` with the SCG Change Indication, the MeNB acts as TS 36.300
says: the indicated SCG change is carried out. -/
@[req "REQ-36423-8.6.4.2-003"]
def scgChangeRequired (indication : Option Nat) : Option Nat := indication

/-- The SeNB behaviour asked by TS 36.300 for the SCG Change Indication and CSG membership, and
the forwarding tunnel of a modification towards the SeNB. -/
@[req "REQ-36423-8.6.3.2-028" "REQ-36423-8.6.3.2-013" "REQ-36423-8.6.3.2-015"
  "REQ-36423-8.6.3.2-020"]
def modificationForwarding (proposed accepted : Bool) (tunnel : Tunnel) : Option Tunnel :=
  if proposed && accepted then some tunnel else none

/-- The correlation IDs and header compression options of a modified E-RAB, as at addition. -/
@[req "REQ-36423-8.6.3.2-016" "REQ-36423-8.6.3.2-017" "REQ-36423-8.6.3.2-018"
  "REQ-36423-8.6.3.2-019"]
theorem modification_options (p : SenbPolicy) (ids : List ErabId) (e : ScgErab) (a : Admitted)
    (h : admitErab p ids e = .ok a) :
    a.lipa = e.correlationId ∧ a.sipto = e.siptoCorrelationId ∧
      a.headerCompression = !(e.nonIp && p.supportsHeaderOption) :=
  ⟨(admitErab_options p ids e a h).2.1, (admitErab_options p ids e a h).2.2.1,
    (admitErab_options p ids e a h).2.2.2.1⟩

/-- The source forwarding address of a modification is stored when supported, and the MeNB keeps
the one of the acknowledgement. -/
@[req "REQ-36423-8.6.3.2-031" "REQ-36423-8.6.3.2-032" "REQ-36423-8.6.1.2-022"
  "REQ-36423-8.6.1.2-020"]
def storedAddress (supported : Bool) (ip : Option Nat) : Option Nat :=
  if supported then ip else none

/-- The downlink forwarding tunnel of the SeNB may differ from the one of the S1 path switch. -/
@[req "REQ-36423-8.6.1.2-011" "REQ-36423-8.6.3.2-003" "REQ-36423-8.6.3.2-006"
  "REQ-36423-8.6.3.2-007"]
def pathTunnel (forwarding s1 : Tunnel) : Tunnel × Tunnel := (forwarding, s1)

end FiveGLean.TS36423.SeNB
