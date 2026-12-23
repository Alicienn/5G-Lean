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

open FiveGLean.TS36423.EnDc (ErabId Tunnel newer)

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
  /-- A `SENB MODIFICATION REQUEST` arrives, with what it carries, while the SeNB may have its
  own modification pending. -/
  | modificationReceived (securityKey forwarding scgChange otherIes : Bool)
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
  ({ s with context := true, userData := true, tdcOverall := some .addition,
            signallingReleased := false },
    [.startTdcOverall])

/-- A modification that needs a report starts `TDcoverall`. -/
@[req "REQ-36423-8.6.3.2-033"]
def SeNbUe.onModificationAccepted (s : SeNbUe) (report : Bool) : SeNbUe × List SeNbAction :=
  if !s.context || s.signallingReleased then (s, [])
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
  if s.context && !s.signallingReleased && s.tdcOverall.isNone then
    ({ s with tdcOverall := some .senbModification }, [.startTdcOverall])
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
  if s.context && !s.signallingReleased then ({ s with userData := false }, [.startForwarding, .stopUserData])
  else (s, [])

/-- After its own `SENB MODIFICATION REQUIRED`, the SeNB may receive a modification request that
carries only a security key, forwarding addresses or the SCG Change Indication; anything else
makes it consider the modification failed. -/
@[req "REQ-36423-8.6.4.2-007" "REQ-36423-8.6.4.2-008" "REQ-36423-8.6.4.2-009"
  "REQ-36423-8.6.4.4-004"]
def acceptableWhileModifying (securityKey forwarding scgChange otherIes : Bool) : Bool :=
  !otherIes && (securityKey || forwarding || scgChange)

theorem acceptable_needs_no_other (k f c : Bool) : acceptableWhileModifying k f c true = false :=
  rfl

/-- A modification request that the SeNB cannot combine with its own pending modification makes
that one fail: `TDcoverall` is stopped. -/
def SeNbUe.onModificationReceived (s : SeNbUe) (securityKey forwarding scgChange otherIes : Bool) :
    SeNbUe × List SeNbAction :=
  if s.tdcOverall == some .senbModification &&
      !acceptableWhileModifying securityKey forwarding scgChange otherIes then
    ({ s with tdcOverall := none }, [.stopTdcOverall, .modificationFailed])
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
  | .modificationReceived k f c o => s.onModificationReceived k f c o

/-- `TDcoverall` runs only while the SeNB has a context. -/
def SeNbUe.Inv (s : SeNbUe) : Prop := s.tdcOverall.isSome → s.context = true

theorem SeNbUe.step_inv (s : SeNbUe) (e : SeNbEvent) (h : s.Inv) : (s.step e).1.Inv := by
  intro ht
  cases e <;> simp only [SeNbUe.step, SeNbUe.onAdditionAccepted, SeNbUe.onModificationAccepted,
    SeNbUe.onReconfigurationComplete, SeNbUe.onOverallExpiry, SeNbUe.onStartModification,
    SeNbUe.onModificationAnswer, SeNbUe.onReleaseRequest, SeNbUe.onReleaseConfirm,
    SeNbUe.onModificationReceived] at ht ⊢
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
  /-- The release of the SeNB has started. -/
  releasing : Bool := false
  deriving DecidableEq, Repr

/-- An action of the MeNB. -/
inductive MeNbAction where
  | startTdcPrep
  | stopTdcPrep
  | startRelease
  | releaseContextAtSenb
  | refuse
  | confirm
  | reconfigurationComplete
  deriving DecidableEq, Repr

/-- Sending an addition or modification request starts `TDcprep`. One preparation is pending at
a time, and a SeNB being released is not modified. An addition starts from a clean state. -/
@[req "REQ-36423-8.6.1.2-001" "REQ-36423-8.6.3.2-001"]
def MeNbUe.onRequest (s : MeNbUe) (p : Preparation) : MeNbUe × List MeNbAction :=
  if s.tdcPrep.isSome then (s, [])
  else match p with
    | .addition => ({ tdcPrep := some p }, [.startTdcPrep])
    | .modification =>
      if s.releasing then (s, []) else ({ s with tdcPrep := some p }, [.startTdcPrep])

/-- An acknowledgement stops `TDcprep`. -/
@[req "REQ-36423-8.6.1.2-018" "REQ-36423-8.6.3.2-029"]
def MeNbUe.onAck (s : MeNbUe) (senbUeId : Nat) (erabs : List ErabId) :
    MeNbUe × List MeNbAction :=
  if s.tdcPrep.isSome then
    ({ s with tdcPrep := none, prepared := s.tdcPrep == some .modification,
              senbUeId := some senbUeId, erabs := erabs }, [.stopTdcPrep])
  else (s, [])

/-- The reconfiguration of the UE is done: the MeNB reports it and no longer has a Prepared SeNB
Modification. -/
def MeNbUe.onReconfigurationDone (s : MeNbUe) : MeNbUe × List MeNbAction :=
  if s.releasing then (s, []) else ({ s with prepared := false }, [.reconfigurationComplete])

/-- On `TDcprep` expiry the preparation failed: an addition leads to a release, a modification
to the release of the context at the SeNB. -/
@[req "REQ-36423-8.6.1.4-008" "REQ-36423-8.6.3.4-005"]
def MeNbUe.onPrepExpiry (s : MeNbUe) : MeNbUe × List MeNbAction :=
  match s.tdcPrep with
  | some .addition => ({ s with tdcPrep := none, releasing := true }, [.startRelease])
  | some .modification =>
    ({ s with tdcPrep := none, releasing := true }, [.releaseContextAtSenb])
  | none => (s, [])

/-- The MeNB refuses a SeNB initiated modification while its own preparation is pending or
prepared or the SeNB is being released, when the SeNB lacks the latest MCG configuration, or
when it cannot perform it; an unknown E-RAB to release makes the procedure fail. -/
@[req "REQ-36423-8.6.3.4-008" "REQ-36423-8.6.3.4-009" "REQ-36423-8.6.4.2-004"
  "REQ-36423-8.6.4.3-001"]
def MeNbUe.onRequired (s : MeNbUe) (ableToPerform senbConfigStale : Bool)
    (toRelease : List ErabId) : MeNbUe × List MeNbAction :=
  if s.tdcPrep.isSome || s.prepared || s.releasing then (s, [.refuse])
  else if toRelease.any (fun i => !s.erabs.contains i) then
    ({ s with releasing := true }, [.startRelease])
  else if !ableToPerform || senbConfigStale then (s, [.refuse])
  else ({ s with erabs := s.erabs.filter (fun i => !toRelease.contains i) }, [.confirm])

/-- With an own preparation pending the MeNB refuses, whatever the SeNB asks. -/
theorem required_refused_when_pending (s : MeNbUe) (a c : Bool) (l : List ErabId)
    (h : s.tdcPrep.isSome = true) : (s.onRequired a c l).2 = [.refuse] := by
  simp [MeNbUe.onRequired, h]

/-- An unknown E-RAB to release does not get confirmed. -/
@[req "REQ-36423-8.6.4.4-003"]
theorem required_unknown (s : MeNbUe) (a c : Bool) (l : List ErabId) (i : ErabId)
    (hi : i ∈ l) (hs : i ∉ s.erabs) : MeNbAction.confirm ∉ (s.onRequired a c l).2 := by
  have h : l.any (fun i => !s.erabs.contains i) = true :=
    List.any_eq_true.mpr ⟨i, hi, by simpa using hs⟩
  unfold MeNbUe.onRequired
  rw [h]
  split
  · simp
  · simp

/-- Nothing is confirmed while the SeNB lacks the latest MCG configuration. -/
@[req "REQ-36423-8.6.4.4-002"]
theorem required_stale (s : MeNbUe) (a : Bool) (l : List ErabId) :
    MeNbAction.confirm ∉ (s.onRequired a true l).2 := by
  unfold MeNbUe.onRequired
  split
  · simp
  · split <;> simp

/-- Releasing the SeNB ends the pending preparation and the prepared modification. Without the
SeNB UE X2AP ID, the resources at the SeNB count as fully released. -/
@[req "REQ-36423-8.6.5.4-002" "REQ-36423-8.6.5.2-002"]
def MeNbUe.onStartRelease (s : MeNbUe) : MeNbUe × Option Nat :=
  ({ s with released := s.senbUeId.isNone, releasing := true, tdcPrep := none,
            prepared := false, erabs := [] }, s.senbUeId)

theorem release_without_id (s : MeNbUe) (h : s.senbUeId = none) :
    (s.onStartRelease).1.released = true := by
  simp [MeNbUe.onStartRelease, h]

/-- An input of the MeNB. -/
inductive MeNbEvent where
  | request (p : Preparation)
  | ack (senbUeId : Nat) (erabs : List ErabId)
  | prepExpiry
  | reconfigurationDone
  | required (ableToPerform senbConfigStale : Bool) (toRelease : List ErabId)
  | startRelease
  deriving DecidableEq, Repr

/-- One step of the MeNB. -/
def MeNbUe.step (s : MeNbUe) : MeNbEvent → MeNbUe × List MeNbAction
  | .request p => s.onRequest p
  | .ack i l => s.onAck i l
  | .prepExpiry => s.onPrepExpiry
  | .reconfigurationDone => s.onReconfigurationDone
  | .required a c l => s.onRequired a c l
  | .startRelease => (s.onStartRelease.1, [])

/-- A SeNB being released, with nothing pending. -/
def MeNbUe.Released (s : MeNbUe) : Prop := s.releasing = true ∧ s.tdcPrep = none

/-- Once the release has started, whatever arrives, until a new addition: the release goes on,
late acknowledgements have no effect and nothing is confirmed. -/
theorem MeNbUe.released_step (s : MeNbUe) (e : MeNbEvent) (h : s.Released)
    (he : e ≠ .request .addition) :
    (s.step e).1.Released ∧ MeNbAction.confirm ∉ (s.step e).2 ∧
      (s.step e).1.erabs.length ≤ s.erabs.length := by
  obtain ⟨hr, ht⟩ := h
  unfold Released
  cases e with
  | request p =>
    cases p with
    | addition => exact absurd rfl he
    | modification => simp [step, onRequest, hr, ht]
  | ack i l => simp [step, onAck, hr, ht]
  | prepExpiry => simp [step, onPrepExpiry, hr, ht]
  | reconfigurationDone => simp [step, onReconfigurationDone, hr, ht]
  | required a c l => simp [step, onRequired, hr, ht]
  | startRelease => simp [step, onStartRelease]

/-- The same for any sequence of events without an addition. -/
theorem MeNbUe.released_run (l : List MeNbEvent) (s : MeNbUe) (h : s.Released)
    (he : .request .addition ∉ l) :
    (l.foldl (fun s e => (s.step e).1) s).Released := by
  induction l generalizing s with
  | nil => exact h
  | cons e l ih =>
    refine ih _ (released_step s e h fun hr => ?_).1 fun hr => ?_
    · exact he (by simp [hr])
    · exact he (List.mem_cons_of_mem _ hr)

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

/-- Information that the receiving node acts on as TS 36.300 says (the SCG Change Indication in
both directions, the CSG Membership Status): it is passed on unchanged. -/
@[req "REQ-36423-8.6.4.2-003" "REQ-36423-8.6.3.2-027" "REQ-36423-8.6.3.2-028"]
def actAsStage2 (ie : Option Nat) : Option Nat := ie

/-- The forwarding tunnel of a modification: given only for a bearer for which forwarding was
proposed and accepted. -/
@[req "REQ-36423-8.6.3.2-012" "REQ-36423-8.6.3.2-013" "REQ-36423-8.6.3.2-015"
  "REQ-36423-8.6.3.2-020"]
def modificationForwarding (proposed accepted : Bool) (tunnel : Tunnel) : Option Tunnel :=
  if proposed && accepted then some tunnel else none

/-- The correlation IDs and header compression options of a modified E-RAB, as at addition. -/
@[req "REQ-36423-8.6.3.2-016" "REQ-36423-8.6.3.2-017" "REQ-36423-8.6.3.2-018"
  "REQ-36423-8.6.3.2-019"]
theorem modification_options (p : SenbPolicy) (ids : List ErabId) (e : ScgErab) (a : Admitted)
    (h : admitErab p ids e = .ok a) :
    a.lipa = e.correlationId ∧ a.sipto = e.siptoCorrelationId ∧
      a.headerCompression = !(e.nonIp && p.supportsHeaderOption) ∧
      a.ethernetCompression = (e.ethernet && p.supportsHeaderOption) :=
  (admitErab_options p ids e a h).2

/-- The source forwarding address of a modification is stored when supported, and the MeNB keeps
the one of the acknowledgement. -/
@[req "REQ-36423-8.6.3.2-031" "REQ-36423-8.6.3.2-032" "REQ-36423-8.6.1.2-022"]
def storedAddress (supported : Bool) (ip : Option Nat) : Option Nat :=
  if supported then ip else none

/-- The downlink forwarding tunnel of the SeNB may differ from the one of the S1 path switch. -/
@[req "REQ-36423-8.6.1.2-011"]
def pathTunnel (forwarding s1 : Tunnel) : Tunnel × Tunnel := (forwarding, s1)

/-- The MeNB transfers the received tunnel information for BBF to the core network. -/
@[req "REQ-36423-8.6.1.2-020"]
def bbfTunnelToCore (received : Option Nat) : Option Nat := received

/-- The Serving PLMN of a modification replaces the one the SeNB may use for RRM purposes. -/
@[req "REQ-36423-8.6.3.2-003"]
def rrmServingPlmn (received stored : Option Nat) : Option Nat := newer received stored

end FiveGLean.TS36423.SeNB
