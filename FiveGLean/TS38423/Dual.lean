/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Dual connectivity between the M-NG-RAN and S-NG-RAN node (TS 38.423 clause 8.3)

The two sides of the S-NODE procedures for one UE:

* `snAdmit`: the S-node admits or rejects an S-NODE ADDITION or MODIFICATION REQUEST;
* `mnStep`: the M-node, with TXnDCprep, one ongoing procedure per UE, and the refusal of
  S-node initiated procedures that collide with its own;
* `snStep`: the S-node, with TXnDCoverall, its own modification and change procedures and
  the release.

RRC transfer, activity notification, E-UTRA NR resource coordination and SCG failure
transfer follow.
-/

namespace FiveGLean.TS38423.Dc

/-! ## Admission at the S-node -/

/-- One PDU session item of an S-NODE ADDITION or MODIFICATION REQUEST. -/
structure Item where
  id : Nat
  /-- PDU Session Resource Setup (or Modification) Info, SN terminated. -/
  snInfo : Bool := false
  /-- PDU Session Resource Setup (or Modification) Info, MN terminated. -/
  mnInfo : Bool := false
  /-- Split Session Indicator set to "split". -/
  split : Bool := false
  securityResult : Bool := false
  /-- An integrity or confidentiality protection indication set to "preferred". -/
  preferred : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What the S-node knows. -/
structure SnCfg where
  allowedEnc : List Nat
  allowedInt : List Nat
  /-- UE XnAP identities of the existing UE contexts. -/
  contexts : List Nat
  /-- PDU sessions the S-node has resources for. -/
  capacity : List Nat
  deriving Repr, Inhabited

/-- An S-NODE ADDITION or MODIFICATION REQUEST. -/
structure SnRequest where
  /-- S-NG-RAN node UE XnAP ID, for an existing context. -/
  snUeId : Option Nat := none
  ueEnc : List Nat
  ueInt : List Nat
  items : List Item
  /-- The M-NG-RAN node to S-NG-RAN node Container holds the required information. -/
  containerComplete : Bool := true
  /-- PCell ID given together with the CHO information of an SN addition. -/
  choPCell : Option Nat := none
  /-- The request asks for a conditional configuration or LTM. -/
  conditional : Bool := false
  deriving Repr, Inhabited

/-- Why a request is rejected. -/
inductive Reject where
  | encryptionAlgorithms
  | integrityAlgorithms
  | unknownUeContext
  | missingSessionInfo
  | incompleteContainer
  | nothingAdmitted
  deriving DecidableEq, Repr, Inhabited

/-- The S-node's answer. -/
inductive Admission where
  | acknowledge (admitted notAdmitted : List Nat) (startsOverall : Bool)
  | reject (cause : Reject) (pcell : Option Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A PDU session the S-node can set up. A split session with a "preferred" protection and
no security result is rejected. -/
@[req "REQ-38423-8.3.1.4-006" "REQ-38423-8.3.3.4-008"]
def sessionOk (cfg : SnCfg) (i : Item) : Bool :=
  cfg.capacity.contains i.id && !(i.split && !i.securityResult && i.preferred)

/-- The UE algorithms, with the mandatory null algorithm, meet the allowed list. -/
def algorithmsMatch (ue allowed : List Nat) : Bool := (0 :: ue).any (allowed.contains ·)

/-- The reasons to reject the whole request: no allowed algorithm, a UE context the S-node
does not have, or an item with neither SN nor MN terminated information. -/
@[req "REQ-38423-8.3.1.4-002" "REQ-38423-8.3.1.4-003" "REQ-38423-8.3.1.4-004"
  "REQ-38423-8.3.3.4-005"]
def rejection (cfg : SnCfg) (r : SnRequest) : Option Reject :=
  if !algorithmsMatch r.ueEnc cfg.allowedEnc then some .encryptionAlgorithms
  else if !algorithmsMatch r.ueInt cfg.allowedInt then some .integrityAlgorithms
  else if r.snUeId.any (fun u => !cfg.contexts.contains u) then some .unknownUeContext
  else if r.items.any (fun i => !i.snInfo && !i.mnInfo) then some .missingSessionInfo
  else if !r.containerComplete then some .incompleteContainer
  else none

/-- The admission of a request. TXnDCoverall starts with the acknowledge when at least one
session is admitted, except for a conditional configuration or LTM; a request admitting
nothing fails, echoing the PCell ID of a conditional addition. -/
@[req "REQ-38423-8.3.1.2-138" "REQ-38423-8.3.3.2-028" "REQ-38423-8.3.3.2-153"
  "REQ-38423-8.3.3.3-001"]
def snAdmit (cfg : SnCfg) (r : SnRequest) : Admission :=
  match rejection cfg r with
  | some c => .reject c r.choPCell
  | none =>
      let admitted := (r.items.filter (sessionOk cfg)).map (·.id)
      if admitted.isEmpty then .reject .nothingAdmitted r.choPCell
      else .acknowledge admitted ((r.items.filter fun i => !sessionOk cfg i).map (·.id))
        (!r.conditional)

/-- A rejection always carries a cause, and echoes the PCell ID of a conditional
addition. -/
@[req "REQ-38423-8.3.3.3-002" "REQ-38423-8.3.1.3-001"]
theorem reject_echoes_pcell (cfg : SnCfg) (r : SnRequest) (c : Reject) (p : Option Nat)
    (h : snAdmit cfg r = .reject c p) : p = r.choPCell := by
  unfold snAdmit at h
  split at h
  · simp only [Admission.reject.injEq] at h
    exact h.2.symm
  · dsimp only at h
    split at h
    · simp only [Admission.reject.injEq] at h
      exact h.2.symm
    · simp at h

/-- An item with neither SN nor MN terminated information fails the preparation, in an
addition or a modification, whether the item adds or modifies a session. -/
@[req "REQ-38423-8.3.1.4-001" "REQ-38423-8.3.3.4-001" "REQ-38423-8.3.3.4-002"]
theorem missing_info_rejected (cfg : SnCfg) (r : SnRequest) (i : Item) (hi : i ∈ r.items)
    (hs : i.snInfo = false) (hm : i.mnInfo = false) : ∃ c, rejection cfg r = some c := by
  have : r.items.any (fun i => !i.snInfo && !i.mnInfo) = true :=
    List.any_eq_true.mpr ⟨i, hi, by simp [hs, hm]⟩
  unfold rejection
  rw [this]
  simp only [ite_true]
  repeat' split
  all_goals exact ⟨_, rfl⟩

/-- No allowed encryption algorithm, or a container without the required information,
rejects the modification. -/
@[req "REQ-38423-8.3.3.4-004" "REQ-38423-8.3.3.3-003"]
theorem unusable_request_rejected (cfg : SnCfg) (r : SnRequest)
    (h : algorithmsMatch r.ueEnc cfg.allowedEnc = false ∨ r.containerComplete = false) :
    ∃ c, rejection cfg r = some c := by
  unfold rejection
  rcases h with h | h
  · simp only [h, Bool.not_false, ite_true]
    exact ⟨_, rfl⟩
  · simp only [h, Bool.not_false, ite_true]
    repeat' split
    all_goals exact ⟨_, rfl⟩

/-- Every session of an acknowledged request is reported as admitted or not admitted. -/
theorem acknowledge_reports_all (cfg : SnCfg) (r : SnRequest) (a n : List Nat) (o : Bool)
    (h : snAdmit cfg r = .acknowledge a n o) : ∀ i ∈ r.items, i.id ∈ a ∨ i.id ∈ n := by
  unfold snAdmit at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · simp only [Admission.acknowledge.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      intro i hi
      by_cases hs : sessionOk cfg i = true
      · exact .inl (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, hs⟩, rfl⟩)
      · exact .inr (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨hi, by simpa using hs⟩, rfl⟩)

/-- Duplicated PDU Session IDs to release count once. -/
@[req "REQ-38423-8.3.3.4-003"]
def releaseList (ids : List Nat) : List Nat := ids.eraseDups

/-- "Re-establish lower layers" is ignored unless "release lower layers" was set before. -/
@[req "REQ-38423-8.3.3.4-007"]
def lowerLayerStatus (releasedBefore reestablish : Bool) : Bool := reestablish && releasedBefore

/-! ## The answer as the M-node reads it -/

/-- The content of an acknowledge. -/
structure Ack where
  admitted : List Item
  notAdmitted : List Nat := []
  deriving Repr, Inhabited

/-- A session in both lists failed; so did one with neither SN nor MN terminated response
information. -/
@[req "REQ-38423-8.3.1.4-005"]
def established (a : Ack) : List Nat :=
  (a.admitted.filter fun i => !a.notAdmitted.contains i.id && (i.snInfo || i.mnInfo)).map (·.id)

/-- An admitted item with no response information makes the M-node release the S-node. -/
@[req "REQ-38423-8.3.1.4-007" "REQ-38423-8.3.3.4-012" "REQ-38423-8.3.3.4-013"]
def needsRelease (a : Ack) : Bool := a.admitted.any fun i => !i.snInfo && !i.mnInfo

theorem established_disjoint (a : Ack) : ∀ i ∈ established a, i ∉ a.notAdmitted := by
  intro i hi
  simp only [established, List.mem_map, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true] at hi
  obtain ⟨x, ⟨-, hn, -⟩, rfl⟩ := hi
  simpa using hn

/-! ## The M-node -/

/-- A procedure of the UE association. -/
inductive Proc where
  | addition
  | modification
  | release
  | modificationRequired
  | changeRequired
  deriving DecidableEq, Repr, Inhabited

/-- The M-node's view of one UE. -/
structure Mn where
  ongoing : Option Proc := none
  tPrep : Bool := false
  /-- A prepared S-node modification not yet confirmed. -/
  prepared : Bool := false
  /-- The M-node has started a handover preparation. -/
  handover : Bool := false
  /-- The S-node holds resources for the UE. -/
  atSn : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- What reaches the M-node. -/
inductive MnEvent where
  | startAddition
  | startModification
  | startRelease (snUeIdKnown : Bool)
  | startHandover
  | additionAck (a : Ack)
  | modificationAck (a : Ack)
  | rejected
  | prepExpiry (releaseToo : Bool)
  | releaseAcknowledged
  | releaseRejected
  /-- S-NODE MODIFICATION REQUIRED: whether each item has its information, the released
  sessions, the number of additional DRB identities asked and those the M-node has. -/
  | modificationRequired (itemsComplete : Bool) (releasing known : List Nat)
      (drbIdsAsked drbIdsFree : Nat) (feasible : Bool)
  /-- S-NODE CHANGE REQUIRED. -/
  | changeRequired (snInfoPresent feasible : Bool)
  deriving Repr, Inhabited

/-- What the M-node sends. -/
inductive MnOutput where
  | additionRequest
  | modificationRequest
  | releaseRequest
  | modificationConfirm
  | modificationRefuse (cause : String)
  | changeConfirm
  | changeRefuse (cause : String)
  | releaseUeContext
  | ignored
  deriving DecidableEq, Repr, Inhabited

/-- At most one M-node procedure per UE at a time. -/
@[req "REQ-38423-5.2-001" "REQ-38423-8.3.1.2-001" "REQ-38423-8.3.3.2-001"]
def mnStart (s : Mn) (p : Proc) (out : MnOutput) : Mn × List MnOutput :=
  match s.ongoing with
  | none => ({ s with ongoing := some p, tPrep := true }, [out])
  | some _ => (s, [.ignored])

/-- The acknowledge stops TXnDCprep. -/
@[req "REQ-38423-8.3.1.2-043" "REQ-38423-8.3.3.2-047"]
def mnAck (s : Mn) (p : Proc) (a : Ack) : Mn × List MnOutput :=
  if s.ongoing = some p ∧ s.tPrep = true then
    ({ s with ongoing := none, tPrep := false, atSn := true },
      if needsRelease a then [.releaseRequest] else [])
  else (s, [.ignored])

/-- TXnDCprep expired: the preparation failed. A failed addition triggers the release; a
failed modification may trigger it too. -/
@[req "REQ-38423-8.3.1.4-008" "REQ-38423-8.3.3.4-006" "REQ-38423-8.3.3.4-014"]
def mnPrepExpiry (s : Mn) (releaseToo : Bool) : Mn × List MnOutput :=
  if s.tPrep = true then
    let release := s.ongoing = some .addition || releaseToo
    ({ s with ongoing := none, tPrep := false, atSn := s.atSn && !release },
      if release then [.releaseRequest] else [])
  else (s, [.ignored])

/-- The release request. Without the S-NG-RAN node UE XnAP ID the M-node considers the
resources fully released at once. -/
@[req "REQ-38423-8.3.6.4-002"]
def mnRelease (s : Mn) (snUeIdKnown : Bool) : Mn × List MnOutput :=
  if snUeIdKnown then
    ({ s with ongoing := some .release, tPrep := false }, [.releaseRequest])
  else ({ s with ongoing := none, tPrep := false, atSn := false }, [.releaseRequest])

/-- An S-node initiated modification is refused when the M-node has its own modification or a
prepared one, a handover is ongoing, information or DRB identities are missing, a released
session is unknown or the change is not possible. -/
@[req "REQ-38423-8.3.3.4-010" "REQ-38423-8.3.3.4-011" "REQ-38423-8.3.4.4-006"]
def mnModificationRequired (s : Mn) (complete : Bool) (releasing known : List Nat)
    (asked free : Nat) (feasible : Bool) : Mn × List MnOutput :=
  if s.handover then (s, [.modificationRefuse "handover ongoing"])
  else if s.ongoing = some .modification ∨ s.prepared = true then
    (s, [.modificationRefuse "M-node modification ongoing"])
  else if !complete then (s, [.modificationRefuse "missing information"])
  else if releasing.any (fun i => !known.contains i) then
    (s, [.modificationRefuse "unknown PDU session"])
  else if free < asked then (s, [.modificationRefuse "no DRB identity"])
  else if !feasible then (s, [.modificationRefuse "not possible"])
  else (s, [.modificationConfirm])

/-- An S-node change is refused during a handover, without the SN terminated information or
when the M-node cannot accept it. -/
@[req "REQ-38423-8.3.5.4-003" "REQ-38423-8.3.5.4-002" "REQ-38423-8.3.5.3-001"
  "REQ-38423-8.3.5.2-003"]
def mnChangeRequired (s : Mn) (snInfo feasible : Bool) : Mn × List MnOutput :=
  if s.handover then (s, [.changeRefuse "handover ongoing"])
  else if !snInfo then (s, [.changeRefuse "missing information"])
  else if !feasible then (s, [.changeRefuse "not possible"])
  else (s, [.changeConfirm])

/-- One step of the M-node. A release rejected, or with no reply in time, may end with the
UE context released. -/
@[req "REQ-38423-8.3.4.3-001" "REQ-38423-8.3.4.3-002" "REQ-38423-8.3.4.2-010"
  "REQ-38423-8.3.6.4-003"]
def mnStep (s : Mn) : MnEvent → Mn × List MnOutput
  | .startAddition => mnStart s .addition .additionRequest
  | .startModification => mnStart s .modification .modificationRequest
  | .startRelease k => mnRelease s k
  | .startHandover => ({ s with handover := true }, [])
  | .additionAck a => mnAck s .addition a
  | .modificationAck a => mnAck s .modification a
  | .rejected => ({ s with ongoing := none, tPrep := false }, [])
  | .prepExpiry r => mnPrepExpiry s r
  | .releaseAcknowledged => ({ s with ongoing := none, atSn := false }, [])
  | .releaseRejected => ({ s with ongoing := none }, [.releaseUeContext])
  | .modificationRequired c r k a f p => mnModificationRequired s c r k a f p
  | .changeRequired i f => mnChangeRequired s i f

/-- A required message with an item without its information, or releasing a session the
M-node does not know, is refused. -/
@[req "REQ-38423-8.3.4.4-001" "REQ-38423-8.3.4.4-003"]
theorem incomplete_required_refused (s : Mn) (c : Bool) (r k : List Nat) (a f : Nat) (p : Bool)
    (h : c = false ∨ (r.any fun i => !k.contains i) = true) :
    ∃ cause, (mnStep s (.modificationRequired c r k a f p)).2 = [.modificationRefuse cause] := by
  simp only [mnStep, mnModificationRequired]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · rcases h with h | h
        · simp_all
        · simp only [h, ite_true]
          exact ⟨_, rfl⟩

/-- A second procedure is not started while one is ongoing. -/
theorem no_parallel (s : Mn) (p : Proc) (h : s.ongoing = some p) :
    mnStep s .startAddition = (s, [.ignored]) ∧
      mnStep s .startModification = (s, [.ignored]) := by
  simp [mnStep, mnStart, h]

/-- Collisions with a prepared or ongoing modification are refused. -/
theorem collision_refused (s : Mn) (h : s.ongoing = some .modification) (c : Bool)
    (r k : List Nat) (a f : Nat) (p : Bool) :
    ∃ cause, (mnStep s (.modificationRequired c r k a f p)).2 = [.modificationRefuse cause] := by
  simp only [mnStep, mnModificationRequired]
  split
  · exact ⟨_, rfl⟩
  · simp [h]

/-! ## The S-node -/

/-- The S-node's view of one UE. -/
structure Sn where
  context : Bool := false
  tOverall : Bool := false
  /-- The S-node initiated procedure under way. -/
  ongoing : Option Proc := none
  deriving DecidableEq, Repr, Inhabited

/-- What reaches the S-node. -/
inductive SnEvent where
  /-- An admitted addition or modification; `startsOverall` from `snAdmit`. -/
  | admitted (startsOverall : Bool)
  | reconfigurationComplete
  | sendModificationRequired
  | sendChangeRequired
  | confirmed (complete : Bool)
  | refused
  | overallExpiry (releaseToo : Bool)
  /-- S-NODE MODIFICATION REQUEST while an S-node modification is ongoing: whether it only
  carries the security key, the LCID for PDCP duplication or the SN triggered indication. -/
  | modificationRequestDuringOwn (compatibleOnly : Bool)
  | releaseRequest (contextKnown canRelease : Bool)
  | ueContextRelease
  deriving DecidableEq, Repr, Inhabited

/-- What the S-node sends or does. -/
inductive SnOutput where
  | modificationRequired
  | changeRequired
  | releaseRequired
  | releaseAcknowledge
  | releaseReject (cause : String)
  | releaseContext
  | startForwarding
  | ignored
  deriving DecidableEq, Repr, Inhabited

/-- Sending a required message starts TXnDCoverall. -/
@[req "REQ-38423-8.3.4.2-001" "REQ-38423-8.3.5.2-001"]
def snRequire (s : Sn) (p : Proc) (out : SnOutput) : Sn × List SnOutput :=
  match s.ongoing with
  | none => ({ s with ongoing := some p, tOverall := true }, [out])
  | some _ => (s, [.ignored])

/-- A confirmation stops TXnDCoverall; a change confirmation also allows data forwarding.
A confirmed item without its information releases the S-node resources. -/
@[req "REQ-38423-8.3.4.2-019" "REQ-38423-8.3.5.2-006" "REQ-38423-8.3.4.4-004"
  "REQ-38423-8.3.5.4-004"]
def snConfirmed (s : Sn) (complete : Bool) : Sn × List SnOutput :=
  match s.ongoing with
  | none => (s, [.ignored])
  | some p =>
      ({ s with ongoing := none, tOverall := false },
        if !complete then [.releaseRequired]
        else if p = .changeRequired then [.startForwarding] else [])

/-- TXnDCoverall expired: the reconfiguration is regarded as not applied. For its own
required procedures the S-node may release; for an M-node initiated one it triggers the
release. -/
@[req "REQ-38423-8.3.1.4-009" "REQ-38423-8.3.3.4-009" "REQ-38423-8.3.4.4-002"
  "REQ-38423-8.3.5.4-001"]
def snExpiry (s : Sn) (releaseToo : Bool) : Sn × List SnOutput :=
  if s.tOverall then
    ({ s with ongoing := none, tOverall := false },
      if s.ongoing.isNone || releaseToo then [.releaseRequired] else [])
  else (s, [.ignored])

/-- One step of the S-node. RECONFIGURATION COMPLETE and the release request stop
TXnDCoverall; a release request for an unknown context is ignored and one the S-node cannot
confirm is rejected; a UE CONTEXT RELEASE releases at once. A modification request that
collides with an own modification makes the latter fail. -/
@[req "REQ-38423-8.3.6.4-001" "REQ-38423-8.3.6.4-004" "REQ-38423-8.3.6.3-001"
  "REQ-38423-8.3.6.2-006"]
def snStep (s : Sn) : SnEvent → Sn × List SnOutput
  | .admitted o => ({ s with context := true, tOverall := s.tOverall || o }, [])
  | .reconfigurationComplete => ({ s with tOverall := false }, [])
  | .sendModificationRequired => snRequire s .modificationRequired .modificationRequired
  | .sendChangeRequired => snRequire s .changeRequired .changeRequired
  | .confirmed c => snConfirmed s c
  | .refused => ({ s with ongoing := none, tOverall := false }, [])
  | .overallExpiry r => snExpiry s r
  | .modificationRequestDuringOwn compatible =>
      if s.ongoing = some .modificationRequired && !compatible then
        ({ s with ongoing := none, tOverall := false }, [])
      else (s, [])
  | .releaseRequest known can =>
      if !known || !s.context then (s, [.ignored])
      else if can then
        ({ context := false, tOverall := false, ongoing := none }, [.releaseAcknowledge])
      else ({ s with tOverall := false }, [.releaseReject "cannot confirm"])
  | .ueContextRelease => ({}, [.releaseContext])

-- see AMB-3842301
/-- A modification request carrying only the security key, the LCID or the SN triggered
indication, possibly with the measurement gap configuration, leaves the S-node's own
modification running; any other makes it fail and stops TXnDCoverall. -/
@[req "REQ-38423-8.3.4.2-053" "REQ-38423-8.3.4.2-054" "REQ-38423-8.3.4.4-005"]
theorem modification_collision (s : Sn) (h : s.ongoing = some .modificationRequired) :
    (snStep s (.modificationRequestDuringOwn true)).1 = s ∧
      (snStep s (.modificationRequestDuringOwn false)).1.ongoing = none ∧
      (snStep s (.modificationRequestDuringOwn false)).1.tOverall = false := by
  simp [snStep, h]

/-- RECONFIGURATION COMPLETE stops TXnDCoverall. -/
@[req "REQ-38423-8.3.1.2-139" "REQ-38423-8.3.2.2-005" "REQ-38423-8.3.3.2-154"]
theorem reconfigurationComplete_stops (s : Sn) :
    (snStep s .reconfigurationComplete).1.tOverall = false := rfl

/-- TXnDCoverall never runs without something to supervise after a release. -/
theorem release_clears (s : Sn) (h : s.context = true) :
    (snStep s (.releaseRequest true true)).1 = {} := by
  simp [snStep, h]

/-! ## RRC transfer (8.3.9) -/

/-- The content of an RRC TRANSFER. -/
inductive RrcContent where
  | splitSrbContainer
  | splitSrbDeliveryStatus (upTo : Nat)
  | ueReport
  | fastMcgToSn
  | fastMcgToMn
  | sdtSrb
  | nothing
  deriving DecidableEq, Repr, Inhabited

/-- What a node does with an RRC TRANSFER. -/
inductive RrcAction where
  /-- Deliver the encapsulated RRC message to the UE. -/
  | deliverToUe
  /-- Consider the RRC messages up to the given PDCP SN delivered. -/
  | delivered (upTo : Nat)
  | mcgFailureDetected
  | considerFromUe
  | ignore
  deriving DecidableEq, Repr, Inhabited

/-- The S-node receiving an RRC TRANSFER. Delivering PDCP-C PDUs to and from the UE and the
delivery status is the purpose of the procedure. -/
@[req "REQ-38423-8.3.9.2-001" "REQ-38423-8.3.9.2-002" "REQ-38423-8.3.9.2-003"
  "REQ-38423-8.3.9.2-004"]
def rrcAtSn : RrcContent → RrcAction
  | .splitSrbContainer => .deliverToUe
  | .fastMcgToSn => .deliverToUe
  | _ => .ignore

/-- The M-node receiving an RRC TRANSFER. -/
@[req "REQ-38423-8.3.9.2-005" "REQ-38423-8.3.9.2-006" "REQ-38423-8.3.9.1-001"
  "REQ-38423-8.3.9.1-002"]
def rrcAtMn : RrcContent → RrcAction
  | .splitSrbDeliveryStatus n => .delivered n
  | .fastMcgToMn => .mcgFailureDetected
  | _ => .ignore

/-- The SDT signalling radio bearer between the new and the old node. -/
@[req "REQ-38423-8.3.9.2-007" "REQ-38423-8.3.9.2-008"]
def rrcSdt (atNewNode : Bool) : RrcContent → RrcAction
  | .sdtSrb => if atNewNode then .deliverToUe else .considerFromUe
  | _ => .ignore

/-- A split SRB transfer not announced at bearer setup may be ignored. -/
@[req "REQ-38423-8.3.9.4-001"]
def mayIgnoreSplit (announced : Bool) : Bool := !announced

/-! ## Activity notification (8.3.11) -/

/-- A "re-activated" report for an object that was not "inactive" is ignored. -/
@[req "REQ-38423-8.3.11.3-001"]
def activity (inactive : List Nat) (obj : Nat) (reactivated : Bool) : List Nat :=
  if reactivated then
    (if inactive.contains obj then inactive.filter (· != obj) else inactive)
  else obj :: inactive.filter (· != obj)

theorem activity_ignored (inactive : List Nat) (obj : Nat) (h : obj ∉ inactive) :
    activity inactive obj true = inactive := by
  simp [activity, h]

/-! ## E-UTRA NR cell resource coordination (8.3.12) -/

/-- Resources of the ng-eNB, per subframe or resource block index. -/
abbrev Alloc := Nat → Bool

/-- The full ng-eNB allocation the gNB computes from the most recent data traffic and
protected resource indications: protected resources take priority. -/
@[req "REQ-38423-8.3.12.2-002" "REQ-38423-8.3.12.2-003" "REQ-38423-8.3.12.2-004"]
def fullAllocation (traffic prot : Alloc) : Alloc := fun i => prot i || traffic i

/-- What the gNB may use after the exchange: what the ng-eNB does not, so the two converge to
a shared resource. -/
@[req "REQ-38423-8.3.12.1-001"]
def gnbShare (wanted full : Alloc) : Alloc := fun i => wanted i && !full i

theorem protected_never_given (traffic prot wanted : Alloc) (i : Nat) (h : prot i = true) :
    gnbShare wanted (fullAllocation traffic prot) i = false := by
  simp [gnbShare, fullAllocation, h]

theorem no_conflict (wanted full : Alloc) (i : Nat) (h : gnbShare wanted full i = true) :
    full i = false := by
  simp only [gnbShare, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact h.2

/-- With network sharing over one signalling transport the Interface Instance Indication is
included in the request and the response. -/
@[req "REQ-38423-8.3.12.2-001"]
def interfaceInstanceNeeded (multipleCellIds sharedXnC : Bool) : Bool :=
  multipleCellIds && sharedXnC

/-! ## SCG failure transfer (8.3.18) -/

/-- The node told about an SCG failure whose root cause lies elsewhere: the M-node. -/
@[req "REQ-38423-8.3.18.1-001"]
def scgFailureReceiver (causeElsewhere : Bool) : Option String :=
  if causeElsewhere then some "M-NG-RAN node" else none

/-! ## UP security after a path switch -/

/-- For a split session with a "preferred" indication in the path switch acknowledge, the
M-node may keep the current policy. -/
@[req "REQ-38423-8.3.3.2-159"]
def policyAfterSwitch (current wanted : Bool) (keep : Bool) : Bool :=
  if keep then current else wanted

end FiveGLean.TS38423.Dc
