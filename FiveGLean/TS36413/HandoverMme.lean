/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.StatusTransfer
import FiveGLean.TS36413.Security

/-!
# The MME side of handover: preparation, cancel, notification and path switch

Clauses 8.4.1, 8.4.3, 8.4.4 and 8.4.5.
-/

namespace FiveGLean.TS36413

/-! ## Handover Preparation: CSG access control -/

/-- The CSG information of HANDOVER REQUIRED. -/
structure RequiredCsg where
  csgId : Option Nat := none
  /-- `Cell Access Mode` = "hybrid". -/
  hybrid : Bool := false

/-- What the MME does towards the target. -/
inductive PreparationDecision where
  /-- Continue, propagating the CSG Id and the membership status (`none`: not provided). -/
  | toTarget (csgId : Option Nat) (member : Option Bool)
  /-- HANDOVER PREPARATION FAILURE. -/
  | failure (cause : Cause)
  deriving DecidableEq, Repr

/-- The MME's access control. For a closed CSG target (no `Cell Access Mode`) it uses the CSG
subscription data: on success, or when an E-RAB has a particular ARP value, the handover goes on
(with "non member" for the latter); otherwise it fails. For a hybrid target the membership status
is computed and passed on. -/
@[req "REQ-36413-8.4.1.2-018" "REQ-36413-8.4.1.2-019"
  "REQ-36413-8.4.1.2-020" "REQ-36413-8.4.1.3-001"]
def csgAccess (subscribed : Nat → Bool) (particularArp : Bool) (r : RequiredCsg) :
    PreparationDecision :=
  match r.csgId with
  | none => .toTarget none none
  | some c =>
    if r.hybrid then .toTarget (some c) (some (subscribed c))
    else if subscribed c then .toTarget (some c) none
    else if particularArp then .toTarget (some c) (some false)
    else .failure .csgNotAccessible

theorem csg_fails_iff (s : Nat → Bool) (p : Bool) (r : RequiredCsg) (cause : Cause) :
    csgAccess s p r = .failure cause ↔
      cause = .csgNotAccessible ∧ p = false ∧ r.hybrid = false ∧
        ∃ c, r.csgId = some c ∧ s c = false := by
  unfold csgAccess
  cases hc : r.csgId with
  | none => simp
  | some c =>
    cases r.hybrid <;> cases hs : s c <;> cases p <;> cases cause <;> simp [hs]

/-- The HANDOVER COMMAND: the target's transparent container, and the E-RABs that the target
could not admit in the list of E-RABs to release. -/
structure HandoverCommand where
  targetContainer : Option Nat
  toRelease : List ErabId
  deriving DecidableEq, Repr

@[req "REQ-36413-8.4.1.2-008" "REQ-36413-8.4.1.2-015"]
def handoverCommand (container : Option Nat) (requested admitted : List ErabId) :
    HandoverCommand :=
  { targetContainer := container, toRelease := requested.filter fun i => !admitted.contains i }

theorem command_releases_not_admitted (c : Option Nat) (req adm : List ErabId) (i : ErabId) :
    i ∈ (handoverCommand c req adm).toRelease ↔ i ∈ req ∧ i ∉ adm := by
  simp [handoverCommand]

/-- A direct data path indicated in HANDOVER REQUIRED is handled as TS 23.401 defines; the
source eNB may use the Direct Forwarding Path Availability it receives in the container. -/
@[req "REQ-36413-8.4.1.2-017" "REQ-36413-8.4.1.2-014" "REQ-36413-8.4.1.2-054"]
def useDirectPath (indicated supported : Bool) : Bool := indicated && supported

/-- The source eNB takes the Security Result of the container as the status of integrity
protection at the target. -/
@[req "REQ-36413-8.4.1.2-016"]
def targetIntegrityStatus (result : Option Bool) (configuredAtSource : Bool) : Bool :=
  result.getD configuredAtSource

/-- A downlink forwarding TEID and address in the command make forwarding possible. -/
@[req "REQ-36413-8.4.1.2-053"]
def forwardingPossible (teid address : Option Nat) : Bool := teid.isSome && address.isSome

/-- An E-RAB listed for forwarding without any valid tunnel pair, uplink or downlink, is a
logical error. -/
@[req "REQ-36413-8.4.1.4-001"]
def forwardingLogicalError (items : List (Option (Nat × Nat) × Option (Nat × Nat))) : Bool :=
  items.any fun i => i.1.isNone && i.2.isNone

/-- On HANDOVER CANCEL the EPC terminates the preparation, releases the resources of the
preparation and acknowledges. -/
@[req "REQ-36413-8.4.5.2-002"]
def epcCancel (prepared : List Nat) (ue : Nat) : List Nat × Bool :=
  (prepared.filter (· != ue), true)

theorem cancel_releases (p : List Nat) (ue : Nat) :
    ue ∉ (epcCancel p ue).1 ∧ (epcCancel p ue).2 = true := by
  simp [epcCancel]

/-! ## Handover Notification -/

/-- The HANDOVER NOTIFY message: sent by the target eNB when the UE has been identified in the
target cell. -/
structure HandoverNotify where
  sent : Bool
  pscell : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-36413-8.4.3.2-001" "REQ-36413-8.4.3.2-004"]
def notify (ueIdentified enDc : Bool) (pscell : Option Nat) : HandoverNotify :=
  { sent := ueIdentified, pscell := if enDc then pscell else none }

/-- The MME uses the BBF tunnel information and the LHN ID, and, when asked, tells the source
eNB with HANDOVER SUCCESS. -/
@[req "REQ-36413-8.4.3.2-002" "REQ-36413-8.4.3.2-003" "REQ-36413-8.4.3.2-005"]
def onNotify (notifySource supported : Bool) : Bool := notifySource && supported

/-! ## Path Switch (clause 8.4.4) -/

/-- What the MME knows about the path switch request. -/
structure PathSwitchRequest where
  /-- `E-RAB To Be Switched in Downlink List`. -/
  toSwitch : List ErabId
  csgId : Option Nat := none
  hybrid : Bool := false
  csgMembership : Option Bool := none
  deriving Repr

/-- The MME's context. -/
structure PathContext where
  erabs : List ErabId
  /-- The cell the UE accesses is a hybrid cell of a CSG the source cell did not have. -/
  hybridWithOtherCsg : Bool := false
  previousCsgOrHybrid : Bool := false

/-- The MME's answer. -/
inductive PathSwitchAnswer where
  | acknowledge (switched toRelease : List ErabId)
  | failure (cause : Cause)
  deriving Repr, DecidableEq

/-- The MME's decision: E-RABs not listed are implicitly released by the eNB; duplicated IDs or
a missing CSG Membership Status in a hybrid cell of another CSG fail the procedure; so does a
failure of the path switch for every listed E-RAB; otherwise the acknowledgement lists the
E-RABs that could not be switched. -/
@[req "REQ-36413-8.4.4.2-003" "REQ-36413-8.4.4.2-005"
  "REQ-36413-8.4.4.3-001" "REQ-36413-8.4.4.4-001"]
def pathSwitch (c : PathContext) (switchOk : ErabId → Bool) (r : PathSwitchRequest) :
    PathSwitchAnswer :=
  if !decide r.toSwitch.Nodup then .failure .multipleErabIdInstances
  else if c.hybridWithOtherCsg && r.csgMembership.isNone then .failure .csgNotAccessible
  else if (r.toSwitch.filter switchOk).isEmpty then .failure .unspecified
  else .acknowledge (r.toSwitch.filter switchOk) (r.toSwitch.filter fun i => !switchOk i)

/-- E-RABs of the UE context that are not in the list are considered released by the eNB. -/
@[req "REQ-36413-8.4.4.2-001"]
def implicitlyReleased (c : PathContext) (r : PathSwitchRequest) : List ErabId :=
  c.erabs.filter fun i => !r.toSwitch.contains i

theorem implicit_release_iff (c : PathContext) (r : PathSwitchRequest) (i : ErabId) :
    i ∈ implicitlyReleased c r ↔ i ∈ c.erabs ∧ i ∉ r.toSwitch := by
  simp [implicitlyReleased]

/-- An acknowledgement has at least one switched E-RAB and lists every other requested one. -/
theorem acknowledged_partition {c ok r s t} (h : pathSwitch c ok r = .acknowledge s t) :
    s ≠ [] ∧ (∀ i, i ∈ r.toSwitch ↔ i ∈ s ∨ i ∈ t) ∧ (∀ i ∈ t, ok i = false) := by
  unfold pathSwitch at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i he
        simp only [PathSwitchAnswer.acknowledge.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨fun hc => he (by rw [hc]; rfl), fun i => ?_, fun i hi => ?_⟩
        · simp only [List.mem_filter, Bool.not_eq_true']
          cases ok i <;> simp
        · simpa using (List.mem_filter.mp hi).2

/-- Duplicated E-RAB IDs fail the procedure. -/
theorem duplicates_fail (c : PathContext) (ok : ErabId → Bool) (r : PathSwitchRequest)
    (h : ¬ r.toSwitch.Nodup) : pathSwitch c ok r = .failure .multipleErabIdInstances := by
  simp [pathSwitch, h]

/-- A hybrid cell of another CSG without the CSG Membership Status fails the procedure. -/
@[req "REQ-36413-8.4.4.4-002"]
theorem hybrid_without_membership_fails (c : PathContext) (ok : ErabId → Bool)
    (r : PathSwitchRequest) (hn : r.toSwitch.Nodup) (h : c.hybridWithOtherCsg = true)
    (hm : r.csgMembership = none) : pathSwitch c ok r = .failure .csgNotAccessible := by
  simp [pathSwitch, hn, h, hm]

/-- The MME's use of the CSG information: a closed cell, a hybrid cell (membership decided by the
MME), or a UE that left a CSG or hybrid cell. -/
@[req "REQ-36413-8.4.4.2-007" "REQ-36413-8.4.4.2-008" "REQ-36413-8.4.4.2-009"]
def pathSwitchCsg (subscribed : Nat → Bool) (c : PathContext) (r : PathSwitchRequest) :
    Option (Option Nat × Bool) :=
  match r.csgId with
  | some i => some (some i, subscribed i)
  | none => if c.previousCsgOrHybrid then some (none, false) else none

/-- The eNB releases the Data Radio Bearers of the E-RABs to be released. -/
@[req "REQ-36413-8.4.4.2-006"]
def afterAcknowledge (active toRelease : List ErabId) : List ErabId :=
  active.filter fun i => !toRelease.contains i

theorem released_gone (a t : List ErabId) (i : ErabId) (h : i ∈ t) :
    i ∉ afterAcknowledge a t := by simp [afterAcknowledge, h]

/-- With `E-RAB To Be Switched in Uplink List` the eNB sends the uplink packets of these E-RABs
to the new endpoints. -/
@[req "REQ-36413-8.4.4.2-016" "REQ-36413-8.4.4.2-017"]
def uplinkEndpoint (current : Nat) (switched : List (ErabId × Nat)) (i : ErabId) : Nat :=
  ((switched.find? (·.1 == i)).map (·.2)).getD current

theorem uplink_unchanged (cur : Nat) (i : ErabId) : uplinkEndpoint cur [] i = cur := rfl

/-- What the eNB puts in the PATH SWITCH REQUEST when it has it: the RRC Resume Cause, the
GUMMEI of the serving MME, its NR security capabilities and the PSCell information. -/
structure PathSwitchOptional where
  rrcResumeCause : Option Nat
  sourceMmeGummei : Option Nat
  nrCapabilities : Option CapabilityBits
  pscell : Option Nat
  deriving Repr

@[req "REQ-36413-8.4.4.2-002" "REQ-36413-8.4.4.2-010"
  "REQ-36413-8.4.4.2-032" "REQ-36413-8.4.4.2-045"]
def pathSwitchOptional (resume gummei : Option Nat) (nr : Option CapabilityBits)
    (enDc : Bool) (pscell : Option Nat) : PathSwitchOptional :=
  { rrcResumeCause := resume, sourceMmeGummei := gummei, nrCapabilities := nr,
    pscell := if enDc then pscell else none }

/-- The acknowledgement establishes the UE-associated logical S1-connection, and may contain the
UE-AMBR, the CSG Membership Status (used in a hybrid cell) and the MME UE S1AP ID 2. -/
@[req "REQ-36413-8.4.4.2-004" "REQ-36413-8.4.4.2-012" "REQ-36413-8.4.4.2-018"]
def onPathSwitchAck (hybridCell : Bool) (membership : Option Bool) : Bool × Option Bool :=
  (true, if hybridCell then membership else none)

/-- The MME stores the NR UE security capabilities of the request and uses the BBF and LHN
information; the Security Indication of a switched E-RAB may come back in the
acknowledgement. -/
@[req "REQ-36413-8.4.4.2-020" "REQ-36413-8.4.4.2-021"
  "REQ-36413-8.4.4.2-033" "REQ-36413-8.4.4.2-052"]
def mmeOnPathSwitch (supported : Bool) (nr : Option CapabilityBits)
    (securityIndications : List ErabId) : Option CapabilityBits × List ErabId :=
  if supported then (nr, securityIndications) else (none, [])

@[req "REQ-36413-8.4.4.2-053"]
def enbSecurityIndication (supported : Bool) (indications : List (ErabId × Nat)) :
    List (ErabId × Nat) := if supported then indications else []

/-- After a PATH SWITCH REQUEST FAILURE the eNB decides what to do next. -/
@[req "REQ-36413-8.4.4.3-002"]
def afterPathFailure {α : Type} (choose : Cause → α) (c : Cause) : α := choose c

/-- A hybrid cell of another CSG without the CSG Membership Status in the acknowledgement: the
eNB considers the procedure failed and performs local error handling. -/
@[req "REQ-36413-8.4.4.4-003"]
def ackAccepted (hybridOtherCsg : Bool) (membership : Option Bool) : Bool :=
  !(hybridOtherCsg && membership.isNone)

end FiveGLean.TS36413
