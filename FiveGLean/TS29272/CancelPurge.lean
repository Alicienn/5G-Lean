/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29272.LocationNode

/-!
# TS 29.272 clauses 5.2.1.2 and 5.2.1.3: Cancel Location and Purge UE
-/

namespace FiveGLean.TS29272

open FiveGLean.Spec

/-! ## Cancel Location -/

/-- Why the HSS invokes Cancel Location: subscription withdrawn or no longer allowing PS or EPC
access, a new serving node, an initial attach, the end of a disaster condition. -/
inductive CancelReason where
  | withdrawal | noPsService | noEpcAccess | newMme | newSgsn | initialAttach | disasterOver
  deriving DecidableEq, Repr

/-- The procedure is used between HSS and MME or SGSN, invoked by the HSS, to delete a
subscriber record. -/
@[req "REQ-29272-5.2.1.2.1-001" "REQ-29272-5.2.1.2.1-002"]
def clrInvoker : String := "HSS"

/-- The reasons of clause 5.2.1.2.1 and the HSS behaviour: every reason gives a cancellation
type. -/
@[req "REQ-29272-5.2.1.2.1-003" "REQ-29272-5.2.1.2.1-004" "REQ-29272-5.2.1.2.1-005"
  "REQ-29272-5.2.1.2.1-006"]
def cancelTypeFor : CancelReason → CancellationType
  | .withdrawal | .noPsService | .noEpcAccess => .subscriptionWithdrawal
  | .newMme => .mmeUpdate
  | .newSgsn => .sgsnUpdate
  | .initialAttach => .initialAttach
  | .disasterOver => .disasterConditionTerminated

/-- The HSS uses it on withdrawal, on a move to a new MME or SGSN, or when Core Network
Restrictions forbid EPC. -/
@[req "REQ-29272-5.2.1.2.3-001" "REQ-29272-5.2.1.2.3-004"]
theorem withdrawal_when_no_service (r : CancelReason)
    (h : r = .withdrawal ∨ r = .noPsService ∨ r = .noEpcAccess) :
    cancelTypeFor r = .subscriptionWithdrawal := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- A new MME area gives "MME Update Procedure", a new SGSN area "SGSN Update Procedure", an
initial attach "Initial Attach Procedure". -/
@[req "REQ-29272-5.2.1.2.3-005" "REQ-29272-5.2.1.2.3-006" "REQ-29272-5.2.1.2.3-007"
  "REQ-29272-5.2.1.2.3-010"]
theorem cancelTypes_move : cancelTypeFor .newMme = .mmeUpdate ∧ cancelTypeFor .newSgsn = .sgsnUpdate
    ∧ cancelTypeFor .initialAttach = .initialAttach
    ∧ cancelTypeFor .disasterOver = .disasterConditionTerminated := by decide

/-- A combined HSS+UDM also cancels when the UE moved to a new AMF and the AMF asked to cancel
the MME or SGSN, with the types of TS 29.563 clause 5.4.2.2. -/
@[req "REQ-29272-5.2.1.2.3-002" "REQ-29272-5.2.1.2.3-003"]
def udmCancels (movedToAmf amfAsks : Bool) : Bool := movedToAmf && amfAsks

/-- CLR-Flags to a combined node during an initial attach names the affected part. -/
@[req "REQ-29272-5.2.1.2.3-008"]
def clrFlagsFor (combined initialAttach s6a : Bool) : List ClrFlag :=
  if combined && initialAttach && s6a then [.s6aIndicator] else []

/-- Disaster condition over while the UE is attached for disaster roaming (indication given in
the ULR): the HSS may cancel. -/
@[req "REQ-29272-5.2.1.2.3-009"]
def disasterCancelAllowed (indicatedInUlr conditionOver : Bool) : Bool :=
  indicatedInUlr && conditionOver

/-- The effect of a Cancel Location in the node. -/
structure CancelEffect where
  result : ResultCode := .success
  deleteData : Bool
  detach : Bool
  reattach : Bool
  unregisterSms : Bool
  deriving DecidableEq, Repr

/-- The node checks that the IMSI is known and the Cancellation Type: withdrawal deletes the
data and detaches (with immediate re-attach when the flag asks); initial attach keeps the data
and, in an MME (or the MME part of a combined node) registered for SMS, ends that registration;
disaster termination deletes the data. An unknown IMSI is answered with DIAMETER_SUCCESS and
nothing else happens. -/
@[req "REQ-29272-5.2.1.2.2-001" "REQ-29272-5.2.1.2.2-002" "REQ-29272-5.2.1.2.2-003"
  "REQ-29272-5.2.1.2.2-005"]
def cancelInNode (known : Bool) (node : NodeKind) (smsRegistered : Bool) (t : CancellationType)
    (clrFlags : Nat) : CancelEffect :=
  if !known then
    { deleteData := false, detach := false, reattach := false, unregisterSms := false }
  else match t with
    | .subscriptionWithdrawal =>
      { deleteData := true, detach := true, reattach := reattachRequested clrFlags,
        unregisterSms := false }
    | .initialAttach =>
      { deleteData := false, detach := false, reattach := false,
        unregisterSms := smsRegistered && (node == .mme ||
          (node == .combined && clrFlags.testBit ClrFlag.s6aIndicator.bit)) }
    | .disasterConditionTerminated =>
      { deleteData := true, detach := false, reattach := false, unregisterSms := false }
    | _ => { deleteData := true, detach := false, reattach := false, unregisterSms := false }

/-- A cancellation is answered with DIAMETER_SUCCESS, whether the IMSI is known or not. -/
@[req "REQ-29272-5.2.1.2.2-004" "REQ-29272-5.2.1.2.2-007"]
theorem cancel_success (k : Bool) (n : NodeKind) (s : Bool) (t : CancellationType) (f : Nat) :
    (cancelInNode k n s t f).result = .success := by
  cases k <;> cases t <;> rfl

/-- For an unknown IMSI nothing is deleted, detached or unregistered. -/
theorem cancel_unknown (n : NodeKind) (s : Bool) (t : CancellationType) (f : Nat) :
    cancelInNode false n s t f =
      { deleteData := false, detach := false, reattach := false, unregisterSms := false } := rfl

/-- "Initial Attach Procedure" never deletes the subscription data. -/
theorem cancel_initialAttach_keeps (n : NodeKind) (s : Bool) (f : Nat) :
    (cancelInNode true n s .initialAttach f).deleteData = false := rfl

/-- "Disaster condition terminated" deletes them; the MME may record the type. -/
@[req "REQ-29272-5.2.1.2.2-009" "REQ-29272-5.2.1.2.2-010"]
theorem cancel_disaster_deletes (n : NodeKind) (s : Bool) (f : Nat) :
    (cancelInNode true n s .disasterConditionTerminated f).deleteData = true := rfl

/-- The MME registered for SMS considers itself unregistered after an initial attach cancel. -/
@[req "REQ-29272-5.2.1.2.2-006"]
theorem cancel_initialAttach_sms (f : Nat) :
    (cancelInNode true .mme true .initialAttach f).unregisterSms = true := rfl

/-- A single combined node checks the Cancellation-Type for the part concerned. -/
@[req "REQ-29272-5.2.1.2.2-008"]
def combinedChecksType (servesBothAccesses : Bool) : Bool := servesBothAccesses

/-! ## Purge UE -/

/-- The purge is initiated by manual action or after long inactivity. -/
inductive PurgeCause where | mmi | inactivity
  deriving DecidableEq, Repr

/-- The Purge UE Requests a node sends, each given by the flags it stands for: the MME sets
"UE Purged in the MME", the SGSN "UE Purged in SGSN"; a combined node with one Origin-Host sends
one request for all registered accesses; with different hosts it sends two, as if it were not
combined. -/
@[req "REQ-29272-5.2.1.3.2-001" "REQ-29272-5.2.1.3.2-002" "REQ-29272-5.2.1.3.2-003"
  "REQ-29272-5.2.1.3.2-005"]
def purgesSent (kind : NodeKind) (sameOriginHost : Bool) : List (List PurFlag) :=
  match kind with
  | .mme => [[.purgedInMme]]
  | .sgsn => [[.purgedInSgsn]]
  | .combined => if sameOriginHost then [[.purgedInMme, .purgedInSgsn]]
    else [[.purgedInMme], [.purgedInSgsn]]

theorem purgesSent_separate : (purgesSent .combined false).length = 2 := rfl

/-- The procedure informs the HSS that the profile was deleted. -/
@[req "REQ-29272-5.2.1.3.1-001" "REQ-29272-5.2.1.3.1-002" "REQ-29272-5.2.1.3.1-005"]
structure PurgeRequest where
  imsi : String
  originHost : String
  /-- PUR-Flags: the part of a combined node that purged; empty without Partial Purge. -/
  partialFlags : List PurFlag := []
  lastKnownMmeLocation : Option String := none
  lastKnownSgsnLocation : Option String := none
  deriving Repr

/-- With the Partial Purge feature a combined node may report a purge of one part only. -/
@[req "REQ-29272-5.2.1.3.2-004"]
def partialPurgeAllowed (hssSupports : Bool) (part : List PurFlag) : Option (List PurFlag) :=
  if hssSupports then some part else none

/-- The answer: result, freeze flags and the updated record. -/
structure PurgeOutcome where
  result : ResultCode
  freezeM : Bool
  freezeP : Bool
  record : HssRecord
  deriving Repr

/-- The HSS processing of a Purge UE Request. `known` says the IMSI is in the database;
`partialSupport` that the HSS supports Partial Purge. -/
@[req "REQ-29272-5.2.1.3.3-001" "REQ-29272-5.2.1.3.3-002" "REQ-29272-5.2.1.3.3-003"]
def purgeUe (known partialSupport : Bool) (r : HssRecord) (q : PurgeRequest) : PurgeOutcome :=
  if !known then ⟨.userUnknown, false, false, r⟩
  else
    let mme := r.mmeIdentity == some q.originHost
    let sgsn := r.sgsnIdentity == some q.originHost
    let onlyMme := partialSupport && q.partialFlags == [.purgedInMme]
    let onlySgsn := partialSupport && q.partialFlags == [.purgedInSgsn]
    let whole := !partialSupport || (q.partialFlags != [.purgedInMme] &&
      q.partialFlags != [.purgedInSgsn])
    let markMme (x : HssRecord) :=
      { x with purgedMme := true, lastMmeLocation := q.lastKnownMmeLocation }
    let markSgsn (x : HssRecord) :=
      { x with purgedSgsn := true, lastSgsnLocation := q.lastKnownSgsnLocation }
    if mme && sgsn then
      if onlyMme then ⟨.success, true, false, markMme r⟩
      else if onlySgsn then ⟨.success, false, true, markSgsn r⟩
      else if whole then ⟨.success, true, true, markMme (markSgsn r)⟩
      else ⟨.success, false, false, r⟩
    else if mme then ⟨.success, true, false, markMme r⟩
    else if sgsn then ⟨.success, false, true, markSgsn r⟩
    else ⟨.success, false, false, r⟩

/-- Unknown IMSI: DIAMETER_ERROR_USER_UNKNOWN and nothing changes. -/
theorem purge_unknown (p : Bool) (r : HssRecord) (q : PurgeRequest) :
    purgeUe false p r q = ⟨.userUnknown, false, false, r⟩ := rfl

/-- A request from a node that is neither the stored MME nor SGSN clears both freeze bits and
changes nothing. -/
@[req "REQ-29272-5.2.1.3.3-008"]
theorem purge_stranger (p : Bool) (r : HssRecord) (q : PurgeRequest)
    (h1 : r.mmeIdentity ≠ some q.originHost) (h2 : r.sgsnIdentity ≠ some q.originHost) :
    purgeUe true p r q = ⟨.success, false, false, r⟩ := by
  simp [purgeUe, h1, h2]

/-- A request from the stored MME only freezes the M-TMSI. -/
@[req "REQ-29272-5.2.1.3.3-006"]
theorem purge_mme_only (p : Bool) (r : HssRecord) (q : PurgeRequest)
    (h1 : r.mmeIdentity = some q.originHost) (h2 : r.sgsnIdentity ≠ some q.originHost) :
    (purgeUe true p r q).freezeM = true ∧ (purgeUe true p r q).freezeP = false ∧
      (purgeUe true p r q).record.purgedMme = true := by
  simp [purgeUe, h1, h2]

/-- A request from the stored SGSN only freezes the P-TMSI. -/
@[req "REQ-29272-5.2.1.3.3-007"]
theorem purge_sgsn_only (p : Bool) (r : HssRecord) (q : PurgeRequest)
    (h1 : r.mmeIdentity ≠ some q.originHost) (h2 : r.sgsnIdentity = some q.originHost) :
    (purgeUe true p r q).freezeP = true ∧ (purgeUe true p r q).freezeM = false ∧
      (purgeUe true p r q).record.purgedSgsn = true := by
  simp [purgeUe, h1, h2]

/-- A combined node without Partial Purge freezes both identities. -/
@[req "REQ-29272-5.2.1.3.3-005"]
theorem purge_combined_whole (r : HssRecord) (q : PurgeRequest)
    (h1 : r.mmeIdentity = some q.originHost) (h2 : r.sgsnIdentity = some q.originHost) :
    (purgeUe true false r q).freezeM = true ∧ (purgeUe true false r q).freezeP = true := by
  simp [purgeUe, h1, h2]

/-- With Partial Purge, a purge in the MME part alone freezes only the M-TMSI. -/
@[req "REQ-29272-5.2.1.3.3-004"]
theorem purge_combined_partial (r : HssRecord) (q : PurgeRequest)
    (h1 : r.mmeIdentity = some q.originHost) (h2 : r.sgsnIdentity = some q.originHost)
    (h3 : q.partialFlags = [.purgedInMme]) :
    (purgeUe true true r q).freezeM = true ∧ (purgeUe true true r q).freezeP = false := by
  simp [purgeUe, h1, h2, h3]

/-- The node handles the answer: on success it blocks the frozen identities from immediate
reuse. -/
@[req "REQ-29272-5.2.1.3.2-006" "REQ-29272-5.2.1.3.2-007" "REQ-29272-5.2.1.3.2-008"
  "REQ-29272-5.2.1.3.2-009"]
def blockedAfterPurge (node : NodeKind) (result : ResultCode) (freezeM freezeP : Bool) :
    Bool × Bool :=
  if result != .success then (false, false)
  else match node with
    | .mme => (freezeM, false)
    | .sgsn => (false, freezeP)
    | .combined => (freezeM, freezeP)

/-- A combined node blocks both as indicated. -/
@[req "REQ-29272-5.2.1.3.2-010" "REQ-29272-5.2.1.3.2-011"]
theorem blocked_combined (a b : Bool) : blockedAfterPurge .combined .success a b = (a, b) := rfl

theorem blocked_failure (n : NodeKind) (a b : Bool) :
    blockedAfterPurge n .userUnknown a b = (false, false) := rfl

end FiveGLean.TS29272
