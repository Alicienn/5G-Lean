/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Erab
import FiveGLean.RanAp.Proc
import FiveGLean.RanAp.S1.Messages

/-!
# Message contents, reports to the MME and causes (clauses 8.2 to 8.4)

What the request messages must and may carry, the information the eNB reports alongside a
response (location, secondary RAT usage, paging recommendations) and what the MME does with it,
and the precision of the causes of failed E-RABs.
-/

namespace FiveGLean.TS36413

/-! ## Contents of the E-RAB and context requests -/

/-- The IE names of an S1AP message with a given presence. -/
def iesOf (msg : String) (p : FiveGLean.RanAp.Presence) : List String :=
  match FiveGLean.RanAp.lookupMsg FiveGLean.RanAp.S1.messages msg with
  | none => []
  | some m => (m.ies.filter (·.presence == p)).map (·.name)

/-- The E-RAB SETUP REQUEST and E-RAB MODIFY REQUEST carry their E-RAB list, and the E-RAB
RELEASE COMMAND its list, as mandatory IEs. -/
@[req "REQ-36413-8.2.1.2-001" "REQ-36413-8.2.2.2-001" "REQ-36413-8.2.3.2.1-001"]
theorem erab_lists_mandatory :
    "id-E-RABToBeSetupListBearerSUReq" ∈ iesOf "E-RABSetupRequest" .mandatory ∧
      "id-E-RABToBeModifiedListBearerModReq" ∈ iesOf "E-RABModifyRequest" .mandatory ∧
      "id-E-RABToBeReleasedList" ∈ iesOf "E-RABReleaseCommand" .mandatory := by
  decide

/-- The optional IEs the request messages may contain. -/
@[req "REQ-36413-8.2.1.2-013" "REQ-36413-8.2.2.2-008"
  "REQ-36413-8.2.3.2.1-007" "REQ-36413-8.3.1.2-009"]
theorem optional_ies_allowed :
    "id-uEaggregateMaximumBitrate" ∈ iesOf "E-RABSetupRequest" .optional ∧
      "id-uEaggregateMaximumBitrate" ∈ iesOf "E-RABModifyRequest" .optional ∧
      "id-NAS-PDU" ∈ iesOf "E-RABReleaseCommand" .optional ∧
      "id-TraceActivation" ∈ iesOf "InitialContextSetupRequest" .optional := by
  decide

/-- A parameter is sent in E-RAB MODIFY REQUEST only when its value changes. -/
@[req "REQ-36413-8.2.2.2-002"]
def changedValue {α : Type} [DecidableEq α] (old new : α) : Option α :=
  if old = new then none else some new

theorem unchanged_not_sent {α : Type} [DecidableEq α] (a : α) : changedValue a a = none := by
  simp [changedValue]

theorem changed_sent {α : Type} [DecidableEq α] (a b v : α) (h : changedValue a b = some v) :
    v = b ∧ a ≠ b := by
  unfold changedValue at h
  split at h
  · simp at h
  · rename_i hne
    simp only [Option.some.injEq] at h
    exact ⟨h.symm, hne⟩

/-! ## Causes of failed E-RABs -/

/-- The cause of an E-RAB that cannot be set up is specific, never "unspecified". -/
@[req "REQ-36413-8.2.1.2-034"]
theorem setup_cause_precise (p : Policy) (active : List Erab) (ids : List ErabId) (it : SetupItem)
    (c : Cause) (h : admitItem p active ids it = .error c) : c ≠ .unspecified := by
  have key : ∀ (a b : Option Cause), a ≠ some .unspecified → b ≠ some .unspecified →
      (a.orElse fun _ => b) ≠ some .unspecified := by
    intro a b ha hb
    cases a <;> simp_all [Option.orElse]
  unfold admitItem at h
  split at h
  · rename_i hc
    simp only [Except.error.injEq] at h
    subst h
    intro hu
    subst hu
    revert hc
    refine key _ _ ?_ (key _ _ ?_ (key _ _ ?_ (key _ _ ?_ ?_)))
    · unfold duplicateRefusal
      split <;> simp
    · unfold activeRefusal
      split <;> simp
    · unfold qosRefusal
      split <;> simp
    · unfold correlationRefusal
      split <;> simp
    · unfold integrityRefusal
      split <;> simp
  · split at h
    · simp at h
    · simp only [Except.error.injEq] at h
      subst h
      simp

/-- Likewise for an E-RAB that cannot be modified. -/
@[req "REQ-36413-8.2.2.2-016"]
theorem modify_cause_precise (p : Policy) (ids : List ErabId) (table : List Erab) (it : ModifyItem)
    (c : Cause) (h : modifyOne p ids table it = .error c) : c ≠ .unspecified := by
  unfold modifyOne modifyQosRefusal at h
  intro hu
  subst hu
  repeat' split at h
  all_goals simp_all

/-- The MME hands the core network's failure cause to the eNB as it is. -/
@[req "REQ-36413-8.2.4.2-012"]
def mmeModificationCause (core : Cause) : Cause := core

/-! ## Reports from the eNB and their handling at the MME -/

/-- What an eNB message may add to the outcome of a procedure. -/
structure EnbReport where
  location : Option Nat := none
  /-- Secondary RAT usage report entries. -/
  usage : List Nat := []
  recommendedForPaging : Option (List Nat) := none
  cellAndCoverageLevel : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- The eNB includes location information when it supports it and has it. -/
@[req "REQ-36413-8.2.1.2-035" "REQ-36413-8.2.2.2-018"
  "REQ-36413-8.2.3.2.1-015" "REQ-36413-8.2.3.2.2-002"]
def reportLocation (supported : Bool) (location : Option Nat) : Option Nat :=
  if supported then location else none

@[req "REQ-36413-8.3.3.2-005" "REQ-36413-8.3.7.2-007"]
theorem location_reported_when_supported (l : Option Nat) :
    reportLocation true l = l ∧ reportLocation false l = none := ⟨rfl, rfl⟩

/-- What the MME keeps about the UE from the reports. -/
structure MmeUeReports where
  location : Option Nat := none
  usage : List Nat := []
  recommendedForPaging : Option (List Nat) := none
  cellAndCoverageLevel : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- The MME's handling of a report: location and paging information replace the stored ones,
usage reports are added to the charging data as TS 23.401 describes. -/
@[req "REQ-36413-8.2.1.2-036" "REQ-36413-8.2.2.2-019"
  "REQ-36413-8.2.3.2.1-017" "REQ-36413-8.2.3.2.2-004"]
def mmeHandleReport (supported : Bool) (k : MmeUeReports) (r : EnbReport) : MmeUeReports :=
  { location := r.location.orElse fun _ => k.location,
    usage := k.usage ++ r.usage,
    recommendedForPaging :=
      (if supported then r.recommendedForPaging else none).orElse fun _ => k.recommendedForPaging,
    cellAndCoverageLevel :=
      (if supported then r.cellAndCoverageLevel else none).orElse fun _ => k.cellAndCoverageLevel }

/-- Usage reports are never lost, from any of the messages that carry them. -/
@[req "REQ-36413-8.2.3.2.1-018" "REQ-36413-8.2.3.2.2-005"
  "REQ-36413-8.2.4.2-003" "REQ-36413-8.3.2.2-002"]
theorem usage_kept (s : Bool) (k : MmeUeReports) (r : EnbReport) :
    (mmeHandleReport s k r).usage = k.usage ++ r.usage := rfl

/-- The paging recommendations and the coverage level received in the release and suspend
messages are stored for subsequent paging. -/
@[req "REQ-36413-8.3.3.2-007" "REQ-36413-8.3.3.2-008"
  "REQ-36413-8.3.7.2-003" "REQ-36413-8.3.7.2-004"]
theorem paging_information_stored (k : MmeUeReports) (r : EnbReport) (l : List Nat)
    (c : Nat × Nat) (h : r.recommendedForPaging = some l) (h' : r.cellAndCoverageLevel = some c) :
    (mmeHandleReport true k r).recommendedForPaging = some l ∧
      (mmeHandleReport true k r).cellAndCoverageLevel = some c := by
  simp [mmeHandleReport, h, h']

@[req "REQ-36413-8.3.3.2-006" "REQ-36413-8.3.3.2-009"
  "REQ-36413-8.3.7.2-005" "REQ-36413-8.2.4.2-014"]
theorem location_replaced (s : Bool) (k : MmeUeReports) (r : EnbReport) (l : Nat)
    (h : r.location = some l) : (mmeHandleReport s k r).location = some l := by
  simp [mmeHandleReport, h]

/-- The MME verifies the CSG membership of the UE with the CSG information and, when received,
the PLMN identity; the result goes back in the CSG Membership Status. -/
@[req "REQ-36413-8.2.4.2-010" "REQ-36413-8.2.4.2-011"]
def csgVerify (member : Nat → Option Nat → Bool) (csgId : Nat) (plmn : Option Nat) : Bool :=
  member csgId plmn

/-- Tunnel information for BBF access is used in the core network as TS 23.139 specifies. -/
@[req "REQ-36413-8.2.4.2-013"]
def forwardBbfTunnel (supported : Bool) (info : Option Nat) : Option Nat :=
  if supported then info else none

/-! ## Command and authorisation handling -/

/-- The eNB answers an E-RAB RELEASE COMMAND with every requested ID in one of the two lists of
the response, whatever it receives. -/
@[req "REQ-36413-8.2.3.2.1-014"]
theorem release_always_answered (table : List Erab) (ids : List ErabId) (i : ErabId)
    (h : i ∈ ids) :
    i ∈ (release table ids).released ∨ i ∈ (release table ids).failed.map (·.1) :=
  ((release_reports_once table ids).2 i).mp h

/-- The target eNB triggers a local error when the source had the Subscriber Profile ID but did
not put it in the transparent container. -/
@[req "REQ-36413-8.4.2.4-003"]
def spidLocalError (availableAtSource inContainer : Bool) : Bool :=
  availableAtSource && !inContainer

/-- A proximity or V2X service, as named by the authorisation IEs. -/
abbrev Service := Nat

/-- The services the UE keeps after an authorisation update: the ones marked "not authorized"
are no longer accessible. -/
@[req "REQ-36413-8.4.4.2-023" "REQ-36413-8.4.4.2-026" "REQ-36413-8.4.4.2-047"]
def afterAuthorisation (supported : Bool) (authorised : Service → Option Bool)
    (active : List Service) : List Service :=
  if supported then active.filter fun s => authorised s != some false else active

theorem revoked_not_accessible (a : Service → Option Bool) (l : List Service) (s : Service)
    (h : a s = some false) : s ∉ afterAuthorisation true a l := by
  simp [afterAuthorisation, h]

end FiveGLean.TS36413
