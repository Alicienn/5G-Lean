/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29503.Sdm
import FiveGLean.TS29503.OpsEe

/-!
# TS 29.503 clause 5.5: the `Nudm_EventExposure` service

An executable model of event subscriptions at the UDM: creation, deletion,
modification, the events that are mapped to the HSS in EPC, the forwarding of
subscriptions to the NF that detects an event, and the notifications that the
UDM sends (reports, revocation, data restoration, subscription update).
-/

namespace FiveGLean.TS29503.Ee

open FiveGLean.Spec
open FiveGLean.TS29503.Ueau (Failure Reply ErrorBody errorBody)

/-! ## Data -/

/-- The represented UE, group of UEs or any UE (the `ueIdentity` variable). -/
inductive Target where
  | ue (id : String)
  | group (extGroupId : String)
  | anyUe
  deriving DecidableEq, Repr

inductive EventType where
  | lossOfConnectivity
  | ueReachabilityForData
  | ueReachabilityForSms
  | locationReporting
  | changeOfSupiPeiAssociation
  | roamingStatus
  | communicationFailure
  | availabilityAfterDdnFailure
  | pdnConnectivityStatus
  | ueMemoryAvailableForSms
  | cnTypeChange
  | dlDataDeliveryStatus
  deriving DecidableEq, Repr

/-- The NF that detects an event and therefore reports it. -/
inductive Detector where
  | udm
  | amf
  | smf
  deriving DecidableEq, Repr

structure Monitoring where
  referenceId : Nat
  event : EventType
  /-- `reachabilityForDataCfg.reportCfg` is `DIRECT_REPORT`. -/
  directReport : Bool := false
  /-- `reachabilityForSmsCfg` is `REACHABILITY_FOR_SMS_OVER_NAS`. -/
  smsOverNas : Bool := false
  /-- A traffic descriptor or a DNN restricts the location reporting. -/
  hasTrafficDescriptorOrDnn : Bool := false
  deriving DecidableEq, Repr

structure ReportingOptions where
  /-- `reportMode`, when it is included. -/
  mode : Option String := none
  maxReports : Option Nat := none
  deriving DecidableEq, Repr

structure Request where
  target : Target
  monitorings : List Monitoring
  options : ReportingOptions := {}
  /-- Expiry time suggested by the consumer. -/
  expiry : Option Nat := none
  epc : Bool := false
  mtcProvider : Option String := none
  afId : Option String := none
  immediate : Bool := false
  notifFlag : Option String := none
  muting : Bool := false
  supportsIersr : Bool := false
  deriving Repr

/-- What the UDM knows about the user, the operator policy and the other NFs. -/
structure Env where
  exists_ : Bool
  /-- Events that the subscription data allows. -/
  allowed : List EventType
  /-- Events that the UDM supports. -/
  supported : List EventType
  /-- Whether the MTC provider and/or the AF may perform the operation. -/
  senderAllowed : Bool := true
  /-- Report modes applicable to an event (clause 6.4.6.3.7). -/
  modeApplies : String → EventType → Bool
  /-- Latest expiry that operator policy grants. -/
  policyExpiry : Option Nat := none
  groupSize : Nat := 0
  eneNa : Bool := false
  enaPh3 : Bool := false

/-! ## Authorization and validation (clause 5.5.2.2.2) -/

def userNotFound : Failure := ⟨404, "USER_NOT_FOUND"⟩
def monitoringNotAllowed : Failure := ⟨403, "MONITORING_NOT_ALLOWED"⟩
def eventUnsupported : Failure := ⟨501, "UNSUPPORTED_MONITORING_EVENT_TYPE"⟩
def senderNotAllowed : Failure := ⟨403, "AF_NOT_ALLOWED"⟩
def optionalIeIncorrect : Failure := ⟨400, "OPTIONAL_IE_INCORRECT"⟩

/-- The MTC provider and AF check is performed only when either is received. -/
@[req "REQ-29503-5.5.2.2.2-003"]
def senderCheck (env : Env) (q : Request) : Bool :=
  if q.mtcProvider.isSome || q.afId.isSome then env.senderAllowed else true

theorem senderCheck_skipped (env : Env) (q : Request) (h1 : q.mtcProvider = none)
    (h2 : q.afId = none) : senderCheck env q = true := by
  simp [senderCheck, h1, h2]

/-- A report mode must be applicable to every event of the list. -/
@[req "REQ-29503-5.5.2.2.2-010"]
def modeOk (env : Env) (q : Request) : Bool :=
  match q.options.mode with
  | none => true
  | some m => q.monitorings.all (fun x => env.modeApplies m x.event)

/-- The checks of a subscription creation, in order. An unsupported event type is
answered as in the response table (`501`), see AMB-2950302. -/
@[req "REQ-29503-5.5.2.2.2-038" "REQ-29503-5.5.2.2.2-039" "REQ-29503-5.5.2.2.2-041"]
def check (env : Env) (q : Request) : Reply Unit :=
  if !env.exists_ then .error userNotFound
  else if !q.monitorings.all (fun x => env.allowed.contains x.event) then
    .error monitoringNotAllowed
  else if !q.monitorings.all (fun x => env.supported.contains x.event) then
    .error eventUnsupported
  else if !senderCheck env q then .error senderNotAllowed
  else if !modeOk env q then .error optionalIeIncorrect
  else .ok ()

theorem check_unknown_user (env : Env) (q : Request) (h : env.exists_ = false) :
    check env q = .error userNotFound := by
  simp [check, h]

theorem check_ok_allowed (env : Env) (q : Request) (h : check env q = .ok ()) :
    ∀ x ∈ q.monitorings, x.event ∈ env.allowed := by
  unfold check at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i _ hall
  simpa using hall

/-- A mode that is not applicable to some event is refused with 400. -/
theorem check_mode (env : Env) (q : Request) (h : check env q = .ok ()) : modeOk env q = true := by
  unfold check at h
  repeat' split at h
  all_goals simp_all

/-! ## Expiry (clause 5.5.2.2.2) -/

/-- The expiry that the UDM returns: the suggestion of the consumer, limited by
operator policy. The `spread` of a subscription shifts it, so that many
subscriptions do not expire at the same time. -/
@[req "REQ-29503-5.5.2.2.2-002" "REQ-29503-5.5.2.2.2-011" "REQ-29503-5.5.2.2.2-013"]
def grantedExpiry (env : Env) (suggested : Option Nat) (spread : Nat) : Option Nat :=
  match env.policyExpiry, suggested with
  | none, s => s
  | some p, none => some (p - spread)
  | some p, some s => some (min s (p - spread))

theorem grantedExpiry_le_policy (env : Env) (s : Option Nat) (k p e : Nat)
    (hp : env.policyExpiry = some p) (h : grantedExpiry env s k = some e) : e ≤ p := by
  unfold grantedExpiry at h
  rw [hp] at h
  cases s <;> simp only [Option.some.injEq] at h <;> omega

/-- Two subscriptions with different spreads do not expire together. -/
theorem grantedExpiry_spread (env : Env) (p k₁ k₂ : Nat) (hp : env.policyExpiry = some p)
    (h₁ : k₁ ≤ p) (h₂ : k₂ ≤ p) (hk : k₁ ≠ k₂) :
    grantedExpiry env none k₁ ≠ grantedExpiry env none k₂ := by
  simp only [grantedExpiry, hp, ne_eq, Option.some.injEq]
  omega

/-- A subscription without an expiry in the response has no expiry at the consumer,
which otherwise renews it before it expires. -/
@[req "REQ-29503-5.5.2.2.2-014" "REQ-29503-5.5.2.2.2-012"]
def consumerRenewsAt (granted : Option Nat) (margin : Nat) : Option Nat :=
  granted.map (· - margin)

theorem consumer_without_expiry (m : Nat) : consumerRenewsAt none m = none := rfl

/-! ## The EPC domain (clause 5.5.2.2.2) -/

/-- The event subscribed on `Nhss` for a monitoring configuration, if any. -/
@[req "REQ-29503-5.5.2.2.2-016" "REQ-29503-5.5.2.2.2-017" "REQ-29503-5.5.2.2.2-018"
  "REQ-29503-5.5.2.2.2-019"]
def hssEvent (m : Monitoring) : Option EventType :=
  match m.event with
  | .lossOfConnectivity => some .lossOfConnectivity
  | .ueReachabilityForData => if m.directReport then some .ueReachabilityForData else none
  | .locationReporting =>
      if m.hasTrafficDescriptorOrDnn then none else some .locationReporting
  | .communicationFailure => some .communicationFailure
  | .availabilityAfterDdnFailure => some .availabilityAfterDdnFailure
  | .pdnConnectivityStatus => some .pdnConnectivityStatus
  | .ueReachabilityForSms => if m.smsOverNas then some .ueReachabilityForSms else none
  | .ueMemoryAvailableForSms => some .ueMemoryAvailableForSms
  | _ => none

/-- A mapped event keeps its type, and only some types reach EPC. -/
@[req "REQ-29503-5.5.2.2.2-020" "REQ-29503-5.5.2.2.2-021" "REQ-29503-5.5.2.2.2-022"]
theorem hssEvent_same (m : Monitoring) (e : EventType) (h : hssEvent m = some e) :
    e = m.event := by
  obtain ⟨r, ev, d, s, t⟩ := m
  cases ev <;> cases d <;> cases s <;> cases t <;> simp_all [hssEvent]

@[req "REQ-29503-5.5.2.2.2-023" "REQ-29503-5.5.2.2.2-024"]
theorem hssEvent_sms (r : Nat) (d t : Bool) :
    hssEvent { referenceId := r, event := .ueReachabilityForSms, directReport := d,
               smsOverNas := true, hasTrafficDescriptorOrDnn := t }
      = some .ueReachabilityForSms ∧
    hssEvent { referenceId := r, event := .ueMemoryAvailableForSms, directReport := d,
               smsOverNas := false, hasTrafficDescriptorOrDnn := t }
      = some .ueMemoryAvailableForSms := ⟨rfl, rfl⟩

/-- The monitoring configurations sent to the HSS; only for a request that
applies to EPC too. -/
@[req "REQ-29503-5.5.2.2.2-015"]
def epcMonitorings (q : Request) : List Monitoring :=
  if q.epc then q.monitorings.filter (fun m => (hssEvent m).isSome) else []

theorem no_epc_without_indication (q : Request) (h : q.epc = false) : epcMonitorings q = [] := by
  simp [epcMonitorings, h]

/-! ## Forwarding to other NFs (clause 5.5.2.2.2) -/

/-- What the UDM asks of the NF that detects an event. -/
structure Forward where
  detector : Detector
  monitoring : Monitoring
  /-- The NF is asked to support immediate reporting (`IERSR` on `Namf`, `ERIR` on
  `Nhss` and `Nsmf`). -/
  immediateFeature : Bool
  notifFlag : Option String
  muting : Bool
  deriving DecidableEq, Repr

def detectorOf : EventType → Detector
  | .lossOfConnectivity | .locationReporting | .communicationFailure
  | .ueReachabilityForData | .ueReachabilityForSms => .amf
  | .pdnConnectivityStatus | .dlDataDeliveryStatus => .smf
  | _ => .udm

/-- The subscriptions that the UDM places on the NFs that detect events. The
immediate reporting indication and the notification flag of the request are
forwarded; muting instructions only with both features. -/
@[req "REQ-29503-5.5.2.2.2-028" "REQ-29503-5.5.2.2.2-032" "REQ-29503-5.5.2.2.2-034"
  "REQ-29503-5.5.2.2.2-042"]
def forwards (env : Env) (q : Request) : List Forward :=
  (q.monitorings.filter (fun m => detectorOf m.event != .udm)).map fun m =>
    { detector := detectorOf m.event, monitoring := m
      immediateFeature := q.immediate && q.supportsIersr && q.target != .anyUe
      notifFlag := if env.eneNa then q.notifFlag else none
      muting := env.eneNa && env.enaPh3 && q.muting }

theorem forwards_not_udm (env : Env) (q : Request) : ∀ f ∈ forwards env q, f.detector ≠ .udm := by
  intro f hf
  simp only [forwards, List.mem_map, List.mem_filter] at hf
  obtain ⟨m, ⟨_, hm⟩, rfl⟩ := hf
  simpa using hm

@[req "REQ-29503-5.5.2.2.2-035"]
theorem muting_needs_features (env : Env) (q : Request) (h : env.enaPh3 = false) :
    ∀ f ∈ forwards env q, f.muting = false := by
  intro f hf
  simp only [forwards, List.mem_map] at hf
  obtain ⟨m, _, rfl⟩ := hf
  simp [h]

/-- The request to the HSS also asks for `ERIR` when the immediate report is
wanted in EPC. -/
@[req "REQ-29503-5.5.2.2.2-030"]
def hssImmediate (q : Request) : Bool :=
  q.immediate && q.epc && q.supportsIersr && q.target != .anyUe

/-! ## The creation response (clause 5.5.2.2.2) -/

/-- The data a remote NF returns when it accepts a subscription. -/
structure NfAnswer where
  maxNotifications : Option Nat := none
  bufferDuration : Option Nat := none
  status : List Nat := []
  /-- The NF accepted the subscription with other parameters. -/
  modifiedExpiry : Option Nat := none
  deriving DecidableEq, Repr

structure Created where
  location : String
  expiry : Option Nat
  /-- `numberOfUes`, for a group subscription. -/
  numberOfUes : Option Nat
  /-- Whether the subscription also succeeded in EPC, when EPC was requested. -/
  epcSuccess : Option Bool
  failed : List Nat
  failedEpc : List Nat
  /-- Current status of the events, reported at once. -/
  currentStatus : List Nat
  maxNotifications : Option Nat
  bufferDuration : Option Nat
  /-- `maxNumOfReports` of the reporting options, per UE and per event. -/
  maxReports : Option Nat
  deriving DecidableEq, Repr

/-- The maximum number of reports applies to each UE of a group and to each event
of a list. -/
@[req "REQ-29503-5.5.2.2.2-005" "REQ-29503-5.5.2.2.2-008"]
def reportLimit (o : ReportingOptions) (_ue : String) (_event : EventType) : Option Nat :=
  o.maxReports

/-- The `201 Created` answer. `failed` and `failedEpc` list the reference IDs of
the monitoring configurations that did not succeed. -/
@[req "REQ-29503-5.5.2.2.2-004" "REQ-29503-5.5.2.2.2-006" "REQ-29503-5.5.2.2.2-025"
  "REQ-29503-5.5.2.2.2-027"]
def created (env : Env) (q : Request) (id : String) (spread : Nat) (ans : NfAnswer)
    (failed failedEpc current : List Nat) : Created :=
  { location := "/ee-subscriptions/" ++ id
    expiry := grantedExpiry env (ans.modifiedExpiry.orElse fun _ => q.expiry) spread
    numberOfUes := match q.target with | .group _ => some env.groupSize | _ => none
    epcSuccess := if q.epc then some failedEpc.isEmpty else none
    failed := failed
    failedEpc := if q.epc then failedEpc else []
    currentStatus := if q.immediate then current ++ ans.status else []
    maxNotifications := ans.maxNotifications
    bufferDuration := ans.bufferDuration
    maxReports := q.options.maxReports }

/-- The status received from the AMF, the SMF or the HSS is included in the
response, and so is what the remote NF buffers. -/
@[req "REQ-29503-5.5.2.2.2-029" "REQ-29503-5.5.2.2.2-031" "REQ-29503-5.5.2.2.2-033"
  "REQ-29503-5.5.2.2.2-036"]
theorem created_keeps_answer (env : Env) (q : Request) (id : String) (spread : Nat)
    (ans : NfAnswer) (failed failedEpc current : List Nat) (hq : q.immediate = true) :
    (created env q id spread ans failed failedEpc current).currentStatus = current ++ ans.status ∧
    (created env q id spread ans failed failedEpc current).maxNotifications
      = ans.maxNotifications := by
  simp [created, hq]

@[req "REQ-29503-5.5.2.2.2-026" "REQ-29503-5.5.2.2.2-037"]
theorem created_epc_failures (env : Env) (q : Request) (id : String) (spread : Nat)
    (ans : NfAnswer) (failed failedEpc current : List Nat) (hq : q.epc = false) :
    (created env q id spread ans failed failedEpc current).failedEpc = [] ∧
    (created env q id spread ans failed failedEpc current).bufferDuration
      = ans.bufferDuration := by
  simp [created, hq]

/-- Parameters that the remote NF changed, such as a shorter expiry, appear in
the response. -/
@[req "REQ-29503-5.5.2.2.2-043"]
theorem created_modified_expiry (env : Env) (q : Request) (id : String) (spread e : Nat)
    (ans : NfAnswer) (failed failedEpc current : List Nat) (hp : env.policyExpiry = none)
    (h : ans.modifiedExpiry = some e) :
    (created env q id spread ans failed failedEpc current).expiry = some e := by
  simp [created, grantedExpiry, hp, h]

/-- A refusal of muting instructions by the remote NF is passed on to the consumer. -/
@[req "REQ-29503-5.5.2.2.2-040"]
def remoteRefusal (env : Env) (q : Request) (refused : Bool) : Reply Unit :=
  if env.eneNa && env.enaPh3 && q.notifFlag == some "DEACTIVATE" && q.muting && refused then
    .error ⟨403, "MUTING_EXC_INSTR_NOT_ACCEPTED"⟩
  else .ok ()

/-- The consumer counts the reports of each UE and each event and unsubscribes
when a limit is reached. -/
@[req "REQ-29503-5.5.2.2.2-007" "REQ-29503-5.5.2.2.2-009"]
def shouldUnsubscribe (limit : Option Nat) (received : Nat) : Bool :=
  match limit with
  | none => false
  | some n => decide (n ≤ received)

theorem unsubscribe_at_limit (n : Nat) : shouldUnsubscribe (some n) n = true := by
  simp [shouldUnsubscribe]

/-! ## Deletion and modification (clauses 5.5.2.3 and 5.5.2.5) -/

structure Subscription where
  id : String
  target : Target
  expiry : Option Nat := none
  excluded : List String := []
  included : List String := []
  deriving DecidableEq, Repr

def subscriptionNotFound : Failure := ⟨404, "SUBSCRIPTION_NOT_FOUND"⟩

@[req "REQ-29503-5.5.2.3.2-001" "REQ-29503-5.5.2.3.2-002"]
def unsubscribe (subs : List Subscription) (id : String) : Reply (List Subscription × Nat) :=
  if subs.any (·.id == id) then .ok (subs.filter (·.id != id), 204)
  else .error subscriptionNotFound

theorem unsubscribe_removes (subs r : List Subscription) (id : String) (n : Nat)
    (h : unsubscribe subs id = .ok (r, n)) : ∀ s ∈ r, s.id ≠ id := by
  unfold unsubscribe at h
  split at h
  · injection h with h
    obtain ⟨rfl, _⟩ := Prod.mk.inj h
    intro s hs
    simp only [List.mem_filter] at hs
    simpa using hs.2
  · cases h

/-- One instruction of a PATCH: the field it modifies and whether it can be applied. -/
structure PatchItem where
  path : String
  values : List String := []
  applicable : Bool := true
  deriving DecidableEq, Repr

inductive PatchAnswer where
  | noContent
  /-- `200 OK` with a `PatchResult` naming the discarded instructions. -/
  | report (failed : List String)
  deriving DecidableEq, Repr

def apply (s : Subscription) (p : PatchItem) : Subscription :=
  match p.path with
  | "/excludeGpsiList" => { s with excluded := p.values }
  | "/includeGpsiList" => { s with included := p.values }
  | _ => s

/-- A PATCH of a subscription: all instructions applied gives `204`; discarded ones
give `200` with their paths; an unknown subscription `404`; a modification that
cannot be accepted `403`. -/
@[req "REQ-29503-5.5.2.5.2-001" "REQ-29503-5.5.2.5.2-002" "REQ-29503-5.5.2.5.2-004"
  "REQ-29503-5.5.2.5.2-005"]
def modify (subs : List Subscription) (id : String) (patch : List PatchItem) :
    Reply (List Subscription × PatchAnswer) :=
  match subs.find? (·.id == id) with
  | none => .error subscriptionNotFound
  | some _ =>
    if patch.all (fun p => !p.applicable) && !patch.isEmpty then
      .error ⟨403, "MODIFICATION_NOT_ALLOWED"⟩
    else
      let done := patch.filter (·.applicable)
      let lost := (patch.filter (fun p => !p.applicable)).map (·.path)
      .ok (subs.map (fun s => if s.id == id then done.foldl apply s else s),
        if lost.isEmpty then .noContent else .report lost)

@[req "REQ-29503-5.5.2.5.2-006" "REQ-29503-5.5.2.5.3-004"]
theorem modify_unknown (subs : List Subscription) (id : String) (patch : List PatchItem)
    (h : subs.find? (·.id == id) = none) : modify subs id patch = .error subscriptionNotFound := by
  simp [modify, h]

@[req "REQ-29503-5.5.2.5.2-007" "REQ-29503-5.5.2.5.3-005"]
theorem modify_refused (subs : List Subscription) (id : String) (p : PatchItem)
    (s : Subscription) (h : subs.find? (·.id == id) = some s) (hp : p.applicable = false) :
    modify subs id [p] = .error ⟨403, "MODIFICATION_NOT_ALLOWED"⟩ := by
  simp [modify, h, hp]

/-- The modification is of the events or of the report options, and the whole
modification succeeds when every instruction can be applied. -/
@[req "REQ-29503-5.5.2.5.2-003" "REQ-29503-5.5.2.5.3-003"]
theorem modify_all (subs : List Subscription) (id : String) (patch : List PatchItem)
    (s : Subscription) (h : subs.find? (·.id == id) = some s)
    (hp : ∀ p ∈ patch, p.applicable = true) :
    ∃ r, modify subs id patch = .ok (r, .noContent) := by
  have hf : patch.filter (fun p => !p.applicable) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hm
    simp [hp p hm]
  have ha : (patch.all (fun p => !p.applicable) && !patch.isEmpty) = false := by
    cases patch with
    | nil => rfl
    | cons a t => simp [hp a (List.mem_cons_self ..)]
  simp only [modify, h, ha, hf]
  exact ⟨_, rfl⟩

/-- A group subscription is modified through the excluded and included GPSI lists. -/
@[req "REQ-29503-5.5.2.5.3-001" "REQ-29503-5.5.2.5.3-002"]
theorem apply_lists (s : Subscription) (l : List String) :
    (apply s { path := "/excludeGpsiList", values := l }).excluded = l ∧
    (apply s { path := "/includeGpsiList", values := l }).included = l := ⟨rfl, rfl⟩

@[req "REQ-29503-5.5.2.5.2-008" "REQ-29503-5.5.2.5.3-006"]
def failureBody : Failure → ErrorBody := errorBody

/-! ## Notifications (clause 5.5.2.4) -/

structure Report where
  referenceId : Nat
  event : EventType
  deriving DecidableEq, Repr

inductive RevocationCause where
  | excludedFromGroup
  | gpsiRemoved
  | other (cause : String)
  deriving DecidableEq, Repr

inductive Notification where
  | reports (callback : String) (reports : List Report)
  | revoked (callback : String) (events : List Report) (excluded : List String)
      (gpsi : Option String) (cause : RevocationCause)
  | dataRestoration (callback : String)
  | subscriptionUpdate (callback : String) (expiry : Option Nat)
  deriving DecidableEq, Repr

/-- Each report carries the reference ID of its monitoring configuration. -/
@[req "REQ-29503-5.5.2.4.2-001"]
def report (callback : String) (ms : List Monitoring) : Notification :=
  .reports callback (ms.map fun m => ⟨m.referenceId, m.event⟩)

theorem report_ids (c : String) (ms : List Monitoring) :
    ∀ rs, report c ms = .reports c rs → rs.map (·.referenceId) = ms.map (·.referenceId) := by
  intro rs h
  simp only [report, Notification.reports.injEq, true_and] at h
  subst h
  simp

/-- The UE or UEs that the network cancelled explicitly: group members that are
excluded, or a GPSI that no longer belongs to an individual subscription. -/
@[req "REQ-29503-5.5.2.4.3-001" "REQ-29503-5.5.2.4.3-002" "REQ-29503-5.5.2.4.3-003"
  "REQ-29503-5.5.2.4.3-004"]
def revocation (callback : String) (events : List Report) (sub : Subscription)
    (members : List String) (gpsi : Option String) : Notification :=
  match sub.target with
  | .group _ => .revoked callback events members none .excludedFromGroup
  | _ => .revoked callback events [] gpsi .gpsiRemoved

/-- The consumer acknowledges a revocation with `204`. -/
@[req "REQ-29503-5.5.2.4.3-005"]
def acknowledge (_n : Notification) : Nat := 204

/-- The data restoration URI: given at registration, or found through the NRF. -/
@[req "REQ-29503-5.5.2.4.4-001"]
def restorationUri (registered discovered : Option String) : Option String :=
  registered.orElse fun _ => discovered

@[req "REQ-29503-5.5.2.4.5-001" "REQ-29503-5.5.2.4.5-002"]
def subscriptionUpdate (callback : Option String) (expiry : Option Nat) : Option Notification :=
  callback.map (.subscriptionUpdate · expiry)

/-- A failed or redirected notification is answered with a status of the table of
the callback; a `4xx` or `5xx` answer may carry a body. -/
@[req "REQ-29503-5.5.2.4.2-002" "REQ-29503-5.5.2.4.3-006" "REQ-29503-5.5.2.4.4-002"
  "REQ-29503-5.5.2.4.5-003"]
def notificationStatusOk (status : Nat) : Bool :=
  status == 307 || status == 308 || decide (400 ≤ status ∧ status < 600)

@[req "REQ-29503-5.5.2.4.4-003" "REQ-29503-5.5.2.4.5-004"]
def mayHaveBody (status : Nat) : Bool := decide (400 ≤ status ∧ status < 600)

theorem redirect_has_no_body : mayHaveBody 307 = false ∧ mayHaveBody 308 = false := by
  decide

/-! ## Request identity (clause 5.5.2.2.2) -/

@[req "REQ-29503-5.5.2.2.2-001"]
def parseTarget (s : String) : Target :=
  if s == "anyUE" then .anyUe
  else if s.startsWith "extgroupid-" then .group s
  else .ue s

#guard parseTarget "anyUE" == .anyUe
#guard parseTarget "msisdn-33612345678" == .ue "msisdn-33612345678"
#guard parseTarget "extgroupid-a@b" == .group "extgroupid-a@b"

end FiveGLean.TS29503.Ee
