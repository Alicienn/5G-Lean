/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29122.Procedures.Core

/-!
# TS 29.122 clauses 4.4.9, 4.4.10, 4.4.12 and 4.4.15: provisioning

CP parameter sets, PFDs, network parameter configurations and RACS information are provisioned
item by item: some can succeed while others fail, and each failure is reported with its code.
-/

namespace FiveGLean.TS29122.Procs.Provisioning

open FiveGLean.Spec
open FiveGLean.TS29522.Proc (Answer Backend)
open FiveGLean.TS29122.Procs

/-! ## Partial success -/

/-- A failed item and its failure code. -/
abbrev Failure := String × String

/-- The items that fail: those already provisioned elsewhere, with the duplication code, and
those that the core network function refused. -/
def failures (requested existing : List String) (refused : List Failure) (duplicate : String) :
    List Failure :=
  requested.filterMap fun i =>
    if existing.contains i then some (i, duplicate) else (refused.lookup i).map (i, ·)

/-- The items that are provisioned. -/
def successes (requested existing : List String) (refused : List Failure) : List String :=
  requested.filter fun i => !existing.contains i && (refused.lookup i).isNone

/-- Every requested item is either provisioned or reported. -/
theorem success_or_failure (requested existing : List String) (refused : List Failure)
    (dup i : String) (h : i ∈ requested) :
    i ∈ successes requested existing refused ∨
      ∃ c, (i, c) ∈ failures requested existing refused dup := by
  by_cases he : existing.contains i = true
  · refine Or.inr ⟨dup, List.mem_filterMap.mpr ⟨i, h, ?_⟩⟩
    rw [ite_eq_left he]
  · cases hr : refused.lookup i with
    | none =>
      refine Or.inl (List.mem_filter.mpr ⟨h, ?_⟩)
      rw [Bool.not_eq_true] at he
      rw [he, hr]
      rfl
    | some c =>
      refine Or.inr ⟨c, List.mem_filterMap.mpr ⟨i, h, ?_⟩⟩
      rw [ite_eq_right he, hr]
      rfl

/-- An item already provisioned is never provisioned again. -/
theorem successes_new (requested existing : List String) (refused : List Failure) (i : String)
    (h : i ∈ successes requested existing refused) : existing.contains i = false := by
  have := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.1

/-! ## CP parameters (clause 4.4.9) -/

/-- A CP provisioning subscription: its provisioned parameter sets by CP parameter set Id,
with the SCEF Reference ID of each. -/
structure CpSub where
  target : String
  sets : List (String × Nat)
  deriving Repr, DecidableEq

/-- The body of a `POST`: the UE or group, the SCS/AS and at least one parameter set. -/
@[req "REQ-29122-4.4.9-001", req "REQ-29122-4.4.9-002", req "REQ-29122-4.4.9-003"]
def cpBodyOk (targets : List (Option String)) (scsAsId : Option String)
    (setIds : List String) : Bool :=
  (targets.filterMap id).length == 1 && scsAsId.isSome && !setIds.isEmpty

/-- The SCS/AS must be authorized; operator policy may limit the number of parameter sets. -/
@[req "REQ-29122-4.4.9-004", req "REQ-29122-4.4.9-005"]
def cpRefusal (authorized : Bool) (count : Nat) (limit : Option Nat) : Option Answer :=
  if !authorized then some (.failed 403)
  else if limit.any (· < count) then some (.failed 403)
  else none

/-- The SCEF Reference ID assigned to a parameter set, derived from its Id by a map of the
SCEF. -/
def assignReferences (referenceOf : String → Nat) (setIds : List String) :
    List (String × Nat) :=
  setIds.map fun i => (i, referenceOf i)

/-- What the answer carries: status, sets provisioned (listed with their `self` URIs) and the
CP reports of the failed ones. -/
structure CpResult where
  answer : Answer
  provisioned : List (String × Nat) := []
  reports : List Failure := []
  deriving Repr, DecidableEq

/-- A `POST`: a reference is assigned to each set, the HSS is asked to update; the subscription
and one sub-resource per successful set are created, `201 Created`, with reports for the others.
When nothing is provisioned, no resource is created and the failure is returned. -/
@[req "REQ-29122-4.4.9-006", req "REQ-29122-4.4.9-007", req "REQ-29122-4.4.9-008"]
def cpCreate (s : Store CpSub) (id target : String) (referenceOf : String → Nat)
    (requested existing : List String) (hssRefused : List Failure) (failure : Nat) :
    Store CpSub × CpResult :=
  let ok := successes requested existing hssRefused
  let reports := failures requested existing hssRefused "SET_ID_DUPLICATED"
  if ok.isEmpty then (s, ⟨.failed failure, [], reports⟩)
  else (s.put id ⟨target, assignReferences referenceOf ok⟩,
    ⟨created, assignReferences referenceOf ok, reports⟩)

theorem cpCreate_nothing (s : Store CpSub) (id t : String) (r : String → Nat)
    (req ex : List String) (h : List Failure) (f : Nat)
    (hn : (successes req ex h).isEmpty = true) :
    (cpCreate s id t r req ex h f).1 = s := by
  simp [cpCreate, List.isEmpty_iff.mp hn]

/-- A `PUT` of a subscription sends the changes to the HSS: `200 OK` with the successful sets or
`204 No Content` when some succeed, otherwise a failure code and nothing is changed; failed
sets are reported. -/
@[req "REQ-29122-4.4.9-009", req "REQ-29122-4.4.9-010", req "REQ-29122-4.4.9-011",
  req "REQ-29122-4.4.9-012"]
def cpReplace (s : Store CpSub) (id : String) (referenceOf : String → Nat)
    (requested existing : List String) (hssRefused : List Failure) (failure : Nat)
    (returnBody : Bool) : Store CpSub × CpResult :=
  match s.get id with
  | none => (s, ⟨.failed 404, [], []⟩)
  | some sub =>
    let ok := successes requested existing hssRefused
    let reports := failures requested existing hssRefused "SET_ID_DUPLICATED"
    if ok.isEmpty then (s, ⟨.failed failure, [], reports⟩)
    else (s.put id { sub with sets := assignReferences referenceOf ok },
      ⟨okOrNoContent returnBody, assignReferences referenceOf ok, reports⟩)

@[req "REQ-29122-4.4.9-013"]
theorem cpReplace_reports (s : Store CpSub) (id : String) (sub : CpSub) (r : String → Nat)
    (req ex : List String) (h : List Failure) (f : Nat) (b : Bool) (hg : s.get id = some sub)
    (i : String) (hi : i ∈ req) (hx : i ∈ ex) :
    (i, "SET_ID_DUPLICATED") ∈ (cpReplace s id r req ex h f b).2.reports := by
  have : (i, "SET_ID_DUPLICATED") ∈ failures req ex h "SET_ID_DUPLICATED" :=
    List.mem_filterMap.mpr ⟨i, hi, by rw [ite_eq_left (List.contains_iff_mem.mpr hx)]⟩
  unfold cpReplace
  rw [hg]
  simp only
  split <;> exact this

/-- A `PUT` of one CP set replaces it after the HSS accepts: `200 OK` or `204 No Content`;
otherwise the resource is not updated. -/
@[req "REQ-29122-4.4.9-014", req "REQ-29122-4.4.9-015", req "REQ-29122-4.4.9-016",
  req "REQ-29122-4.4.9-017"]
def cpReplaceSet (s : Store (List String)) (setId : String) (content : List String)
    (hss : Backend) (returnBody : Bool) : Store (List String) × Answer :=
  match s.get setId with
  | none => (s, .failed 404)
  | some _ => afterBackend hss s (·.put setId content) (okOrNoContent returnBody)

/-- A failed replacement of a set is rejected with the report of its failure. -/
@[req "REQ-29122-4.4.9-018"]
def cpSetFailure (setId code : String) (status : Nat) : Answer × Failure :=
  (.failed status, (setId, code))

/-- A deletion of one CP set: the HSS is asked to delete its reference and the sub-resource is
deleted, `204 No Content`. -/
@[req "REQ-29122-4.4.9-019", req "REQ-29122-4.4.9-020", req "REQ-29122-4.4.9-021"]
def cpDeleteSet (s : Store CpSub) (id setId : String) : Store CpSub × Answer × Option Nat :=
  match s.get id with
  | none => (s, .failed 404, none)
  | some sub =>
    match sub.sets.lookup setId with
    | none => (s, .failed 404, none)
    | some ref => (s.put id { sub with sets := sub.sets.filter (·.1 != setId) }, noContent,
        some ref)

/-- A deletion of the subscription: all its references are deleted at the HSS, the resource and
its sub-resources are removed, `204 No Content`. -/
@[req "REQ-29122-4.4.9-022", req "REQ-29122-4.4.9-023", req "REQ-29122-4.4.9-024"]
def cpDelete (s : Store CpSub) (id : String) : Store CpSub × Answer × List Nat :=
  match s.get id with
  | none => (s, .failed 404, [])
  | some sub => (s.del id, noContent, sub.sets.map (·.2))

theorem cpDelete_refs (s : Store CpSub) (id : String) (sub : CpSub) (h : s.get id = some sub) :
    (cpDelete s id).2.2 = sub.sets.map (·.2) ∧ (cpDelete s id).1.get id = none := by
  simp [cpDelete, h, Store.get_del]

/-! ## PFD management (clause 4.4.10) -/

/-- The PFDs of each external Application Identifier of a transaction. -/
abbrev PfdTransaction := List (String × List String)

/-- A failure report of PFD provisioning. -/
structure PfdReport where
  externalAppIds : List String
  failureCode : String
  locationArea : Option String := none
  deriving Repr, DecidableEq

/-- What the answer to a transaction request carries. -/
structure PfdResult where
  answer : Answer
  applications : List String := []
  reports : List Failure := []
  deriving Repr, DecidableEq

/-- The SCS/AS creates, updates and removes PFDs of application identifiers; a `POST` carries
the identifiers with their PFDs, and possibly an allowed delay. -/
@[req "REQ-29122-4.4.10-001", req "REQ-29122-4.4.10-002", req "REQ-29122-4.4.10-003"]
def pfdBodyOk (body : PfdTransaction) (_allowedDelay : Option Nat) : Bool :=
  !body.isEmpty && body.all (fun a => !a.2.isEmpty)

/-- A provisioning request: authorized requests go to the PFDF; the successful applications
become sub-resources of the transaction, `201 Created` (on a `POST`) with their `self` URIs and
the reports of the failed ones. If all fail, `500` with the reports. -/
@[req "REQ-29122-4.4.10-004", req "REQ-29122-4.4.10-005", req "REQ-29122-4.4.10-006",
  req "REQ-29122-4.4.10-007"]
def pfdProvision (s : Store PfdTransaction) (id : String) (body : PfdTransaction)
    (existing : List String) (pfdfRefused : List Failure) (ok : Answer) :
    Store PfdTransaction × PfdResult :=
  let requested := body.map (·.1)
  let good := successes requested existing pfdfRefused
  let reports := failures requested existing pfdfRefused "APP_ID_DUPLICATED"
  if good.isEmpty then (s, ⟨.failed 500, [], reports⟩)
  else (s.put id (body.filter fun a => good.contains a.1), ⟨ok, good, reports⟩)

/-- When all the applications fail the answer is `500` with the reports. -/
@[req "REQ-29122-4.4.10-021"]
theorem pfdProvision_allFail (s : Store PfdTransaction) (id : String) (b : PfdTransaction)
    (e : List String) (r : List Failure) (a : Answer)
    (h : (successes (b.map (·.1)) e r).isEmpty = true) :
    (pfdProvision s id b e r a).2.answer = .failed 500 ∧
      (pfdProvision s id b e r a).1 = s := by
  simp [pfdProvision, List.isEmpty_iff.mp h]

/-- A `PUT` of a transaction sends the change to the PFDF and creates or updates the
sub-resources of the successful applications, reporting the others. -/
@[req "REQ-29122-4.4.10-008", req "REQ-29122-4.4.10-009", req "REQ-29122-4.4.10-010",
  req "REQ-29122-4.4.10-011"]
def pfdReplace (s : Store PfdTransaction) (id : String) (body : PfdTransaction)
    (existing : List String) (pfdfRefused : List Failure) : Store PfdTransaction × PfdResult :=
  match s.get id with
  | none => (s, ⟨.failed 404, [], []⟩)
  | some _ => pfdProvision s id body existing pfdfRefused ok200

/-- The patched transaction: the given applications replace the old ones. -/
def patchTransaction (old patch : PfdTransaction) : PfdTransaction :=
  patch ++ old.filter fun a => (patch.lookup a.1).isNone

/-- A partial modification with `PatchUpdate`, sent to the PFDF like a replacement. -/
@[req "REQ-29122-4.4.10-012", req "REQ-29122-4.4.10-013", req "REQ-29122-4.4.10-014",
  req "REQ-29122-4.4.10-015"]
def pfdPatch (s : Store PfdTransaction) (id : String) (features : List String)
    (patch : PfdTransaction) (existing : List String) (pfdfRefused : List Failure) :
    Store PfdTransaction × PfdResult :=
  if !features.contains "PatchUpdate" then (s, ⟨.failed 405, [], []⟩)
  else match s.get id with
    | none => (s, ⟨.failed 404, [], []⟩)
    | some old => pfdProvision s id (patchTransaction old patch) existing pfdfRefused ok200

/-- After the change the successful applications are the sub-resources, the failures are
reported. -/
@[req "REQ-29122-4.4.10-016", req "REQ-29122-4.4.10-017"]
theorem pfdProvision_reports (s : Store PfdTransaction) (id : String) (b : PfdTransaction)
    (e : List String) (r : List Failure) (a : Answer) (i : String) (hi : i ∈ b.map (·.1)) :
    i ∈ (pfdProvision s id b e r a).2.applications ∨
      ∃ c, (i, c) ∈ (pfdProvision s id b e r a).2.reports := by
  have h := success_or_failure (b.map (·.1)) e r "APP_ID_DUPLICATED" i hi
  unfold pfdProvision
  dsimp only
  split
  · rcases h with h | h
    · rename_i hn
      rw [List.isEmpty_iff.mp hn] at h
      simp at h
    · exact Or.inr h
  · exact h

/-- A `PUT` or `PATCH` of one application: the change goes to the PFDF and the resource is
updated; a refusal is answered with the status code and the report of the application. -/
@[req "REQ-29122-4.4.10-018", req "REQ-29122-4.4.10-019", req "REQ-29122-4.4.10-020",
  req "REQ-29122-4.4.10-031"]
def pfdUpdateApplication (s : Store (List String)) (appId : String) (pfds : List String)
    (refusal : Option String) (status : Nat) : Store (List String) × Answer × List Failure :=
  match s.get appId with
  | none => (s, .failed 404, [])
  | some _ =>
    match refusal with
    | some code => (s, .failed status, [(appId, code)])
    | none => (s.put appId pfds, ok200, [])

theorem pfdUpdate_refused (s : Store (List String)) (a : String) (p old : List String)
    (c : String) (st : Nat) (h : s.get a = some old) :
    pfdUpdateApplication s a p (some c) st = (s, .failed st, [(a, c)]) := by
  simp [pfdUpdateApplication, h]

/-- The full replacement of the PFDs of one application, and a partial update of it. -/
@[req "REQ-29122-4.4.10-022", req "REQ-29122-4.4.10-023", req "REQ-29122-4.4.10-024",
  req "REQ-29122-4.4.10-025"]
def pfdApplicationContent (replacement : Bool) (old fresh : List String) : List String :=
  if replacement then fresh else old ++ fresh.filter fun p => !old.contains p

/-- After a `PATCH` or `DELETE` of an application the PFDF is informed and the answer has the
corresponding status code; a `DELETE` removes the resource. -/
@[req "REQ-29122-4.4.10-026", req "REQ-29122-4.4.10-027", req "REQ-29122-4.4.10-028",
  req "REQ-29122-4.4.10-029"]
def pfdDeleteApplication (s : Store (List String)) (appId : String) (pfdf : Backend) :
    Store (List String) × Answer :=
  match s.get appId with
  | none => (s, .failed 404)
  | some _ => afterBackend pfdf s (·.del appId) noContent

@[req "REQ-29122-4.4.10-030"]
theorem pfdDelete_success (s : Store (List String)) (a : String) (p : List String)
    (h : s.get a = some p) :
    (pfdDeleteApplication s a .success).1.get a = none ∧
      (pfdDeleteApplication s a .success).2 = noContent := by
  simp [pfdDeleteApplication, h, afterBackend, Store.get_del]

/-- A failure report from the PFDF is posted with the `PfdMgmtNotification` feature: the
impacted applications, `PARTIAL_FAILURE`, and the location areas that could not enforce. -/
@[req "REQ-29122-4.4.10-032", req "REQ-29122-4.4.10-033", req "REQ-29122-4.4.10-034"]
def pfdNotification (features : List String) (destination : String) (appIds : List String)
    (area : Option String) : Option (String × PfdReport) :=
  if features.contains "PfdMgmtNotification" then
    some (destination, ⟨appIds, "PARTIAL_FAILURE", area⟩)
  else none

/-- The SCS/AS answers `204 No Content`. -/
@[req "REQ-29122-4.4.10-035"]
def pfdNotificationAnswer : Answer := noContent

/-! ## Network parameter configuration (clause 4.4.12) -/

/-- A network parameter configuration. -/
structure NpConfig where
  externalId : Option String := none
  msisdn : Option String := none
  externalGroupId : Option String := none
  scsAsId : String
  maximumLatency : Option Nat := none
  maximumResponseTime : Option Nat := none
  suggestedDlPackets : Option Nat := none
  groupGuardTime : Option Nat := none
  mpsMessaging : Bool := false
  notificationDestination : Option String := none
  deriving Repr, DecidableEq

/-- A configuration is for one UE or a group; a group needs a notification destination. -/
@[req "REQ-29122-4.4.12.1-001", req "REQ-29122-4.4.12.1-002", req "REQ-29122-4.4.12.1-003",
  req "REQ-29122-4.4.12.3-001"]
def NpConfig.ok (c : NpConfig) : Bool :=
  ([c.externalId, c.msisdn, c.externalGroupId].filterMap id).length == 1 &&
    (c.externalGroupId.isNone || c.notificationDestination.isSome)

/-- A `PUT` replaces all properties, a `PATCH` changes only the given ones. -/
@[req "REQ-29122-4.4.12.1-004", req "REQ-29122-4.4.12.1-005"]
def npUpdate (put : Bool) (old new : Doc) (patch : FiveGLean.Optional.MergePatch String String) :
    Doc :=
  if put then new else applyPatch old patch

/-- The three parameters are checked against the operator ranges, rejected or modified. -/
@[req "REQ-29122-4.4.12.1-006", req "REQ-29122-4.4.12.1-007", req "REQ-29122-4.4.12.1-008",
  req "REQ-29122-4.4.12.1-009"]
def npRanges (policy : RangePolicy) (params : List Param) :
    Except (Answer × List String) (List Param) := checkRanges policy params

/-- Through the HSS over S6t: an individual UE, or a group. On an error nothing is created or
updated. -/
@[req "REQ-29122-4.4.12.2-001", req "REQ-29122-4.4.12.2-002", req "REQ-29122-4.4.12.2-003"]
def npConfigure (s : Store NpConfig) (id : String) (c : NpConfig) (isCreate : Bool)
    (hss : Backend) : Store NpConfig × Answer :=
  afterBackend hss s (·.put id c) (if isCreate then created else ok200)

/-- A group: when the HSS says processing is in progress, `201 Created` with `Location` for a
`POST`, `200 OK` or `204 No Content` for a `PUT` or `PATCH`; an error changes nothing. -/
@[req "REQ-29122-4.4.12.3-002", req "REQ-29122-4.4.12.3-003", req "REQ-29122-4.4.12.3-004",
  req "REQ-29122-4.4.12.3-005"]
def npConfigureGroup (s : Store NpConfig) (id : String) (c : NpConfig) (isCreate : Bool)
    (returnBody : Bool) (hss : Backend) : Store NpConfig × Answer :=
  afterBackend hss s (·.put id c) (if isCreate then created else okOrNoContent returnBody)

theorem npConfigureGroup_error (s : Store NpConfig) (id : String) (c : NpConfig) (i r : Bool)
    (st : Nat) (ca : Option String) :
    (npConfigureGroup s id c i r (.error st ca)).1 = s :=
  afterBackend_error st ca s _ _

/-- The processing results of the group members are posted to the SCS/AS, which answers. -/
@[req "REQ-29122-4.4.12.3-006", req "REQ-29122-4.4.12.3-007"]
def npGroupResult (destination id : String) (results : List (String × Bool)) :
    (String × String × List (String × Bool)) × (Nat → Bool) :=
  ((destination, id, results), acknowledges)

/-- The applied parameter configuration received from the HSS is notified. -/
@[req "REQ-29122-4.4.12.4-001"]
def npAppliedParam (features : List String) (applied : Option String) : Option String :=
  if features.contains "Enhanced_param_config" then applied else none

/-- A deletion goes to the HSS with the SCEF Reference ID, then removes the resource,
`204 No Content`. -/
@[req "REQ-29122-4.4.12.1-010", req "REQ-29122-4.4.12.1-011", req "REQ-29122-4.4.12.1-012"]
def npDelete (s : Store NpConfig) (id : String) (hss : Backend) : Store NpConfig × Answer :=
  match s.get id with
  | none => (s, .failed 404)
  | some _ => afterBackend hss s (·.del id) noContent

theorem npDelete_success (s : Store NpConfig) (id : String) (c : NpConfig)
    (h : s.get id = some c) :
    (npDelete s id .success).1.get id = none ∧ (npDelete s id .success).2 = noContent := by
  simp [npDelete, h, afterBackend, Store.get_del]

/-! ## RACS parameter provisioning (clause 4.4.15) -/

/-- The radio capability of one RACS ID and the IMEI-TACs of the UE models using it. -/
structure RacsInfo where
  racsId : String
  capability : String
  imeiTacs : List String
  deriving Repr, DecidableEq

/-- A `POST` or `PUT` lists the RACS IDs, each with its capability and UE models. -/
@[req "REQ-29122-4.4.15-001", req "REQ-29122-4.4.15-002", req "REQ-29122-4.4.15-003",
  req "REQ-29122-4.4.15-004"]
def racsBodyOk (body : List RacsInfo) : Bool :=
  !body.isEmpty && body.all fun r => !r.capability.isEmpty && !r.imeiTacs.isEmpty

/-- A `PATCH` changes some entries; the given ones replace those with the same RACS ID. -/
@[req "REQ-29122-4.4.15-005"]
def racsPatch (old patch : List RacsInfo) : List RacsInfo :=
  patch ++ old.filter fun r => !patch.any (·.racsId == r.racsId)

/-- What the answer carries. -/
structure RacsResult where
  answer : Answer
  provisioned : List String := []
  reports : List Failure := []
  deriving Repr, DecidableEq

/-- An authorized request goes to the UCMF. If at least one RACS ID is provisioned the resource
is created or updated, `201 Created` or `200 OK` (or `204 No Content`), with reports for the
failed ones; otherwise a failure, `500` with reports when all failed. -/
@[req "REQ-29122-4.4.15-006", req "REQ-29122-4.4.15-007", req "REQ-29122-4.4.15-008",
  req "REQ-29122-4.4.15-009"]
def racsProvision (s : Store (List String)) (id : String) (authorized : Bool)
    (requested existing : List String) (ucmfRefused : List Failure) (ok : Answer) :
    Store (List String) × RacsResult :=
  if !authorized then (s, ⟨.failed 403, [], []⟩)
  else
    let good := successes requested existing ucmfRefused
    let reports := failures requested existing ucmfRefused "RACS_ID_DUPLICATED"
    if good.isEmpty then (s, ⟨.failed 500, [], reports⟩)
    else (s.put id good, ⟨ok, good, reports⟩)

theorem racsProvision_allFail (s : Store (List String)) (id : String)
    (req ex : List String) (r : List Failure) (a : Answer)
    (h : (successes req ex r).isEmpty = true) :
    (racsProvision s id true req ex r a).2.answer = .failed 500 := by
  simp [racsProvision, List.isEmpty_iff.mp h]

/-- A deletion is made at the UCMF, then the resource is removed, `204 No Content`. -/
@[req "REQ-29122-4.4.15-010", req "REQ-29122-4.4.15-011", req "REQ-29122-4.4.15-012"]
def racsDelete (s : Store (List String)) (id : String) (ucmf : Backend) :
    Store (List String) × Answer :=
  match s.get id with
  | none => (s, .failed 404)
  | some _ => afterBackend ucmf s (·.del id) noContent

theorem racsDelete_success (s : Store (List String)) (id : String) (x : List String)
    (h : s.get id = some x) :
    (racsDelete s id .success).1.get id = none ∧ (racsDelete s id .success).2 = noContent := by
  simp [racsDelete, h, afterBackend, Store.get_del]

end FiveGLean.TS29122.Procs.Provisioning
