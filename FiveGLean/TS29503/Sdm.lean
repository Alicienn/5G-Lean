/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Optional
import FiveGLean.TS29503.Uecm
import FiveGLean.TS29503.OpsSdm

/-!
# TS 29.503 clauses 5.2 and 6.1.3: the `Nudm_SubscriberDataManagement` service

An executable model of the UDM answering for the subscription data of a UE:
retrieval of data sets per PLMN, shared data and their precedence, identifier
and group translation, subscriptions to data changes and their notifications.
-/

namespace FiveGLean.TS29503.Sdm

open FiveGLean.Spec
open FiveGLean.TS29503.Ueau (Failure Reply)
open FiveGLean.TS29503.Uecm (Snssai nssaiMatches)

def userNotFound : Failure := ⟨404, "USER_NOT_FOUND"⟩
def dataNotFound : Failure := ⟨404, "DATA_NOT_FOUND"⟩
def forbiddenAf : Failure := ⟨403, "AF_NOT_ALLOWED"⟩

/-! ## Shared data (clause 5.2.2.2.1) -/

/-- Subscription attributes as name and value. -/
abbrev Attrs := List (String × String)

/-- The shared data identifiers of the UE data that the consumer does not yet
have: those it has to retrieve. -/
@[req "REQ-29503-5.2.2.1-001" "REQ-29503-5.2.2.1-002" "REQ-29503-5.2.2.2.1-001"]
def sharedToRetrieve (ids available : List String) : List String :=
  ids.filter (fun i => !available.contains i)

theorem retrieved_not_available (ids av : List String) (i : String)
    (h : i ∈ sharedToRetrieve ids av) : i ∈ ids ∧ av.contains i = false := by
  have := List.mem_filter.mp h
  exact ⟨this.1, by simpa using this.2⟩

/-- When shared data can neither be found nor retrieved, the operator decides:
refuse the service or limit it. -/
inductive Degraded where
  | full
  | limited
  | refused
  deriving DecidableEq, Repr

@[req "REQ-29503-5.2.2.2.1-002"]
def onMissingShared (missing : List String) (operatorRefuses : Bool) : Degraded :=
  if missing.isEmpty then .full else if operatorRefuses then .refused else .limited

theorem full_iff_nothing_missing (m : List String) (b : Bool) :
    onMissingShared m b = .full ↔ m = [] := by
  unfold onMissingShared
  cases m <;> cases b <;> simp

/-- The value of an attribute: the individual data first, then the shared data in
the order of the identifiers. -/
@[req "REQ-29503-5.2.2.2.1-003"]
def effective (individual : Attrs) (shared : List Attrs) (name : String) : Option String :=
  (individual :: shared).findSome? (fun a => a.lookup name)

theorem individual_precedes (individual : Attrs) (shared : List Attrs) (n v : String)
    (h : individual.lookup n = some v) : effective individual shared n = some v := by
  simp [effective, h]

theorem earlier_shared_precedes (a b : Attrs) (rest : List Attrs) (n v : String)
    (h : a.lookup n = some v) : effective [] (a :: b :: rest) n = some v := by
  simp [effective, List.findSome?_cons, h]

/-- A consumer with `sharedData` may subscribe to, modify and end subscriptions to
changes of shared data. -/
@[req "REQ-29503-5.2.2.1-003" "REQ-29503-5.2.2.1-004" "REQ-29503-5.2.2.1-005"]
def sharedDataSubscriptionAllowed (consumerSupportsSharedData : Bool) : Bool :=
  consumerSupportsSharedData

/-! ## Retrieval (clauses 5.2.2.2 and 6.1.3) -/

/-- A stored data set of a UE: the resource name, the PLMN it applies to and its
content. -/
structure DataSet where
  name : String
  plmn : String
  content : Attrs
  snssai : Option Snssai := none
  dnn : Option String := none
  deriving DecidableEq

/-- The data of a UE in the UDR. -/
structure UeData where
  ueId : String
  hplmn : String
  sets : List DataSet := []

/-- The PLMN of a query: `plmn-id` if present, else the HPLMN. -/
@[req "REQ-29503-6.1.3.2.3.1-003" "REQ-29503-6.1.3.2.3.1-004" "REQ-29503-6.1.3.5.3.1-006" "REQ-29503-6.1.3.5.3.1-007"]
def queryPlmn (u : UeData) (plmnId : Option String) : String := plmnId.getD u.hplmn

/-- The same rule for SMF selection, trace, LCS broadcast assistance and SM data. -/
@[req "REQ-29503-6.1.3.6.3.1-003" "REQ-29503-6.1.3.6.3.1-004" "REQ-29503-6.1.3.14.3.1-002" "REQ-29503-6.1.3.14.3.1-003"]
def queryPlmnOfSet (u : UeData) (plmnId : Option String) : String := queryPlmn u plmnId

@[req "REQ-29503-6.1.3.28.3.1-002" "REQ-29503-6.1.3.28.3.1-003" "REQ-29503-6.1.3.8.3.1-011" "REQ-29503-6.1.3.8.3.1-012"]
def queryPlmnOfData : UeData → Option String → String := queryPlmn

theorem queryPlmn_default (u : UeData) : queryPlmn u none = u.hplmn := rfl

/-- `GET` of a named data set: `404` when the UE has no valid data. -/
@[req "REQ-29503-5.2.2.2.2-001" "REQ-29503-5.2.2.2.3-004" "REQ-29503-5.2.2.2.4-001"]
def getData (u : UeData) (name : String) (plmnId : Option String) : Reply Attrs :=
  match u.sets.find? (fun s => s.name == name && s.plmn == queryPlmn u plmnId) with
  | some s => .ok s.content
  | none => .error dataNotFound

/-- Without data of that name the answer is `404`. -/
theorem getData_missing (u : UeData) (n : String) (p : Option String)
    (h : u.sets.find? (fun s => s.name == n && s.plmn == queryPlmn u p) = none) :
    getData u n p = .error dataNotFound := by
  simp [getData, h]

/-- Data sets whose absence is `404 Not Found`: NSSAI, access and mobility, SMF
selection, SMS, SMS management, ProSe, V2X, LCS, MBS and similar. -/
@[req "REQ-29503-5.2.2.2.15-001" "REQ-29503-5.2.2.2.16-001" "REQ-29503-5.2.2.2.17-001" "REQ-29503-5.2.2.2.18-001"]
theorem getData_absent (u : UeData) (n : String) (h : u.sets = []) :
    getData u n none = .error dataNotFound := by
  simp [getData, h]

@[req "REQ-29503-5.2.2.2.19-001" "REQ-29503-5.2.2.2.26-001" "REQ-29503-5.2.2.2.27-001" "REQ-29503-5.2.2.2.29-001"]
theorem getData_no_plmn (u : UeData) (n p : String) (h : ∀ s ∈ u.sets, s.plmn ≠ p) :
    getData u n (some p) = .error dataNotFound := by
  have : u.sets.find? (fun s => s.name == n && s.plmn == p) = none := by
    rw [List.find?_eq_none]
    intro s hs
    simp [h s hs]
  simp [getData, queryPlmn, this]

@[req "REQ-29503-5.2.2.2.30-001" "REQ-29503-5.2.2.2.20-003" "REQ-29503-5.2.2.2.12-003" "REQ-29503-5.2.2.2.13-003"]
def getContextData : UeData → String → Option String → Reply Attrs := getData

/-- Every failed retrieval returns the error status with a `ProblemDetails` body. -/
@[req "REQ-29503-5.2.2.2.2-002" "REQ-29503-5.2.2.2.3-005" "REQ-29503-5.2.2.2.4-002" "REQ-29503-5.2.2.2.5-002"]
def failureBody : Failure → FiveGLean.TS29503.Ueau.ErrorBody := FiveGLean.TS29503.Ueau.errorBody

@[req "REQ-29503-5.2.2.2.6-001" "REQ-29503-5.2.2.2.7-001" "REQ-29503-5.2.2.2.8-005" "REQ-29503-5.2.2.2.9-001"]
def failureBodyContext := failureBody

@[req "REQ-29503-5.2.2.2.12-004" "REQ-29503-5.2.2.2.13-004" "REQ-29503-5.2.2.2.15-002" "REQ-29503-5.2.2.2.16-002"]
def failureBodyData := failureBody

@[req "REQ-29503-5.2.2.2.17-002" "REQ-29503-5.2.2.2.18-002" "REQ-29503-5.2.2.2.19-002" "REQ-29503-5.2.2.2.20-004"]
def failureBodyRestrictions := failureBody

@[req "REQ-29503-5.2.2.2.22-001" "REQ-29503-5.2.2.2.23-001" "REQ-29503-5.2.2.2.24-001" "REQ-29503-5.2.2.2.26-002"]
def failureBodyServices := failureBody

@[req "REQ-29503-5.2.2.2.27-002" "REQ-29503-5.2.2.2.28-001" "REQ-29503-5.2.2.2.29-002" "REQ-29503-5.2.2.2.30-002"]
def failureBodyOthers := failureBody

/-- Indirect network sharing: the PLMN ID is the selected one. -/
@[req "REQ-29503-5.2.2.2.3-001"]
def sharingPlmn (indirectSharing : Bool) (selected serving : String) : String :=
  if indirectSharing then selected else serving

/-- `shared-data-ids` tells the UDM which shared access and mobility data the
consumer already has; only the others accompany the answer. -/
@[req "REQ-29503-5.2.2.2.3-002" "REQ-29503-5.2.2.2.3-003"]
def amSharedDataToSend (sharedAmDataIds available : List String) : List String :=
  sharedToRetrieve sharedAmDataIds available

/-- Session management data: `404` when the UE subscription has no entry for the
requested slice and DNN. -/
@[req "REQ-29503-5.2.2.2.5-001"]
def getSmData (u : UeData) (nssai : Option Snssai) (dnn : Option String) (plmnId : Option String) :
    Reply (List DataSet) :=
  let found := u.sets.filter fun s =>
    s.name == "sm-data" && s.plmn == queryPlmn u plmnId &&
      (nssai.all fun q => s.snssai.any (nssaiMatches q ·)) && (dnn.all fun d => s.dnn == some d)
  if found.isEmpty then .error dataNotFound else .ok found

/-- `single-nssai` and `dnn` only restrict: what they select is part of the answer without them. -/
theorem getSmData_narrows (u : UeData) (nssai : Option Snssai) (dnn : Option String)
    (plmnId : Option String) (l : List DataSet) (h : getSmData u nssai dnn plmnId = .ok l) :
    ∃ all, getSmData u none none plmnId = .ok all ∧ l.Sublist all := by
  unfold getSmData at h ⊢
  simp only [Option.all_none, Bool.and_true] at h ⊢
  split at h
  · simp at h
  · rename_i hne
    obtain rfl := Except.ok.inj h
    have hs : (u.sets.filter fun s => s.name == "sm-data" && s.plmn == queryPlmn u plmnId &&
          (nssai.all fun q => s.snssai.any (nssaiMatches q ·)) &&
          (dnn.all fun d => s.dnn == some d)).Sublist
        (u.sets.filter fun s => s.name == "sm-data" && s.plmn == queryPlmn u plmnId) := by
      refine FiveGLean.Optional.filter_mono _ fun s hp => ?_
      simp only [Bool.and_eq_true] at hp ⊢
      exact hp.1.1
    split
    · rename_i he
      rw [List.isEmpty_iff] at he
      rw [he, List.sublist_nil] at hs
      exact absurd (List.isEmpty_iff.mpr hs) hne
    · exact ⟨_, rfl, hs⟩

/-- The `single-nssai` and `dnn` combinations of session management data. -/
@[req "REQ-29503-6.1.3.8.3.1-007" "REQ-29503-6.1.3.8.3.1-008" "REQ-29503-6.1.3.8.3.1-009" "REQ-29503-6.1.3.8.3.1-010"]
theorem getSmData_filters (u : UeData) (n : Option Snssai) (d : Option String) (p : Option String)
    (l : List DataSet) (h : getSmData u n d p = .ok l) (s : DataSet) (hs : s ∈ l) :
    s ∈ u.sets ∧ (d.all fun x => s.dnn == some x) = true ∧
      (n.all fun q => s.snssai.any (nssaiMatches q ·)) = true := by
  unfold getSmData at h
  simp only at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst h
    obtain ⟨hm, hp⟩ := List.mem_filter.mp hs
    simp only [Bool.and_eq_true] at hp
    exact ⟨hm, hp.2, hp.1.2⟩

/-- The `sd` wildcard rules of the `single-nssai` parameter, the DNN as Network
Identifier only, and JSON encoded values. -/
@[req "REQ-29503-6.1.3.8.3.1-002" "REQ-29503-6.1.3.8.3.1-003" "REQ-29503-6.1.3.11.3.1-004" "REQ-29503-6.1.3.11.3.1-005"]
theorem snssai_wildcard (q s : Snssai) :
    (q.sd = none → nssaiMatches q s = (q.sst == s.sst)) ∧
      (q.sd = some 0xFFFFFF → nssaiMatches q s = (q.sst == s.sst && s.sd.isNone)) :=
  ⟨FiveGLean.TS29503.Uecm.nssai_no_sd q s, FiveGLean.TS29503.Uecm.nssai_reserved_sd q s⟩

@[req "REQ-29503-6.1.3.8.3.1-004" "REQ-29503-6.1.3.11.3.1-006"]
def smDnnOk : String → Bool := FiveGLean.TS29503.Uecm.dnnIsNetworkIdentifier

@[req "REQ-29503-6.1.3.8.3.1-005" "REQ-29503-6.1.3.8.3.1-006"]
def smQueryContentType : String → Option String := FiveGLean.TS29503.Uecm.queryJsonContentType

/-- A wildcard DNN subscription lets an SMF learn that the wildcard entry, and not
the requested DNN, is subscribed; it then includes the wildcard in the
subscription. -/
@[req "REQ-29503-6.1.3.3.1-001" "REQ-29503-6.1.3.8.1-001"]
def recognizedDnn (subscribed : List String) (requested : String) : Option String :=
  if subscribed.contains requested then some requested
  else if subscribed.contains "*" then some "*" else none

theorem recognized_is_subscribed (s : List String) (r d : String) (h : recognizedDnn s r = some d) :
    d ∈ s := by
  unfold recognizedDnn at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp_all
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp_all
    · simp at h

/-- The UE context in SMF data: empty, still `200`, when no PDU session is stored. -/
@[req "REQ-29503-5.2.2.2.8-001" "REQ-29503-5.2.2.2.8-002" "REQ-29503-5.2.2.2.8-003" "REQ-29503-5.2.2.2.8-004"]
def getUeContextInSmf (known : Bool) (sessions : List (Nat × String)) :
    Reply (List (Nat × String)) :=
  if known then .ok sessions else .error userNotFound

theorem no_session_empty_ok : getUeContextInSmf true [] = .ok [] := rfl

/-- The UE context in SMSF and in AMF data requests. -/
@[req "REQ-29503-5.2.2.2.12-001" "REQ-29503-5.2.2.2.12-002" "REQ-29503-5.2.2.2.20-001" "REQ-29503-5.2.2.2.20-002"]
def getUeContextInAmf (u : FiveGLean.TS29503.Uecm.Ue) : List String :=
  (u.amf3gpp.toList ++ u.amfNon3gpp.toList).map (·.amfInstanceId)

/-- Trace data: `200` with the trace configuration of the UE. -/
@[req "REQ-29503-5.2.2.2.13-001" "REQ-29503-5.2.2.2.13-002"]
def getTrace (u : UeData) (plmnId : Option String) : Reply Attrs := getData u "trace-data" plmnId

/-- LCS privacy, mobile originated, ProSe, MBS, consent, location service,
ranging and sidelink positioning data are returned for the UE identified in the
URI. -/
@[req "REQ-29503-6.1.3.23.3.1-002" "REQ-29503-6.1.3.24.3.1-002" "REQ-29503-6.1.3.30.3.1-002" "REQ-29503-6.1.3.31.3.1-002"]
def getForUe (u : UeData) (name : String) : Reply Attrs := getData u name none

@[req "REQ-29503-6.1.3.32.3.1-002" "REQ-29503-6.1.3.36.3.1-002" "REQ-29503-6.1.3.37.3.1-002" "REQ-29503-6.1.3.39.3.1-002"]
def getForUeOther : UeData → String → Reply Attrs := getForUe

/-- The adjacent PLMN restrictions and MDT consents are returned only for the
indicated PLMNs. -/
@[req "REQ-29503-6.1.3.5.3.1-002" "REQ-29503-6.1.3.11.3.1-002"]
def adjacentPlmnData (indicated : List String) (restrictions : List (String × String)) :
    List (String × String) :=
  restrictions.filter (fun r => indicated.contains r.1)

theorem adjacent_only_indicated (i : List String) (r : List (String × String))
    (x : String × String) (h : x ∈ adjacentPlmnData i r) : i.contains x.1 = true :=
  (List.mem_filter.mp h).2

/-- `shared-data-ids` in a request: shared data may be included in the answer only
with that parameter. -/
@[req "REQ-29503-6.1.3.5.3.1-004" "REQ-29503-6.1.3.5.3.1-005" "REQ-29503-6.1.3.3.3.1-002" "REQ-29503-6.1.3.3.3.1-003"]
def conveyedShared (sharedDataIdsParam : Option (List String)) (needed : List String) : List String :=
  match sharedDataIdsParam with
  | some available => sharedToRetrieve needed available
  | none => []

theorem no_param_no_shared (n : List String) : conveyedShared none n = [] := rfl

/-! ## Identifier and group translation (clauses 5.2.2.2.10, 5.2.2.2.14, 5.2.2.2.25) -/

/-- The identifiers of one UE; the GPSI may be specific to an AF. -/
structure Identity where
  supi : String
  gpsi : String
  /-- AF specific GPSI: `(AF identifier, External Identifier or MSISDN)`. -/
  afGpsi : List (String × String) := []
  /-- The AFs not allowed for this UE. -/
  blockedAfs : List String := []
  deriving DecidableEq

/-- The GPSI returned for an AF: the AF specific one if any. -/
@[req "REQ-29503-5.2.2.2.10-004" "REQ-29503-5.2.2.2.10-005"]
def gpsiFor (i : Identity) (afId : Option String) : String :=
  match afId.bind (i.afGpsi.lookup ·) with
  | some g => g
  | none => i.gpsi

/-- The identifier asked for: the SUPI for a GPSI, the GPSI for a SUPI. -/
@[req "REQ-29503-5.2.2.2.10-001" "REQ-29503-5.2.2.2.10-002" "REQ-29503-5.2.2.2.10-003"]
def translate (db : List Identity) (ueId : String) (afId : Option String) : Reply String :=
  match db.find? (fun i => i.supi == ueId || i.gpsi == ueId) with
  | none => .error userNotFound
  | some i =>
    if afId.any i.blockedAfs.contains then .error forbiddenAf
    else .ok (if i.supi == ueId then gpsiFor i afId else i.supi)

@[req "REQ-29503-5.2.2.2.10-006" "REQ-29503-5.2.2.2.10-008"]
theorem translate_unknown (ueId : String) (afId : Option String) :
    translate [] ueId afId = .error userNotFound := rfl

/-- A blocked AF is refused with `403`. -/
@[req "REQ-29503-5.2.2.2.10-007"]
theorem translate_blocked (db : List Identity) (ueId a : String) (i : Identity)
    (h : db.find? (fun i => i.supi == ueId || i.gpsi == ueId) = some i)
    (hb : i.blockedAfs.contains a = true) : translate db ueId (some a) = .error forbiddenAf := by
  simp_all [translate]

/-- The GPSI type attributes of an identifier translation result: the application
port identity and the MTC provider information accompany a SUPI query. -/
@[req "REQ-29503-6.1.3.12.3.1-002" "REQ-29503-6.1.3.12.3.1-003" "REQ-29503-6.1.3.12.3.1-004" "REQ-29503-6.1.3.12.3.1-005"]
def gpsiTypeParameterOk (ueIdIsSupi hasType : Bool) : Bool := ueIdIsSupi || !hasType

@[req "REQ-29503-6.1.3.33.3.1-002" "REQ-29503-6.1.3.33.3.1-003" "REQ-29503-6.1.3.33.3.1-004"]
def supiListParameterOk (supiList hasType : Bool) : Bool := supiList || !hasType

/-- Translation of a list of identifiers: the successful ones; `404` only if none
succeeds, `403` only if the AF is refused for every UE. -/
@[req "REQ-29503-5.2.2.2.25-001" "REQ-29503-5.2.2.2.25-002" "REQ-29503-5.2.2.2.25-003" "REQ-29503-5.2.2.2.25-004"]
def translateMany (db : List Identity) (ids : List String) (afId : Option String) :
    Reply (List (String × String)) :=
  let results := ids.filterMap fun x =>
    match translate db x afId with | .ok r => some (x, r) | .error _ => none
  if !results.isEmpty then .ok results
  else if !ids.isEmpty && ids.all (fun x =>
      match translate db x afId with | .error f => f == forbiddenAf | .ok _ => false) then
    .error forbiddenAf
  else .error userNotFound

/-- One successful translation is enough for a `200`. -/
@[req "REQ-29503-5.2.2.2.25-005" "REQ-29503-5.2.2.2.25-006" "REQ-29503-5.2.2.2.25-007" "REQ-29503-5.2.2.2.25-008"]
theorem translateMany_partial (db : List Identity) (x g : String) (rest : List String)
    (afId : Option String) (h : translate db x afId = .ok g) :
    ∃ l, translateMany db (x :: rest) afId = .ok l ∧ (x, g) ∈ l := by
  unfold translateMany
  simp [h]

/-- An external group: its internal identifier, members and refused AFs. -/
structure Group where
  external : String
  internal : String
  members : List String
  blockedAfs : List String := []
  deriving DecidableEq

structure GroupAnswer where
  internal : Option String
  external : Option String
  ueIds : Option (List String)
  deriving DecidableEq, Repr

/-- `GET /group-data/group-identifiers` by external or internal identifier; the
member list only when asked. -/
@[req "REQ-29503-5.2.2.2.14-001" "REQ-29503-5.2.2.2.14-002" "REQ-29503-5.2.2.2.14-003" "REQ-29503-5.2.2.2.14-004"]
def groupByExternal (db : List Group) (ext : String) (withMembers : Bool) (afId : Option String) :
    Reply GroupAnswer :=
  match db.find? (·.external == ext) with
  | none => .error ⟨404, "GROUP_IDENTIFIER_NOT_FOUND"⟩
  | some g =>
    if afId.any g.blockedAfs.contains then .error forbiddenAf
    else .ok { internal := some g.internal, external := none,
               ueIds := if withMembers then some g.members else none }

@[req "REQ-29503-5.2.2.2.14-007" "REQ-29503-5.2.2.2.14-008" "REQ-29503-5.2.2.2.14-009" "REQ-29503-5.2.2.2.14-010"]
def groupByInternal (db : List Group) (int : String) (withMembers : Bool) (afId : Option String) :
    Reply GroupAnswer :=
  match db.find? (·.internal == int) with
  | none => .error ⟨404, "GROUP_IDENTIFIER_NOT_FOUND"⟩
  | some g =>
    if afId.any g.blockedAfs.contains then .error forbiddenAf
    else .ok { internal := none, external := some g.external,
               ueIds := if withMembers then some g.members else none }

/-- A blocked AF gets `403`, an unknown group `404`. -/
@[req "REQ-29503-5.2.2.2.14-005" "REQ-29503-5.2.2.2.14-006" "REQ-29503-5.2.2.2.14-011"]
theorem group_unknown (e : String) (b : Bool) (a : Option String) :
    groupByExternal [] e b a = .error ⟨404, "GROUP_IDENTIFIER_NOT_FOUND"⟩ := rfl

/-- Shared data by identifiers: `404` when one is unknown. -/
@[req "REQ-29503-5.2.2.2.11-001" "REQ-29503-5.2.2.2.11-002" "REQ-29503-5.2.2.2.21-001" "REQ-29503-5.2.2.2.21-002"]
def getSharedData (db : List (String × Attrs)) (ids : List String) : Reply (List Attrs) :=
  match ids.mapM (db.lookup ·) with
  | some l => .ok l
  | none => .error dataNotFound

theorem shared_unknown (db : List (String × Attrs)) (i : String) (h : db.lookup i = none) :
    getSharedData db [i] = .error dataNotFound := by
  simp [getSharedData, h]

/-! ## Subscriptions (clauses 5.2.2.3, 5.2.2.4 and 5.2.2.7) -/

/-- `SdmSubscription`. -/
structure SdmSubscription where
  nfInstanceId : String
  callbackReference : String
  monitoredResourceUris : List String
  uniqueSubscription : Bool := false
  immediateReport : Bool := false
  /-- GUAMI of an AMF consumer. -/
  guami : Option String := none
  dataRestorationCallbackUri : Option String := none
  /-- The UDM ends the subscription of an SMF with its last PDU session of the UE. -/
  implicitUnsubscribe : Bool := false
  deriving DecidableEq

structure Stored where
  id : Nat
  ueId : String
  sub : SdmSubscription
  deriving DecidableEq

structure Subscriptions where
  next : Nat := 0
  items : List Stored := []

/-- A created subscription: its identifier and, if asked, the current data. -/
structure Created where
  id : Nat
  location : String
  monitored : List String
  report : Option (List Attrs) := none

/-- `POST /{ueId}/sdm-subscriptions`. Unsupported resources are dropped (partial
success); `501` only if none is supported; `404` without subscription data. A
`uniqueSubscription` replaces the earlier one of the same consumer. -/
@[req "REQ-29503-5.2.2.3.2-001" "REQ-29503-5.2.2.3.2-006" "REQ-29503-5.2.2.3.2-009" "REQ-29503-5.2.2.3.2-010"]
def subscribe (supported : String → Bool) (current : String → Option Attrs) (hasData : Bool)
    (ueId : String) (q : SdmSubscription) (s : Subscriptions) :
    Subscriptions × Reply Created :=
  if !hasData then (s, .error userNotFound)
  else
    let monitored := q.monitoredResourceUris.filter supported
    if monitored.isEmpty then (s, .error ⟨501, "UNSUPPORTED_RESOURCE_URI"⟩)
    else
      let kept := s.items.filter fun x =>
        !(q.uniqueSubscription && x.ueId == ueId && x.sub.nfInstanceId == q.nfInstanceId &&
          x.sub.uniqueSubscription)
      ({ next := s.next + 1, items := ⟨s.next, ueId, { q with monitoredResourceUris := monitored }⟩ :: kept },
        .ok { id := s.next,
              location := "/nudm-sdm/v2/" ++ ueId ++ "/sdm-subscriptions/" ++ toString s.next,
              monitored,
              report := if q.immediateReport then some (monitored.filterMap current) else none })

/-- `501` is returned only when no monitored resource is supported. -/
@[req "REQ-29503-5.2.2.3.2-011" "REQ-29503-5.2.2.3.2-012" "REQ-29503-5.2.2.3.2-013"]
theorem subscribe_partial (sup : String → Bool) (cur : String → Option Attrs) (ueId : String)
    (q : SdmSubscription) (s : Subscriptions) (u : String) (hu : u ∈ q.monitoredResourceUris)
    (h : sup u = true) :
    (subscribe sup cur true ueId q s).2 ≠ .error ⟨501, "UNSUPPORTED_RESOURCE_URI"⟩ := by
  have hne : (q.monitoredResourceUris.filter sup).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨u, List.mem_filter.mpr ⟨hu, h⟩⟩
  simp [subscribe, hne]

/-- The immediate report is in the `201` answer when asked for. -/
@[req "REQ-29503-5.2.2.3.2-007" "REQ-29503-5.2.2.3.2-008"]
theorem immediate_report (sup : String → Bool) (cur : String → Option Attrs) (ueId : String)
    (q : SdmSubscription) (s : Subscriptions) (c : Created)
    (h : (subscribe sup cur true ueId q s).2 = .ok c) : c.report.isSome = q.immediateReport := by
  unfold subscribe at h
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · simp at h
  · simp only [Except.ok.injEq] at h
    subst h
    cases q.immediateReport <;> rfl

/-- A consumer with `LimitedSubscriptions` asks for a unique subscription per UE;
an AMF consumer states its GUAMI. -/
@[req "REQ-29503-5.2.2.3.2-002" "REQ-29503-5.2.2.3.2-003" "REQ-29503-5.2.2.3.2-004" "REQ-29503-5.2.2.3.2-005"]
def subscriptionRequest (limitedSubscriptions isAmf : Bool) (guami : String)
    (q : SdmSubscription) : SdmSubscription :=
  { q with uniqueSubscription := limitedSubscriptions, guami := if isAmf then some guami else none }

/-- The same for the shared data subscriptions. -/
@[req "REQ-29503-5.2.2.3.3-001" "REQ-29503-5.2.2.3.3-002" "REQ-29503-5.2.2.3.3-003" "REQ-29503-5.2.2.3.3-004"]
def subscribeShared (supported : String → Bool) (q : SdmSubscription) (s : Subscriptions) :
    Subscriptions × Reply Created :=
  subscribe supported (fun _ => none) true "shared-data" q s

/-- `DELETE` of a subscription: `404` for an unknown identifier or one of another UE. -/
@[req "REQ-29503-5.2.2.4.2-001" "REQ-29503-5.2.2.4.2-002" "REQ-29503-5.2.2.4.3-001" "REQ-29503-5.2.2.4.3-002"]
def unsubscribe (ueId : String) (id : Nat) (s : Subscriptions) : Subscriptions × Reply Nat :=
  if s.items.any (fun x => x.id == id && x.ueId == ueId) then
    ({ s with items := s.items.filter (fun x => !(x.id == id && x.ueId == ueId)) }, .ok 204)
  else (s, .error ⟨404, "SUBSCRIPTION_NOT_FOUND"⟩)

theorem unsubscribe_removes (ueId : String) (id : Nat) (s : Subscriptions) :
    (unsubscribe ueId id s).1.items.all (fun x => !(x.id == id && x.ueId == ueId)) = true := by
  unfold unsubscribe
  split
  · simp only [List.all_eq_true]
    intro x hx
    exact (List.mem_filter.mp hx).2
  · rename_i h
    simp only [List.all_eq_true]
    intro x hx
    cases hm : x.id == id && x.ueId == ueId with
    | false => rfl
    | true => exact absurd (List.any_eq_true.mpr ⟨x, hx, hm⟩) h

/-- A request under the URI of another UE cannot delete a subscription. -/
theorem unsubscribe_other_ue (ueId : String) (id : Nat) (s : Subscriptions)
    (h : ∀ x ∈ s.items, x.id = id → x.ueId ≠ ueId) :
    unsubscribe ueId id s = (s, .error ⟨404, "SUBSCRIPTION_NOT_FOUND"⟩) := by
  have : s.items.any (fun x => x.id == id && x.ueId == ueId) = false := by
    rw [List.any_eq_false]
    intro x hx hm
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    exact h x hx hm.1 hm.2
  simp [unsubscribe, this]

/-- `PATCH` of a subscription may replace the monitored resources. -/
@[req "REQ-29503-5.2.2.7.2-001" "REQ-29503-5.2.2.7.2-002" "REQ-29503-5.2.2.7.3-001" "REQ-29503-5.2.2.7.3-002"]
def modify (ueId : String) (id : Nat) (monitored : List String) (s : Subscriptions) :
    Subscriptions × Reply Nat :=
  if s.items.any (fun x => x.id == id && x.ueId == ueId) then
    ({ s with items := s.items.map fun x =>
        if x.id == id && x.ueId == ueId then
          { x with sub := { x.sub with monitoredResourceUris := monitored } }
        else x },
      .ok 200)
  else (s, .error ⟨404, "SUBSCRIPTION_NOT_FOUND"⟩)

@[req "REQ-29503-5.2.2.7.2-003" "REQ-29503-5.2.2.7.3-003"]
theorem modify_unknown (u : String) (m : List String) :
    (modify u 0 m ({ next := 0, items := [] } : Subscriptions)).2 =
      .error ⟨404, "SUBSCRIPTION_NOT_FOUND"⟩ := rfl

/-- Deregistration of an SMF (clause 5.3.2.4.4): once no PDU session of the UE is
registered for the instance, its subscriptions with implicit unsubscribe end. -/
def endImplicit (u : FiveGLean.TS29503.Uecm.Ue) (smfInstanceId : String) (s : Subscriptions) :
    Subscriptions :=
  if u.smf.any (·.smfInstanceId == smfInstanceId) then s
  else
    { s with items := s.items.filter fun x =>
        !(x.ueId == u.supi && x.sub.nfInstanceId == smfInstanceId && x.sub.implicitUnsubscribe) }

theorem endImplicit_while_registered (u : FiveGLean.TS29503.Uecm.Ue) (i : String)
    (s : Subscriptions) (h : u.smf.any (·.smfInstanceId == i) = true) : endImplicit u i s = s := by
  simp [endImplicit, h]

/-- Subscriptions without the flag survive the deregistration. -/
theorem endImplicit_keeps_explicit (u : FiveGLean.TS29503.Uecm.Ue) (i : String)
    (s : Subscriptions) (x : Stored) (hx : x ∈ s.items) (h : x.sub.implicitUnsubscribe = false) :
    x ∈ (endImplicit u i s).items := by
  unfold endImplicit
  split
  · exact hx
  · exact List.mem_filter.mpr ⟨hx, by simp [h]⟩

/-! ## Notifications (clause 5.2.2.5) -/

/-- A change of one attribute: a new array value, and the original one when every
element was removed. -/
structure ChangeItem where
  path : String
  newValue : List String
  origValue : Option (List String) := none
  deriving DecidableEq, Repr

/-- Arrays are replaced completely; an emptied array keeps its original value. -/
@[req "REQ-29503-5.2.2.5.2-002" "REQ-29503-5.2.2.5.2-003"]
def arrayChange (path : String) (old new : List String) : ChangeItem :=
  { path, newValue := new, origValue := if new.isEmpty then some old else none }

theorem emptied_array_keeps_original (p : String) (old : List String) :
    (arrayChange p old []).origValue = some old := rfl

/-- The notification of a data change for a UE. -/
structure DataChange where
  callback : String
  items : List ChangeItem
  oldGuami : Option String := none
  deriving DecidableEq

/-- Notifications go to the callbacks of the subscriptions that monitor the
resource; a reselected AMF of the same set gets the old GUAMI. -/
@[req "REQ-29503-5.2.2.5.2-001" "REQ-29503-5.2.2.5.2-004"]
def notifyChange (ueId resource : String) (item : ChangeItem) (reselectedAmf : Bool)
    (s : Subscriptions) : List DataChange :=
  (s.items.filter fun x => x.ueId == ueId && x.sub.monitoredResourceUris.contains resource).map
    fun x => { callback := x.sub.callbackReference, items := [item],
               oldGuami := if reselectedAmf then x.sub.guami else none }

/-- Only subscriptions that monitor the resource are notified. -/
theorem notify_monitored_only (u r : String) (i : ChangeItem) (b : Bool) (s : Subscriptions)
    (n : DataChange) (h : n ∈ notifyChange u r i b s) :
    ∃ x ∈ s.items, x.ueId = u ∧ x.sub.monitoredResourceUris.contains r = true ∧
      n.callback = x.sub.callbackReference := by
  unfold notifyChange at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨x, hm, hp.1, hp.2, rfl⟩

/-- Answers to notifications: success, redirection or the listed failures. -/
@[req "REQ-29503-5.2.2.5.2-005" "REQ-29503-5.2.2.5.2-006" "REQ-29503-5.2.2.5.3-002" "REQ-29503-5.2.2.5.3-003"]
def notificationAnswerOk (status : Nat) (problemBody : Bool) : Bool :=
  (status == 204 || status == 307 || status == 308 || 400 ≤ status) &&
    (!problemBody || 400 ≤ status)

/-- The data restoration callback: from the subscription, else from the NRF. -/
@[req "REQ-29503-5.2.2.5.3-001" "REQ-29503-6.1.5.3-001"]
def restorationTarget (q : SdmSubscription) (fromNrfProfile : Option String) : Option String :=
  q.dataRestorationCallbackUri.orElse fun _ => fromNrfProfile

/-- Data change notifications use `POST` on the subscribed URI. -/
@[req "REQ-29503-6.1.5.2-001"]
def dataChangeRequest (q : SdmSubscription) : String × String := ("POST", q.callbackReference)

/-! ## Acknowledgements (clause 5.2.2.6) -/

/-- The acknowledgement resources of steering of roaming, parameter update,
subscribed S-NSSAIs, CAG information and SoR update. -/
inductive Ack where
  | sor | upu | snssais | cag | sorUpdate
  deriving DecidableEq, Repr

/-- A failed acknowledgement returns the status with a `ProblemDetails` body. -/
@[req "REQ-29503-5.2.2.6.2-001" "REQ-29503-5.2.2.6.3-001" "REQ-29503-5.2.2.6.4-001" "REQ-29503-5.2.2.6.5-001"]
def ackAnswer (known : Bool) (_a : Ack) : Reply Nat :=
  if known then .ok 204 else .error userNotFound

/-- The SoR update operation and its failure. -/
@[req "REQ-29503-5.2.2.6.6-001" "REQ-29503-6.1.3.5.4.2.1-001"]
def sorUpdate (registrationType : String) (sorUpdateIndicators : List String) : Bool :=
  sorUpdateIndicators.contains registrationType

/-! ## Slices returned to a PGW-C+SMF (clause 6.1.3.2.1) -/

/-- A PGW-C+SMF does not indicate `Nssaa`, so it selects only the slices of the
answer: subscribed and not subject to network slice specific authentication. -/
@[req "REQ-29503-6.1.3.2.1-001" "REQ-29503-6.1.3.2.1-002"]
def selectableSlices (returned : List Snssai) (candidates : List Snssai) : List Snssai :=
  candidates.filter returned.contains

theorem selectable_subset (r c : List Snssai) (s : Snssai) (h : s ∈ selectableSlices r c) :
    s ∈ r := by
  have := (List.mem_filter.mp h).2
  simpa using this

/-- Unknown `plmn-id` parameters: the PLMN may be used by the UDM only to check
the core network type restriction. -/
@[req "REQ-29503-6.1.3.7.3.1-002"]
def plmnForRestrictionCheckOnly (plmnId : Option String) : Option String := plmnId

/-- The request body of the listed operations is empty. -/
@[req "REQ-29503-6.1.3.4.3.1-003" "REQ-29503-6.1.3.17.3.1-003"]
def emptyBody : String → Bool := FiveGLean.TS29503.Uecm.emptyBody

/-- A failed multiple identifier translation returns the status and a body. -/
@[req "REQ-29503-5.2.2.2.25-009"]
def failureBodyTranslation := failureBody

@[req "REQ-29503-6.1.3.6.3.1-002"]
def smfSelectionPlmnOk (snpn nidPresent : Bool) : Bool := !snpn || nidPresent

/-- `supported-features` and SNPN identifiers in query parameters. -/
@[req "REQ-29503-6.1.3.9.3.1-002" "REQ-29503-6.1.3.10.3.1-002" "REQ-29503-6.1.3.2.3.1-002"]
def snpnNidRequired (identifiesSnpn nidPresent : Bool) : Bool := !identifiesSnpn || nidPresent

@[req "REQ-29503-6.1.3.20.3.1-002" "REQ-29503-6.1.3.11.3.1-003" "REQ-29503-6.1.3.5.3.1-003"]
def queryAttributeOk (param : String) (value : Option String) : Bool :=
  param.length > 0 && value.all (fun v => v.length > 0)

end FiveGLean.TS29503.Sdm
