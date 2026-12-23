/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Optional
import FiveGLean.TS29562.Common
import FiveGLean.TS29562.Types
import FiveGLean.TS29562.OpsSdm

/-!
# TS 29.562 clause 5.3.2.2: Nhss_imsSubscriberDataManagement, retrieval

The HSS holds, per IMS identity, the data sets that the service retrieves. Each
retrieval of clause 5.3.2.2 answers 404 when the data is not there, carries
error information on failure and redirects when another HSS serves it.
-/

namespace FiveGLean.TS29562.Sdm

open FiveGLean.Spec FiveGLean.TS29562

/-- The data sets that can be retrieved, one per operation of clause 5.3.2.2. -/
inductive Item where
  | imsAssociatedIdentities
  | msisdns
  | privateIdentities
  | imeisv
  | scscfCapabilities
  | serverName
  | registrationStatus
  | selectionAssistance
  | userProfile
  | priorityLevels
  | ifcs
  | serviceTraceInfo
  | chargingInfo
  | location
  | ipAddress
  | tadsInfo
  | userState
  | csrn
  | referenceLocation
  | srvccData
  | psiStatus
  | smsRegistration
  | dsai
  | repositoryData
  | repositoryDataList
  | sharedData
  deriving DecidableEq, Repr

/-- The operation table of the resource of each data set (clause 6.2.3). -/
def Item.operation : Item → FiveGLean.TS29518.Api.Operation
  | .imsAssociatedIdentities => c6_2_3_2_3_1
  | .msisdns => c6_2_3_3_3_1
  | .privateIdentities => c6_2_3_32_3_1
  | .imeisv => c6_2_3_21_3_1
  | .scscfCapabilities => c6_2_3_4_3_1
  | .serverName => c6_2_3_13_3_1
  | .registrationStatus => c6_2_3_10_3_1
  | .selectionAssistance => c6_2_3_33_3_1
  | .userProfile => c6_2_3_5_3_1
  | .priorityLevels => c6_2_3_11_3_1
  | .ifcs => c6_2_3_12_3_1
  | .serviceTraceInfo => c6_2_3_14_3_1
  | .chargingInfo => c6_2_3_34_3_1
  | .location => c6_2_3_15_3_1
  | .ipAddress => c6_2_3_22_3_1
  | .tadsInfo => c6_2_3_23_3_1
  | .userState => c6_2_3_26_3_1
  | .csrn => c6_2_3_28_3_1
  | .referenceLocation => c6_2_3_29_3_1
  | .srvccData => c6_2_3_17_3_1
  | .psiStatus => c6_2_3_18_3_1
  | .smsRegistration => c6_2_3_30_3_1
  | .dsai => c6_2_3_31_3_1
  | .repositoryData => c6_2_3_19_3_1
  | .repositoryDataList => c6_2_3_35_3_1
  | .sharedData => c6_2_3_20_3_1

/-- The application error of a 404 without valid data: `DATA_NOT_FOUND`, or the
404 cause of the table of the resource when it lists none. -/
def Item.noData (i : Item) : String :=
  let causes := i.operation.causesFor 404
  if causes.contains "DATA_NOT_FOUND" then "DATA_NOT_FOUND" else causes.headD "DATA_NOT_FOUND"

/-- The application error of a 404 for an unknown identity. -/
def Item.unknownUser (i : Item) : String :=
  if (i.operation.causesFor 404).contains "USER_NOT_FOUND" then "USER_NOT_FOUND" else i.noData

/-- State of the HSS for the retrievals. -/
structure Hss where
  /-- The identity is known to the HSS. -/
  known : Impu → Bool
  /-- The stored data of a data set. -/
  data : Impu → Item → Option String
  elsewhere : Option String := none

/-- Retrieve a data set: 404 for an unknown identity or without valid data, with
the application error of the resource table, else 200. -/
def get (h : Hss) (u : Impu) (i : Item) : Hss × Reply String :=
  serve h.elsewhere h <|
    if !h.known u then (h, .fail 404 i.unknownUser)
    else
      match h.data u i with
      | none => (h, .fail 404 i.noData)
      | some d => (h, .ok d)

/-- What the three sentences of each retrieval ask: well formed answers and
redirection to another HSS, and a 404 with error information when there is no
valid data. -/
def Retrieval (h : Hss) (u : Impu) (i : Item) : Prop :=
  Answers h.elsewhere h (get h u i) ∧
    (h.elsewhere = none → h.data u i = none →
      (get h u i).2.status = 404 ∧ (get h u i).2.problem.isSome)

theorem retrieval (h : Hss) (u : Impu) (i : Item) : Retrieval h u i := by
  refine ⟨?_, fun he hd => ?_⟩
  · refine answers_serve ?_
    repeat' split
    all_goals first
      | exact Reply.wf_fail _ _ (by decide)
      | exact Reply.wf_ok _
  · unfold get serve
    rw [he]
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · rw [hd]
      exact ⟨rfl, rfl⟩

/-- A retrieval never changes the state of the HSS. -/
theorem get_state (h : Hss) (u : Impu) (i : Item) : (get h u i).1 = h := by
  unfold get serve
  repeat' split
  all_goals rfl

/-- Each failure of a retrieval carries an application error that the table of
its resource lists for the status code. -/
theorem get_listed (h : Hss) (u : Impu) (i : Item) (hf : 400 ≤ (get h u i).2.status) :
    ∃ c, (get h u i).2.cause = some c ∧ c ∈ i.operation.causesFor (get h u i).2.status := by
  have hu : i.unknownUser ∈ i.operation.causesFor 404 := by cases i <;> decide
  have hn : i.noData ∈ i.operation.causesFor 404 := by cases i <;> decide
  unfold get serve at hf ⊢
  cases he : h.elsewhere <;> simp only [he] at hf ⊢
  · cases hk : h.known u <;> simp only [hk, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false] at hf ⊢
    · exact ⟨_, rfl, hu⟩
    · cases hd : h.data u i <;> simp only [hd] at hf ⊢
      · exact ⟨_, rfl, hn⟩
      · simp [Reply.ok] at hf
  · simp [Reply.redirect] at hf

/-! ## The retrievals -/

/-- Retrieval of the IMS associated identities (IRS and alias group), clause 5.3.2.2.2.1. -/
@[req "REQ-29562-5.3.2.2.2.1-001" "REQ-29562-5.3.2.2.2.1-002" "REQ-29562-5.3.2.2.2.1-003"]
theorem imsIdentities_retrieval (h : Hss) (u : Impu) : Retrieval h u .imsAssociatedIdentities :=
  retrieval h u _

/-- Retrieval of the MSISDNs, clause 5.3.2.2.2.2. -/
@[req "REQ-29562-5.3.2.2.2.2-001" "REQ-29562-5.3.2.2.2.2-002" "REQ-29562-5.3.2.2.2.2-003"]
theorem msisdns_retrieval (h : Hss) (u : Impu) : Retrieval h u .msisdns :=
  retrieval h u _

/-- Retrieval of the private identities, clause 5.3.2.2.2.3. -/
@[req "REQ-29562-5.3.2.2.2.3-002" "REQ-29562-5.3.2.2.2.3-003" "REQ-29562-5.3.2.2.2.3-004"]
theorem privateIds_retrieval (h : Hss) (u : Impu) : Retrieval h u .privateIdentities :=
  retrieval h u _

/-- Retrieval of the IMEI(SV), clause 5.3.2.2.2.4. -/
@[req "REQ-29562-5.3.2.2.2.4-001" "REQ-29562-5.3.2.2.2.4-002" "REQ-29562-5.3.2.2.2.4-003"]
theorem imeisv_retrieval (h : Hss) (u : Impu) : Retrieval h u .imeisv :=
  retrieval h u _

/-- Retrieval of the S-CSCF capabilities, clause 5.3.2.2.3.1. -/
@[req "REQ-29562-5.3.2.2.3.1-001" "REQ-29562-5.3.2.2.3.1-002" "REQ-29562-5.3.2.2.3.1-003"]
theorem scscfCapabilities_retrieval (h : Hss) (u : Impu) : Retrieval h u .scscfCapabilities :=
  retrieval h u _

/-- Retrieval of the S-CSCF server name, clause 5.3.2.2.3.2. -/
@[req "REQ-29562-5.3.2.2.3.2-001" "REQ-29562-5.3.2.2.3.2-002" "REQ-29562-5.3.2.2.3.2-003"]
theorem serverName_retrieval (h : Hss) (u : Impu) : Retrieval h u .serverName :=
  retrieval h u _

/-- Retrieval of the IMS registration status, clause 5.3.2.2.3.3. -/
@[req "REQ-29562-5.3.2.2.3.3-001" "REQ-29562-5.3.2.2.3.3-002" "REQ-29562-5.3.2.2.3.3-003"]
theorem registrationStatus_retrieval (h : Hss) (u : Impu) : Retrieval h u .registrationStatus :=
  retrieval h u _

/-- Retrieval of the S-CSCF selection assistance information, clause 5.3.2.2.3.4. -/
@[req "REQ-29562-5.3.2.2.3.4-001" "REQ-29562-5.3.2.2.3.4-002" "REQ-29562-5.3.2.2.3.4-003"]
theorem selectionAssistance_retrieval (h : Hss) (u : Impu) : Retrieval h u .selectionAssistance :=
  retrieval h u _

/-- Retrieval of the IMS user profile, clause 5.3.2.2.4.1. -/
@[req "REQ-29562-5.3.2.2.4.1-002" "REQ-29562-5.3.2.2.4.1-003" "REQ-29562-5.3.2.2.4.1-004"]
theorem userProfile_retrieval (h : Hss) (u : Impu) : Retrieval h u .userProfile :=
  retrieval h u _

/-- Retrieval of the service priority levels, clause 5.3.2.2.4.2. -/
@[req "REQ-29562-5.3.2.2.4.2-001" "REQ-29562-5.3.2.2.4.2-002" "REQ-29562-5.3.2.2.4.2-003"]
theorem priorityLevels_retrieval (h : Hss) (u : Impu) : Retrieval h u .priorityLevels :=
  retrieval h u _

/-- Retrieval of the initial filter criteria, clause 5.3.2.2.4.3. -/
@[req "REQ-29562-5.3.2.2.4.3-001" "REQ-29562-5.3.2.2.4.3-002" "REQ-29562-5.3.2.2.4.3-003"]
theorem ifcs_retrieval (h : Hss) (u : Impu) : Retrieval h u .ifcs :=
  retrieval h u _

/-- Retrieval of the service trace level information, clause 5.3.2.2.4.4. -/
@[req "REQ-29562-5.3.2.2.4.4-001" "REQ-29562-5.3.2.2.4.4-002" "REQ-29562-5.3.2.2.4.4-003"]
theorem serviceTrace_retrieval (h : Hss) (u : Impu) : Retrieval h u .serviceTraceInfo :=
  retrieval h u _

/-- Retrieval of the charging information, clause 5.3.2.2.4.5. -/
@[req "REQ-29562-5.3.2.2.4.5-001" "REQ-29562-5.3.2.2.4.5-002" "REQ-29562-5.3.2.2.4.5-003"]
theorem chargingInfo_retrieval (h : Hss) (u : Impu) : Retrieval h u .chargingInfo :=
  retrieval h u _

/-- Retrieval of the location information of the CS and PS domains, clause 5.3.2.2.5.1. -/
@[req "REQ-29562-5.3.2.2.5.1-001" "REQ-29562-5.3.2.2.5.1-002" "REQ-29562-5.3.2.2.5.1-003"]
theorem locationInfo_retrieval (h : Hss) (u : Impu) : Retrieval h u .location :=
  retrieval h u _

/-- Retrieval of the IP address information, clause 5.3.2.2.5.2. -/
@[req "REQ-29562-5.3.2.2.5.2-001" "REQ-29562-5.3.2.2.5.2-002" "REQ-29562-5.3.2.2.5.2-003"]
theorem ipAddress_retrieval (h : Hss) (u : Impu) : Retrieval h u .ipAddress :=
  retrieval h u _

/-- Retrieval of the T-ADS information, clause 5.3.2.2.5.3. -/
@[req "REQ-29562-5.3.2.2.5.3-001" "REQ-29562-5.3.2.2.5.3-002" "REQ-29562-5.3.2.2.5.3-003"]
theorem tadsInfo_retrieval (h : Hss) (u : Impu) : Retrieval h u .tadsInfo :=
  retrieval h u _

/-- Retrieval of the user state of the CS and PS domains, clause 5.3.2.2.5.4. -/
@[req "REQ-29562-5.3.2.2.5.4-001" "REQ-29562-5.3.2.2.5.4-002" "REQ-29562-5.3.2.2.5.4-003"]
theorem userState_retrieval (h : Hss) (u : Impu) : Retrieval h u .userState :=
  retrieval h u _

/-- Retrieval of the CSRN, clause 5.3.2.2.5.5. -/
@[req "REQ-29562-5.3.2.2.5.5-001" "REQ-29562-5.3.2.2.5.5-002" "REQ-29562-5.3.2.2.5.5-003"]
theorem csrn_retrieval (h : Hss) (u : Impu) : Retrieval h u .csrn :=
  retrieval h u _

/-- Retrieval of the reference location information, clause 5.3.2.2.5.6. -/
@[req "REQ-29562-5.3.2.2.5.6-001" "REQ-29562-5.3.2.2.5.6-002" "REQ-29562-5.3.2.2.5.6-003"]
theorem referenceLocation_retrieval (h : Hss) (u : Impu) : Retrieval h u .referenceLocation :=
  retrieval h u _

/-- Retrieval of the SRVCC data, clause 5.3.2.2.6.1. -/
@[req "REQ-29562-5.3.2.2.6.1-001" "REQ-29562-5.3.2.2.6.1-002" "REQ-29562-5.3.2.2.6.1-003"]
theorem srvccData_retrieval (h : Hss) (u : Impu) : Retrieval h u .srvccData :=
  retrieval h u _

/-- Retrieval of the PSI activation state, clause 5.3.2.2.7.1. -/
@[req "REQ-29562-5.3.2.2.7.1-001" "REQ-29562-5.3.2.2.7.1-002" "REQ-29562-5.3.2.2.7.1-003"]
theorem psiStatus_retrieval (h : Hss) (u : Impu) : Retrieval h u .psiStatus :=
  retrieval h u _

/-- Retrieval of the SMS registration information, clause 5.3.2.2.7.2. -/
@[req "REQ-29562-5.3.2.2.7.2-001" "REQ-29562-5.3.2.2.7.2-002" "REQ-29562-5.3.2.2.7.2-003"]
theorem smsRegistration_retrieval (h : Hss) (u : Impu) : Retrieval h u .smsRegistration :=
  retrieval h u _

/-- Retrieval of the DSAI tags of an application server, clause 5.3.2.2.7.3. -/
@[req "REQ-29562-5.3.2.2.7.3-002" "REQ-29562-5.3.2.2.7.3-003" "REQ-29562-5.3.2.2.7.3-004"]
theorem dsai_retrieval (h : Hss) (u : Impu) : Retrieval h u .dsai :=
  retrieval h u _

/-- Retrieval of the repository data of a service indication, clause 5.3.2.2.8.1. -/
@[req "REQ-29562-5.3.2.2.8.1-001" "REQ-29562-5.3.2.2.8.1-002" "REQ-29562-5.3.2.2.8.1-003"]
theorem repositoryData_retrieval (h : Hss) (u : Impu) : Retrieval h u .repositoryData :=
  retrieval h u _

/-- Retrieval of the repository data of several service indications, clause 5.3.2.2.8.2. -/
@[req "REQ-29562-5.3.2.2.8.2-001" "REQ-29562-5.3.2.2.8.2-002" "REQ-29562-5.3.2.2.8.2-003"]
theorem repositoryDataList_retrieval (h : Hss) (u : Impu) : Retrieval h u .repositoryDataList :=
  retrieval h u _

/-- Retrieval of the shared subscription data, clause 5.3.2.2.9.1. -/
@[req "REQ-29562-5.3.2.2.9.1-001" "REQ-29562-5.3.2.2.9.1-002" "REQ-29562-5.3.2.2.9.1-003"]
theorem sharedDataGet_retrieval (h : Hss) (u : Impu) : Retrieval h u .sharedData :=
  retrieval h u _

/-! ## Behaviour specific to a data set -/

/-- A private identity returned to the consumer. -/
structure PrivateId where
  type : PrivateIdentityType
  value : String
  /-- IMPI an IMSI is associated with. -/
  impiOf : Option Impi := none
  deriving DecidableEq, Repr

/-- With an `impi` query parameter only the IMSIs associated with it are
returned. -/
@[req "REQ-29562-5.3.2.2.2.3-001"]
def privateIdentities (ids : List PrivateId) (impi : Option Impi) : List PrivateId :=
  match impi with
  | none => ids
  | some i => ids.filter (fun x => x.type == .imsi && x.impiOf == some i)

theorem privateIdentities_imsi (ids : List PrivateId) (i : Impi) (x : PrivateId)
    (hx : x ∈ privateIdentities ids (some i)) : x.type = .imsi ∧ x.impiOf = some i := by
  simp only [privateIdentities, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx
  exact hx.2

/-- `impi` only restricts. -/
theorem privateIdentities_isFilter (ids : List PrivateId) :
    FiveGLean.Optional.IsFilter ids (privateIdentities ids) :=
  ⟨rfl, fun _ => List.filter_sublist⟩

/-- The IMS user profile with the additional information that may go with it. -/
structure UserProfile where
  ifcs : String
  priorityLevels : Option String := none
  chargingInfo : Option String := none
  traceInfo : Option String := none
  maxAllowedSimulReg : Option Nat := none

/-- The profile carries each piece of additional information that is stored. -/
@[req "REQ-29562-5.3.2.2.4.1-001"]
def userProfile (ifcs : String) (priority charging trace : Option String) (maxReg : Option Nat) :
    UserProfile :=
  { ifcs, priorityLevels := priority, chargingInfo := charging, traceInfo := trace,
    maxAllowedSimulReg := maxReg }

/-- A DSAI retrieval may carry further query parameters, `supported-features`
among them. -/
@[req "REQ-29562-5.3.2.2.7.3-001"]
def dsaiQueryOk (required : String) (params : List String) : Bool := params.contains required

theorem dsaiQueryOk_extra (required : String) (params extra : List String)
    (h : dsaiQueryOk required params = true) : dsaiQueryOk required (params ++ extra) = true := by
  simp_all [dsaiQueryOk]

/-! ## Shared data (clauses 5.3.2.1, 5.3.2.2.1 and 6.2.8) -/

/-- An operator policy for the shared data of a consumer without `SharedData`. -/
inductive SharedPolicy where
  /-- The UE gets services on its individual data only. -/
  | omit
  /-- The shared data is sent as if it were individual data. -/
  | sendAsIndividual
  deriving DecidableEq, Repr

/-- UE individual data with identifiers of shared data. -/
structure Profile where
  individual : List String
  sharedIds : List String
  deriving DecidableEq, Repr

/-- The retrieved profile: with the feature, the identifiers are returned; without
it, no identifier is, and the policy decides about the shared data. -/
@[req "REQ-29562-5.3.2.1-001" "REQ-29562-6.2.8-002" "REQ-29562-6.2.8-003"]
def profileFor (supports : Bool) (policy : SharedPolicy) (shared : String → List String)
    (p : Profile) : Profile :=
  if supports then p
  else
    match policy with
    | .omit => ⟨p.individual, []⟩
    | .sendAsIndividual => ⟨p.individual ++ p.sharedIds.flatMap shared, []⟩

theorem profileFor_unsupported (policy : SharedPolicy) (shared : String → List String) (p : Profile) :
    (profileFor false policy shared p).sharedIds = [] := by
  cases policy <;> rfl

/-- With the feature, the consumer retrieves the shared data it does not already
have. -/
@[req "REQ-29562-5.3.2.2.1-001"]
def sharedToRetrieve (supports : Bool) (ids available : List String) : List String :=
  if supports then ids.filter (fun i => !available.contains i) else []

theorem sharedToRetrieve_complete (ids available : List String) (i : String) (hi : i ∈ ids)
    (hn : i ∉ available) : i ∈ sharedToRetrieve true ids available := by
  simp [sharedToRetrieve, hi, hn]

/-- A consumer with the feature may subscribe to changes of shared data and
unsubscribe from them. -/
@[req "REQ-29562-5.3.2.1-002" "REQ-29562-5.3.2.1-003"]
def mayUseSharedSubscriptions (supports : Bool) : Bool := supports

/-! ## Location and user state queries (clauses 6.2.3.15, 6.2.3.16 and 6.2.3.26) -/

/-- The query parameters of the location and user state retrievals. -/
structure AccessQuery where
  requestedNodes : List RequestedNode := []
  currentLocation : Bool := false
  servingNode : Bool := false
  localTime : Bool := false

/-- The consumer may name the nodes; without a name the HSS uses all of them. -/
@[req "REQ-29562-6.2.3.15.1-001" "REQ-29562-6.2.3.15.3.1-003"]
def queriedNodes (q : AccessQuery) : List RequestedNode :=
  if q.requestedNodes.isEmpty then [.amf, .mme, .sgsn] else q.requestedNodes

theorem queriedNodes_default (q : AccessQuery) (h : q.requestedNodes = []) :
    queriedNodes q = [.amf, .mme, .sgsn] := by
  simp [queriedNodes, h]

/-- The user state is asked from the named nodes, or from all of them. -/
@[req "REQ-29562-6.2.3.26.1-001" "REQ-29562-6.2.3.26.3.1-002"]
def userStateNodes : AccessQuery → List RequestedNode := queriedNodes

/-- A PS domain location query: `serving-node` and `local-time` are absent with an
active location retrieval. -/
@[req "REQ-29562-6.2.3.15.3.1-002"]
def psQueryOk (q : AccessQuery) : Bool := !q.currentLocation || (!q.servingNode && !q.localTime)

/-- The same for the CS domain, where `current-location` is served by the MSC/VLR. -/
@[req "REQ-29562-6.2.3.16.3.1-002" "REQ-29562-6.2.3.16.3.1-003"]
def csQueryOk : AccessQuery → Bool := psQueryOk

/-- What the location answer of the CS domain holds. -/
inductive CsAnswer where
  | servingNodeOnly
  | localTimeOnly
  | fullFromMsc
  deriving DecidableEq, Repr

/-- Without `serving-node` and `local-time` the HSS returns the location data it
retrieves from the MSC/VLR. -/
@[req "REQ-29562-6.2.3.16.3.1-004" "REQ-29562-6.2.3.16.3.1-005"]
def csAnswer (q : AccessQuery) : CsAnswer :=
  if q.servingNode then .servingNodeOnly
  else if q.localTime then .localTimeOnly
  else .fullFromMsc

theorem csAnswer_default (q : AccessQuery) (h1 : q.servingNode = false) (h2 : q.localTime = false) :
    csAnswer q = .fullFromMsc := by
  simp [csAnswer, h1, h2]

end FiveGLean.TS29562.Sdm
