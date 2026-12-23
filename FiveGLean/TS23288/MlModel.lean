/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Adrf

/-!
# TS 23.288 clauses 6.2A, 6.2B.7 and 6.2F: ML model provisioning and training

An NWDAF containing an AnLF (or the LMF) obtains trained models from an NWDAF containing an
MTLF, possibly through the ADRF; an MTLF asks other MTLFs to train models.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Provisioning (clause 6.2A) -/

/-- A model an MTLF holds. -/
structure MlModel where
  id : Nat
  analytics : AnalyticsId
  address : String
  version : Nat := 0
  adrfSet : Option String := none
  deriving DecidableEq, Repr

/-- The MTLF side. -/
structure Mtlf where
  /-- IDs of peer MTLFs it is configured with. -/
  configured : List String := []
  models : List MlModel := []
  canBeFlServer : Bool := false
  deriving Repr

/-- The AnLF uses its configured MTLFs, or discovers one. -/
@[req "REQ-23288-6.2A.0-001"]
def providerFor (configured : List (String × AnalyticsId)) (discovered : Option String)
    (a : AnalyticsId) : Option String :=
  ((configured.find? (·.2 == a)).map (·.1)).or discovered

/-- What the MTLF does on a subscription or request. -/
inductive Provisioning where
  /-- An existing trained model serves. -/
  | provide (model : MlModel)
  /-- Further training is triggered, after collecting data. -/
  | train (sources : List String)
  /-- Federated learning is needed and another NWDAF must be the server. -/
  | askFlServer
  deriving DecidableEq, Repr

/-- The MTLF first determines whether an existing model serves, else triggers training,
collecting data from the 5GC NFs, the UE application or OAM; when federated learning is
needed and it cannot be the server, it discovers one. It may also fetch models from another
MTLF. -/
@[req "REQ-23288-6.2A.0-002" "REQ-23288-6.2A.0-003" "REQ-23288-6.2A.0-004"
  "REQ-23288-6.2A.1-001"]
def Mtlf.provision (m : Mtlf) (a : AnalyticsId) (fresh : MlModel → Bool) (needsFl : Bool) :
    Provisioning :=
  match m.models.find? (fun x => x.analytics == a && fresh x) with
  | some x => .provide x
  | none =>
    if needsFl && !m.canBeFlServer then .askFlServer
    else .train ["AMF/DCCF/ADRF", "AF (UE application)", "OAM"]

theorem Mtlf.provision_existing {m : Mtlf} {a fresh fl x} (h : m.provision a fresh fl = .provide x) :
    x ∈ m.models ∧ x.analytics = a := by
  unfold Mtlf.provision at h
  split at h
  · next y hy =>
    cases h
    have := List.find?_some (p := fun x : MlModel => x.analytics == a && fresh x) hy
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨List.mem_of_find?_eq_some hy, this.1⟩
  · split at h <;> cases h

@[req "REQ-23288-6.2A.1-002" "REQ-23288-6.2A.1-003" "REQ-23288-6.2A.1-004"
  "REQ-23288-6.2A.3-001"]
def onSubscription := Mtlf.provision

@[req "REQ-23288-6.2A.3-002" "REQ-23288-6.2A.3-003" "REQ-23288-6.2A.3-004"]
def onRequest := Mtlf.provision

/-- A modification may be answered with a different or a re-trained model in a notification. -/
@[req "REQ-23288-6.2A.1-005"]
def modificationAnswer (old : MlModel) (other : Option MlModel) : MlModel :=
  other.getD { old with version := old.version + 1 }

theorem modificationAnswer_differs (old) : modificationAnswer old none ≠ old := by
  intro h
  have := congrArg MlModel.version h
  simp [modificationAnswer] at this

/-- With the ML Model provide indicator the consumer retrieves the models from the ADRF
(clause 6.2B.7). -/
@[req "REQ-23288-6.2A.1-006"]
def retrieveFromAdrf (provideIndicator : Bool) : Option String :=
  if provideIndicator then some "6.2B.7" else none

/-! ### Contents (clause 6.2A.2) -/

/-- The parameters a consumer may give; the filter is the ML Model Filter Information or the
Target of ML Model Reporting. -/
@[req "REQ-23288-6.2A.2-004"]
structure ProvisionRequest where
  analytics : List AnalyticsId
  vendorId : Option String := none
  useCaseContext : Option String := none
  filter : Option (List (String × String)) := none
  adrfSet : Option String := none
  storageTransaction : Option Nat := none
  deriving Repr

@[req "REQ-23288-6.2A.2-001" "REQ-23288-6.2A.2-002" "REQ-23288-6.2A.2-003"]
def ProvisionRequest.wellFormed (r : ProvisionRequest) : Bool := !r.analytics.isEmpty

@[req "REQ-23288-6.2A.2-005" "REQ-23288-6.2A.2-007"]
def ProvisionRequest.withContext (r : ProvisionRequest) (ctx : String)
    (filter : List (String × String)) : ProvisionRequest :=
  { r with useCaseContext := some ctx, filter := some filter }

/-- When an ADRF Set ID is given and the MTLF authorises the consumer to retrieve all models of
a storage transaction, the Storage Transaction ID may be given too. -/
@[req "REQ-23288-6.2A.2-006" "REQ-23288-6.2B.7-005"]
def withTransaction (r : ProvisionRequest) (authorised : Bool) (txn : Nat) :
    ProvisionRequest :=
  if r.adrfSet.isSome && authorised then { r with storageTransaction := some txn } else r

theorem withTransaction_needs_adrf (r ok t) (h : r.adrfSet = none)
    (h' : r.storageTransaction = none) : (withTransaction r ok t).storageTransaction = none := by
  simp [withTransaction, h, h']

/-! ## Retrieval from ADRF (clause 6.2B.7) -/

/-- The LMF subscribes to or requests models at the MTLF as any consumer does. -/
@[req "REQ-23288-6.2B.7-001" "REQ-23288-6.2B.7-002"]
def modelConsumers : List Nf := [.nwdaf, .lmf]

/-- The MTLF decides whether the models should be retrieved from the ADRF, and then gives the
ADRF Set ID instead of file addresses. -/
structure ModelInformation where
  address : Option String := none
  adrfSet : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2B.7-003" "REQ-23288-6.2B.7-004"]
def modelInformation (useAdrf : Bool) (m : MlModel) : ModelInformation :=
  if useAdrf then { adrfSet := m.adrfSet } else { address := some m.address }

/-- A consumer that received the ADRF Set ID or the provide indicator may retrieve the models
by transaction or identifiers. -/
@[req "REQ-23288-6.2B.7-006"]
def retrieveModels (s : ModelStore) (info : ModelInformation) (provideIndicator : Bool)
    (ids txns : List Nat) : List (Nat × String) :=
  if info.adrfSet.isSome || provideIndicator then s.retrieve ids txns else []

/-! ## Training (clause 6.2F) -/

/-- A request to train a model. -/
structure TrainingRequest where
  analytics : AnalyticsId
  modelFile : Option String := none
  interoperability : Option String := none
  area : List String := []
  accuracyCheck : Bool := false
  maxResponseTime : Nat
  deriving DecidableEq, Repr

/-- The training service, used for federated learning or to update a model, is subscribed and
unsubscribed. -/
@[req "REQ-23288-6.2F.1-001" "REQ-23288-6.2F.1-002"]
def trainingOperations : List String :=
  ["Nnwdaf_MLModelTraining_Subscribe", "Nnwdaf_MLModelTraining_Unsubscribe"]

/-- An FL server checks whether the NWDAF meets the requirements, and may get the accuracy of
the global model computed by the client. -/
@[req "REQ-23288-6.2F.1-003" "REQ-23288-6.2F.1-004" "REQ-23288-6.2F.1-007"]
def meetsRequirement (r : TrainingRequest) (interop : List String) (served : List String)
    (hasData : Bool) : Bool :=
  r.interoperability.all interop.contains && r.area.all served.contains && hasData

/-- Without the model file in the request, the NWDAF first gets the model using the
information given. -/
@[req "REQ-23288-6.2F.1-005"]
def modelToTrain (r : TrainingRequest) (fetch : TrainingRequest → String) : String :=
  r.modelFile.getD (fetch r)

/-- An NWDAF that will not notify again tells the consumer with a termination request and a
cause. -/
@[req "REQ-23288-6.2F.1-006"]
def terminateTraining (giveUp : Bool) (cause : String) : Option (String × String) :=
  if giveUp then some ("Nnwdaf_MLModelTraining_Notify", cause) else none

/-- The inputs of the training services (clause 6.2F.2). -/
@[req "REQ-23288-6.2F.2-006" "REQ-23288-6.2F.2-017" "REQ-23288-6.2F.2-018"]
structure TrainingInputs where
  analytics : AnalyticsId
  interoperability : Option String := none
  notificationTarget : Option String := none
  modelInformation : Option String := none
  modelFile : Option String := none
  eventIds : List String := []
  datasetProperties : Option String := none
  timeWindow : Option (Int × Int) := none
  minimumSamples : Option Nat := none
  availabilityRequirement : Option (Int × Int) := none
  trainingFilter : List (String × String) := []
  targetGroups : List String := []
  anyUe : Bool := false
  useCaseContext : Option String := none
  maxResponseTime : Nat
  iterationRound : Option Nat := none
  expiry : Option Int := none
  skipRound : Bool := false
  expectedCompletion : Option Nat := none
  deriving Repr

@[req "REQ-23288-6.2F.2-001" "REQ-23288-6.2F.2-002" "REQ-23288-6.2F.2-003"
  "REQ-23288-6.2F.2-004"]
def TrainingInputs.subscribeValid (i : TrainingInputs) : Bool := i.notificationTarget.isSome

@[req "REQ-23288-6.2F.2-005" "REQ-23288-6.2F.2-007" "REQ-23288-6.2F.2-008"]
def TrainingInputs.withData (i : TrainingInputs) (events : List String)
    (window : Int × Int) : TrainingInputs :=
  { i with eventIds := events, timeWindow := some window }

@[req "REQ-23288-6.2F.2-009" "REQ-23288-6.2F.2-010" "REQ-23288-6.2F.2-011"
  "REQ-23288-6.2F.2-012"]
def dataRequirementMet (i : TrainingInputs) (samples : Nat) (available : Int × Int) : Bool :=
  i.minimumSamples.all (· ≤ samples) &&
    i.availabilityRequirement.all fun w => available.1 ≤ w.1 && w.2 ≤ available.2

/-- The availability requirement selects the clients; filter parameters are among those of
the model filter information. -/
@[req "REQ-23288-6.2F.2-013" "REQ-23288-6.2F.2-014" "REQ-23288-6.2F.2-015"]
def filterAllowed (modelFilterTypes : List String) (filter : List (String × String)) : Bool :=
  filter.all fun p => modelFilterTypes.contains p.1

@[req "REQ-23288-6.2F.2-016" "REQ-23288-6.2F.2-019"]
def nextRound (i : TrainingInputs) : TrainingInputs :=
  { i with iterationRound := some (i.iterationRound.getD 0 + 1) }

theorem nextRound_increases (i) : (nextRound i).iterationRound = some
    (i.iterationRound.getD 0 + 1) := rfl

@[req "REQ-23288-6.2F.2-020" "REQ-23288-6.2F.2-021" "REQ-23288-6.2F.2-022"
  "REQ-23288-6.2F.2-023"]
def expired (i : TrainingInputs) (now : Int) : Bool := i.expiry.any (· < now)

/-! ### Training information request (clause 6.2F.3) -/

@[req "REQ-23288-6.2F.3-001" "REQ-23288-6.2F.3-002"]
def trainingInfoOperation : String := "Nnwdaf_MLModelTrainingInfo_Request"

/-- The request checks the requirements, or obtains the accuracy of a provided model on the
local training data. -/
@[req "REQ-23288-6.2F.3-003" "REQ-23288-6.2F.3-004"]
def trainingInfo {D} (meets : Bool) (accuracyOn : D → Nat) (localData : D)
    (wantAccuracy : Bool) : Bool × Option Nat :=
  (meets, if wantAccuracy then some (accuracyOn localData) else none)

end FiveGLean.TS23288
