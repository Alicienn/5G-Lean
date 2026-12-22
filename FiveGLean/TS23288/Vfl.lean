/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Discovery

/-!
# TS 23.288 clauses 5.4 and 6.2H: vertical federated learning

The participants hold different features of the same samples. A server (NWDAF or AF) keeps
the labels; samples are aligned before training; inference combines the local results.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-! ## Roles (clause 5.4) -/

/-- A VFL participant. -/
structure VflParticipant where
  id : String
  af : Bool := false
  trusted : Bool := true
  deriving DecidableEq, Repr

/-- One server and one or more clients, NWDAFs or AFs. -/
structure VflGroup where
  server : VflParticipant
  clients : List VflParticipant
  deriving DecidableEq, Repr

@[req "REQ-23288-5.4-001" "REQ-23288-5.4-002"]
def VflGroup.valid (g : VflGroup) : Bool :=
  !g.clients.isEmpty && !(g.clients.map (·.id)).contains g.server.id

/-- The server exchanges a separate message with each client and may give the final inference
result to the consumer; each client trains on its own data. -/
@[req "REQ-23288-5.4-003" "REQ-23288-5.4-004" "REQ-23288-5.4-005"]
def VflGroup.perClient {M} (g : VflGroup) (message : VflParticipant → M) :
    List (String × M) :=
  g.clients.map fun c => (c.id, message c)

theorem VflGroup.perClient_each {M} (g : VflGroup) (f : VflParticipant → M) :
    (g.perClient f).map (·.1) = g.clients.map (·.id) := by
  simp [VflGroup.perClient, Function.comp_def]

/-! ## Registration and discovery (clause 6.2H.2.1) -/

/-- An untrusted AF registers at the NEF; NWDAF clients register at the NRF with the analytics
they support, possibly with their capability to aggregate the results of other clients. -/
structure VflRegistration where
  participant : VflParticipant
  analytics : List AnalyticsId
  interoperability : List (AnalyticsId × String) := []
  featureIds : List String := []
  canAggregate : Bool := false
  deriving Repr

def registrationNf (p : VflParticipant) : Nf :=
  if p.af then (if p.trusted then .nrf else .nef) else .nrf

@[req "REQ-23288-6.2H.2.1.1-001"]
theorem registrationNf_untrusted (p : VflParticipant) (h : p.af = true) (ht : p.trusted = false) :
    registrationNf p = .nef := by simp [registrationNf, h, ht]

/-- The NF types of the discovered AF clients: AF when trusted, NEF when untrusted, both when
both kinds are involved. -/
@[req "REQ-23288-6.2H.2.1.1-002"]
def afClientNfTypes (clients : List VflParticipant) : List Nf :=
  (if clients.any (fun c => c.af && c.trusted) then [.af] else []) ++
    (if clients.any (fun c => c.af && !c.trusted) then [.nef] else [])

@[req "REQ-23288-6.2H.2.1.2-001" "REQ-23288-6.2H.2.1.2-002" "REQ-23288-6.2H.2.1.2-004"]
def nwdafClientRegistration (p : VflParticipant) (a : List AnalyticsId) (aggregates : Bool) :
    VflRegistration :=
  { participant := p, analytics := a, canAggregate := aggregates }

/-- An untrusted AF may register as VFL server for an analytics ID at the NEF, so that an
NWDAF can ask it to train. -/
@[req "REQ-23288-6.2H.2.1.2-003"]
def afServerRegistration (policy : Bool) (p : VflParticipant) (a : AnalyticsId) :
    Option (Nf × AnalyticsId) :=
  if policy && p.af && !p.trusted then some (.nef, a) else none

/-- NEF may pick an NWDAF client that aggregates the others. -/
@[req "REQ-23288-6.2H.2.1.2-005"]
def pickAggregatingClient (regs : List VflRegistration) : Option VflRegistration :=
  regs.find? (·.canAggregate)

/-- The NWDAF identifiers that NEF keeps for an AF's VFL correlation ID. -/
abbrev ExternalIds := List (Nat × String)

/-- When the AF says it no longer uses a VFL process, NEF removes the stored external IDs. -/
@[req "REQ-23288-6.2H.2.1.2-006" "REQ-23288-6.2H.2.1.2-007"]
def ExternalIds.drop (m : ExternalIds) (correlation : Nat) : ExternalIds :=
  m.filter (·.1 != correlation)

theorem ExternalIds.drop_removes (m : ExternalIds) (c : Nat) : ∀ e ∈ m.drop c, e.1 ≠ c := by
  intro e he
  simpa [ExternalIds.drop] using (List.mem_filter.mp he).2

/-! ## Preparation (clause 6.2H.2.2) -/

/-- The preparation procedure negotiates interoperability, aligns samples and, when the server
did not learn them at discovery, features; it may also know them from configuration. -/
@[req "REQ-23288-6.2H.2.2.0-001"]
def knownFeatures (discovered configured : Option (List String)) : Option (List String) :=
  discovered.or configured

/-- The service a server uses to prepare each kind of client. -/
def preparationService (serverIsAf : Bool) (client : VflParticipant) : String :=
  if serverIsAf then "Nnwdaf_VFLTraining_Request"
  else if client.af then (if client.trusted then "Naf_VFLTraining_Request"
    else "Nnef_VFLTraining_Request")
  else "Nnwdaf_VFLTraining_Request"

@[req "REQ-23288-6.2H.2.2.1-001" "REQ-23288-6.2H.2.2.1-002" "REQ-23288-11.2.1-001"
  "REQ-23288-12.2.1-001"]
theorem preparationService_untrusted (c : VflParticipant) (h : c.af = true)
    (ht : c.trusted = false) : preparationService false c = "Nnef_VFLTraining_Request" := by
  simp [preparationService, h, ht]

/-- The server may give training requirements; each client says which features it supports, or
the server knows them. -/
@[req "REQ-23288-6.2H.2.2.1-003" "REQ-23288-6.2H.2.2.1-004"]
def supportedFeatures (asked : Option (List String)) (own : List String) : List String :=
  asked.elim own fun fs => own.filter fs.contains

/-- NEF maps SUPIs to GPSIs before sending sample IDs to an AF; an NWDAF server may map sample
IDs of different types back to SUPIs. -/
@[req "REQ-23288-6.2H.2.2.1-005" "REQ-23288-6.2H.2.2.1-006"]
def mapSamples (table : List (String × String)) (ids : List String) : List String :=
  ids.filterMap fun i => (table.find? (·.1 == i)).map (·.2)

theorem mapSamples_known {t ids x} (h : x ∈ mapSamples t ids) : ∃ i ∈ ids, (i, x) ∈ t := by
  obtain ⟨i, hi, hx⟩ := List.mem_filterMap.mp h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  have h1 := List.find?_some (p := fun p : String × String => p.1 == i) hp
  exact ⟨i, hi, by
    have : p.1 = i := by simpa using h1
    exact this ▸ List.mem_of_find?_eq_some hp⟩

/-- An aggregating NWDAF client may itself prepare the other clients. -/
@[req "REQ-23288-6.2H.2.2.2-001"]
def aggregatorPrepares (aggregates : Bool) (others : List String) : List String :=
  if aggregates then others else []

/-! ## Sample alignment -/

/-- The samples that every client supports, among those the server suggested. -/
def alignSamples (suggested : List String) (clients : List (List String)) : List String :=
  suggested.filter fun s => clients.all fun c => c.contains s

/-- Every aligned sample is known to every client. -/
theorem alignSamples_common {s sug cs c} (h : s ∈ alignSamples sug cs) (hc : c ∈ cs) :
    s ∈ c :=
  List.contains_iff_mem.mp (List.all_eq_true.mp (List.mem_filter.mp h).2 c hc)

/-! ## Training (clause 6.2H.2.3) -/

/-- An MTLF that wants VFL but cannot be the server discovers an AF server and asks it to
train. -/
@[req "REQ-23288-6.2H.2.3.1-001"]
def delegateToAfServer (canServe : Bool) (afServers : List String) : Option (String × String) :=
  if canServe then none else afServers.head?.map (·, "Naf_Training_Subscribe")

/-- The answer to a model provisioning subscription when the model is vertical. -/
structure VflProvisioning where
  noModelIdentifier : Bool := true
  trainingOngoing : Bool
  serverId : Option String := none
  completionTime : Option Int := none
  subscriptionTerminated : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2H.2.3.1-002" "REQ-23288-6.2H.2.3.1-005" "REQ-23288-6.2H.2.3.1-010"]
def vflProvisioning (complete terminate : Bool) (server : Option String) : VflProvisioning :=
  { trainingOngoing := !complete, serverId := server, subscriptionTerminated := terminate }

theorem vflProvisioning_no_model (c t s) : (vflProvisioning c t s).noModelIdentifier = true :=
  rfl

/-- The deadline for the model, as forwarded to the server. A server that cannot meet it does
not start, and estimates when it could finish. -/
@[req "REQ-23288-6.2H.2.3.1-003" "REQ-23288-6.2H.2.3.1-004" "REQ-23288-6.2H.2.3.1-006"
  "REQ-23288-6.2H.2.3.1-007"]
def startTraining (neededAt completion : Int) : Bool := completion ≤ neededAt

@[req "REQ-23288-6.2H.2.3.1-008"]
def cannotMeet (neededAt completion : Int) (furtherRequests : Bool) : Option Int :=
  if neededAt < completion && !furtherRequests then some completion else none

/-- The AnLF asks the VFL server for inference when an analytics request arrives; a VFL server
that supports the analytics trains first if it has not. -/
@[req "REQ-23288-6.2H.2.3.1-009" "REQ-23288-6.2H.2.3.1-011" "REQ-23288-6.2H.2.3.2-001"]
def trainBeforeInference (trained : Bool) : Bool := !trained

/-- Checkpoints, filter translation by NEF and sample deltas during training. -/
structure TrainingState where
  iteration : Nat := 0
  checkpoints : List Nat := []
  samples : List String := []
  clients : List String := []
  stopped : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2H.2.3.1-012" "REQ-23288-6.2H.2.3.1-015"]
def TrainingState.resume (s : TrainingState) (from_ : Nat) : TrainingState :=
  if s.checkpoints.contains from_ then { s with iteration := from_ } else s

@[req "REQ-23288-6.2H.2.3.1-013"]
def translateFilter (tais : List String) (area : String → String) : List String := tais.map area

/-- A client may report samples that leave; they are removed from the rest of training. -/
@[req "REQ-23288-6.2H.2.3.1-014"]
def TrainingState.removeSamples (s : TrainingState) (delta : List String) : TrainingState :=
  { s with samples := s.samples.filter fun x => !delta.contains x }

/-- A client may ask to leave; the server may remove it, or stop the whole process. -/
@[req "REQ-23288-6.2H.2.3.1-016" "REQ-23288-6.2H.2.3.1-025" "REQ-23288-6.2H.2.3.1-026"
  "REQ-23288-6.2H.2.3.1-027"]
def TrainingState.remove (s : TrainingState) (leaving : List String) (stopAll : Bool) :
    TrainingState :=
  { s with clients := if stopAll then [] else s.clients.filter fun c => !leaving.contains c,
           stopped := stopAll || (s.clients.filter fun c => !leaving.contains c).isEmpty }

theorem TrainingState.remove_gone (s : TrainingState) (l : List String) (b) :
    ∀ c ∈ (s.remove l b).clients, c ∉ l := by
  intro c hc
  unfold TrainingState.remove at hc
  cases b <;> simp_all

/-- What a client reports: local accuracy when monitoring is asked, or that it cannot deliver
in time. -/
@[req "REQ-23288-6.2H.2.3.1-017" "REQ-23288-6.2H.2.3.1-018"]
def clientReport (monitoringFlag inTime : Bool) (accuracy : Nat) : Option Nat × Bool :=
  (if monitoringFlag then some accuracy else none, !inTime)

/-- The server computes its own intermediate result, one per client where they differ, the
contribution weights and, when asked, the global metric. -/
@[req "REQ-23288-6.2H.2.3.1-019" "REQ-23288-6.2H.2.3.1-020" "REQ-23288-6.2H.2.3.1-021"]
def contributionWeights (scores : List (String × Nat)) : List (String × Nat) :=
  scores.map fun p => (p.1, 100 * p.2 / max 1 (scores.map (·.2)).sum)

@[req "REQ-23288-6.2H.2.3.1-022" "REQ-23288-6.2H.2.3.1-023" "REQ-23288-6.2H.2.3.1-024"]
def vflGlobalMetric (serverSide : Nat) (clientSide : Option Nat) : Nat :=
  clientSide.elim serverSide fun c => (serverSide + c) / 2

/-- The server reports the status, with the metric, periodically or when a target is reached,
and says when training is complete. -/
structure VflStatus where
  metric : Option Nat
  correlationId : Option Nat
  complete : Bool
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2H.2.3.1-028" "REQ-23288-6.2H.2.3.1-029" "REQ-23288-6.2H.2.3.1-030"]
def vflStatus (metric : Nat) (threshold : Nat) (timeExpired : Bool) (correlation : Option Nat) :
    VflStatus :=
  { metric := some metric, correlationId := correlation,
    complete := decide (threshold ≤ metric) || timeExpired }

/-- The server keeps the identities of the clients for inference. -/
@[req "REQ-23288-6.2H.2.3.1-031"]
def inferenceClients (stored : TrainingState) : List String := stored.clients

/-! ### Untrusted AF as server (clause 6.2H.2.3.2) -/

/-- An aggregating NWDAF client subscribes to and unsubscribes from its indirect clients. -/
@[req "REQ-23288-6.2H.2.3.2-002" "REQ-23288-6.2H.2.3.2-003"]
def indirectClients (configured : List String) (active : Bool) : List (String × String) :=
  configured.map fun c =>
    (c, if active then "Nnwdaf_VFLTraining_Subscribe" else "Nnwdaf_VFLTraining_Unsubscribe")

/-! ## Inference (clause 6.2H.2.4) -/

/-- What the VFL server knows of a client at inference time. -/
structure ClientStatus where
  id : String
  available : Bool
  contribution : Nat
  responseTime : Nat
  deriving DecidableEq, Repr

/-- Inference starts on a consumer request or subscription or an internal decision; the
server trains first if there is no model. -/
@[req "REQ-23288-6.2H.2.4.1-001" "REQ-23288-6.2H.2.4.2-001"]
def inferenceTriggered (request subscription internal : Bool) : Bool :=
  request || subscription || internal

@[req "REQ-23288-6.2H.2.4.1-002"]
def trainFirst (haveModel : Bool) : Bool := !haveModel

/-- The server selects the clients that can answer within the time the analytics are needed. -/
@[req "REQ-23288-6.2H.2.4.1-003" "REQ-23288-6.2H.2.4.1-004"]
def selectInference (needed : Nat) (minContribution : Nat) (cs : List ClientStatus) :
    List ClientStatus :=
  cs.filter fun c => c.available && c.responseTime ≤ needed && minContribution ≤ c.contribution

/-- No selected client answers later than the analytics are needed. -/
theorem selectInference_in_time {n m cs c} (h : c ∈ selectInference n m cs) :
    c.responseTime ≤ n := by
  have := (List.mem_filter.mp h).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.2

/-- With no client selected, the server's local model alone gives the result. -/
@[req "REQ-23288-6.2H.2.4.1-005"]
def inferenceResult (serverResult : Int) (clientResults : List Int) : Int :=
  match clientResults with
  | [] => serverResult
  | r :: rs => (serverResult + (r :: rs).sum) / ((r :: rs).length + 1)

theorem inferenceResult_alone (s) : inferenceResult s [] = s := rfl

/-- A client that is not available is replaced by another trained client, or a new one that is
trained; a client may also answer with its status and a cause for rejecting. -/
@[req "REQ-23288-6.2H.2.4.1-006" "REQ-23288-6.2H.2.4.1-007"]
def replacement (unavailable : String) (trained spare : List String) : Option String :=
  (trained.filter (· != unavailable)).head?.or spare.head?

/-- With an inference subscription the reporting step repeats. -/
@[req "REQ-23288-6.2H.2.4.1-008" "REQ-23288-6.2H.2.4.2-003"]
def reportsRepeat (subscription : Bool) : Bool := subscription

/-- The server may also contribute its own local result, and computes the accuracy when asked;
the AnLF then provides it to the consumer. -/
@[req "REQ-23288-6.2H.2.4.1-009" "REQ-23288-6.2H.2.4.1-010" "REQ-23288-6.2H.2.4.1-011"]
def vflAccuracy (asked : Bool) (value : Nat) : Option Nat := if asked then some value else none

@[req "REQ-23288-6.2H.2.4.2-002"]
def indirectInference (others : List String) (subscribe : Bool) : List (String × String) :=
  others.map (·, if subscribe then "Nnwdaf_VFLInference_Subscribe"
    else "Nnwdaf_VFLInference_Request")

end FiveGLean.TS23288
