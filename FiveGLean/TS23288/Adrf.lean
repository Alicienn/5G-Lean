/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.DataFramework
import FiveGLean.TS29520.Behaviour

/-!
# TS 23.288: the Analytics Data Repository Function

Storage, retrieval and deletion of data, analytics and ML models (ADRF of clause 5B,
procedures of clause 6.2B, services of clause 10).
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-- ADRF instances are selected with the ADRF discovery mechanism. -/
@[req "REQ-23288-5.5-058"]
def adrfCandidates (profiles : List (String × List String)) (need : String) : List String :=
  (profiles.filter fun p => p.2.contains need).map (·.1)

/-- One stored item of data or analytics. -/
structure Record where
  /-- Storage Transaction Identifier. -/
  txn : Nat
  content : String
  dataSetTag : Option String := none
  storedAt : Int := 0
  /-- Requested lifetime, when one was requested. -/
  lifetime : Option Nat := none
  alertBeforeDeletion : Bool := false
  deriving DecidableEq, Repr

/-- The repository. -/
structure Adrf where
  records : List Record := []
  nextTxn : Nat := 1
  deriving Repr

/-- The ways data reaches the ADRF: a storage request carrying it, or a request that the
ADRF subscribes for it at an NWDAF or DCCF. -/
@[req "REQ-23288-5.5-059" "REQ-23288-5.5-060" "REQ-23288-5.5-061"]
def Adrf.storageRequest (a : Adrf) (content : String) (tag : Option String) (now : Int) :
    Adrf × Bool :=
  ({ records := { txn := a.nextTxn, content := content, dataSetTag := tag, storedAt := now } ::
      a.records, nextTxn := a.nextTxn + 1 }, true)

/-- A storage subscription request: the ADRF subscribes with its notification address and a
correlation identifier, and receives notifications. -/
structure StorageSubscription where
  source : Nf
  notificationAddress : String
  correlationId : Nat
  deriving DecidableEq, Repr

@[req "REQ-23288-5.5-062" "REQ-23288-5.5-063" "REQ-23288-5.5-064"]
def adrfSubscribe (viaDccf : Bool) (address : String) (id : Nat) : StorageSubscription :=
  ⟨if viaDccf then .dccf else .nwdaf, address, id⟩

theorem adrfSubscribe_source (v a i) : (adrfSubscribe v a i).source = .dccf ∨
    (adrfSubscribe v a i).source = .nwdaf := by
  cases v <;> simp [adrfSubscribe]

/-- Retrieval: by Storage Transaction Identifier, or following fetch instructions of a
retrieval notification. -/
@[req "REQ-23288-5.5-065" "REQ-23288-5.5-066" "REQ-23288-5.5-067" "REQ-23288-10.2.5-001"]
def Adrf.retrieve (a : Adrf) (txn : Nat) : Option String :=
  (a.records.find? (·.txn == txn)).map (·.content)

/-- Retrieval subscription for a collection time window. -/
@[req "REQ-23288-5.5-068"]
def Adrf.window (a : Adrf) (from_ to : Int) : List Record :=
  a.records.filter fun r => from_ ≤ r.storedAt && r.storedAt ≤ to

/-- Deletion on request, with a result indication. -/
@[req "REQ-23288-5.5-069" "REQ-23288-5.5-070" "REQ-23288-5.5-071" "REQ-23288-10.1-001"]
def Adrf.delete (a : Adrf) (txn : Nat) : Adrf × Bool :=
  ({ a with records := a.records.filter (·.txn != txn) }, a.records.any (·.txn == txn))

/-- After a deletion the item cannot be retrieved. -/
theorem Adrf.retrieve_delete (a : Adrf) (t : Nat) : (a.delete t).1.retrieve t = none := by
  simp only [Adrf.delete, Adrf.retrieve, Option.map_eq_none_iff]
  apply List.find?_eq_none.mpr
  intro r hr
  have := (List.mem_filter.mp hr).2
  simpa using this

/-- Removal of the records of a DataSetTag. -/
@[req "REQ-23288-6.2B.4-001"]
def Adrf.deleteTag (a : Adrf) (tag : String) : Adrf :=
  { a with records := a.records.filter (·.dataSetTag != some tag) }

theorem Adrf.deleteTag_clears (a : Adrf) (tag : String) {r} (h : r ∈ (a.deleteTag tag).records) :
    r.dataSetTag ≠ some tag := by
  simpa [Adrf.deleteTag] using (List.mem_filter.mp h).2

/-- An ADRF may register the data it collects with a DCCF, which can then take it from the
ADRF. -/
@[req "REQ-23288-5.5-072" "REQ-23288-5.5-073"]
def adrfRegistration (d : Dccf) (adrf : String) (spec : DataSpec) : Dccf :=
  d.register ⟨spec, adrf⟩

/-! ## ML models in the ADRF -/

/-- A stored ML model. -/
structure StoredModel where
  txn : Nat
  modelId : Nat
  address : String
  deriving DecidableEq, Repr

structure ModelStore where
  models : List StoredModel := []
  nextTxn : Nat := 1
  deriving Repr

/-- Models are retrieved by unique model identifier or Storage Transaction Identifier; the
answer gives identifiers and file addresses. -/
@[req "REQ-23288-5.5-074" "REQ-23288-5.5-075" "REQ-23288-5.5-076"]
def ModelStore.retrieve (s : ModelStore) (ids txns : List Nat) : List (Nat × String) :=
  (s.models.filter fun m => ids.contains m.modelId || txns.contains m.txn).map
    fun m => (m.modelId, m.address)

/-- Storing or updating a model (identified by its unique identifier). -/
@[req "REQ-23288-5.5-077" "REQ-23288-5.5-078" "REQ-23288-5.5-079" "REQ-23288-10.1-002"]
def ModelStore.store (s : ModelStore) (modelId : Nat) (address : String) : ModelStore × Bool :=
  ({ models := ⟨s.nextTxn, modelId, address⟩ :: s.models.filter (·.modelId != modelId),
     nextTxn := s.nextTxn + 1 }, true)

/-- A stored model can be retrieved by its identifier, at its latest address. -/
theorem ModelStore.retrieve_store (s : ModelStore) (i : Nat) (addr : String) :
    (i, addr) ∈ (s.store i addr).1.retrieve [i] [] := by
  refine List.mem_map.mpr ⟨⟨s.nextTxn, i, addr⟩, List.mem_filter.mpr ⟨List.mem_cons_self, ?_⟩, rfl⟩
  simp

/-- An update returns a new Storage Transaction Identifier. -/
@[req "REQ-23288-10.3.2-001"]
def ModelStore.newTxn (s : ModelStore) : Nat := s.nextTxn

/-- Deletion of the models of a storage transaction: all of them are deleted. -/
@[req "REQ-23288-5.5-080" "REQ-23288-5.5-081" "REQ-23288-5.5-082" "REQ-23288-10.3.3-001"]
def ModelStore.delete (s : ModelStore) (txn : Nat) : ModelStore × Bool :=
  ({ s with models := s.models.filter (·.txn != txn) }, s.models.any (·.txn == txn))

theorem ModelStore.delete_all (s : ModelStore) (t : Nat) {m} (h : m ∈ (s.delete t).1.models) :
    m.txn ≠ t := by
  simpa [ModelStore.delete] using (List.mem_filter.mp h).2

/-! ## Storage handling -/

/-- Storage Handling information: a lifetime, and an alert before deletion. -/
structure Handling where
  lifetime : Option Nat := none
  alert : Bool := false
  deriving DecidableEq, Repr

/-- The handling applied to a request: what the consumer asks, else the operator policy. -/
@[req "REQ-23288-5.5-083" "REQ-23288-5.5-084" "REQ-23288-5.5-085" "REQ-23288-5.5-086"]
def storageHandling (requested : Option Handling) (operatorDefault : Handling) : Handling :=
  requested.getD operatorDefault

/-- Several consumers of the same data: the longest requested lifetime applies, as in the
NWDAF services of TS 29.520. -/
@[req "REQ-23288-5.5-087"]
def approachLifetime (requested : List Nat) : Nat := TS29520.storageLifetime requested

theorem approachLifetime_covers {l : List Nat} {x} (h : x ∈ l) : x ≤ approachLifetime l :=
  TS29520.le_storageLifetime h

/-- A record whose lifetime has passed may be removed; while an alert is requested it is
announced first. -/
@[req "REQ-23288-10.2.8-002" "REQ-23288-10.2.8-004"]
def deletionAlert (now : Int) (r : Record) : Bool :=
  r.alertBeforeDeletion && r.lifetime.any fun l => r.storedAt + l ≤ now

/-- The stored items a notification subscriber still has to fetch, with fetch correlation
identifiers and a deadline. -/
structure FetchInstructions where
  address : String
  fetchIds : List Nat
  deadline : Int
  deriving DecidableEq, Repr

@[req "REQ-23288-10.2.8-001" "REQ-23288-10.2.8-003"]
def fetchInstructions (address : String) (items : List Record) (deadline : Int) :
    FetchInstructions :=
  ⟨address, items.map (·.txn), deadline⟩

/-- The subscriber named for notifications may be a DCCF or an NWDAF that can provide the
data. -/
@[req "REQ-23288-10.2.3-001"]
def subscriptionTargets : List Nf := [.dccf, .nwdaf]

/-! ## Storage procedures (clause 6.2B) -/

/-- The procedures of clause 6.2B for each operation. -/
@[req "REQ-23288-6.2B.1-001" "REQ-23288-6.2B.1-002"]
def dataProcedures : List (ModelOp × String) :=
  [(.store, "6.2B.2"), (.store, "6.2B.3"), (.delete, "6.2B.4")]

@[req "REQ-23288-6.2B.1-003" "REQ-23288-6.2B.1-004" "REQ-23288-6.2B.1-005"]
def modelProcedures : List (ModelOp × String) :=
  [(.store, "6.2B.5"), (.delete, "6.2B.6"), (.retrieve, "6.2B.7")]

/-- A consumer that obtained data stores it, with a DataSetTag and, optionally, information
on its synthesis and compression. -/
structure StorageRequest where
  content : String
  dataSetTag : Option String := none
  synthesisInfo : Option String := none
  /-- Endpoint alerted before deletion (implicit subscription). -/
  notifyEndpoint : Option String := none
  handling : Option Handling := none
  deriving DecidableEq, Repr

@[req "REQ-23288-6.2B.2-001" "REQ-23288-6.2B.2-002" "REQ-23288-6.2B.2-003"
  "REQ-23288-6.2B.2-004"]
def storageRequestOf (content : String) (tag dsc endpoint : Option String) : StorageRequest :=
  { content := content, dataSetTag := tag, synthesisInfo := dsc, notifyEndpoint := endpoint }

/-- The ADRF may refuse to store again what it already stores or is storing. -/
@[req "REQ-23288-6.2B.2-005"]
def Adrf.storeDeduplicated (a : Adrf) (content : String) (tag : Option String) (now : Int) :
    Adrf :=
  if a.records.any (·.content == content) then a
  else (a.storageRequest content tag now).1

theorem Adrf.storeDeduplicated_idem (a : Adrf) (c tag now) :
    (a.storeDeduplicated c tag now).storeDeduplicated c tag now =
      a.storeDeduplicated c tag now := by
  unfold Adrf.storeDeduplicated
  split
  · next h => simp
  · simp [Adrf.storageRequest]

/-- Retrieval announced to the alerted NF but not started within a fixed time: the ADRF
may delete on its own. -/
@[req "REQ-23288-6.2B.2-006" "REQ-23288-6.2B.2-007"]
def mayAutoDelete (announced retrievalStarted : Bool) (waited fixedTime : Nat) : Bool :=
  announced && !retrievalStarted && fixedTime ≤ waited

/-! ### Storage through notifications (clause 6.2B.3) -/

/-- A subscription whose notifications are stored carries the tag, the storage handling and
the endpoint to alert. -/
@[req "REQ-23288-6.2B.3-001" "REQ-23288-6.2B.3-002" "REQ-23288-6.2B.3-003"
  "REQ-23288-6.2B.3-004"]
def storedSubscription (tag : Option String) (h : Option Handling) (endpoint : Option String) :
    StorageRequest :=
  { content := "", dataSetTag := tag, handling := h, notifyEndpoint := endpoint }

/-- The response gives the Storage Approach: the handling actually applied. -/
@[req "REQ-23288-6.2B.3-005" "REQ-23288-6.2B.3-006" "REQ-23288-6.2B.3-007"]
def storageApproach (requests : List Handling) (operatorDefault : Handling) : Handling :=
  { lifetime := if requests.all (·.lifetime.isNone) then operatorDefault.lifetime
      else some (approachLifetime (requests.filterMap (·.lifetime))),
    alert := requests.any (·.alert) }

/-- No consumer's lifetime is shortened by the approach. -/
theorem storageApproach_lifetime {rs d r l} (hr : r ∈ rs) (hl : Handling.lifetime r = some l) :
    ∃ L, (storageApproach rs d).lifetime = some L ∧ l ≤ L := by
  have hne : rs.all (·.lifetime.isNone) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have := List.all_eq_true.mp h r hr
    simp [hl] at this
  refine ⟨approachLifetime (rs.filterMap (·.lifetime)), by simp [storageApproach, hne], ?_⟩
  exact approachLifetime_covers (List.mem_filterMap.mpr ⟨r, hr, hl⟩)

/-- Notifications that are stored carry a timestamp; the NWDAF talks to the data source, the
DCCF to the data source and the messaging framework. -/
@[req "REQ-23288-6.2B.3-008"]
def timestamped {α} (now : Int) (payload : α) : Int × α := (now, payload)

@[req "REQ-23288-6.2B.3-009"]
def storageProducers : Nf → List Nf
  | .nwdaf => [.nwdaf]
  | .dccf => [.dccf, .mfaf]
  | _ => []

/-- After storage, the DCCF or NWDAF retrieves from the ADRF, and unretrieved data may be
deleted on the ADRF's initiative. -/
@[req "REQ-23288-6.2B.3-010" "REQ-23288-6.2B.3-011"]
def afterNotifyStorage (retrieved : Bool) (waited fixedTime : Nat) : Bool :=
  mayAutoDelete true retrieved waited fixedTime

end FiveGLean.TS23288
