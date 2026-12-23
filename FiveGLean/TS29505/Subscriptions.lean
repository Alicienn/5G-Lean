/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29505.Common
import FiveGLean.TS29504.Subscriptions
import FiveGLean.TS29503.Sdm
import FiveGLean.TS29571.Subscription

/-!
# TS 29.505 clauses 5.2.16, 5.2.20, 5.2.21 and 5.4.2.5: subscriptions held by the UDR

The SDM subscriptions of the NF service consumers of the UDM and the subscriptions of the UDM to
data changes, with the limits of the unique subscriptions, the deletion by query and the
conditions of the `SubscriptionDataSubscriptions` type. Time is a natural number.
-/

namespace FiveGLean.TS29505

open FiveGLean.TS29504 (MonitoredUri confirmExpiry)
open FiveGLean.TS29501 (confirmedExpiryOk)
open FiveGLean.TS29503.Sdm (SdmSubscription)
open FiveGLean.TS29571 (Snssai)

/-! ## A replacement keyed by a criterion -/

/-- Store `x` and drop the entries that share its criterion (entries without one are never
replaced). -/
def insertUnique {α κ : Type} [BEq κ] (crit : α → Option κ) (x : α) (l : List α) : List α :=
  x :: l.filter fun y => !(crit x).any fun c => crit y == some c

/-- At most one entry per criterion. -/
def UniqueBy {α κ : Type} [BEq κ] (crit : α → Option κ) (l : List α) : Prop :=
  ∀ c : κ, (l.filter fun y => crit y == some c).length ≤ 1

/-- Inserting keeps at most one entry per criterion. -/
theorem uniqueBy_insert {α κ : Type} [BEq κ] [LawfulBEq κ] (crit : α → Option κ) (x : α)
    (l : List α) (h : UniqueBy crit l) : UniqueBy crit (insertUnique crit x l) := by
  intro c
  unfold insertUnique
  have hsub : ∀ p : α → Bool,
      ((l.filter p).filter fun y => crit y == some c).length ≤
        (l.filter fun y => crit y == some c).length := by
    intro p
    apply List.Sublist.length_le
    exact List.Sublist.filter _ List.filter_sublist
  rw [List.filter_cons]
  split
  · rename_i hx
    have hx' : crit x = some c := by simpa using hx
    have : ((l.filter fun y => !(crit x).any fun c' => crit y == some c').filter
        fun y => crit y == some c) = [] := by
      rw [List.filter_filter, List.filter_eq_nil_iff]
      intro y _
      simp [hx']
    rw [this]
    simp
  · exact Nat.le_trans (hsub _) (h c)

/-- The new entry is stored. -/
theorem mem_insertUnique_self {α κ : Type} [BEq κ] (crit : α → Option κ) (x : α) (l : List α) :
    x ∈ insertUnique crit x l := List.mem_cons_self ..

/-! ## SDM subscriptions (clause 5.2.16) -/

/-- A stored SDM subscription, with its filter criteria. -/
structure SdmEntry where
  ueId : String
  sub : SdmSubscription
  dnn : Option String := none
  singleNssai : Option Snssai := none
  deriving DecidableEq

/-- What makes two unique subscriptions the same: UE, consumer and filter criteria. -/
structure SdmKey where
  ueId : String
  nfInstanceId : String
  dnn : Option String
  singleNssai : Option Snssai
  deriving DecidableEq

/-- The criterion of a unique subscription (none otherwise). -/
@[req "REQ-29505-5.2.16.3.2-003"]
def SdmEntry.criterion (e : SdmEntry) : Option SdmKey :=
  if e.sub.uniqueSubscription then some ⟨e.ueId, e.sub.nfInstanceId, e.dnn, e.singleNssai⟩
  else none

/-- `POST` of an SDM subscription: an existing one for the same criterion is replaced. -/
@[req "REQ-29505-5.2.16.3.2-004"]
def sdmPost (e : SdmEntry) (l : List SdmEntry) : List SdmEntry :=
  insertUnique SdmEntry.criterion e l

/-- The UDR holds at most one unique subscription per UE, consumer and filter criteria, after any
sequence of creations. -/
theorem sdmPost_unique (es : List SdmEntry) :
    UniqueBy SdmEntry.criterion (es.foldl (fun l e => sdmPost e l) []) := by
  have : ∀ (es l : List SdmEntry), UniqueBy SdmEntry.criterion l →
      UniqueBy SdmEntry.criterion (es.foldl (fun l e => sdmPost e l) l) := by
    intro es
    induction es with
    | nil => exact fun _ h => h
    | cons e t ih => exact fun l h => ih _ (uniqueBy_insert _ _ _ h)
  exact this es [] fun c => by simp

/-! ## Subscriptions to data changes (clauses 5.2.20 and 5.4.2.5) -/

/-- A representation of a monitored resource in an immediate report. -/
structure ReportItem where
  resource : List String
  data : FiveGLean.TS29504.Record
  deriving DecidableEq

/-- `SubscriptionDataSubscriptions`. -/
structure DataSubscription where
  callbackReference : String
  originalCallbackReference : Option String := none
  ueId : Option String := none
  monitoredResourceUris : List MonitoredUri := []
  expiry : Option Nat := none
  sdmSubscription : Option SdmEntry := none
  /-- Data related subscription at the HSS. -/
  hssSubscriptionInfo : Option String := none
  subscriptionId : Option String := none
  uniqueSubscription : Bool := false
  supportedFeatures : List String := []
  immediateReport : Option Bool := none
  report : Option (List ReportItem) := none
  additionalDataRefs : List String := []
  resetIds : List String := []
  deriving DecidableEq

/-- Is an immediate report asked for (`false` by default). -/
@[req "REQ-29505-5.4.2.5-014" "REQ-29505-5.4.2.5-019" "REQ-29505-5.4.2.5-020"]
def DataSubscription.wantsReport (s : DataSubscription) : Bool := s.immediateReport.getD false

/-- The criteria under which the UDR limits the number of subscriptions. -/
inductive Criterion where
  /-- UE based SDM subscription: UE, consumer and filter criteria. -/
  | ueSdm (k : SdmKey)
  /-- Shared data SDM subscription: the consumer. -/
  | sharedSdm (nfInstanceId : String)
  /-- UE based UDM subscription: the UE. -/
  | ueUdm (ueId : String)
  deriving DecidableEq

/-- The criterion of a subscription: with an SDM subscription, the unique flag of that one
decides (shared data when the request has no `ueId`); else the one of the object itself, per UE.
See AMB-2950507. -/
@[req "REQ-29505-5.2.20.3.1-003" "REQ-29505-5.2.20.3.1-004" "REQ-29505-5.2.20.3.1-005"
  "REQ-29505-5.2.20.3.1-006"]
def DataSubscription.criterion (s : DataSubscription) : Option Criterion :=
  match s.sdmSubscription with
  | some e =>
    match s.ueId with
    | some u => ({ e with ueId := u } : SdmEntry).criterion.map .ueSdm
    | none => if e.sub.uniqueSubscription then some (.sharedSdm e.sub.nfInstanceId) else none
  | none => if s.uniqueSubscription then s.ueId.map .ueUdm else none

/-- `POST` of a subscription: it replaces the one with the same criterion. -/
@[req "REQ-29505-5.2.20.3.1-007"]
def subsPost (s : DataSubscription) (l : List DataSubscription) : List DataSubscription :=
  insertUnique DataSubscription.criterion s l

/-- The UDR keeps at most one subscription for each criterion. -/
theorem subsPost_unique (ss : List DataSubscription) :
    UniqueBy DataSubscription.criterion (ss.foldl (fun l s => subsPost s l) []) := by
  have : ∀ (ss l : List DataSubscription), UniqueBy DataSubscription.criterion l →
      UniqueBy DataSubscription.criterion (ss.foldl (fun l s => subsPost s l) l) := by
    intro ss
    induction ss with
    | nil => exact fun _ h => h
    | cons s t ih => exact fun l h => ih _ (uniqueBy_insert _ _ _ h)
  exact this ss [] fun c => by simp

/-! ### Deletion by query (clause 5.2.20.3.3) -/

/-- The query parameters of the deletion. -/
structure DeleteQuery where
  ueId : String
  nfInstanceId : Option String := none
  deleteAllNfs : Option Bool := none
  implicitUnsubscribe : Option Bool := none
  deriving DecidableEq

/-- The note of the parameter table: either `nf-instance-id` or `delete-all-nfs` is included. -/
def DeleteQuery.valid (q : DeleteQuery) : Bool := q.nfInstanceId.isSome || q.deleteAllNfs.isSome

/-- A stored subscription of a consumer of the UDM, with the `implicitUnsubscribe` it was created
with. -/
structure Stored where
  ueId : String
  nfInstanceId : String
  implicitUnsubscribe : Bool := false
  deriving DecidableEq

/-- Whether the query designates the subscription. With `nf-instance-id` only those of that
consumer, without it all those that match the other parameters; `implicit-unsubscribe-indication`
set restricts to the subscriptions created with that value, unset or false does not restrict. -/
@[req "REQ-29505-5.2.20.3.3-002" "REQ-29505-5.2.20.3.3-003" "REQ-29505-5.2.20.3.3-005"
  "REQ-29505-5.2.20.3.3-006"]
def DeleteQuery.designates (q : DeleteQuery) (s : Stored) : Bool :=
  s.ueId == q.ueId && q.nfInstanceId.all (s.nfInstanceId == ·) &&
    (!(q.implicitUnsubscribe == some true) || s.implicitUnsubscribe)

/-- `DELETE` of the subscriptions of a UE. -/
@[req "REQ-29505-5.2.20.3.3-007" "REQ-29505-5.2.20.3.3-004"]
def subsDelete (q : DeleteQuery) (l : List Stored) : List Stored :=
  l.filter fun s => !q.designates s

/-- Leaving `nf-instance-id` out of a deletion deletes no less: a parameter of a `DELETE` only
narrows what it designates. -/
theorem subsDelete_omit_nfInstanceId (q : DeleteQuery) (l : List Stored) :
    (subsDelete { q with nfInstanceId := none } l).Sublist (subsDelete q l) := by
  refine FiveGLean.Optional.filter_mono l fun s h => ?_
  simp only [DeleteQuery.designates, Option.all_none, Bool.and_true, Bool.not_eq_true'] at h ⊢
  revert h
  cases s.ueId == q.ueId <;> cases q.nfInstanceId.all (s.nfInstanceId == ·) <;> simp

/-- With `delete-all-nfs` and nothing else, every subscription of the UE is deleted and no other
one. -/
theorem subsDelete_all (u : String) (l : List Stored) (s : Stored) :
    s ∈ subsDelete { ueId := u, deleteAllNfs := some true } l ↔ s ∈ l ∧ s.ueId ≠ u := by
  simp [subsDelete, DeleteQuery.designates]

/-- With `nf-instance-id`, the subscriptions of the other consumers stay. -/
theorem subsDelete_other (q : DeleteQuery) (n : String) (hn : q.nfInstanceId = some n)
    (l : List Stored) (s : Stored) (hs : s ∈ l) (h : s.nfInstanceId ≠ n) :
    s ∈ subsDelete q l := by
  simp [subsDelete, DeleteQuery.designates, hn, hs, h]

/-! ### The conditions of the type (clause 5.4.2.5) -/

/-- A monitored URI as a string: absolute or an absolute path, without query. -/
@[req "REQ-29505-5.4.2.5-003" "REQ-29505-5.4.2.5-004"]
def monitoredUriOk (uri : String) : Bool :=
  (uri.toList.head? == some '/' || (uri.splitOn "://").length != 1) && !uri.toList.contains '?'

/-- With an SDM subscription, the original callback may be left out; when given it is the callback
of the SDM subscription. -/
@[req "REQ-29505-5.4.2.5-002"]
def DataSubscription.originalOk (s : DataSubscription) : Bool :=
  match s.sdmSubscription with
  | some e => s.originalCallbackReference.all (· == e.sub.callbackReference)
  | none => true

/-- The UDR notifies the callback of the UDM, or of its pool, that the subscription names. -/
@[req "REQ-29505-5.4.2.5-001"]
def DataSubscription.notificationTarget (s : DataSubscription) : String := s.callbackReference

/-- The unique flag: only for a UE based subscription of the UDM itself. -/
@[req "REQ-29505-5.4.2.5-012" "REQ-29505-5.4.2.5-013"]
def DataSubscription.uniqueOk (s : DataSubscription) : Bool :=
  !s.uniqueSubscription || (s.sdmSubscription.isNone && s.ueId.isSome)

/-- The request of a UDM that wants a single subscription per UE. -/
@[req "REQ-29505-5.4.2.5-011"]
def DataSubscription.requestUnique (s : DataSubscription) (ueId : String) : DataSubscription :=
  { s with ueId := some ueId, sdmSubscription := none, uniqueSubscription := true }

/-- The request for a unique subscription satisfies the conditions and replaces per UE. -/
theorem requestUnique_ok (s : DataSubscription) (u : String) :
    (s.requestUnique u).uniqueOk = true ∧ (s.requestUnique u).criterion = some (.ueUdm u) := by
  simp [DataSubscription.requestUnique, DataSubscription.uniqueOk, DataSubscription.criterion]

/-- The identifier is present in a representation sent in a GET answer or in a notification. -/
@[req "REQ-29505-5.4.2.5-009" "REQ-29505-5.4.2.5-010"]
def DataSubscription.represent (id : Nat) (s : DataSubscription) : DataSubscription :=
  { s with subscriptionId := some (toString id) }

/-- The expiry of the answer: a suggestion is confirmed by a time that is not later, and an
answer to a suggestion is not without one. -/
@[req "REQ-29505-5.4.2.5-005" "REQ-29505-5.4.2.5-006" "REQ-29505-5.4.2.5-007"
  "REQ-29505-5.4.2.5-008"]
def expiryAnswerOk (now : Nat) (suggested confirmed : Option Nat) : Bool :=
  confirmedExpiryOk now suggested confirmed

/-- The expiry that `TS29504.confirmExpiry` chooses is accepted whenever it finds one. -/
theorem confirmExpiry_answerOk (now s x : Nat) (limit : Option Nat) (used : List Nat)
    (h : confirmExpiry now (some s) limit used = some x) :
    expiryAnswerOk now (some s) (some x) = true := by
  have := FiveGLean.TS29504.confirmed_within_suggestion now s limit used x h
  simp [expiryAnswerOk, confirmedExpiryOk, this.1, this.2]

/-- The answer of the subscription creation: the immediate report, when asked, holds the
representations of the monitored resources; the references to additional data and the reset
identifiers of the request are kept. -/
@[req "REQ-29505-5.4.2.5-015" "REQ-29505-5.4.2.5-016" "REQ-29505-5.4.2.5-018"]
def DataSubscription.answer (current : List String → Option FiveGLean.TS29504.Record)
    (resetIds : List String) (id : Nat) (s : DataSubscription) : DataSubscription :=
  { s.represent id with
    report := if s.wantsReport then
      some (s.monitoredResourceUris.filterMap fun u => (current u.path).map fun d => ⟨u.path, d⟩)
      else none
    resetIds := resetIds }

/-- A report is in the answer exactly when it was asked for, and reports only monitored
resources. -/
theorem answer_report (cur : List String → Option FiveGLean.TS29504.Record) (r : List String)
    (id : Nat) (s : DataSubscription) :
    (s.answer cur r id).report.isSome = s.wantsReport ∧
      ∀ items, (s.answer cur r id).report = some items →
        ∀ i ∈ items, i.resource ∈ s.monitoredResourceUris.map (·.path) := by
  constructor
  · cases h : s.wantsReport <;> simp [DataSubscription.answer, h]
  · intro items hi i him
    simp only [DataSubscription.answer] at hi
    split at hi
    · obtain rfl := Option.some.inj hi
      obtain ⟨u, hu, hm⟩ := List.mem_filterMap.1 him
      obtain ⟨d, _, rfl⟩ := Option.map_eq_some_iff.1 hm
      exact List.mem_map.2 ⟨u, hu, rfl⟩
    · simp at hi

/-! ### PATCH with partial success (clause 5.2.21.3.2) -/

/-- The content of the answer to a successful `PATCH` of a subscription. When the server has set a
value other than the requested one (`adjusted`, for example the confirmed expiry) the
subscription is returned; else nothing when all instructions were applied, an execution report
when some were discarded and the consumer supports `PatchReport`, and the subscription
otherwise. -/
inductive PatchAnswer where
  | noContent
  | report (discarded : List String)
  | representation (s : DataSubscription)
  deriving DecidableEq

@[req "REQ-29505-5.2.21.3.2-003"]
def patchAnswer (supportsPatchReport adjusted : Bool) (discarded : List String)
    (s : DataSubscription) : PatchAnswer :=
  if adjusted then .representation s
  else if discarded.isEmpty then .noContent
  else if supportsPatchReport then .report discarded
  else .representation s

/-- Without `PatchReport`, a partial success returns the subscription object. -/
theorem patchAnswer_partial (a : Bool) (s : DataSubscription) (d : String) (l : List String) :
    patchAnswer false a (d :: l) s = .representation s := by
  cases a <;> rfl

/-- `204 No Content` only when nothing was discarded and nothing was set differently. -/
theorem patchAnswer_noContent (report adjusted : Bool) (discarded : List String)
    (s : DataSubscription) :
    patchAnswer report adjusted discarded s = .noContent ↔
      adjusted = false ∧ discarded = [] := by
  cases adjusted <;> cases report <;> cases discarded <;> simp [patchAnswer]

end FiveGLean.TS29505
