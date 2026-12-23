/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29562.Sdm
import FiveGLean.TS29562.Uecm

/-!
# TS 29.562 clauses 5.3.2.3 to 5.3.2.7: subscriptions, notifications and updates

Subscriptions to data changes (with the one-time subscription to UE
reachability for IP), the notifications of the HSS, and the updates of
repository data, STN-SR, PSI activation state, SMS registration information and
DSAI activation state.
-/

namespace FiveGLean.TS29562.Sdm

open FiveGLean.Spec FiveGLean.TS29562

/-! ## Subscriptions to data change (clauses 5.3.2.3 to 5.3.2.5) -/

/-- A subscription held by the HSS. `owner` is absent for shared data. -/
structure Subscription where
  id : Nat
  owner : Option Impu
  callback : String
  monitored : List String
  deriving DecidableEq, Repr

structure SubHss where
  subs : List Subscription := []
  next : Nat := 0
  /-- The UE has subscription data. -/
  hasData : Impu → Bool
  /-- The data reference can be monitored. -/
  supported : String → Bool
  elsewhere : Option String := none

/-- The URI of a subscription resource. -/
def subUri (s : Subscription) : String :=
  match s.owner with
  | some u => u ++ "/sdm-subscriptions/" ++ toString s.id
  | none => "shared-data-subscriptions/" ++ toString s.id

def SubHss.add (h : SubHss) (s : Subscription) : SubHss := { h with subs := s :: h.subs, next := h.next + 1 }

/-- Subscribe to changes of the data of a UE: 404 without subscription data, 501
when a data reference cannot be monitored, else 201 with the created
representation. -/
def subscribe (h : SubHss) (u : Impu) (callback : String) (refs : List String) :
    SubHss × Reply Subscription :=
  serve h.elsewhere h <|
    if !h.hasData u then (h, .fail 404 "USER_NOT_FOUND")
    else if refs.all h.supported then
      let s : Subscription := ⟨h.next, some u, callback, refs⟩
      (h.add s, .created (subUri s) s)
    else (h, .fail 501 "UNSUPPORTED_RESOURCE_URI")

/-- The `Location` of a successful subscription is the URI of the subscription
that the HSS now holds. -/
@[req "REQ-29562-5.3.2.3.2-001"]
theorem subscribe_location (h : SubHss) (u : Impu) (cb : String) (refs : List String)
    (he : h.elsewhere = none) (hd : h.hasData u = true) (hs : refs.all h.supported = true) :
    ∃ s, s ∈ (subscribe h u cb refs).1.subs ∧ (subscribe h u cb refs).2.location = some (subUri s) := by
  refine ⟨⟨h.next, some u, cb, refs⟩, ?_, ?_⟩ <;> simp only [subscribe, serve, he] <;>
    simp [hd, hs, SubHss.add, Reply.created]

@[req "REQ-29562-5.3.2.3.2-002" "REQ-29562-5.3.2.3.2-003"]
theorem subscribe_errors (h : SubHss) (u : Impu) (cb : String) (refs : List String)
    (he : h.elsewhere = none) :
    (h.hasData u = false → (subscribe h u cb refs).2.status = 404 ∧
        (subscribe h u cb refs).2.problem.isSome) ∧
      (h.hasData u = true → refs.all h.supported = false →
        (subscribe h u cb refs).2.status = 501 ∧ (subscribe h u cb refs).2.problem.isSome) := by
  refine ⟨fun hd => ?_, fun hd hs => ?_⟩
  · simp [subscribe, serve, he, hd, Reply.fail]
  · unfold subscribe serve
    rw [he]
    simp only [hd, hs]
    exact ⟨rfl, rfl⟩

@[req "REQ-29562-5.3.2.3.2-004" "REQ-29562-5.3.2.3.2-005"]
theorem subscribe_answers (h : SubHss) (u : Impu) (cb : String) (refs : List String) :
    Answers h.elsewhere h (subscribe h u cb refs) := by
  refine answers_serve ?_
  dsimp only
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_created _ _

/-- Subscribe to changes of shared data. -/
def subscribeShared (h : SubHss) (callback : String) (refs : List String) :
    SubHss × Reply Subscription :=
  serve h.elsewhere h <|
    let s : Subscription := ⟨h.next, none, callback, refs⟩
    (h.add s, .created (subUri s) s)

@[req "REQ-29562-5.3.2.3.3-001"]
theorem subscribeShared_location (h : SubHss) (cb : String) (refs : List String)
    (he : h.elsewhere = none) :
    ∃ s, s ∈ (subscribeShared h cb refs).1.subs ∧
      (subscribeShared h cb refs).2.location = some (subUri s) := by
  refine ⟨⟨h.next, none, cb, refs⟩, ?_, ?_⟩ <;> simp [subscribeShared, serve, he, SubHss.add, Reply.created]

@[req "REQ-29562-5.3.2.3.3-002" "REQ-29562-5.3.2.3.3-003"]
theorem subscribeShared_answers (h : SubHss) (cb : String) (refs : List String) :
    Answers h.elsewhere h (subscribeShared h cb refs) := by
  refine answers_serve ?_
  exact Reply.wf_created _ _

def SubHss.find (h : SubHss) (id : Nat) : Option Subscription := h.subs.find? (·.id == id)

/-- Delete a subscription: 404 when there is none with that identifier. -/
def unsubscribe (h : SubHss) (id : Nat) : SubHss × Reply Unit :=
  serve h.elsewhere h <|
    match h.find id with
    | none => (h, .fail 404 "SUBSCRIPTION_NOT_FOUND")
    | some _ => ({ h with subs := h.subs.filter (·.id != id) }, .noContent)

/-- No notification reaches a subscription after its deletion. -/
theorem unsubscribe_gone (h : SubHss) (id : Nat) (hok : (unsubscribe h id).2.status = 204) :
    (unsubscribe h id).1.subs.all (·.id != id) := by
  unfold unsubscribe serve at hok ⊢
  cases he : h.elsewhere <;> simp only [he] at hok ⊢
  · cases hf : h.find id <;> simp only [hf] at hok ⊢
    · simp [Reply.fail] at hok
    · simp [List.all_filter]
  · simp [Reply.redirect] at hok

/-- Clauses 5.3.2.4.2 to 5.3.2.4.4: the three unsubscribe operations. -/
def UnsubscribeSpec (h : SubHss) (id : Nat) : Prop :=
  Answers h.elsewhere h (unsubscribe h id) ∧
    (h.elsewhere = none → h.find id = none →
      (unsubscribe h id).2.status = 404 ∧ (unsubscribe h id).2.problem.isSome)

theorem unsubscribeSpec (h : SubHss) (id : Nat) : UnsubscribeSpec h id := by
  refine ⟨?_, fun he hf => ?_⟩
  · refine answers_serve ?_
    repeat' split
    all_goals first
      | exact Reply.wf_fail _ _ (by decide)
      | exact Reply.wf_noContent
  · simp [unsubscribe, serve, he, hf, Reply.fail]

@[req "REQ-29562-5.3.2.4.2-001" "REQ-29562-5.3.2.4.2-002" "REQ-29562-5.3.2.4.2-003"]
theorem unsubscribe_dataChange (h : SubHss) (id : Nat) : UnsubscribeSpec h id := unsubscribeSpec h id

@[req "REQ-29562-5.3.2.4.3-001" "REQ-29562-5.3.2.4.3-002" "REQ-29562-5.3.2.4.3-003"]
theorem unsubscribe_sharedData (h : SubHss) (id : Nat) : UnsubscribeSpec h id := unsubscribeSpec h id

@[req "REQ-29562-5.3.2.4.4-001" "REQ-29562-5.3.2.4.4-002" "REQ-29562-5.3.2.4.4-003"]
theorem unsubscribe_reachability (h : SubHss) (id : Nat) : UnsubscribeSpec h id := unsubscribeSpec h id

/-- Modify a subscription: `monitoredResourceUris`, when sent, replaces the
monitored list; 404 when there is no such subscription. -/
def modify (h : SubHss) (id : Nat) (monitored : Option (List String)) : SubHss × Reply Subscription :=
  serve h.elsewhere h <|
    match h.find id with
    | none => (h, .fail 404 "SUBSCRIPTION_NOT_FOUND")
    | some s =>
      let s' := { s with monitored := monitored.getD s.monitored }
      ({ h with subs := h.subs.map (fun x => if x.id == id then s' else x) }, .ok s')

/-- The monitored resource URIs that the consumer sends replace the previous
ones. -/
@[req "REQ-29562-5.3.2.5.2-001" "REQ-29562-5.3.2.5.3-001"]
theorem modify_replaces (h : SubHss) (id : Nat) (l : List String) (s : Subscription)
    (he : h.elsewhere = none) (hf : h.find id = some s) :
    (modify h id (some l)).2.body = some { s with monitored := l } := by
  simp [modify, serve, he, hf, Reply.ok]

def ModifySpec (h : SubHss) (id : Nat) (m : Option (List String)) : Prop :=
  Answers h.elsewhere h (modify h id m) ∧
    (h.elsewhere = none → h.find id = none →
      (modify h id m).2.status = 404 ∧ (modify h id m).2.problem.isSome)

theorem modifySpec (h : SubHss) (id : Nat) (m : Option (List String)) : ModifySpec h id m := by
  refine ⟨?_, fun he hf => ?_⟩
  · refine answers_serve ?_
    dsimp only
    repeat' split
    all_goals first
      | exact Reply.wf_fail _ _ (by decide)
      | exact Reply.wf_ok _
  · simp [modify, serve, he, hf, Reply.fail]

@[req "REQ-29562-5.3.2.5.2-002" "REQ-29562-5.3.2.5.2-003" "REQ-29562-5.3.2.5.2-004"]
theorem modify_dataChange (h : SubHss) (id : Nat) (m : Option (List String)) : ModifySpec h id m :=
  modifySpec h id m

@[req "REQ-29562-5.3.2.5.3-002" "REQ-29562-5.3.2.5.3-003" "REQ-29562-5.3.2.5.3-004"]
theorem modify_sharedData (h : SubHss) (id : Nat) (m : Option (List String)) : ModifySpec h id m :=
  modifySpec h id m

/-- Clause 5.3.2.5.4 repeats the title of clause 5.3.2.5.2 (AMB-2956205). -/
@[req "REQ-29562-5.3.2.5.4-001" "REQ-29562-5.3.2.5.4-002" "REQ-29562-5.3.2.5.4-003"]
theorem modify_dataChange_repeated (h : SubHss) (id : Nat) (m : Option (List String)) : ModifySpec h id m :=
  modifySpec h id m

/-! ## Data change notification (clauses 5.3.2.6.2 and 6.2.5) -/

/-- The notifications of a change of a resource of a UE: a `POST` to the
`callbackReference` of each subscription that monitors it. -/
@[req "REQ-29562-6.2.5.2-001"]
def dataChangeNotifications (h : SubHss) (u : Impu) (resource : String) : List (String × String) :=
  (h.subs.filter (fun s => s.owner == some u && s.monitored.contains resource)).map
    (fun s => ("post", s.callback))

theorem dataChangeNotifications_post (h : SubHss) (u : Impu) (r : String) :
    (dataChangeNotifications h u r).all (·.1 == "post") := by
  simp [dataChangeNotifications, List.all_map, Function.comp_def]

/-- A subscriber to the changed resource is notified. -/
theorem dataChangeNotifications_complete (h : SubHss) (u : Impu) (r : String) (s : Subscription)
    (hs : s ∈ h.subs) (ho : s.owner = some u) (hm : r ∈ s.monitored) :
    ("post", s.callback) ∈ dataChangeNotifications h u r :=
  List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, by simp [ho, hm]⟩, rfl⟩

@[req "REQ-29562-5.3.2.6.2-001" "REQ-29562-5.3.2.6.2-002"]
theorem dataChange_answer (a : CallbackAnswer) (h : ∀ s c, a = .failure s c → 400 ≤ s) :
    (callbackReply a).WellFormed := callbackReply_wf a h

@[req "REQ-29562-5.3.2.6.3-001" "REQ-29562-5.3.2.6.3-002"]
theorem reachability_answer (a : CallbackAnswer) (h : ∀ s c, a = .failure s c → 400 ≤ s) :
    (callbackReply a).WellFormed := callbackReply_wf a h

/-! ## UE reachability for IP (clause 5.3.2.3.4) -/

/-- The serving nodes whose URRP flag the HSS sets. -/
inductive ServingNode where
  | mme
  | sgsn
  | amf
  deriving DecidableEq, Repr

/-- The request suggests the expiry time of the subscription. -/
@[req "REQ-29562-5.3.2.3.4-001"]
structure ReachRequest where
  imsUeId : Impu
  callback : String
  expiry : Nat
  deriving DecidableEq, Repr

structure ReachSub where
  id : Nat
  owner : Impu
  callback : String
  expiry : Nat
  deriving DecidableEq, Repr

structure ReachHss where
  subs : List ReachSub := []
  next : Nat := 0
  known : Impu → Bool
  serving : Impu → List ServingNode
  /-- Serving nodes with the URRP flag set. -/
  urrp : List (Impu × ServingNode) := []
  /-- Width of the window over which granted expiry times are spread. -/
  spread : Nat
  elsewhere : Option String := none

/-- The HSS may shorten the suggested expiry (operator policy) and spreads the
granted times over a window so that subscriptions do not all expire together. -/
def grantExpiry (suggested spread n : Nat) : Nat := suggested - n % spread

/-- Subscriptions taken within one window are granted different expiry times. -/
@[req "REQ-29562-5.3.2.3.4-005"]
theorem grantExpiry_distinct (suggested spread i j : Nat) (hi : i < spread) (hj : j < spread)
    (hs : spread ≤ suggested + 1) (hij : i ≠ j) :
    grantExpiry suggested spread i ≠ grantExpiry suggested spread j := by
  unfold grantExpiry
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  omega

theorem grantExpiry_le (suggested spread n : Nat) : grantExpiry suggested spread n ≤ suggested :=
  Nat.sub_le _ _

/-- Subscribe: 404 for an unknown user, else set the URRP flag of the serving
nodes and answer 201 with the expiry the HSS decided. -/
def subscribeReach (h : ReachHss) (r : ReachRequest) : ReachHss × Reply ReachSub :=
  serve h.elsewhere h <|
    if !h.known r.imsUeId then (h, .fail 404 "USER_NOT_FOUND")
    else
      let s : ReachSub := ⟨h.next, r.imsUeId, r.callback, grantExpiry r.expiry h.spread h.next⟩
      ({ h with subs := s :: h.subs, next := h.next + 1,
                urrp := (h.serving r.imsUeId).map (r.imsUeId, ·) ++ h.urrp },
        .created (r.imsUeId ++ "/access-data/ps-domain/ue-reach-subscriptions/" ++ toString s.id) s)

/-- On success the URRP flag of each serving node of the UE is set. -/
@[req "REQ-29562-5.3.2.3.4-002"]
theorem subscribeReach_urrp (h : ReachHss) (r : ReachRequest) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId = true) (n : ServingNode) (hn : n ∈ h.serving r.imsUeId) :
    (r.imsUeId, n) ∈ (subscribeReach h r).1.urrp := by
  simp only [subscribeReach, serve, he]
  simp [hk, hn]

@[req "REQ-29562-5.3.2.3.4-003"]
theorem subscribeReach_location (h : ReachHss) (r : ReachRequest) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId = true) : (subscribeReach h r).2.location.isSome = true := by
  simp only [subscribeReach, serve, he]
  simp [hk, Reply.created]

@[req "REQ-29562-5.3.2.3.4-006"]
theorem subscribeReach_unknown (h : ReachHss) (r : ReachRequest) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId = false) :
    (subscribeReach h r).2.status = 404 ∧ (subscribeReach h r).2.problem.isSome := by
  simp [subscribeReach, serve, he, hk, Reply.fail]

@[req "REQ-29562-5.3.2.3.4-007" "REQ-29562-5.3.2.3.4-008"]
theorem subscribeReach_answers (h : ReachHss) (r : ReachRequest) :
    Answers h.elsewhere h (subscribeReach h r) := by
  refine answers_serve ?_
  dsimp only
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_created _ _

/-- The UE became reachable at time `t`: the unexpired subscriptions of the UE
are notified and, being one-time requests, removed. -/
def reachable (h : ReachHss) (u : Impu) (t : Nat) : ReachHss × List ReachSub :=
  ({ h with subs := h.subs.filter (·.owner != u) },
    h.subs.filter (fun s => s.owner == u && t < s.expiry))

theorem reachable_once (h : ReachHss) (u : Impu) (t t' : Nat) :
    (reachable (reachable h u t).1 u t').2 = [] := by
  unfold reachable
  apply List.filter_eq_nil_iff.mpr
  intro s hs
  simp only [List.mem_filter, bne_iff_ne] at hs
  simp [hs.2]

/-- An expired subscription is not notified. -/
theorem reachable_unexpired (h : ReachHss) (u : Impu) (t : Nat) (s : ReachSub)
    (hs : s ∈ (reachable h u t).2) : t < s.expiry := by
  simp only [reachable, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hs
  exact hs.2.2

/-- A consumer that still wants notifications creates a new subscription once the
previous one has expired. -/
@[req "REQ-29562-5.3.2.3.4-004"]
def renewal (old : ReachSub) (t newExpiry : Nat) (stillWanted : Bool) : Option ReachRequest :=
  if stillWanted && old.expiry ≤ t then some ⟨old.owner, old.callback, newExpiry⟩ else none

theorem renewal_after_expiry (old : ReachSub) (t e : Nat) (h : old.expiry ≤ t) :
    renewal old t e true = some ⟨old.owner, old.callback, e⟩ := by
  simp [renewal, h]

/-! ## Repository data (clauses 5.3.2.7.2 and 5.3.2.7.3) -/

/-- Stored repository data with its version. -/
structure Repository where
  data : String
  sequenceNumber : Nat
  deriving DecidableEq, Repr

structure RepoHss where
  store : List ((Impu × String) × Repository) := []
  known : Impu → Bool
  /-- The consumer may write the service indication. -/
  permitted : String → String → Bool
  /-- Whether the new sequence number of an update follows the stored one. -/
  follows : Nat → Nat → Bool
  maxSize : Nat
  elsewhere : Option String := none

def RepoHss.find (h : RepoHss) (u : Impu) (si : String) : Option Repository :=
  (h.store.find? (·.1 == (u, si))).map (·.2)

/-- The request identifies the IMPU, the service indication and the data with its
sequence number. -/
@[req "REQ-29562-5.3.2.7.2-001"]
structure RepoPut where
  imsUeId : Impu
  serviceIndication : String
  value : Repository
  deriving DecidableEq, Repr

/-- A sequence number of zero asks for a creation, a positive one for an update. -/
@[req "REQ-29562-5.3.2.7.2-002"]
def isCreation (sequenceNumber : Nat) : Bool := sequenceNumber == 0

def RepoHss.put (h : RepoHss) (r : RepoPut) : RepoHss :=
  { h with store := ((r.imsUeId, r.serviceIndication), r.value) ::
      h.store.filter (·.1 != (r.imsUeId, r.serviceIndication)) }

/-- Create or update: 404 unknown user, 403 without permission, 413 too much
data, 409 for a version that does not fit, 201 for a creation and 200 for an
update. -/
def repositoryPut (h : RepoHss) (consumer : String) (r : RepoPut) : RepoHss × Reply Unit :=
  serve h.elsewhere h <|
    if !h.known r.imsUeId then (h, .fail 404 "USER_NOT_FOUND")
    else if !h.permitted consumer r.serviceIndication then (h, .fail 403 "OPERATION_NOT_ALLOWED")
    else if h.maxSize < r.value.data.length then (h, .fail 413 "TOO_MUCH_DATA")
    else
      match h.find r.imsUeId r.serviceIndication with
      | none =>
        if isCreation r.value.sequenceNumber then
          (h.put r, .created (r.imsUeId ++ "/repository-data/" ++ r.serviceIndication) ())
        else (h, .fail 409 "OUT_OF_SYNC")
      | some old =>
        if !isCreation r.value.sequenceNumber && h.follows old.sequenceNumber r.value.sequenceNumber then
          (h.put r, .ok ())
        else (h, .fail 409 "OUT_OF_SYNC")

@[req "REQ-29562-5.3.2.7.2-004"]
theorem repositoryPut_forbidden (h : RepoHss) (c : String) (r : RepoPut) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId = true) (hp : h.permitted c r.serviceIndication = false) :
    (repositoryPut h c r).2.status = 403 ∧ (repositoryPut h c r).1 = h := by
  simp [repositoryPut, serve, he, hk, hp, Reply.fail]

@[req "REQ-29562-5.3.2.7.2-005" "REQ-29562-5.3.2.7.2-006"]
theorem repositoryPut_answers (h : RepoHss) (c : String) (r : RepoPut) :
    Answers h.elsewhere h (repositoryPut h c r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_created _ _
    | exact Reply.wf_ok _

/-- The HSS may refuse a large repository data entry, under a local policy. -/
@[req "REQ-29562-6.2.7.3-002"]
theorem repositoryPut_tooMuch (h : RepoHss) (c : String) (r : RepoPut) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId = true) (hp : h.permitted c r.serviceIndication = true)
    (hs : h.maxSize < r.value.data.length) :
    (repositoryPut h c r).2.status = 413 ∧ (repositoryPut h c r).2.cause = some "TOO_MUCH_DATA" := by
  simp [repositoryPut, serve, he, hk, hp, hs, Reply.fail, Reply.cause]

theorem RepoHss.find_put (h : RepoHss) (r : RepoPut) :
    (h.put r).find r.imsUeId r.serviceIndication = some r.value := by
  simp [RepoHss.put, RepoHss.find]

/-- A successful write is what a later read returns. -/
theorem repositoryPut_stored (h : RepoHss) (c : String) (r : RepoPut)
    (hok : (repositoryPut h c r).2.status < 300) :
    (repositoryPut h c r).1.find r.imsUeId r.serviceIndication = some r.value := by
  unfold repositoryPut serve at hok ⊢
  repeat' split
  all_goals simp_all [Reply.fail, Reply.redirect, RepoHss.find_put]

/-- The answer may carry a body, for example the features the HSS supports. -/
structure UpdateInfo where
  supportedFeatures : Option (List Nat) := none

@[req "REQ-29562-5.3.2.7.2-003" "REQ-29562-5.3.2.7.6-003"]
def updateInfo (features : List Nat) : UpdateInfo :=
  { supportedFeatures := if features.isEmpty then none else some features }

/-- The request identifies the IMPU and the service indication. -/
@[req "REQ-29562-5.3.2.7.3-001"]
structure RepoDelete where
  imsUeId : Impu
  serviceIndication : String
  deriving DecidableEq, Repr

def repositoryDelete (h : RepoHss) (consumer : String) (r : RepoDelete) : RepoHss × Reply Unit :=
  serve h.elsewhere h <|
    if !h.known r.imsUeId then (h, .fail 404 "USER_NOT_FOUND")
    else if !h.permitted consumer r.serviceIndication then (h, .fail 403 "OPERATION_NOT_ALLOWED")
    else
      match h.find r.imsUeId r.serviceIndication with
      | none => (h, .fail 404 "DATA_NOT_FOUND")
      | some _ =>
        ({ h with store := h.store.filter (·.1 != (r.imsUeId, r.serviceIndication)) }, .noContent)

@[req "REQ-29562-5.3.2.7.3-002" "REQ-29562-5.3.2.7.3-003"]
theorem repositoryDelete_errors (h : RepoHss) (c : String) (r : RepoDelete) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId = true) :
    (h.permitted c r.serviceIndication = true → h.find r.imsUeId r.serviceIndication = none →
        (repositoryDelete h c r).2.status = 404) ∧
      (h.permitted c r.serviceIndication = false → (repositoryDelete h c r).2.status = 403) := by
  refine ⟨fun hp hf => ?_, fun hp => ?_⟩
  · simp [repositoryDelete, serve, he, hk, hp, hf, Reply.fail]
  · simp [repositoryDelete, serve, he, hk, hp, Reply.fail]

@[req "REQ-29562-5.3.2.7.3-004" "REQ-29562-5.3.2.7.3-005"]
theorem repositoryDelete_answers (h : RepoHss) (c : String) (r : RepoDelete) :
    Answers h.elsewhere h (repositoryDelete h c r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_noContent

/-! ## STN-SR, PSI and DSAI updates (clauses 5.3.2.7.4, 5.3.2.7.5 and 5.3.2.7.8) -/

/-- A resource that an IMS AS patches: it may not exist, and the AS may not have
the permission. -/
structure PatchHss where
  /-- The current value, absent when the resource does not exist. -/
  value : Option String
  /-- The 404 application error of the resource. -/
  notFound : String := "DATA_NOT_FOUND"
  permitted : Bool
  elsewhere : Option String := none

/-- `PATCH` of a resource: 404 when it does not exist, 403 without permission,
else 204 with the new value stored. -/
def patch (h : PatchHss) (new : String) : PatchHss × Reply Unit :=
  serve h.elsewhere h <|
    match h.value with
    | none => (h, .fail 404 h.notFound)
    | some _ =>
      if h.permitted then ({ h with value := some new }, .noContent)
      else (h, .fail 403 "OPERATION_NOT_ALLOWED")

def PatchSpec (h : PatchHss) (new : String) : Prop :=
  Answers h.elsewhere h (patch h new) ∧
    (h.elsewhere = none → (h.value = none → (patch h new).2.status = 404) ∧
      (h.value.isSome → h.permitted = false → (patch h new).2.status = 403))

theorem patchSpec (h : PatchHss) (new : String) : PatchSpec h new := by
  refine ⟨?_, fun he => ⟨fun hv => ?_, fun hv hp => ?_⟩⟩
  · refine answers_serve ?_
    repeat' split
    all_goals first
      | exact Reply.wf_fail _ _ (by decide)
      | exact Reply.wf_noContent
  · simp [patch, serve, he, hv, Reply.fail]
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hv
    simp [patch, serve, he, hv, hp, Reply.fail]

/-- The `PATCH` of STN-SR: an IMPU or IMPI and an instruction to modify it. -/
@[req "REQ-29562-5.3.2.7.4-001"]
structure StnSrUpdate where
  imsUeId : Uecm.ImsUeId
  stnSr : String

@[req "REQ-29562-5.3.2.7.4-002" "REQ-29562-5.3.2.7.4-003"]
theorem stnSr_errors (h : PatchHss) (n : String) : PatchSpec h n := patchSpec h n

@[req "REQ-29562-5.3.2.7.4-004" "REQ-29562-5.3.2.7.4-005"]
theorem stnSr_answers (h : PatchHss) (n : String) : Answers h.elsewhere h (patch h n) :=
  (patchSpec h n).1

@[req "REQ-29562-5.3.2.7.5-001" "REQ-29562-5.3.2.7.5-002" "REQ-29562-5.3.2.7.5-003" "REQ-29562-5.3.2.7.5-004"]
theorem psi_update (h : PatchHss) (n : String) : PatchSpec h n := patchSpec h n

@[req "REQ-29562-5.3.2.7.8-001" "REQ-29562-5.3.2.7.8-002" "REQ-29562-5.3.2.7.8-003" "REQ-29562-5.3.2.7.8-004"]
theorem dsai_update (h : PatchHss) (n : String) : PatchSpec h n := patchSpec h n

/-! ## SMS registration (clauses 5.3.2.7.6 and 5.3.2.7.7) -/

/-- The IP-SM-GW registration: its number, its Diameter identity and realm when
S6c is supported, and whether it supports SBI based MT SM transmit. -/
structure SmsReg where
  ipSmGwNumber : String
  diameterIdentity : Option String := none
  diameterRealm : Option String := none
  sbiSupport : Bool := false
  deriving DecidableEq, Repr

/-- The request identifies the IMPU and the registration information. -/
@[req "REQ-29562-5.3.2.7.6-001"]
structure SmsPut where
  imsUeId : Impu
  registration : SmsReg

/-- An IP-SM-GW with SBI based MT SM transmit indicates it in the registration. -/
@[req "REQ-29562-5.3.2.7.6-002"]
def smsRegistrationOf (number : String) (s6c : Option (String × String)) (sbi : Bool) : SmsReg :=
  { ipSmGwNumber := number, diameterIdentity := s6c.map (·.1), diameterRealm := s6c.map (·.2),
    sbiSupport := sbi }

theorem smsRegistrationOf_sbi (number : String) (s6c : Option (String × String)) :
    (smsRegistrationOf number s6c true).sbiSupport = true := rfl

structure SmsHss where
  current : Option SmsReg := none
  known : Impu → Bool
  permitted : Bool
  /-- The number is pre-configured and cannot be changed or deleted. -/
  preconfigured : Bool := false
  elsewhere : Option String := none

def smsPut (h : SmsHss) (r : SmsPut) : SmsHss × Reply Unit :=
  serve h.elsewhere h <|
    if !h.known r.imsUeId then (h, .fail 404 "USER_NOT_FOUND")
    else if !h.permitted || h.preconfigured then (h, .fail 403 "OPERATION_NOT_ALLOWED")
    else
      match h.current with
      | none => ({ h with current := some r.registration },
          .created (r.imsUeId ++ "/service-data/sms-registration-info") ())
      | some _ => ({ h with current := some r.registration }, .ok ())

/-- Without permission, or when the number is pre-configured, the registration is
refused and kept. -/
@[req "REQ-29562-5.3.2.7.6-004"]
theorem smsPut_forbidden (h : SmsHss) (r : SmsPut) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId = true) (hf : h.permitted = false ∨ h.preconfigured = true) :
    (smsPut h r).2.status = 403 ∧ (smsPut h r).1 = h := by
  rcases hf with hf | hf <;> simp [smsPut, serve, he, hk, hf, Reply.fail]

@[req "REQ-29562-5.3.2.7.6-005" "REQ-29562-5.3.2.7.6-006"]
theorem smsPut_answers (h : SmsHss) (r : SmsPut) : Answers h.elsewhere h (smsPut h r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_created _ _
    | exact Reply.wf_ok _

/-- The request identifies the IMPU. -/
@[req "REQ-29562-5.3.2.7.7-001"]
structure SmsDelete where
  imsUeId : Impu

def smsDelete (h : SmsHss) (r : SmsDelete) : SmsHss × Reply Unit :=
  serve h.elsewhere h <|
    if !h.known r.imsUeId then (h, .fail 404 "USER_NOT_FOUND")
    else
      match h.current with
      | none => (h, .fail 404 "DATA_NOT_FOUND")
      | some _ =>
        if !h.permitted || h.preconfigured then (h, .fail 403 "OPERATION_NOT_ALLOWED")
        else ({ h with current := none }, .noContent)

@[req "REQ-29562-5.3.2.7.7-002" "REQ-29562-5.3.2.7.7-003"]
theorem smsDelete_errors (h : SmsHss) (r : SmsDelete) (he : h.elsewhere = none)
    (hk : h.known r.imsUeId = true) :
    (h.current = none → (smsDelete h r).2.status = 404) ∧
      (h.current.isSome → h.permitted = false ∨ h.preconfigured = true →
        (smsDelete h r).2.status = 403 ∧ (smsDelete h r).1 = h) := by
  refine ⟨fun hc => ?_, fun hc hf => ?_⟩
  · simp [smsDelete, serve, he, hk, hc, Reply.fail]
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hc
    rcases hf with hf | hf <;> simp [smsDelete, serve, he, hk, hc, hf, Reply.fail]

@[req "REQ-29562-5.3.2.7.7-004" "REQ-29562-5.3.2.7.7-005"]
theorem smsDelete_answers (h : SmsHss) (r : SmsDelete) : Answers h.elsewhere h (smsDelete h r) := by
  refine answers_serve ?_
  repeat' split
  all_goals first
    | exact Reply.wf_fail _ _ (by decide)
    | exact Reply.wf_noContent

end FiveGLean.TS29562.Sdm
