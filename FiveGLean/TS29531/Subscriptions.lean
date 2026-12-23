/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29531.Availability

/-!
# TS 29.531: subscriptions and notifications of `Nnssf_NSSAIAvailability`

Subscribe, modify, unsubscribe and notify (clauses 5.3.2.3 to 5.3.2.5, 6.2.3.3,
6.2.3.4, 6.2.5 and 6.2.6.2.8 to 6.2.6.2.12): changes of the available S-NSSAIs,
Network Slice Replacement, Network Slice Instance unavailability and validity
times. Time is a natural number of seconds.
-/

namespace FiveGLean.TS29531

open FiveGLean.Spec
open FiveGLean.TS29571.Part2 (ExtSnssai)
open FiveGLean.TS29571.Part2.Sub2Deps (Snssai PlmnId Tai)

/-! ## Subscription data -/

inductive Event where
  | statusChange | replacement | nsiUnavailability | validityTime
  | other (name : String)
  deriving DecidableEq, Repr

structure ReplacementSubscribeInfo where
  snssaiToSubscribe : List Snssai
  nfType : String
  nfId : NfInstanceId
  plmnId : Option PlmnId := none
  deriving DecidableEq, Repr

structure NsiSubscribeInfo where
  nsiToSubscribe : List NsiId := []
  snssaiToSubscribe : List Snssai := []
  deriving DecidableEq, Repr

structure SubscriptionData where
  nfNssaiAvailabilityUri : Uri
  taiList : Option (List Tai) := none
  event : Event
  additionalEvents : List Event := []
  expiry : Option Nat := none
  amfSetId : Option String := none
  taiRangeList : List TaiRange := []
  amfId : Option NfInstanceId := none
  supportedFeatures : Option (List AvFeature) := none
  allAmfSetTaiInd : Bool := false
  nsrpSubscribeInfo : Option ReplacementSubscribeInfo := none
  nsiunSubscribeInfo : Option NsiSubscribeInfo := none
  validityTimeSubList : List Snssai := []
  deriving DecidableEq, Repr

def SubscriptionData.events (d : SubscriptionData) : List Event := d.event :: d.additionalEvents

def SubscriptionData.consumerHas (d : SubscriptionData) (f : AvFeature) : Bool :=
  (d.supportedFeatures.getD []).contains f

/-- Events of TS 29.531 and the NSSF feature each one needs. -/
def eventFeature : Event → Option AvFeature
  | .statusChange => none
  | .replacement => some .nsrp
  | .nsiUnavailability => some .nsiun
  | .validityTime => none
  | .other _ => none

/-- The events an NSSF with these features accepts. -/
def accepts (features : List AvFeature) (e : Event) : Bool :=
  match e with
  | .other _ => false
  | e => (eventFeature e).all features.contains

/-! ## Presence conditions of the request (clauses 5.3.2.3.1 and 6.2.6.2.8) -/

/-- A status-change subscription names the TAIs. -/
@[req "REQ-29531-6.2.6.2.8-001" "REQ-29531-6.2.6.2.8-002"]
def taiListPresent (d : SubscriptionData) : Bool :=
  !d.events.contains .statusChange || d.taiList.isSome

/-- An empty `taiList` needs TAI ranges with ONSSAI, or all TAIs of an AMF set
with SATAS. -/
def emptyTaiListOk (features : List AvFeature) (d : SubscriptionData) : Bool :=
  d.taiList != some [] ||
    (features.contains .onssai && !d.taiRangeList.isEmpty) ||
    (features.contains .satas && d.allAmfSetTaiInd)

/-- Several events use `additionalEvents`. -/
@[req "REQ-29531-6.2.6.2.8-003" "REQ-29531-6.2.6.2.8-004"]
theorem events_cons (d : SubscriptionData) :
    d.events = d.event :: d.additionalEvents := rfl

/-- `allAmfSetTaiInd` only with an AMF set, on an NSSF supporting SATAS. -/
@[req "REQ-29531-5.3.2.3.1-006" "REQ-29531-6.2.6.2.8-012" "REQ-29531-6.2.6.2.8-013"]
def allAmfSetOk (features : List AvFeature) (d : SubscriptionData) : Bool :=
  !d.allAmfSetTaiInd || (d.amfSetId.isSome && features.contains .satas)

/-- `taiRangeList` only towards an NSSF known to support ONSSAI. -/
@[req "REQ-29531-6.2.6.2.8-009"]
def taiRangeOk (features : List AvFeature) (d : SubscriptionData) : Bool :=
  d.taiRangeList.isEmpty || features.contains .onssai

/-- The AMF set restricts the notifications, and follows its pattern. -/
@[req "REQ-29531-5.3.2.3.1-005" "REQ-29531-6.2.6.2.8-007" "REQ-29531-6.2.6.2.8-008"]
def amfSetIdPresentOk (d : SubscriptionData) : Bool := d.amfSetId.all amfSetIdOk

/-- A replacement subscription lists the S-NSSAIs, NF type and NF identifier, and
the HPLMN identifier for HPLMN S-NSSAIs. -/
@[req "REQ-29531-5.3.2.3.1-007" "REQ-29531-5.3.2.3.1-008"]
def replacementOk (d : SubscriptionData) : Bool :=
  !d.events.contains .replacement ||
    d.nsrpSubscribeInfo.any fun i => !i.snssaiToSubscribe.isEmpty && !i.nfType.isEmpty &&
      !i.nfId.isEmpty

@[req "REQ-29531-6.2.6.2.8-014" "REQ-29531-6.2.6.2.11-001"]
def replacementInfoPresent (d : SubscriptionData) : Bool :=
  !d.events.contains .replacement || d.nsrpSubscribeInfo.isSome

/-- The information a replacement subscription carries, roaming or not. -/
@[req "REQ-29531-5.3.2.3.1-009" "REQ-29531-6.2.6.2.11-002" "REQ-29531-6.2.6.2.11-005" "REQ-29531-6.2.6.2.11-007"]
def roamingInfoOk (hplmnSlices : Bool) (i : ReplacementSubscribeInfo) : Bool :=
  !hplmnSlices || i.plmnId.isSome

@[req "REQ-29531-6.2.6.2.11-003" "REQ-29531-6.2.6.2.11-004" "REQ-29531-6.2.6.2.11-006"]
def mkReplacementInfo (s : List Snssai) (nfType : String) (nfId : NfInstanceId)
    (plmnId : Option PlmnId) : ReplacementSubscribeInfo :=
  { snssaiToSubscribe := s, nfType, nfId, plmnId }

/-- An instance-unavailability subscription lists S-NSSAIs or NSI identifiers. -/
@[req "REQ-29531-5.3.2.3.1-010" "REQ-29531-5.3.2.3.1-011" "REQ-29531-6.2.6.2.8-015"]
def nsiInfoOk (d : SubscriptionData) : Bool :=
  !d.events.contains .nsiUnavailability ||
    d.nsiunSubscribeInfo.any fun i => !i.nsiToSubscribe.isEmpty || !i.snssaiToSubscribe.isEmpty

@[req "REQ-29531-6.2.6.2.12-001" "REQ-29531-6.2.6.2.12-002"]
def mkNsiInfo (ids : List NsiId) (s : List Snssai) : NsiSubscribeInfo :=
  { nsiToSubscribe := ids, snssaiToSubscribe := s }

@[req "REQ-29531-6.2.6.2.8-016" "REQ-29531-6.2.6.2.8-017"]
def validityListOk (d : SubscriptionData) : Bool :=
  !d.events.contains .validityTime || !d.validityTimeSubList.isEmpty

@[req "REQ-29531-6.2.6.2.8-005" "REQ-29531-6.2.6.2.8-006" "REQ-29531-6.2.6.2.8-010"]
def expiryAndAmfOk (now : Nat) (d : SubscriptionData) : Bool :=
  d.expiry.all (now < ·) && d.amfId.all (!·.isEmpty)

@[req "REQ-29531-5.3.2.3.1-002" "REQ-29531-5.3.2.3.1-003"]
def createOk (features : List AvFeature) (d : SubscriptionData) : Bool :=
  !d.nfNssaiAvailabilityUri.isEmpty && taiListPresent d && emptyTaiListOk features d &&
    allAmfSetOk features d && taiRangeOk features d && amfSetIdPresentOk d &&
    replacementOk d && nsiInfoOk d && validityListOk d

/-! ## The subscription store -/

structure Subscription where
  id : Nat
  data : SubscriptionData
  accepted : List Event
  expiry : Option Nat
  deriving DecidableEq, Repr

structure SubState where
  av : AvState := {}
  subs : List Subscription := []
  nextId : Nat := 0
  /-- Operator limit on the lifetime of a subscription; `none` for no expiry. -/
  maxLifetime : Option Nat := some 86400
  apiRoot : String := ""
  deriving Repr

structure CreatedData where
  subscriptionId : String
  expiry : Option Nat := none
  authorizedNssaiAvailabilityData : List AuthorizedData := []
  supportedFeatures : Option (List AvFeature) := none
  acceptedEvents : List Event := []
  deriving DecidableEq, Repr

inductive SubReply where
  | created (location : String) (data : CreatedData)
  | ok (data : CreatedData)
  | noContent
  | problem (status : Nat) (cause : String)
  | methodNotAllowed
  deriving DecidableEq, Repr

/-- The HTTP status of a reply. -/
@[req "REQ-29531-6.2.3.3.3.1-001"]
def SubReply.status : SubReply → Nat
  | .created .. => 201
  | .ok _ => 200
  | .noContent => 204
  | .problem s _ => s
  | .methodNotAllowed => 405

/-- Expiry chosen by the NSSF, from operator policy and the requested time. The
identifier spreads the expiry times of subscriptions made together. -/
@[req "REQ-29531-5.3.2.3.1-004" "REQ-29531-5.3.2.3.1-016"]
def chooseExpiry (maxLifetime : Option Nat) (now id : Nat) (requested : Option Nat) : Option Nat :=
  maxLifetime.map fun l =>
    let own := now + l + id
    (requested.map (min · own)).getD own

/-- Distinct subscriptions without a requested time never expire together. -/
@[req "REQ-29531-5.3.2.3.1-018"]
theorem chooseExpiry_spread (l now i j : Nat) (h : i ≠ j) :
    chooseExpiry (some l) now i none ≠ chooseExpiry (some l) now j none := by
  simp [chooseExpiry, h]

/-- The expiry never exceeds the requested one. -/
@[req "REQ-29531-6.2.6.2.9-001" "REQ-29531-6.2.6.2.9-002"]
theorem chooseExpiry_le (m : Option Nat) (now id r e : Nat)
    (h : chooseExpiry m now id (some r) = some e) : e ≤ r := by
  cases m with
  | none => cases h
  | some l =>
    simp only [chooseExpiry, Option.map_some, Option.getD_some, Option.some.injEq] at h
    omega

/-- A subscription without expiry stays valid. -/
@[req "REQ-29531-5.3.2.3.1-019"]
def Subscription.active (now : Nat) (s : Subscription) : Bool := s.expiry.all (now < ·)

/-- Past its expiry the subscription is gone; a consumer that still wants events
creates a new one. -/
@[req "REQ-29531-5.3.2.3.1-017" "REQ-29531-6.2.6.2.9-003"]
theorem expired_inactive (now e : Nat) (s : Subscription) (h : s.expiry = some e) (he : e ≤ now) :
    s.active now = false := by
  simp [Subscription.active, h, Nat.not_lt.mpr he]

/-- The TAIs a subscription follows, among those with stored data. -/
def follows (d : SubscriptionData) (t : Tai) : Bool :=
  d.allAmfSetTaiInd || (d.taiList.getD []).contains t || d.taiRangeList.any (·.contains t)

/-- The authorized availability of the TAs a subscription follows. -/
def subscribedData (av : AvState) (d : SubscriptionData) : List AuthorizedData :=
  (authorize av (av.store.flatMap (·.2.data))).filter fun a => follows d a.tai

def createdDataOf (st : SubState) (s : Subscription) : CreatedData :=
  { subscriptionId := toString s.id, expiry := s.expiry,
    authorizedNssaiAvailabilityData :=
      if s.accepted.contains .statusChange then subscribedData st.av s.data else [],
    supportedFeatures := availabilitySupported s.data.supportedFeatures st.av.features,
    acceptedEvents := if s.data.additionalEvents.isEmpty then [] else s.accepted }

def subscriptionUri (apiRoot : String) (id : Nat) : String :=
  apiRoot ++ "/nnssf-nssaiavailability/v1/nssai-availability/subscriptions/" ++ toString id

/-- `POST /nssai-availability/subscriptions`. -/
@[req "REQ-29531-5.3.2.3.1-001" "REQ-29531-5.3.2.3.1-012"]
def subscribe (st : SubState) (now : Nat) (d : SubscriptionData) : SubState × SubReply :=
  if d.amfId.any st.av.unauthorized.contains then (st, .problem 403 "NOT_AUTHORIZED")
  else if !createOk st.av.features d then (st, .problem 400 "MANDATORY_IE_INCORRECT")
  else
    let acc := d.events.filter (accepts st.av.features)
    if acc.isEmpty then (st, .problem 501 "UNSUPPORTED_EVENT_TYPE")
    else
      let s : Subscription :=
        { id := st.nextId, data := d, accepted := acc,
          expiry := chooseExpiry st.maxLifetime now st.nextId d.expiry }
      ({ st with subs := st.subs ++ [s], nextId := st.nextId + 1 },
        .created (subscriptionUri st.apiRoot s.id) (createdDataOf st s))

/-- The `Location` of the created resource. -/
@[req "REQ-29531-5.3.2.3.1-015" "REQ-29531-6.2.6.2.10-001"]
theorem subscribe_location (st : SubState) (now : Nat) (d : SubscriptionData) (l : String)
    (c : CreatedData) (h : (subscribe st now d).2 = .created l c) :
    l = subscriptionUri st.apiRoot st.nextId ∧ c.subscriptionId = toString st.nextId := by
  unfold subscribe at h
  dsimp only at h
  repeat' split at h
  all_goals cases h
  exact ⟨rfl, rfl⟩

/-- The response may carry the current authorized availability, only for a
status-change subscription; a TA with none is absent. -/
@[req "REQ-29531-5.3.2.3.1-013" "REQ-29531-5.3.2.3.1-014" "REQ-29531-6.2.6.2.9-004"]
theorem createdData_authorized (st : SubState) (s : Subscription) (a : AuthorizedData)
    (h : a ∈ (createdDataOf st s).authorizedNssaiAvailabilityData) :
    s.accepted.contains .statusChange = true ∧ a.supportedSnssaiList ≠ [] := by
  simp only [createdDataOf] at h
  split at h
  · rename_i hc
    exact ⟨hc, authorize_nonempty _ _ _ (List.mem_filter.mp h).1⟩
  · cases h

/-- `acceptedEvents` answers a request for several events. -/
@[req "REQ-29531-5.3.2.3.1-020" "REQ-29531-6.2.6.2.9-006" "REQ-29531-6.2.6.2.9-007"]
theorem createdData_accepted (st : SubState) (s : Subscription)
    (h : s.data.additionalEvents ≠ []) : (createdDataOf st s).acceptedEvents = s.accepted := by
  have : s.data.additionalEvents.isEmpty = false := by simpa using h
  simp [createdDataOf, this]

@[req "REQ-29531-6.2.6.2.9-005"]
theorem createdData_features (st : SubState) (s : Subscription) :
    (createdDataOf st s).supportedFeatures =
      availabilitySupported s.data.supportedFeatures st.av.features := rfl

/-- The status codes of creation and the error causes. -/
@[req "REQ-29531-5.3.2.3.1-021"]
def createFailureOk (status : Nat) : Bool :=
  [307, 308, 403, 501].contains status || errorOk .post status

@[req "REQ-29531-6.2.3.3.3.1-001"]
theorem subscribe_unsupported_cause :
    availabilityCauseOk 501 "UNSUPPORTED_EVENT_TYPE" = true ∧
      availabilityCauseOk 403 "NOT_AUTHORIZED" = true := by decide

/-- A temporary or permanent redirect carries a `Location`, possibly the same URI
when an SCP redirects to the same resource. -/
@[req "REQ-29531-6.2.3.3.3.1-002" "REQ-29531-6.2.3.3.3.1-003" "REQ-29531-6.2.3.3.3.1-004" "REQ-29531-6.2.3.3.3.1-005"]
def creationRedirectOk (r : NssfRedirect) (originalUri : String) (viaOtherScp : Bool) : Bool :=
  (r.status == 307 || r.status == 308) && !r.location.isEmpty &&
    (r.location != originalUri || viaOtherScp)

@[req "REQ-29531-6.2.3.3.3.1-006" "REQ-29531-6.2.3.3.3.1-007"]
def subscribeProblemCauses : List (Nat × String) :=
  [(403, "NOT_AUTHORIZED"), (501, "UNSUPPORTED_EVENT_TYPE")]

@[req "REQ-29531-6.2.3.3.2-001"]
def subscriptionsResource : String × List String :=
  ("/nssai-availability/subscriptions", ["apiRoot", "apiVersion"])

@[req "REQ-29531-6.2.3.4.2-001"]
def subscriptionResource : String × List String :=
  ("/nssai-availability/subscriptions/{subscriptionId}",
    ["apiRoot", "apiVersion", "subscriptionId"])

/-! ## Modification (clause 5.3.2.3.2) -/

/-- Instructions of a `PatchDocument` on the subscription data. -/
inductive SubPatch where
  | setTaiList (l : List Tai)
  | setTaiRangeList (l : List TaiRange)
  | setExpiry (e : Option Nat)
  | setUri (u : Uri)
  | setEvent (e : Event)
  deriving DecidableEq, Repr

/-- The `event` of the subscription cannot be changed. -/
def SubPatch.apply (d : SubscriptionData) : SubPatch → Option SubscriptionData
  | .setTaiList l => some { d with taiList := some l }
  | .setTaiRangeList l => some { d with taiRangeList := l }
  | .setExpiry e => some { d with expiry := e }
  | .setUri u => some { d with nfNssaiAvailabilityUri := u }
  | .setEvent _ => none

def patchData (d : SubscriptionData) (ops : List SubPatch) : Option SubscriptionData :=
  ops.foldlM SubPatch.apply d

@[req "REQ-29531-5.3.2.3.2-005"]
theorem patchData_keeps_event (ops : List SubPatch) (d d' : SubscriptionData)
    (h : patchData d ops = some d') : d'.event = d.event := by
  induction ops generalizing d with
  | nil =>
    simp [patchData] at h
    rw [h]
  | cons o t ih =>
    simp only [patchData, List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d1, h1, h2⟩ := h
    have := ih d1 h2
    cases o <;> simp only [SubPatch.apply, Option.some.injEq, reduceCtorEq] at h1 <;>
      (subst h1; exact this)

/-- `PATCH` on a subscription, for an NSSF supporting SUMOD. The `taiList` of a
status-change subscription may only be emptied with ONSSAI on both sides. -/
@[req "REQ-29531-5.3.2.3.2-001" "REQ-29531-5.3.2.3.2-002" "REQ-29531-5.3.2.3.2-003"]
def modify (st : SubState) (now id : Nat) (ops : List SubPatch) : SubState × SubReply :=
  if !st.av.features.contains .sumod then (st, .methodNotAllowed)
  else match st.subs.find? (fun (s : Subscription) => s.id == id && s.active now) with
    | none => (st, .problem 404 "SUBSCRIPTION_NOT_FOUND")
    | some s =>
      match patchData s.data ops with
      | none => (st, .problem 400 "MANDATORY_IE_INCORRECT")
      | some d =>
        if d.taiList == some [] &&
            !(st.av.features.contains .onssai && d.consumerHas .onssai) then
          (st, .problem 400 "MANDATORY_IE_INCORRECT")
        else
          let s' := { s with data := d, expiry := chooseExpiry st.maxLifetime now s.id d.expiry }
          ({ st with subs := st.subs.map fun x => if x.id == id then s' else x },
            .ok (createdDataOf st s'))

/-- Modification is only offered by an NSSF with SUMOD. -/
@[req "REQ-29531-5.3.2.3.2-004" "REQ-29531-6.2.3.4.3.2-001"]
theorem modify_needs_sumod (st : SubState) (now id : Nat) (ops : List SubPatch)
    (h : st.av.features.contains .sumod = false) :
    (modify st now id ops).2 = .methodNotAllowed := by
  have h' : AvFeature.sumod ∉ st.av.features := by simpa using h
  simp [modify, h']

/-- An emptied TAI list needs ONSSAI. -/
@[req "REQ-29531-5.3.2.3.2-006"]
theorem modify_emptyTai (st : SubState) (now id : Nat) (ops : List SubPatch) (c : CreatedData)
    (h : (modify st now id ops).2 = .ok c) :
    ∃ (s : Subscription) (d : SubscriptionData), patchData s.data ops = some d ∧
      (d.taiList = some [] → st.av.features.contains .onssai = true ∧
        d.consumerHas .onssai = true) := by
  unfold modify at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i s _
      split at h
      · cases h
      · rename_i d hd
        split at h
        · cases h
        · rename_i hg
          refine ⟨s, d, hd, fun he => ?_⟩
          rw [he] at hg
          simpa using hg

/-- A successful modification answers `200` with the updated representation,
whose authorized data omits TAs without authorized S-NSSAI. -/
@[req "REQ-29531-5.3.2.3.2-007" "REQ-29531-5.3.2.3.2-008"]
theorem modify_authorized_nonempty (st : SubState) (s : Subscription) (a : AuthorizedData)
    (h : a ∈ (createdDataOf st s).authorizedNssaiAvailabilityData) :
    a.supportedSnssaiList ≠ [] :=
  (createdData_authorized st s a h).2

@[req "REQ-29531-5.3.2.3.2-009"]
def modifyFailureOk (status : Nat) : Bool :=
  [307, 308, 404].contains status || errorOk .patch status

@[req "REQ-29531-6.2.3.4.3.2-002"]
theorem subscriptionNotFound_cause :
    availabilityCauseOk 404 "SUBSCRIPTION_NOT_FOUND" = true := by decide

/-! ## Unsubscribe (clause 5.3.2.4) -/

/-- `DELETE` of a subscription. -/
@[req "REQ-29531-5.3.2.4.1-001"]
def unsubscribe (st : SubState) (id : Nat) : SubState × SubReply :=
  if st.subs.any (·.id == id) then
    ({ st with subs := st.subs.filter (·.id != id) }, .noContent)
  else (st, .problem 404 "SUBSCRIPTION_NOT_FOUND")

/-- On `204` the subscription is gone. -/
@[req "REQ-29531-5.3.2.4.1-002"]
theorem unsubscribe_removes (st : SubState) (id : Nat)
    (_h : (unsubscribe st id).2 = .noContent) :
    ∀ s ∈ (unsubscribe st id).1.subs, s.id ≠ id := by
  intro s hs
  unfold unsubscribe at hs
  split at hs
  · simpa using (List.mem_filter.mp hs).2
  · rename_i hn
    intro he
    exact hn (List.any_eq_true.mpr ⟨s, hs, by simpa using he⟩)

@[req "REQ-29531-5.3.2.4.1-003" "REQ-29531-6.2.3.4.3.1-001"]
def unsubscribeStatusOk (status : Nat) : Bool :=
  [204, 307, 308, 404].contains status || errorOk .delete status

/-- Roaming: the AMF subscribes at the V-NSSF, which subscribes at the H-NSSF. -/
@[req "REQ-29531-5.3.1-001"]
def roamingSubscribe (vnssf hnssf : SubState) (now : Nat) (d : SubscriptionData)
    (vUri : Uri) : SubState × SubState × SubReply :=
  let v := subscribe vnssf now d
  match v.2 with
  | .created _ _ =>
    let h := subscribe hnssf now { d with nfNssaiAvailabilityUri := vUri }
    (v.1, h.1, v.2)
  | _ => (v.1, hnssf, v.2)

end FiveGLean.TS29531
