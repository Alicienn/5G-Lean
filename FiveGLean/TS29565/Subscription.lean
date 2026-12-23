/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29565.TimeSyncData

/-!
# TS 29.565 clauses 5.2.2.2 to 5.2.2.4: capability subscriptions

The TSCTSF keeps the PDU sessions it has learnt of and, per "Individual Time Synchronization
Exposure Subscription", the AF sessions associated with it. Creation, modification, deletion and
the establishment and termination of PDU sessions are executable state transitions that answer the
consumer and send requests to the PCF, UDM and BSF.

The invariant `WellFormed` states that an associated AF session always matches the subscription,
is authorized by the UE's subscription data and exists with the PCF. It is preserved by every
transition.
-/

namespace FiveGLean.TS29565

open FiveGLean.Spec
open FiveGLean.TS29571 (Supi Gpsi GroupId Dnn Snssai)

/-- What the TSCTSF knows from its environment. -/
structure Env where
  groupMembers : GroupId → List Supi := fun _ => []
  externalGroupMembers : ExternalGroupId → List Supi := fun _ => []
  supiOfGpsi : Gpsi → Option Supi := fun _ => none
  subData : Supi → SubData := fun _ => {}
  /-- Longest subscription that the operator policy grants. -/
  maxExpiry : Option Time := none

/-- A PDU session that the TSCTSF learnt of. -/
structure Session where
  id : Nat
  supi : Supi
  gpsi : Option Gpsi := none
  dnn : Dnn
  snssai : Snssai
  /-- The TSCTSF has an AF session with the PCF of this PDU session. -/
  afSession : Bool := false
  /-- The time synchronization capabilities of the DS-TT and NW-TT are available. -/
  capsKnown : Bool := false
  deriving DecidableEq, Repr

/-- The UEs a request targets; `none` means any UE. Groups and GPSIs are resolved by the UDM. -/
def targets (env : Env) (r : SubscReq) : Option (List Supi) :=
  if r.anyUeInd == some true then none
  else some <|
    r.supis.getD [] ++ (r.gpsis.getD []).filterMap env.supiOfGpsi ++
      (r.interGrpId.map env.groupMembers).getD [] ++
      (r.exterGrpId.map env.externalGroupMembers).getD []

/-- The parameters of a subscription: DNN, S-NSSAI and UEs. -/
def matchesParams (env : Env) (r : SubscReq) (s : Session) : Bool :=
  r.dnn == some s.dnn && r.snssai == some s.snssai && (targets env r).all (·.contains s.supi)

/-- An AF session is authorized when the UE's subscription allows AF-provided (g)PTP. -/
def authorized (env : Env) (s : Session) : Bool := (env.subData s.supi).gptpAllowed

/-- A session is associated with a subscription when the parameters match and the UE is
authorized. -/
@[req "REQ-29565-5.2.2.2.2-025" "REQ-29565-5.2.2.2.2-040"]
def associates (env : Env) (r : SubscReq) (s : Session) : Bool :=
  matchesParams env r s && authorized env s

/-- "Individual Time Synchronization Exposure Subscription" resource. -/
structure SubRecord where
  req : SubscReq
  /-- Identifiers of the associated AF sessions. -/
  sessions : List Nat := []
  deriving Repr

/-- The state of the capability exposure. -/
structure TsState where
  sessions : List Session := []
  subs : Store SubRecord := {}
  deriving Repr

/-- The subscription with identifier `id` refers to the session with identifier `sid`. -/
def TsState.refersTo (st : TsState) (id sid : Nat) : Prop :=
  ∃ rec, (id, rec) ∈ st.subs.entries ∧ sid ∈ rec.sessions

/-- Every associated session exists, has an AF session, and satisfies `associates`. -/
def TsState.WellFormed (env : Env) (st : TsState) : Prop :=
  ∀ e ∈ st.subs.entries, ∀ sid ∈ e.2.sessions,
    ∃ s ∈ st.sessions, s.id = sid ∧ s.afSession = true ∧ associates env e.2.req s = true

theorem TsState.wellFormed_empty (env : Env) : TsState.WellFormed env {} := by
  intro e he
  simp at he

/-- The resource URI of an Individual Time Synchronization Exposure Subscription. -/
def subscriptionUri (apiRoot : String) (id : Nat) : String :=
  apiRoot ++ "/ntsctsf-time-sync/v1/subscriptions/" ++ toString id

/-- The URI of the subscriptions collection, target of the creation. -/
@[req "REQ-29565-5.2.2.2.2-001" "REQ-29565-5.2.2.2.2-002"]
def subscriptionsUri (apiRoot : String) : String :=
  apiRoot ++ "/ntsctsf-time-sync/v1/subscriptions"

/-- Whether the request explicitly names a UE that may not use AF-provided (g)PTP. -/
def requestNotAllowed (env : Env) (r : SubscReq) : Bool :=
  (targets env r).any fun l => l.any fun u => !(env.subData u).gptpAllowed

/-- The refusal of an unauthorized request: 403, with "UE_SERVICE_NOT_AUTHORIZED" when
"SupportReport" is supported (AMB-2956503). -/
@[req "REQ-29565-5.2.2.2.2-035" "REQ-29565-5.2.2.2.3-007"]
def refusal {α : Type} (supportReport : Bool) : Response α :=
  problem 403 (if supportReport then some "UE_SERVICE_NOT_AUTHORIZED" else none)

/-- Requests to the UDM to resolve group members and GPSIs. -/
def identifierLookups (r : SubscReq) : List Action :=
  if r.gpsis.isSome || r.interGrpId.isSome || r.exterGrpId.isSome then [.udmIdentifiers] else []

/-- The PCF request for a session that becomes associated: create the AF session when there is
none, update it otherwise. -/
def pcfFor (s : Session) : Action := if s.afSession then .pcfUpdate s.id else .pcfCreate s.id

/-- Mark the sessions of `ids` as having an AF session. -/
def withAfSessions (ss : List Session) (ids : List Nat) : List Session :=
  ss.map fun s => if ids.contains s.id then { s with afSession := true } else s

theorem mem_withAfSessions_of_mem {ss : List Session} {ids : List Nat} {s : Session}
    (h : s ∈ ss) (hid : s.id ∈ ids) : { s with afSession := true } ∈ withAfSessions ss ids := by
  refine List.mem_map.mpr ⟨s, h, ?_⟩
  simp [hid]

theorem mem_withAfSessions_keep {ss : List Session} {ids : List Nat} {s : Session}
    (h : s ∈ ss) (ha : s.afSession = true) : s ∈ withAfSessions ss ids := by
  refine List.mem_map.mpr ⟨s, h, ?_⟩
  split
  · cases s; simp_all
  · rfl

/-- `associates` ignores the AF session flag. -/
theorem associates_withAf (env : Env) (r : SubscReq) (s : Session) (b : Bool) :
    associates env r { s with afSession := b } = associates env r s := rfl

/-- Creation of a subscription (clause 5.2.2.2.2). Returns the new state, the response with the
subscription as content and its URI, and the requests to other functions. -/
@[req "REQ-29565-5.2.2.2.2-020" "REQ-29565-5.2.2.2.2-021" "REQ-29565-5.2.2.2.2-022"
  "REQ-29565-5.2.2.2.2-024"]
def createSubscription (env : Env) (apiRoot : String) (st : TsState) (r : SubscReq)
    (supportReport : Bool) : TsState × Response SubscReq × List Action :=
  if !r.valid then (st, problem 400, [])
  else if requestNotAllowed env r then (st, refusal supportReport, [])
  else
    let chosen := st.sessions.filter (associates env r)
    let ids := chosen.map (·.id)
    let body := { r with expiry := selectExpiry env.maxExpiry r.expiry }
    let (subs, id) := st.subs.insert { req := body, sessions := ids }
    ({ sessions := withAfSessions st.sessions ids, subs },
      { status := 201, body := some body, location := some (subscriptionUri apiRoot id) },
      identifierLookups r ++ chosen.map pcfFor)

/-- The expiry time does not affect which sessions a subscription selects. -/
theorem associates_expiry (env : Env) (r : SubscReq) (e : Option Time) (s : Session) :
    associates env { r with expiry := e } s = associates env r s := rfl

/-- A refused creation changes nothing and sends no request. -/
theorem createSubscription_refused {env : Env} {a : String} {st : TsState} {r : SubscReq}
    {sr : Bool} (h : requestNotAllowed env r = true) :
    (createSubscription env a st r sr).1 = st ∧ (createSubscription env a st r sr).2.2 = [] := by
  unfold createSubscription
  cases r.valid <;> simp [h]

/-- A successful creation answers 201 with the URI of the new resource. -/
@[req "REQ-29565-5.2.2.2.2-037"]
theorem createSubscription_location {env : Env} {a : String} {st : TsState} {r : SubscReq}
    {sr : Bool} (hv : r.valid = true) (h : requestNotAllowed env r = false) :
    (createSubscription env a st r sr).2.1.status = 201 ∧
      (createSubscription env a st r sr).2.1.location =
        some (subscriptionUri a st.subs.next) := by
  simp [createSubscription, hv, h, Store.insert]

theorem createSubscription_wellFormed {env : Env} {a : String} {st : TsState} {r : SubscReq}
    {sr : Bool} (h : st.WellFormed env) :
    (createSubscription env a st r sr).1.WellFormed env := by
  unfold createSubscription
  split
  · exact h
  split
  · exact h
  intro e he sid hsid
  simp only [Store.insert, List.mem_cons] at he
  rcases he with rfl | he
  · simp only [List.mem_map, List.mem_filter] at hsid
    obtain ⟨s, ⟨hs, ha⟩, rfl⟩ := hsid
    refine ⟨{ s with afSession := true }, mem_withAfSessions_of_mem hs ?_, rfl, rfl, ?_⟩
    · exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, ha⟩, rfl⟩
    · simpa [associates_expiry, associates_withAf] using ha
  · obtain ⟨s, hs, h1, h2, h3⟩ := h e he sid hsid
    exact ⟨s, mem_withAfSessions_keep hs h2, h1, h2, h3⟩

/-- Every session associated by a creation is authorized by the UE's subscription. -/
theorem createSubscription_authorized {env : Env} {a : String} {st : TsState} {r : SubscReq}
    {sr : Bool} (h : st.WellFormed env) {id sid : Nat}
    (hr : (createSubscription env a st r sr).1.refersTo id sid) :
    ∃ s ∈ (createSubscription env a st r sr).1.sessions, s.id = sid ∧ authorized env s = true := by
  obtain ⟨rec, he, hsid⟩ := hr
  obtain ⟨s, hs, h1, _, h3⟩ := createSubscription_wellFormed h (id, rec) he sid hsid
  simp only [associates, Bool.and_eq_true] at h3
  exact ⟨s, hs, h1, h3.2⟩

/-! ## PDU session establishment and termination -/

/-- The subscriptions that an established PDU session joins. -/
def joining (env : Env) (st : TsState) (s : Session) : List Nat :=
  (st.subs.entries.filter fun e => associates env e.2.req s).map Prod.fst

/-- A new PDU session is reported by the PCF. The TSCTSF retrieves the PCF binding from the BSF,
creates an AF session to subscribe to TSC user plane node events, retrieves the subscription data,
reads missing capabilities of the DS-TT and NW-TT, and associates the AF session with every
matching subscription. The third component lists the subscriptions whose capability changed. -/
@[req "REQ-29565-5.2.2.2.2-026" "REQ-29565-5.2.2.2.2-027" "REQ-29565-5.2.2.2.2-028"
  "REQ-29565-5.2.2.2.2-029"]
def sessionEstablished (env : Env) (st : TsState) (s : Session) :
    TsState × List Action × List Nat :=
  let s := { s with afSession := true }
  let affected := joining env st s
  let subs := st.subs.mapValues fun rec =>
    if associates env rec.req s then { rec with sessions := s.id :: rec.sessions } else rec
  ({ sessions := s :: st.sessions.filter (·.id != s.id), subs },
    [.bsfDiscover s.id, .pcfCreate s.id, .udmSubscriptionData s.supi] ++
      (if s.capsKnown then [] else [.pcfUpdate s.id]),
    affected)

/-- A PDU session is associated with exactly the subscriptions that it matches and is authorized
for; an unauthorized session is excluded. -/
@[req "REQ-29565-5.2.2.2.2-031" "REQ-29565-5.2.2.2.2-032" "REQ-29565-5.2.2.2.2-038"
  "REQ-29565-5.2.2.2.2-039"]
theorem joining_iff (env : Env) (st : TsState) (s : Session) (id : Nat) :
    id ∈ joining env st s ↔
      ∃ rec, (id, rec) ∈ st.subs.entries ∧ matchesParams env rec.req s = true ∧
        authorized env s = true := by
  simp [joining, associates]

theorem sessionEstablished_wellFormed {env : Env} {st : TsState} {s : Session}
    (h : st.WellFormed env) (hfresh : ∀ t ∈ st.sessions, t.id ≠ s.id) :
    (sessionEstablished env st s).1.WellFormed env := by
  intro e he sid hsid
  simp only [sessionEstablished, Store.mapValues, List.mem_map] at he ⊢
  obtain ⟨e0, he0, rfl⟩ := he
  have keep : sid ∈ e0.2.sessions → associates env e0.2.req = associates env e0.2.req →
      ∃ t ∈ { s with afSession := true } :: st.sessions.filter (·.id != s.id),
        t.id = sid ∧ t.afSession = true ∧ associates env e0.2.req t = true := by
    intro hm _
    obtain ⟨t, ht, h1, h2, h3⟩ := h e0 he0 sid hm
    refine ⟨t, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ht, ?_⟩), h1, h2, h3⟩
    simp [hfresh t ht]
  by_cases ha : associates env e0.2.req { s with afSession := true } = true
  · simp only [ha, ite_true, List.mem_cons] at hsid ⊢
    rcases hsid with rfl | hm
    · exact ⟨{ s with afSession := true }, Or.inl rfl, rfl, rfl, ha⟩
    · simpa only [List.mem_cons] using keep hm rfl
  · simp only [ha, Bool.false_eq_true, ite_false] at hsid ⊢
    exact keep hsid rfl

/-- The subscriptions that referred to a session. -/
def referring (st : TsState) (sid : Nat) : List Nat :=
  (st.subs.entries.filter fun e => e.2.sessions.contains sid).map Prod.fst

/-- Termination of a PDU session: the TSCTSF deletes the AF session with the PCF, removes it from
every subscription and reports the capability change of the DS-TT. -/
@[req "REQ-29565-5.2.2.2.2-033" "REQ-29565-5.2.2.2.2-034" "REQ-29565-5.2.2.2.2-041"
  "REQ-29565-5.2.2.2.2-030"]
def sessionTerminated (st : TsState) (sid : Nat) : TsState × List Action × List Nat :=
  let had := st.sessions.any fun s => s.id == sid && s.afSession
  let subs := st.subs.mapValues fun rec =>
    { rec with sessions := rec.sessions.filter (· != sid) }
  ({ sessions := st.sessions.filter (·.id != sid), subs },
    if had then [.pcfDelete sid] else [], referring st sid)

/-- No subscription refers to a terminated session. -/
theorem sessionTerminated_forgets (st : TsState) (sid id : Nat) :
    ¬(sessionTerminated st sid).1.refersTo id sid := by
  rintro ⟨rec, he, hm⟩
  simp only [sessionTerminated, Store.mapValues, List.mem_map, Prod.mk.injEq] at he
  obtain ⟨e0, _, _, rfl⟩ := he
  simp at hm

theorem sessionTerminated_wellFormed {env : Env} {st : TsState} {sid : Nat}
    (h : st.WellFormed env) : (sessionTerminated st sid).1.WellFormed env := by
  intro e he x hx
  simp only [sessionTerminated, Store.mapValues, List.mem_map] at he ⊢
  obtain ⟨e0, he0, rfl⟩ := he
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
  obtain ⟨t, ht, h1, h2, h3⟩ := h e0 he0 x hx.1
  refine ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, h1, h2, h3⟩
  subst h1
  simpa using hx.2

/-! ## Modification and deletion -/

/-- Sessions referred to by a subscription other than `id`. -/
def usedElsewhere (st : TsState) (id sid : Nat) : Bool :=
  st.subs.entries.any fun e => e.1 != id && e.2.sessions.contains sid

/-- The PCF requests of a modification: create or update the AF session of the added and of the
remaining UEs, delete that of the removed ones unless another subscription still uses it. -/
@[req "REQ-29565-5.2.2.2.3-006"]
def modificationActions (st : TsState) (id : Nat) (old : List Nat) (chosen : List Session) :
    List Action :=
  chosen.map pcfFor ++
    (old.filter fun sid => !(chosen.map (·.id)).contains sid && !usedElsewhere st id sid).map
      .pcfDelete

/-- Modification of a subscription (clause 5.2.2.2.3). `withContent` selects the 200 answer with
the resource rather than 204. -/
@[req "REQ-29565-5.2.2.2.3-001" "REQ-29565-5.2.2.2.3-004" "REQ-29565-5.2.2.2.3-005"
  "REQ-29565-5.2.2.2.3-010"]
def modifySubscription (env : Env) (st : TsState) (id : Nat) (r : SubscReq)
    (supportReport withContent : Bool) : TsState × Response SubscReq × List Action :=
  match st.subs.find id with
  | none => (st, problem 404, [])
  | some rec =>
    if !r.valid then (st, problem 400, [])
    else if requestNotAllowed env r then (st, refusal supportReport, [])
    else
      let chosen := st.sessions.filter (associates env r)
      let ids := chosen.map (·.id)
      let body := { r with expiry := selectExpiry env.maxExpiry r.expiry }
      ({ sessions := withAfSessions st.sessions ids,
         subs := st.subs.set id { req := body, sessions := ids } },
        if withContent then { status := 200, body := some body } else { status := 204 },
        identifierLookups r ++ modificationActions st id rec.sessions chosen)

/-- The content of a modification is the one of a creation (clauses 5.2.2.2.3 steps 2 and 3),
and the two answers of a success are 200 with content and 204. -/
@[req "REQ-29565-5.2.2.2.3-002" "REQ-29565-5.2.2.2.3-003" "REQ-29565-5.2.2.2.3-011"]
theorem modifySubscription_status {env : Env} {st : TsState} {id : Nat} {r : SubscReq}
    {sr w : Bool} {rec : SubRecord} (hf : st.subs.find id = some rec) (hv : r.valid = true)
    (ha : requestNotAllowed env r = false) :
    (modifySubscription env st id r sr w).2.1.status = (if w then 200 else 204) := by
  cases w <;> simp [modifySubscription, hf, hv, ha]

theorem modifySubscription_wellFormed {env : Env} {st : TsState} {id : Nat} {r : SubscReq}
    {sr w : Bool} (h : st.WellFormed env) :
    (modifySubscription env st id r sr w).1.WellFormed env := by
  unfold modifySubscription
  split
  · exact h
  split
  · exact h
  split
  · exact h
  intro e he sid hsid
  simp only [Store.set, List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  split at hsid
  · rename_i hc
    simp only [hc, ite_true]
    simp only [List.mem_map, List.mem_filter] at hsid
    obtain ⟨s, ⟨hs, ha⟩, rfl⟩ := hsid
    refine ⟨{ s with afSession := true }, mem_withAfSessions_of_mem hs ?_, rfl, rfl, ?_⟩
    · exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, ha⟩, rfl⟩
    · simpa [associates_expiry, associates_withAf] using ha
  · rename_i hc
    simp only [hc, Bool.false_eq_true, ite_false]
    obtain ⟨s, hs, h1, h2, h3⟩ := h e0 he0 sid hsid
    exact ⟨s, mem_withAfSessions_keep hs h2, h1, h2, h3⟩

/-- A modification deletes no AF session that another subscription uses. -/
theorem modificationActions_shared {st : TsState} {id sid : Nat} {old : List Nat}
    {chosen : List Session} (h : usedElsewhere st id sid = true) :
    Action.pcfDelete sid ∉ modificationActions st id old chosen := by
  intro hm
  simp only [modificationActions, List.mem_append, List.mem_map, List.mem_filter] at hm
  rcases hm with ⟨s, _, hs⟩ | ⟨x, ⟨_, hx⟩, he⟩
  · unfold pcfFor at hs
    split at hs <;> cases hs
  · cases he
    simp [h] at hx

/-- Deletion of a subscription (clause 5.2.2.3.2): 204, the subscription is removed and the AF
sessions that no other subscription uses are deleted with the PCF. -/
@[req "REQ-29565-5.2.2.3.2-002" "REQ-29565-5.2.2.3.2-003" "REQ-29565-5.2.2.3.2-004"
  "REQ-29565-5.2.2.3.2-005"]
def deleteSubscription (st : TsState) (id : Nat) : TsState × Response Unit × List Action :=
  match st.subs.find id with
  | none => (st, problem 404, [])
  | some rec =>
    ({ st with subs := st.subs.erase id }, { status := 204 },
      (rec.sessions.filter fun sid => !usedElsewhere st id sid).map .pcfDelete)

/-- The resource URI of the deletion is that of the subscription. -/
@[req "REQ-29565-5.2.2.3.2-001"]
def deletionUri (apiRoot : String) (id : Nat) : String := subscriptionUri apiRoot id

theorem deleteSubscription_gone (st : TsState) (id : Nat) :
    (deleteSubscription st id).1.subs.find id = none := by
  unfold deleteSubscription
  cases h : st.subs.find id
  · simpa
  · simp [Store.find_erase]

theorem deleteSubscription_wellFormed {env : Env} {st : TsState} {id : Nat}
    (h : st.WellFormed env) : (deleteSubscription st id).1.WellFormed env := by
  unfold deleteSubscription
  split
  · exact h
  intro e he sid hsid
  exact h e (List.mem_filter.mp he).1 sid hsid

/-- The deletion as clause 5.2.2.3.2 words it, one PCF deletion per affected AF session. -/
def literalDeletion (rec : SubRecord) : List Action := rec.sessions.map .pcfDelete

/-- Read literally, deleting one of two subscriptions that share a UE deletes the AF session that
the other one still needs (AMB-2956504). Clause 5.3.2.4.4 excludes this case for QoS. -/
theorem literalDeletion_breaks :
    ∃ (st : TsState) (rec : SubRecord) (id sid : Nat),
      st.subs.find id = some rec ∧ Action.pcfDelete sid ∈ literalDeletion rec ∧
        usedElsewhere st id sid = true := by
  refine ⟨{ subs := { next := 2, entries := [(0, { req := {}, sessions := [7] }),
    (1, { req := {}, sessions := [7] })] } }, { req := {}, sessions := [7] }, 0, 7, rfl,
    by decide, by decide⟩

/-- Reading a subscription (GET). -/
def readSubscription (st : TsState) (id : Nat) : Response SubscReq :=
  match st.subs.find id with
  | none => problem 404
  | some rec => { status := 200, body := some rec.req }

/-- A request that the TSCTSF determines has to go elsewhere is answered with a redirection and
has no other effect. -/
@[req "REQ-29565-5.2.2.2.3-009" "REQ-29565-5.2.2.3.2-007"]
def redirectOr {σ α : Type} (r : Option Redirection) (st : σ)
    (k : Unit → σ × Response α × List Action) : σ × Response α × List Action :=
  match r with
  | some r => (st, redirectResponse r, [])
  | none => k ()

theorem redirectOr_unchanged {σ α : Type} (r : Redirection) (st : σ)
    (k : Unit → σ × Response α × List Action) : (redirectOr (some r) st k).1 = st := rfl

/-- The answer to a request that cannot be fulfilled: the status and cause of clause 6.1.7, for an
error in the request (400) or an internal error of the TSCTSF (500). -/
@[req "REQ-29565-5.2.2.2.2-036" "REQ-29565-5.2.2.2.3-008" "REQ-29565-5.2.2.3.2-006"]
def timeSyncError {α : Type} (internal : Bool) (cause : Option String) : Response α :=
  problem (if internal then 500 else 400) cause

theorem timeSyncError_not_ok {α : Type} (i : Bool) (c : Option String) :
    (timeSyncError i c : Response α).ok = false := by
  cases i <;> simp [timeSyncError, problem, Response.ok]

/-! ## Capability notification (clause 5.2.2.4) -/

/-- The capability change that the TSCTSF has to report for one subscription: the PTP
capabilities of the UEs that are new or whose capability changed, keyed by SUPI, or by GPSI when
the consumer used external identifiers. A UE whose PDU session ended is reported with
"PDU_SESSION_TERMINATION" when "SupportReport" is supported. -/
@[req "REQ-29565-5.2.2.4.2-006" "REQ-29565-5.2.2.4.2-010" "REQ-29565-5.2.2.4.2-011"
  "REQ-29565-5.2.2.4.2-012"]
def capability (upNodeId : Nat) (gm : List GmCapable) (clock : Option String)
    (external : Bool) (changed : List (Supi × Option Gpsi × ReportedCapability)) : Capability :=
  let entries := changed.map fun c => (c.1, c.2.1, c.2.2)
  { upNodeId, gmCapables := gm, asTimeRes := clock,
    ptpCapForUes :=
      if external then []
      else entries.map fun e => (e.1, { supi := some e.1, ptpCaps := [e.2.2] }),
    ptpCapForGpsis :=
      if external then
        entries.filterMap fun e => e.2.1.map fun g => (g, { gpsi := some g, ptpCaps := [e.2.2] })
      else [] }

/-- The identifiers used in the capability report follow the ones of the request. -/
@[req "REQ-29565-5.2.2.4.2-013" "REQ-29565-6.1.6.2.5-001" "REQ-29565-6.1.6.2.5-002"]
def externalIdentifiers (r : SubscReq) : Bool := r.gpsis.isSome || r.exterGrpId.isSome

/-- A report with a grandmaster capability or a clock quality is valid. -/
theorem capability_valid {n : Nat} {gm : List GmCapable} {clk : Option String} {ext : Bool}
    {c : List (Supi × Option Gpsi × ReportedCapability)} (h : gm ≠ [] ∨ clk.isSome) :
    (capability n gm clk ext c).valid = true := by
  have h1 : (!gm.isEmpty || clk.isSome) = true := by
    rcases h with h | h
    · simp [h]
    · simp [h]
  cases ext
  · simp [capability, Capability.valid, h1, List.all_eq_true]
  · simp only [capability, Capability.valid, h1, Bool.true_and, ite_true, List.all_nil,
      List.map_map, List.all_eq_true, List.mem_filterMap, Bool.and_eq_true]
    rintro e ⟨x, _, hx⟩
    obtain ⟨g, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    simp

/-- The `TimeSyncExposureSubsNotif` request: POST to the notification URI of the subscription,
carrying its correlation identifier and one event notification per observed event. -/
@[req "REQ-29565-5.2.2.4.2-002" "REQ-29565-5.2.2.4.2-003" "REQ-29565-5.2.2.4.2-004"
  "REQ-29565-5.2.2.4.2-005"]
def capabilityNotification (rec : SubRecord) (capas : List Capability) :
    Option (String × SubsNotif) :=
  match rec.req.subsNotifUri, rec.req.subsNotifId with
  | some uri, some corr =>
    some (uri, ⟨corr, [⟨.availabilityForTimeSyncService, capas⟩]⟩)
  | _, _ => none

theorem capabilityNotification_id {rec : SubRecord} {c : List Capability} {u : String}
    {n : SubsNotif} (h : capabilityNotification rec c = some (u, n)) :
    rec.req.subsNotifUri = some u ∧ rec.req.subsNotifId = some n.subsNotifId := by
  unfold capabilityNotification at h
  split at h
  · rename_i uri corr hu hn
    cases h
    exact ⟨hu, hn⟩
  · exact absurd h (by simp)

/-- A notification is possible when the capability changes, in particular upon PDU session
establishment or termination, while the subscription is live and below its report limit. -/
@[req "REQ-29565-5.2.2.4.2-001"]
def mayNotifyCapability (rec : SubRecord) (now : Time) (sent : Nat) (changed : Bool) : Bool :=
  changed && liveAt rec.req.expiry now && rec.req.mayReport sent

/-- No capability notification after the expiry time. -/
theorem no_notification_after_expiry {rec : SubRecord} {now e : Time} {n : Nat} {c : Bool}
    (h : rec.req.expiry = some e) (hn : e ≤ now) : mayNotifyCapability rec now n c = false := by
  simp [mayNotifyCapability, h, not_liveAt_after hn]

/-- The consumer acknowledges a notification with 204, rejects it with a cause, or redirects
it. -/
@[req "REQ-29565-5.2.2.4.2-007" "REQ-29565-5.2.2.4.2-008" "REQ-29565-5.2.2.4.2-009"]
def answerNotification (accept : Bool) (redirect : Option Redirection) (cause : Option String) :
    Response Unit :=
  match redirect with
  | some r => redirectResponse r
  | none => if accept then { status := 204 } else problem 400 cause

theorem answerNotification_accept (c : Option String) :
    answerNotification true none c = { status := 204 } := rfl

end FiveGLean.TS29565
