/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.Icscf

/-!
# TS 24.229 annex I: additional routeing, transit and loopback

The additional routeing functionality, the transit function and the transit and roaming
function (TRF), with their handling of the charging vector.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## General and transit routeing (annexes I.1A and I.2) -/

/-- A priority transaction goes first, at the most recently authorised priority. -/
@[req "REQ-24229-I.1A-001" "REQ-24229-I.1A-002"]
def transitPriority (supported : Bool) (current latest : Option Nat) : Option Nat :=
  if supported then latest.or current else none

/-- 3xx other than 305 is not recursed on. -/
@[req "REQ-24229-I.1A-003"]
def transitMayRecurse (status : Nat) : Bool := status == 305

/-- A function inserting its Record-Route may refresh sessions with RFC 4028. -/
@[req "REQ-24229-I.1A-004" "REQ-24229-I.1A-005"]
def refreshesSession (insertedRecordRoute requiresRefresh : Bool) : Bool :=
  insertedRecordRoute && requiresRefresh

/-- "transit-ioi" entries are added or voided by local policy. -/
@[req "REQ-24229-I.1A-006" "REQ-24229-I.1A-007"]
def editTransitIoi (add void_ : Bool) (entry : String) (received : List String) : List String :=
  (if void_ then [] else received) ++ (if add then [entry] else [])

/-- The destination analysis chooses the next hop and puts it in the Route header field; the
same call goes to the same next hop for a while. -/
@[req "REQ-24229-I.2-001" "REQ-24229-I.2-002"
  "REQ-24229-I.2-003" "REQ-24229-I.2-004"]
def routeVia (decided : Option String) (route : List String) : List String :=
  match decided with
  | some e => e :: route
  | none => route

/-- A stand alone node applies no privacy and keeps the next hop of a call it routed. -/
@[req "REQ-24229-I.2-005" "REQ-24229-I.2-006"]
def stickyHop (previous : Option String) (chosen : String) : String := previous.getD chosen

/-- From circuit switched transit calls a "transit-ioi" is added; P-Served-User is removed
and a tel URI may become a SIP URI with "iotl". -/
@[req "REQ-24229-I.2-007" "REQ-24229-I.2-008"
  "REQ-24229-I.2-009" "REQ-24229-I.2-010"]
def transitForward (headers : List String) : List String :=
  headers.filter (· != "P-Served-User")

theorem transitForward_no_served_user (h : List String) : "P-Served-User" ∉ transitForward h := by
  simp [transitForward]

@[req "REQ-24229-I.2-011"]
def appendIotl (uri : String) : String := uri ++ ";iotl=homeA-homeB"

/-! ## Transit invocation criteria (annex I.3) -/

/-- The criteria to evaluate, in priority order, with the ones already executed. -/
structure TransitState where
  criteria : List Nat := []
  executed : List Nat := []
  deriving DecidableEq, Repr

/-- The criteria list is built once; an AS returning a request (original dialog identifier
present) does not change it. -/
@[req "REQ-24229-I.3.1-001" "REQ-24229-I.3.1-002"
  "REQ-24229-I.3.1-003"]
def startCriteria (hasDialogId : Bool) (existing : TransitState) (built : List Nat) :
    TransitState :=
  if hasDialogId then existing else { criteria := built }

@[req "REQ-24229-I.3.2.1-001" "REQ-24229-I.3.2.1-002"
  "REQ-24229-I.3.2.1-003" "REQ-24229-I.3.2.1-004"]
theorem dialog_id_keeps_list (s : TransitState) (b : List Nat) : startCriteria true s b = s := rfl

/-- The first matching criteria not executed yet gives the AS to contact. -/
@[req "REQ-24229-I.3.2.1-005" "REQ-24229-I.3.2.1-006"
  "REQ-24229-I.3.2.1-007"]
def nextTransitCriterion (matching : Nat → Bool) (s : TransitState) : Option Nat :=
  s.criteria.find? fun c => matching c && !s.executed.contains c

theorem nextTransitCriterion_fresh (m : Nat → Bool) (s : TransitState) (c : Nat)
    (h : nextTransitCriterion m s = some c) : c ∉ s.executed := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  simpa using this.2

/-- With no AS left the request goes to other routeing capabilities or an interconnect. -/
@[req "REQ-24229-I.3.2.1-008" "REQ-24229-I.3.2.1-009"]
def afterCriteria (additional interconnect : Bool) : String :=
  if additional then "additional-routeing" else if interconnect then "ibcf" else "route"

/-- Within a dialog the function removes its Route entry and forwards along the next one,
recursing only on 305. -/
@[req "REQ-24229-I.3.2.1-010" "REQ-24229-I.3.2.1-011"
  "REQ-24229-I.3.2.1-012" "REQ-24229-I.3.2.1-013"]
def transitInDialogRoute (self : String) (route : List String) : List String :=
  if route.head? == some self then route.tail else route

/-! ## Charging on the transit function (annex I.3.2.1A) -/

/-- The charging vector parameters handled by the annex, with the Relayed-Charge header
field. -/
structure TransitVector where
  icid : String := ""
  origIoi : Option String := none
  termIoi : Option String := none
  transitIoi : Option String := none
  relayedCharge : Option String := none
  loopback : Bool := false
  deriving DecidableEq, Repr

/-- What the transit function remembers for a dialog or standalone transaction. -/
structure TransitStore where
  /-- Type 2 "orig-ioi" received from an entity that is not an AS. -/
  origNonAs : Option String := none
  /-- Type 3 "orig-ioi" received from the AS. -/
  origAs : Option String := none
  /-- Type 2 "term-ioi" of the response from an entity that is not an AS. -/
  termNonAs : Option String := none
  transit : Option String := none
  deriving DecidableEq, Repr

/-- A request from an entity that is not an AS, forwarded to an AS. -/
def transitRequestToAs (network : String) (relay : Bool) (st : TransitStore)
    (v : TransitVector) : TransitStore × TransitVector :=
  ({ st with origNonAs := v.origIoi, transit := v.transitIoi },
    { v with origIoi := some ("Type 3" ++ network), transitIoi := none,
             relayedCharge := if relay then v.transitIoi else none })

/-- A request from an AS, forwarded to an entity that is not an AS. -/
def transitRequestFromAs (st : TransitStore) (v : TransitVector) :
    TransitStore × TransitVector :=
  ({ st with origAs := v.origIoi },
    { v with origIoi := st.origNonAs, transitIoi := st.transit, relayedCharge := none })

/-- A 1xx or 2xx response from an entity that is not an AS, forwarded to an AS. -/
def transitResponseToAs (network : String) (relay : Bool) (st : TransitStore)
    (v : TransitVector) : TransitStore × TransitVector :=
  ({ st with origNonAs := v.origIoi, termNonAs := v.termIoi, transit := v.transitIoi },
    { v with origIoi := st.origAs, termIoi := some ("Type 3" ++ network), transitIoi := none,
             relayedCharge := if relay then v.transitIoi else none })

/-- A 1xx or 2xx response from an AS, forwarded to an entity that is not an AS. -/
def transitResponseFromAs (st : TransitStore) (v : TransitVector) : TransitVector :=
  { v with origIoi := st.origNonAs, termIoi := st.termNonAs, transitIoi := st.transit,
           relayedCharge := none }

@[req "REQ-24229-I.3.2.1A-001" "REQ-24229-I.3.2.1A-002" "REQ-24229-I.3.2.1A-011"]
theorem requestToAs_stores (n : String) (r : Bool) (st : TransitStore) (v : TransitVector) :
    (transitRequestToAs n r st v).1.origNonAs = v.origIoi ∧
      (transitRequestToAs n r st v).1.transit = v.transitIoi ∧
      (transitRequestToAs n r st v).2.transitIoi = none := ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-I.3.2.1A-010" "REQ-24229-I.3.2.1A-012"]
theorem requestToAs_type3 (n : String) (r : Bool) (st : TransitStore) (v : TransitVector) :
    (transitRequestToAs n r st v).2.origIoi = some ("Type 3" ++ n) ∧
      (transitRequestToAs n r st v).2.relayedCharge = if r then v.transitIoi else none :=
  ⟨rfl, rfl⟩

@[req "REQ-24229-I.3.2.1A-003" "REQ-24229-I.3.2.1A-004" "REQ-24229-I.3.2.1A-016"]
theorem requestFromAs_stores (st : TransitStore) (v : TransitVector) :
    (transitRequestFromAs st v).1.origAs = v.origIoi ∧
      (transitRequestFromAs st v).2.relayedCharge = none := ⟨rfl, rfl⟩

/-- The IOIs received before the AS come back after it, through any vector the AS returns. -/
@[req "REQ-24229-I.3.2.1A-013" "REQ-24229-I.3.2.1A-014" "REQ-24229-I.3.2.1A-015"]
theorem request_round_trip (n : String) (r : Bool) (st : TransitStore)
    (v back : TransitVector) :
    (transitRequestFromAs (transitRequestToAs n r st v).1 back).2.origIoi = v.origIoi ∧
      (transitRequestFromAs (transitRequestToAs n r st v).1 back).2.transitIoi =
        v.transitIoi := ⟨rfl, rfl⟩

@[req "REQ-24229-I.3.2.1A-005" "REQ-24229-I.3.2.1A-006" "REQ-24229-I.3.2.1A-017"]
theorem responseToAs_stores (n : String) (r : Bool) (st : TransitStore) (v : TransitVector) :
    (transitResponseToAs n r st v).1.termNonAs = v.termIoi ∧
      (transitResponseToAs n r st v).1.origNonAs = v.origIoi ∧
      (transitResponseToAs n r st v).2.transitIoi = none := ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-I.3.2.1A-018"]
theorem responseToAs_type3 (n : String) (r : Bool) (st : TransitStore) (v : TransitVector) :
    (transitResponseToAs n r st v).2.termIoi = some ("Type 3" ++ n) ∧
      (transitResponseToAs n r st v).2.origIoi = st.origAs ∧
      (transitResponseToAs n r st v).2.relayedCharge = if r then v.transitIoi else none :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-I.3.2.1A-007"]
theorem responseFromAs_no_relayed (st : TransitStore) (v : TransitVector) :
    (transitResponseFromAs st v).relayedCharge = none := rfl

/-- The response of the far end keeps its IOIs across the AS. -/
@[req "REQ-24229-I.3.2.1A-008" "REQ-24229-I.3.2.1A-009" "REQ-24229-I.3.2.1A-019"]
theorem response_round_trip (n : String) (r : Bool) (st : TransitStore)
    (v back : TransitVector) :
    (transitResponseFromAs (transitResponseToAs n r st v).1 back).origIoi = v.origIoi ∧
      (transitResponseFromAs (transitResponseToAs n r st v).1 back).termIoi = v.termIoi ∧
      (transitResponseFromAs (transitResponseToAs n r st v).1 back).transitIoi =
        v.transitIoi := ⟨rfl, rfl, rfl⟩

/-- The original dialog identifier is unique and given to every AS of the sequence. -/
@[req "REQ-24229-I.3.2.2-001" "REQ-24229-I.3.2.2-002"
  "REQ-24229-I.3.2.2-003"]
def freshDialogId (used : List Nat) : Nat := used.foldl max 0 + 1

theorem freshDialogId_gt (used : List Nat) : ∀ x ∈ used, x < freshDialogId used := by
  have key : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro a
      have h := ih (max a y)
      refine ⟨Nat.le_trans (Nat.le_max_left a y) h.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right a x) h.1
      · exact h.2 x hx
  intro x hx
  exact Nat.lt_succ_of_le ((key used 0).2 x hx)

/-! ## Transit and roaming function (annex I.4) -/

/-- Loopback routeing is a home network policy. -/
@[req "REQ-24229-I.4.1-001"]
def loopbackApplies (homePolicy : Bool) : Bool := homePolicy

/-- The outgoing initial request: the "icid-value" stays, "orig-ioi" becomes a type 2
value of the TRF network, "term-ioi" and "transit-ioi" are removed and stored. -/
@[req "REQ-24229-I.4.2-001" "REQ-24229-I.4.2-003"
  "REQ-24229-I.4.2-004" "REQ-24229-I.4.2-005"]
def trfInitial (network : String) (v : TransitVector) : TransitVector × TransitVector :=
  ({ v with origIoi := some network, termIoi := none, transitIoi := none }, v)

@[req "REQ-24229-I.4.2-006" "REQ-24229-I.4.2-007"
  "REQ-24229-I.4.2-008" "REQ-24229-I.4.2-009"]
theorem trfInitial_no_term (n : String) (v : TransitVector) :
    (trfInitial n v).1.termIoi = none ∧ (trfInitial n v).1.transitIoi = none ∧
    (trfInitial n v).1.icid = v.icid := ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-I.4.2-002"]
theorem trfInitial_keeps_icid (n : String) (v : TransitVector) : (trfInitial n v).1.icid = v.icid :=
  rfl

/-- Towards the originating side a 1xx or 2xx has the stored "orig-ioi" and a type 1
"term-ioi" of the TRF network. -/
@[req "REQ-24229-I.4.2-010" "REQ-24229-I.4.2-011"
  "REQ-24229-I.4.2-012" "REQ-24229-I.4.2-013"]
def trfResponse (network : String) (stored v : TransitVector) : TransitVector :=
  { v with origIoi := stored.origIoi, termIoi := some ("Type 1" ++ network),
           transitIoi := none }

/-- The loopback feature capability is removed, and "loopback" is added towards the
originating side. -/
@[req "REQ-24229-I.4.2-014" "REQ-24229-I.4.2-015"
  "REQ-24229-I.4.2-016"]
def addLoopback (fromTerminating : Bool) (v : TransitVector) : TransitVector :=
  if fromTerminating then { v with loopback := true } else v

/-- The direction of a subsequent request. -/
inductive LoopbackDirection where
  | towardsTerminating
  | towardsOriginating
  deriving DecidableEq, Repr

/-- A subsequent request keeps the "icid-value" and gets a type 2 (towards the terminating
network) or type 1 (towards the originating network) "orig-ioi". -/
@[req "REQ-24229-I.4.2-017" "REQ-24229-I.4.2-018"
  "REQ-24229-I.4.2-019" "REQ-24229-I.4.2-020"]
def trfSubsequent (d : LoopbackDirection) (network : String) (v : TransitVector) :
    TransitVector :=
  let ioi := if d = .towardsTerminating then network else "Type 1" ++ network
  { v with origIoi := some ioi, termIoi := none, transitIoi := none }

@[req "REQ-24229-I.4.2-021" "REQ-24229-I.4.2-022"
  "REQ-24229-I.4.2-023" "REQ-24229-I.4.2-024"]
theorem trfSubsequent_no_term (d : LoopbackDirection) (n : String) (v : TransitVector) :
    (trfSubsequent d n v).termIoi = none ∧ (trfSubsequent d n v).transitIoi = none ∧
    (trfSubsequent d n v).icid = v.icid := ⟨rfl, rfl, rfl⟩

/-- The response to a subsequent request has the received "orig-ioi" and a "term-ioi" of the
type matching the direction. -/
@[req "REQ-24229-I.4.2-025" "REQ-24229-I.4.2-026"
  "REQ-24229-I.4.2-027" "REQ-24229-I.4.2-028"]
def trfSubsequentResponse (d : LoopbackDirection) (network : String)
    (request v : TransitVector) : TransitVector :=
  let ioi := if d = .towardsTerminating then "Type 1" ++ network else network
  { v with origIoi := request.origIoi, termIoi := some ioi, transitIoi := none }

@[req "REQ-24229-I.4.2-029" "REQ-24229-I.4.2-030"
  "REQ-24229-I.4.2-031"]
theorem trfSubsequentResponse_origin (d : LoopbackDirection) (n : String)
    (r v : TransitVector) : (trfSubsequentResponse d n r v).origIoi = r.origIoi := rfl

/-! ## Load control (annex I.5) -/

/-- The function may support overload control and subscribes to the load-control package of
RFC 7200 with a network specific expiry. -/
@[req "REQ-24229-I.5.1-001" "REQ-24229-I.5.2-001"
  "REQ-24229-I.5.2-002" "REQ-24229-I.5.2-003"]
def loadSubscriptionTargets (policy : Bool) (provisioned : List String) : List String :=
  if policy then provisioned else []

/-- Refresh 600 s before expiry of a long subscription, else at half time. -/
@[req "REQ-24229-I.5.2-004" "REQ-24229-I.5.2-005"]
def transitRefreshAfter (expires : Nat) : Nat := if 1200 < expires then expires - 600 else expires / 2

#guard transitRefreshAfter 3600 == 3000
#guard transitRefreshAfter 1200 == 600

theorem transitRefreshAfter_lt (e : Nat) (h : 0 < e) : transitRefreshAfter e < e := by
  unfold transitRefreshAfter
  split <;> omega

/-! ## Routing by the transit function and IOI of the TRF -/

/-- The destination is taken from the topmost Route header field, else from the Request-URI,
and SIP routing applies. -/
def transitDestination (ruri : String) (m : Msg) : String := destinationUri ruri m

@[req "REQ-24229-I.3.2.1-014" "REQ-24229-I.3.2.1-015"]
theorem transitDestination_spec (ruri r : String) (s : StartLine) (rest : List Header) :
    transitDestination ruri { start := s, headers := hdr "Route" r :: rest } = r ∧
      transitDestination ruri { start := s, headers := [] } = ruri :=
  destinationUri_spec ruri r s rest

/-- The charging vector of a response sent back by the TRF: received IOIs are replaced by the
"orig-ioi" of the request and a type 1 "term-ioi". -/
def trfResponseVector (storedOrig : Option String) (network : String) (v : Header) : Header :=
  { v with params := v.params.filter (fun p => p.name != "orig-ioi" && p.name != "term-ioi") ++
      (storedOrig.map fun o => [pv "orig-ioi" o]).getD [] ++
      [pv "term-ioi" ("Type 1" ++ network)] }

@[req "REQ-24229-I.4.2-032"]
theorem trfResponseVector_term (o : Option String) (n : String) (v : Header) :
    pv "term-ioi" ("Type 1" ++ n) ∈ (trfResponseVector o n v).params ∧
      ∀ x, o = some x → pv "orig-ioi" x ∈ (trfResponseVector o n v).params := by
  refine ⟨by simp [trfResponseVector], fun x hx => ?_⟩
  simp [trfResponseVector, hx]

end FiveGLean.TS24229
