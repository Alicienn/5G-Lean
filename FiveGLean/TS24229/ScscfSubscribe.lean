/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.ScscfThirdParty
import FiveGLean.TS24229.UeSubscribe

/-!
# TS 24.229 clause 5.4.2: subscription and notification of registration state at the S-CSCF

Authorisation of reg event subscriptions, their responses, the content of NOTIFY requests,
and outgoing load-control subscriptions.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Subscription (clause 5.4.2.1.1) -/

/-- Who subscribes. -/
inductive Subscriber where
  | ownIdentity | pathEntity | applicationServer | other
  deriving DecidableEq, Repr

/-- Who may subscribe: the user's non-barred identities, the entities of the Path (P-CSCF,
IBCF) and the trusted application servers of the Filter Criteria. -/
structure SubscriberSets where
  ownIdentities : List HssIdentity
  path : List String
  trustedAs : List String
  deriving Repr

@[req "REQ-24229-5.4.2.1.1-002" "REQ-24229-5.4.2.1.1-003" "REQ-24229-5.4.2.1.1-004"
  "REQ-24229-5.4.2.1.1-005"]
def classify (s : SubscriberSets) (who : String) : Subscriber :=
  if (notifiable s.ownIdentities).any (·.uri == who) then .ownIdentity
  else if s.path.contains who then .pathEntity
  else if s.trustedAs.contains who then .applicationServer
  else .other

/-- The answer to the SUBSCRIBE: 480 without a binding, 403 when not authorised, else
200. -/
@[req "REQ-24229-5.4.2.1.1-016"]
def subscribeAnswer (refresh bindingExists : Bool) (who : Subscriber) : Nat :=
  if refresh then 200
  else if !bindingExists then 480
  else if who = .other then 403
  else 200

/-- A subscription refresh is accepted even after deregistration. -/
theorem refresh_accepted (b : Bool) (w : Subscriber) : subscribeAnswer true b w = 200 := rfl

/-- The expiry granted is at most the requested one. -/
@[req "REQ-24229-5.4.2.1.1-007"]
def grantedExpiry (requested maximum : Nat) : Nat := min requested maximum

theorem grantedExpiry_le (r m : Nat) : grantedExpiry r m ≤ r := Nat.min_le_left _ _

/-- The charging vector of a response: type 3 towards an application server, type 1
otherwise. -/
@[req "REQ-24229-5.4.2.1.1-008" "REQ-24229-5.4.2.1.1-009" "REQ-24229-5.4.2.1.1-012"
  "REQ-24229-5.4.2.1.1-013"]
def subscribeResponseVector (who : Subscriber) (origIoi : Option String)
    (network icid : String) : Header :=
  let type_ := if who = .applicationServer then "Type 3" else "Type 1"
  { name := "P-Charging-Vector"
    params := (origIoi.map (pv "orig-ioi")).toList ++
      [pv "term-ioi" (type_ ++ network), pv "icid-value" icid] }

theorem subscribeResponseVector_term (w : Subscriber) (o : Option String) (n i : String) :
    (subscribeResponseVector w o n i).hasParam "term-ioi" = true := by
  cases o <;> rfl

/-- The S-CSCF may name the dialog in Contact, and notifies after the 200 (OK). -/
@[req "REQ-24229-5.4.2.1.1-010"]
def subscribeOk (correlation : Option String) (expires : Nat) : Msg :=
  { start := .response 200,
    headers := hdr "Expires" (toString expires) :: (correlation.map (hdr "Contact")).toList }

/-! ## Notification (clause 5.4.2.1.2) -/

/-- The event of a contact element. -/
inductive ContactEvent where
  | registered | created | refreshed | shortened | unregistered | deactivated | rejected
  | expired | probation
  deriving DecidableEq, Repr

/-- What happened to a binding. -/
inductive BindingChange where
  | newBinding (byNetwork : Bool)
  | reregistered (shortenedLifetime : Bool)
  | unchanged (previous : ContactEvent)
  | removed (event : ContactEvent)
  deriving DecidableEq, Repr

/-- The state and event of a contact element. -/
def contactElement : BindingChange → Bool × ContactEvent
  | .newBinding byNetwork => (true, if byNetwork then .created else .registered)
  | .reregistered short => (true, if short then .shortened else .refreshed)
  | .unchanged e => (true, e)
  | .removed e => (false, e)

theorem newBinding_active (b : Bool) : (contactElement (.newBinding b)).1 = true := rfl

theorem removed_terminated (e : ContactEvent) : (contactElement (.removed e)).1 = false := rfl

/-- NOTIFY goes on every dialog subscribed to the user, whenever an event pertaining to it
occurs. -/
@[req "REQ-24229-5.4.2.1.2-005" "REQ-24229-5.4.2.1.2-006"]
def notifyDialogs (eventOccurred : Bool) (dialogs : List String) : List String :=
  if eventOccurred then dialogs else []

/-- Every NOTIFY carries the full state: one registration element per identity known to the
user (with contacts of other users sharing it). -/
@[req "REQ-24229-5.4.2.1.2-008" "REQ-24229-5.4.2.1.2-013" "REQ-24229-5.4.2.1.2-014"
  "REQ-24229-5.4.2.1.2-022"]
def fullState (owned : List HssIdentity) (bindings : List ScscfBinding) :
    List (String × List String) :=
  (notifiable owned).map fun i =>
    (i.uri, (bindings.filter (·.impu == i.uri)).map (·.contact))

@[req "REQ-24229-5.4.1.5-009"]
theorem fullState_length (o : List HssIdentity) (b : List ScscfBinding) :
    (fullState o b).length = (notifiable o).length := by simp [fullState]

/-- An identity whose deregistration was already reported is left out. -/
@[req "REQ-24229-5.4.2.1.2-016"]
def omitReported (reported : List String) (elements : List (String × List String)) :
    List (String × List String) :=
  elements.filter fun e => !(e.2.isEmpty && reported.contains e.1)

/-- GRUUs of RFC 5628 are included for SIP URIs with an instance and no "bnc". -/
def includeGruus (hasInstance bnc : Bool) : Bool := hasInstance && !bnc

/-- The charging vector of a NOTIFY. -/
@[req "REQ-24229-5.4.2.1.2-018" "REQ-24229-5.4.2.1.2-020"]
def notifyVector (toAs : Bool) (network icid : String) : Header :=
  { name := "P-Charging-Vector"
    params := [pv "icid-value" icid,
      pv "orig-ioi" ((if toAs then "Type 3" else "Type 1") ++ network)] }

@[req "REQ-24229-5.4.2.1.2-019" "REQ-24229-5.4.2.1.2-021"]
theorem notifyVector_no_term (a : Bool) (n i : String) :
    (notifyVector a n i).hasParam "term-ioi" = false := rfl

@[req "REQ-24229-5.4.2.1.2-011" "REQ-24229-5.4.2.1.2-012" "REQ-24229-5.4.2.1.2-017"
  "REQ-24229-5.4.2.1.2-023"]
def regNotify (uri : String) (route : List String) (toAs : Bool) (network icid body : String)
    (allTerminated : Bool) : Msg :=
  { start := .request "NOTIFY" uri,
    headers := route.map (hdr "Route") ++ [hdr "Event" "reg", notifyVector toAs network icid] ++
      (if allTerminated then [hdr "Subscription-State" "terminated"] else []),
    bodies := [("application/reginfo+xml", body)] }

/-- When all contacts of a UE are gone its subscription is cancelled; only non-barred
identities are notified, and the "term-ioi" of a response is kept. -/
@[req "REQ-24229-5.4.2.1.2-024"]
def cancelSubscription (ueActiveContacts : Nat) : Bool := ueActiveContacts == 0

/-! ## Load-control subscriptions (clause 5.4.2.1A) -/

@[req "REQ-24229-5.4.2.1A-001" "REQ-24229-5.4.2.1A-003" "REQ-24229-5.4.2.1A-004"]
def loadControlSubscribe (policy otherNetwork ibcfRequired : Bool) (target ibcf : String)
    (expires : Nat) : Option Msg :=
  if policy then
    some { start := .request "SUBSCRIBE" target,
           headers := [hdr "Event" "load-control", hdr "Expires" (toString expires)] ++
             (if otherNetwork && ibcfRequired then [hdr "Route" ibcf] else []) }
  else none

@[req "REQ-24229-5.4.2.1A-005"]
def loadControlRefresh (initial : Nat) : Nat := refreshAfter initial

#guard subscribeAnswer false false .ownIdentity = 480
#guard subscribeAnswer false true .other = 403

/-- The response to a subscriber has a type 1 "term-ioi" and repeats "orig-ioi" and ICID. -/
@[req "REQ-24229-5.4.2.1.1-015"]
theorem subscribeResponseVector_type1 (who : Subscriber) (h : who ≠ .applicationServer)
    (o network icid : String) :
    (subscribeResponseVector who (some o) network icid).params =
      [pv "orig-ioi" o, pv "term-ioi" ("Type 1" ++ network), pv "icid-value" icid] := by
  simp [subscribeResponseVector, h]

/-- The full state has, for each identity, one contact per binding. -/
@[req "REQ-24229-5.4.2.1.2-001"]
theorem fullState_bindings (owned : List HssIdentity) (bindings : List ScscfBinding)
    (i : HssIdentity) (h : i ∈ notifiable owned) :
    (i.uri, (bindings.filter (·.impu == i.uri)).map (·.contact)) ∈
      fullState owned bindings := by
  simp only [fullState, List.mem_map]
  exact ⟨i, h, rfl⟩

/-- For a subscriber other than an application server, the vector of a response is the
received "orig-ioi", a type 1 "term-ioi" and the "icid-value". -/
@[req "REQ-24229-5.4.2.1.1-014"]
theorem subscribeResponseVector_owner (who : Subscriber) (h : who ≠ .applicationServer)
    (o : Option String) (n i : String) :
    (subscribeResponseVector who o n i).params =
      (o.map (pv "orig-ioi")).toList ++
        [pv "term-ioi" ("Type 1" ++ n), pv "icid-value" i] := by
  simp [subscribeResponseVector, h]

end FiveGLean.TS24229
