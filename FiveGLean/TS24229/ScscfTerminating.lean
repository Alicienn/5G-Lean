/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.ScscfOriginating

/-!
# TS 24.229 clause 5.4.3.3: requests terminated at the served user

Served user from the Request-URI, filter criteria, target set and forking, the Route built
from the Path values, restoration, responses and in-dialog requests.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## The served user and filter criteria -/

/-- For a request seen the first time the served user is the Request-URI (a temporary GRUU
maps to its identity); barred gets 404. -/
@[req "REQ-24229-5.4.3.3-005" "REQ-24229-5.4.3.3-006" "REQ-24229-5.4.3.3-007"]
def terminatingServedUser (gruuIdentity : Option String) (requestUri : String)
    (barred : String → Bool) : Nat ⊕ String :=
  let user := gruuIdentity.getD requestUri
  if barred user then .inl 404 else .inr user

theorem terminatingServedUser_barred (u : String) :
    terminatingServedUser none u (fun _ => true) = .inl 404 := rfl

/-- Priority and its latest value, as in the originating case. -/
@[req "REQ-24229-5.4.3.3-002"]
def terminatingPriority (stored received : Option String) : Option String :=
  adjustPriority stored received

/-- How a request returning from an AS with another Request-URI is handled. -/
inductive Retarget where
  /-- The same user: keep evaluating. -/
  | continue_
  /-- Stop the iFC and forward. -/
  | forward
  /-- Evaluate the originating iFC after retargeting. -/
  | originatingAfterRetarget
  deriving DecidableEq, Repr

/-- A match is an equal canonical form, GRUUs of the same or alias identity, or an alias; else
the operator decides. -/
@[req "REQ-24229-5.4.3.3-009" "REQ-24229-5.4.3.3-011" "REQ-24229-5.4.3.3-012"]
def retarget (equal sameGruuUser alias_ runOriginating : Bool) : Retarget :=
  if equal || sameGruuUser || alias_ then .continue_
  else if runOriginating then .originatingAfterRetarget else .forward

/-- Originating services after retargeting stop the evaluation of the current criteria. -/
@[req "REQ-24229-5.4.3.3-014"]
theorem retarget_originating : retarget false false false true = .originatingAfterRetarget := rfl

/-- Otherwise the request is forwarded on its Request-URI. -/
theorem retarget_forward : retarget false false false false = .forward := rfl

theorem retarget_same (a b : Bool) : retarget true a b false = .continue_ := by
  simp [retarget]

/-- The asserted service must be subscribed (else 403 by operator option), and an ICSI is
asserted when required. -/
@[req "REQ-24229-5.4.3.3-015"]
def subscribedService (asserted : Option String) (subscribed : List String) (reject : Bool) :
    Option Nat :=
  match asserted with
  | some s => if !subscribed.contains s && reject then some 403 else none
  | none => none

/-- The first matching criterion, with a temporary GRUU replaced by the public one, the AS on
top of Route and the served user in P-Served-User. -/
@[req "REQ-24229-5.4.3.3-018"]
def toTerminatingAs (c : FilterCriterion) (own served : String) (publicGruu : Option String)
    (requestUri : String) (m : Msg) : Msg :=
  let uri := publicGruu.getD requestUri
  let params := servedUserParams { c with sessionCase := "term" }
  let pservedUser : Header := { name := "P-Served-User", value := served, params := params }
  let headers := hdr "Route" c.asUri :: hdr "Route" own :: pservedUser :: m.headers
  { m with start := .request "INVITE" uri, headers := headers }

/-- The charging vector towards the AS: a type 3 "orig-ioi", no "term-ioi" and no
"transit-ioi". -/
@[req "REQ-24229-5.4.3.3-020" "REQ-24229-5.4.3.3-021" "REQ-24229-5.4.3.3-022"
  "REQ-24229-5.4.3.3-024"]
def terminatingToAs (network : String) (v : Header) : Header :=
  toApplicationServer true network v

@[req "REQ-24229-5.4.3.3-025"]
def terminatingRelayed (policy : Bool) (v : Header) : Option Header := relayedCharge policy v

/-- By local policy the own "fe-addr" is added towards the AS and in the forwarded request. -/
def terminatingFeIdentifier (own : Option String) (v : Header) : Header := addFeIdentifier own v

/-! ## Targets -/

/-- A registered contact with its preference. -/
structure Target where
  contact : String
  instanceId : Option String := none
  regId : Option Nat := none
  q : Nat := 0
  path : List String := []
  outbound : Bool := false
  deriving DecidableEq, Repr

/-- At most one contact per instance. -/
@[req "REQ-24229-5.4.3.3-029"]
def onePerInstance : List Target → List Target
  | [] => []
  | t :: rest =>
    t :: (onePerInstance rest).filter fun u => t.instanceId.isNone || u.instanceId != t.instanceId

/-- "no-fork": the contact with the highest qvalue; else all, preferred first. -/
@[req "REQ-24229-5.4.3.3-027"]
def chooseTargets (noFork : Bool) (targets : List Target) : List Target :=
  let best := targets.foldl (fun b t => match b with
    | none => some t
    | some x => if x.q < t.q then some t else some x) none
  if noFork then best.toList else targets

theorem chooseTargets_noFork_length (l : List Target) : (chooseTargets true l).length ≤ 1 := by
  simp only [chooseTargets, ite_true]
  cases l.foldl _ none <;> simp

/-- A 430 (Flow Failed) replaces the branch with the same instance and another "reg-id". -/
@[req "REQ-24229-5.4.3.3-030"]
def replaceFlowTarget (failed : Target) (all : List Target) : Option Target :=
  all.find? fun t => t.instanceId == failed.instanceId && t.regId != failed.regId

/-- The Route from the Path of the chosen binding; with loose routing and a binding without
RFC 5626 the target itself ends the Route. P-Served-User is removed towards the UE and no
Privacy value is removed. -/
def routeToTarget (looseRoute : Bool) (t : Target) : List String :=
  if looseRoute && !t.outbound then t.path ++ [t.contact] else t.path

/-- Record-routing: the operator decides towards a trusted AS, otherwise yes. -/
@[req "REQ-24229-5.4.3.3-032"]
def terminatingRecordRoute (toTrustedAs policy : Bool) : Bool := if toTrustedAs then policy
  else true

/-! ## Responses, restoration and unregistered users -/

/-- With HSS based P-CSCF restoration the S-CSCF answers 480 after a 404, after silence of a
P-CSCF serving a non-roaming user, or after a 408 or 504 carrying Restoration-Info
"noresponse" for a UE that did not register as "server". -/
@[req "REQ-24229-5.4.3.3-037"]
def onTerminatingFailure (hssRestoration icsServer noResponseInfo nonRoaming : Bool)
    (code : Option Nat) : Option Nat :=
  let lost := match code with
    | none => nonRoaming
    | some c => c == 404 || ((c == 408 || c == 504) && noResponseInfo && !icsServer)
  if hssRestoration && lost then some 480 else none

#guard onTerminatingFailure true false false true (some 408) == none
#guard onTerminatingFailure true false true true (some 504) == some 480
#guard onTerminatingFailure true true false false (some 404) == some 480
#guard onTerminatingFailure true false false false none == none

/-- The AS failure handling and the forwarding of its final response are those of the
originating case. -/
@[req "REQ-24229-5.4.3.3-040"]
def terminatingAsFailure (c : FilterCriterion) (answered : Bool) (code : Option Nat) :
    Option (Nat ⊕ Unit) := onAsFailure c answered code

/-- A response forwarded to an AS gets the received "orig-ioi" and a type 3 "term-ioi". -/
def responseToAs (network : String) (origIoi : Option String) (v : Header) : Header :=
  responseCharging true network origIoi v

/-- An unregistered served user or a PSI gets the steps of the registered case without
targets; when no AS remains, an error such as 480 is returned. A user assigned to another
S-CSCF gets 305 with its URI. -/
@[req "REQ-24229-5.4.3.3-047" "REQ-24229-5.4.3.3-048"]
def unregisteredAnswer (moreAs : Bool) : Option Nat := if moreAs then none else some 480

@[req "REQ-24229-5.4.3.3-049"]
def otherScscf (uri : String) : Msg :=
  { start := .response 305, headers := [hdr "Contact" uri] }

/-- A 1xx or 2xx to the initial request: Relayed-Charge removed unless to an AS, a type 2
"term-ioi", and no received identifiers. -/
@[req "REQ-24229-5.4.3.3-052" "REQ-24229-5.4.3.3-053" "REQ-24229-5.4.3.3-054"]
def finalCharging (network : String) (origIoi : Option String) (v : Header) : Header :=
  { v with params := (v.params.filter fun p =>
      p.name != "orig-ioi" && p.name != "term-ioi" && p.name != "transit-ioi") ++
    (origIoi.map (pv "orig-ioi")).toList ++ [pv "term-ioi" network] }

/-- A response to an initial request loses Relayed-Charge when the next hop is not an AS. -/
@[req "REQ-24229-5.4.3.3-050"]
def finalRelayed (nextIsAs : Bool) (m : Msg) : Msg :=
  if nextIsAs then m else m.remove "Relayed-Charge"

/-- Towards the originating user the access network information may stay, by local policy. -/
@[req "REQ-24229-5.4.3.3-060"]
def originatingUserAccessInfo (retain : Bool) (m : Msg) : Msg :=
  if retain then m else m.remove "P-Access-Network-Info"

@[req "REQ-24229-5.4.3.3-061" "REQ-24229-5.4.3.3-062"]
def gruuRoutingNeeded (recordRouteSaved validGruu : Bool) : Bool := recordRouteSaved && validGruu

/-- The alias of a tel URI is added for a non privileged sender. -/
@[req "REQ-24229-5.4.3.3-065" "REQ-24229-5.4.3.3-066"]
def responseAlias (privileged : Bool) (displayName : Option String) (number home : String) :
    Option String := if privileged then none else some (sipAlias displayName ("+" ++ number) home)

/-- The alias ends with "user=phone" and keeps the display name of the tel URI. -/
@[req "REQ-24229-5.4.3.3-057" "REQ-24229-5.4.3.3-058"]
theorem responseAlias_named (d n h : String) :
    responseAlias false (some d) n h =
      some (d ++ " <" ++ ("sip:" ++ ("+" ++ n) ++ "@" ++ h ++ ";user=phone") ++ ">") := rfl

/-- The added alias carries "user=phone". -/
@[req "REQ-24229-5.4.3.3-059" "REQ-24229-5.4.3.3-067"]
theorem responseAlias_userPhone (n h : String) :
    responseAlias false none n h =
      some ("sip:" ++ ("+" ++ n) ++ "@" ++ h ++ ";user=phone") := rfl

theorem responseAlias_privileged (d : Option String) (n h : String) :
    responseAlias true d n h = none := rfl

/-- "access-network-charging-info" is kept only towards a trusted AS. -/
@[req "REQ-24229-5.4.3.3-068" "REQ-24229-5.4.3.3-076" "REQ-24229-5.4.3.3-079"
  "REQ-24229-5.4.6.1.2-004"]
def accessChargingFor (trustedAs : Bool) (v : Header) : Header :=
  if trustedAs then v else forwardedCharging v

@[req "REQ-24229-5.4.3.3-071"]
def standaloneOk (toAs : Bool) (m : Msg) : Msg :=
  if toAs then m
  else { m with headers := m.headers.map fun h =>
    if h.name == "Feature-Caps" then
      { h with params := h.params.filter (·.name != "+g.3gpp.registration-token") }
    else h }

private def tokenCaps : Header :=
  { name := "Feature-Caps", params := [flag "a", pv "+g.3gpp.registration-token" "t"] }

#guard ((standaloneOk false { start := .response 200, headers := [tokenCaps] }).headers.map
  (·.params.map (·.name))) == [["a"]]

/-! ## Requests within a dialog towards the served user -/

/-- A dialog with GRUU routing needs that GRUU in the Request-URI (else 400), and a target:
480 when none can be selected. -/
def dialogTarget (gruu : Option String) (requestUri : String) (contact : Option String) :
    Nat ⊕ String :=
  match gruu with
  | some g =>
    if requestUri != g then .inl 400
    else match contact with
      | some c => .inr c
      | none => .inl 480
  | none => .inr requestUri

theorem dialogTarget_wrong_gruu (g u : String) (c : Option String) (h : u ≠ g) :
    dialogTarget (some g) u c = .inl 400 := by
  simp [dialogTarget, h]

#guard terminatingServedUser none "a" (fun _ => false) = .inr "a"
#guard retarget false false false false = .forward

/-! ## Own Route entry and charging of the incoming side -/

/-- Before forwarding, the S-CSCF takes its own URI off the top of Route. -/
@[req "REQ-24229-5.4.3.3-081" "REQ-24229-5.4.3.3-085" "REQ-24229-5.4.3.3-087"]
theorem terminating_pops_own_route (own : String) (rest : List String) :
    popOwnRoute own (own :: rest) = rest := by
  simp [popOwnRoute]

/-- The stored and the forwarded charging vector of an incoming request: identifiers of the
other side are kept back from an entity that is not an AS, which gets a type 1 "orig-ioi". -/
def terminatingInbound (nextIsAs : Bool) (network : String) (v : Header) :
    Option String × Header :=
  (v.paramValue? "orig-ioi",
    if nextIsAs then v
    else { v with params := (v.params.filter fun p =>
        p.name != "orig-ioi" && p.name != "term-ioi" && p.name != "transit-ioi") ++
      [pv "orig-ioi" ("Type 1" ++ network)] })

@[req "REQ-24229-5.4.3.3-082"]
theorem terminatingInbound_stores (a : Bool) (n : String) (v : Header) :
    (terminatingInbound a n v).1 = v.paramValue? "orig-ioi" := rfl

@[req "REQ-24229-5.4.3.3-084"]
theorem terminatingInbound_to_ue (n : String) (v : Header) :
    (∀ p ∈ (terminatingInbound false n v).2.params,
        p.name ≠ "term-ioi" ∧ p.name ≠ "transit-ioi") ∧
      pv "orig-ioi" ("Type 1" ++ n) ∈ (terminatingInbound false n v).2.params := by
  refine ⟨fun p hp => ?_, by simp [terminatingInbound]⟩
  simp only [terminatingInbound, Bool.false_eq_true, ite_false, List.mem_append,
    List.mem_filter, List.mem_singleton] at hp
  rcases hp with ⟨_, h⟩ | rfl
  · simp only [Bool.and_eq_true, bne_iff_ne] at h
    exact ⟨h.1.2, h.2⟩
  · simp [pv]

/-- The S-CSCF puts itself in Record-Route of a dialog. -/
@[req "REQ-24229-5.4.3.3-086" "REQ-24229-5.4.3.2-072" "REQ-24229-5.4.3.2-074"
  "REQ-24229-5.4.3.3-034"]
def addOwnRecordRoute (own : String) (m : Msg) : Msg :=
  { m with headers := hdr "Record-Route" own :: m.headers }

/-- Towards an AS outside the trust domain the access charging information is removed. -/
@[req "REQ-24229-5.4.6.1.3-004"]
theorem accessChargingFor_untrusted (v : Header) :
    (accessChargingFor false v).hasParam "access-network-charging-info" = false :=
  forwardedCharging_clean v

end FiveGLean.TS24229
