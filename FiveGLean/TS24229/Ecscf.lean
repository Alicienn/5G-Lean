/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clause 5.11: the E-CSCF

Emergency request routing to a PSAP, directly, through IBCF or BGCF, or through an LRF,
privacy towards the PSAP, and current location discovery over dialog and presence events.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## General (clause 5.11.1) -/

/-- How a PSAP is reached. -/
inductive PsapKind where
  | ims
  | otherNetwork
  | pstn
  deriving DecidableEq, Repr

/-- The PSAP may be directly connected, in another network or behind the PSTN, and the
E-CSCF may ignore the domain responsibility rule of RFC 3261. -/
@[req "REQ-24229-5.11.1-001" "REQ-24229-5.11.1-002" "REQ-24229-5.11.1-003"]
def psapViaBgcf : PsapKind → Bool
  | .pstn => true
  | _ => false

/-- With privacy requested and allowed, the privacy service removes the location body and the
Geolocation header fields. -/
@[req "REQ-24229-5.11.1-004" "REQ-24229-5.11.1-005" "REQ-24229-5.11.1-006"]
def ecscfPrivacy (requested allowed : Bool) (m : Msg) : Msg :=
  if requested && allowed then
    let m := (m.remove "Geolocation").remove "Geolocation-Routing"
    { m with bodies := m.bodies.filter (·.1 != "application/pidf+xml") }
  else m

theorem ecscfPrivacy_no_location (m : Msg) :
    (ecscfPrivacy true true m).has "Geolocation-Routing" = false := by
  simp only [ecscfPrivacy, Bool.and_self, ↓reduceIte]
  exact Msg.remove_has _ _

@[req "REQ-24229-5.11.1-007"]
def ecscfMustLog (policy : Bool) (m : Msg) : Bool :=
  policy && m.headers.any fun h => h.name == "Session-ID" && h.hasParam "logme"

@[req "REQ-24229-5.11.1-008"]
def ecscfResponseSource (policy : Bool) (feParam : String) (m : Msg) : Msg :=
  let source : Header :=
    { name := "Response-Source", params := [pv "fe" ("urn:3gpp:fe:e-cscf" ++ feParam)] }
  if policy then m.add [source] else m

/-! ## UE originating case (clause 5.11.2) -/

/-- An emergency URN or number is needed, else 403. -/
@[req "REQ-24229-5.11.2-002" "REQ-24229-5.11.2-009"]
def ecscfAdmit (sosUrn emergencyNumber : Bool) : Option Nat :=
  if sosUrn || emergencyNumber then none else some 403

/-- With an E-CSCF URI on top and an instance ID (IMEI, or MEID) and policy, the request goes
to the EATF. -/
@[req "REQ-24229-5.11.2-003" "REQ-24229-5.11.2-004"]
def goesToEatf (topIsEcscf imeiOrMeid policy : Bool) : Bool := topIsEcscf && imeiOrMeid && policy

/-- The next hop of the E-CSCF. -/
inductive NextHop where
  | psap
  | ibcf
  | bgcf
  | eatf
  | lrf
  deriving DecidableEq, Repr

/-- Charging fields towards each next hop: a PSAP gets none, an IBCF or BGCF a type 2
"orig-ioi", the EATF and the LRF a type 3 one; no "term-ioi". -/
def ecscfVector (hop : NextHop) (network icid : String) : Option Header :=
  let v (t : String) : Header :=
    { name := "P-Charging-Vector",
      params := [pv "icid-value" icid, pv "orig-ioi" (t ++ network)] }
  match hop with
  | .psap => none
  | .ibcf | .bgcf => some (v "Type2")
  | .eatf | .lrf => some (v "Type3")

@[req "REQ-24229-5.11.2-005" "REQ-24229-5.11.2-007"]
theorem ecscfVector_type (n i : String) :
    (ecscfVector .eatf n i).map (fun v => v.paramValue? "orig-ioi") = some (some ("Type3" ++ n)) ∧
    (ecscfVector .bgcf n i).map (fun v => v.paramValue? "orig-ioi") = some (some ("Type2" ++ n))
    := ⟨rfl, rfl⟩

@[req "REQ-24229-5.11.2-006" "REQ-24229-5.11.2-008"]
theorem ecscfVector_noTerm (h : NextHop) (n i : String) :
    ∀ v ∈ ecscfVector h n i, v.hasParam "term-ioi" = false := by
  intro v hv
  cases h <;> simp [ecscfVector] at hv <;> subst hv <;>
    simp [Header.hasParam, Header.param?, pv]

/-- The geolocation is used for routing only if Geolocation-Routing allows it. -/
def usesGeolocation (routing : Option String) : Bool := routing == some "yes"

/-- Routing of the request: an IMS PSAP on the Route, a PSTN one through the BGCF with a tel
Request-URI, an IBCF in front when interconnect functions are needed. -/
@[req "REQ-24229-5.11.2-001"]
def routePsap (kind : PsapKind) (psap bgcf tel : String) (ibcf : Option String) (m : Msg) :
    Msg × Option String :=
  let top := match kind with
    | .pstn => hdr "Route" bgcf
    | _ => hdr "Route" psap
  let routes := (ibcf.map fun i => [hdr "Route" i]).getD [] ++ [top]
  ({ m with headers := routes ++ m.headers },
    if kind = .pstn then some tel else none)

theorem routePsap_pstn (p b t : String) (i : Option String) (m : Msg) :
    (routePsap .pstn p b t i m).2 = some t := rfl

/-- Responses: the received access network charging information is stored and retained, saved
values may be reinserted, and received IOIs are replaced by the stored type 2 ones. -/
@[req "REQ-24229-5.11.2-010" "REQ-24229-5.11.2-011" "REQ-24229-5.11.2-012"
  "REQ-24229-5.11.2-013"]
def ecscfResponseVector (accessInfo storedOrig : Option String) (network : String) : Header :=
  { name := "P-Charging-Vector",
    params := (accessInfo.map fun a => [pv "access-network-charging-info" a]).getD [] ++
      (storedOrig.map fun o => [pv "orig-ioi" o]).getD [] ++
      [pv "term-ioi" ("Type2" ++ network)] }

/-- "fe-addr" by policy; the asserted identity of responses is the emergency number as a tel
URI; "term-ioi" of responses is stored. -/
@[req "REQ-24229-5.11.2-014"]
def ecscfFeAddr (policy : Bool) (own : String) : List Param :=
  if policy then [pv "fe-identifier" ("fe-addr=" ++ own)] else []

@[req "REQ-24229-5.11.2-015"]
def emergencyAssert (number : String) (m : Msg) : Msg :=
  ((m.remove "P-Preferred-Identity").remove "P-Asserted-Identity").add
    [hdr "P-Asserted-Identity" ("tel:" ++ number)]

@[req "REQ-24229-5.11.2-016"]
def ecscfStoreTerm (v : Header) : Option String × Header :=
  (v.paramValue? "term-ioi",
    { v with params := v.params.filter fun p => p.name != "term-ioi" && p.name != "orig-ioi" })

/-- Session refresh by RFC 4028 clause 8. -/
@[req "REQ-24229-5.11.2-017" "REQ-24229-5.11.2-018"]
def ecscfSessionRefresh (needed : Bool) : Option String :=
  if needed then some "RFC 4028 clause 8" else none

/-- When the UE offered current location discovery, the 2xx allows PUBLISH and the presence
event. -/
@[req "REQ-24229-5.11.2-019" "REQ-24229-5.11.2-020"]
def discoveryAllow (supported recvInfo accept : Bool) : List Header :=
  if supported && recvInfo && accept then
    [hdr "Allow" "PUBLISH", hdr "Allow-Events" "presence"] else []

/-! ## Use of an LRF (clause 5.11.3) -/

/-- Emergency requests go to the LRF with a type 3 "orig-ioi" when the operator uses one. -/
@[req "REQ-24229-5.11.3-001" "REQ-24229-5.11.3-002" "REQ-24229-5.11.3-003"
  "REQ-24229-5.11.3-004"]
def toLrf (useLrf : Bool) (lrf network icid : String) (m : Msg) : Msg :=
  match ecscfVector .lrf network icid with
  | some v => if useLrf then (routeViaLrf lrf m).add [v] else m
  | none => m
where
  routeViaLrf (lrf : String) (m : Msg) : Msg := { m with headers := hdr "Route" lrf :: m.headers }

@[req "REQ-24229-5.11.3-005" "REQ-24229-5.11.3-006"]
theorem toLrf_unused (l n i : String) (m : Msg) : toLrf false l n i m = m := by
  simp [toLrf, ecscfVector]

/-- A 3xx from the LRF gives the PSAP: its URI goes on the Route (IMS) or in the Request-URI
(PSTN). -/
@[req "REQ-24229-5.11.3-007" "REQ-24229-5.11.3-008" "REQ-24229-5.11.3-009"]
def psapFromContacts (contacts : List String) : Option String := contacts.head?

/-- A location by reference of the 3xx becomes a Geolocation header field if policy allows. -/
@[req "REQ-24229-5.11.3-010"]
def lrfGeolocation (policy : Bool) (url : Option String) : List Header :=
  if policy then (url.map fun u => [hdr "Geolocation" u]).getD [] else []

/-- After a timeout or a 4xx/5xx the next Contact URI is tried, else a configured default;
6xx is handled by RFC 3261. The default is also used when the LRF does not answer. -/
@[req "REQ-24229-5.11.3-011" "REQ-24229-5.11.3-012" "REQ-24229-5.11.3-014"]
def nextPsap (tried contacts : List String) (default_ : String) : String :=
  (contacts.find? fun c => !tried.contains c).getD default_

theorem nextPsap_exhausted (c : List String) (d : String) : nextPsap c c d = d := by
  unfold nextPsap
  have : c.find? (fun x => !c.contains x) = none := by simp
  rw [this]
  rfl

@[req "REQ-24229-5.11.3-013"]
def lrfResponse (v : Header) : Option String × Header := ecscfStoreTerm v

/-! ## Current location discovery (clauses 5.11.4 and 5.11.5) -/

/-- Only the LRFs of the operator may subscribe, others get an error. -/
@[req "REQ-24229-5.11.4.1-001" "REQ-24229-5.11.4.1-002" "REQ-24229-5.11.4.1-003"
  "REQ-24229-5.11.4.1-004"]
def authorisedSubscriber (ownLrfs : List String) (requester : String) : Option Nat :=
  if ownLrfs.contains requester then none else some 403

/-- The 200 (OK): no longer expiry than asked and a type 3 "term-ioi" with the stored values. -/
@[req "REQ-24229-5.11.4.1-005" "REQ-24229-5.11.4.1-006" "REQ-24229-5.11.4.1-007"
  "REQ-24229-5.11.4.1-008"]
def ecscfSubscribeOk (requested limit : Nat) (orig icid : Option String) (network : String) : Msg :=
  let v : Header :=
    { name := "P-Charging-Vector",
      params := (orig.map fun o => [pv "orig-ioi" o]).getD [] ++
        [pv "term-ioi" ("Type3" ++ network)] ++
        (icid.map fun i => [pv "icid-value" i]).getD [] }
  { start := .response 200, headers := [hdr "Expires" (toString (min requested limit)), v] }

@[req "REQ-24229-5.11.4.1-009" "REQ-24229-5.11.4.1-010" "REQ-24229-5.11.4.1-011"]
def acceptRefresh : Nat := 200

/-- A NOTIFY of the dialog or presence event: type 3 "orig-ioi", no "term-ioi". -/
def ecscfNotify (target event icid network : String) (body : List (String × String))
    (final : Bool) : Msg :=
  let v : Header :=
    { name := "P-Charging-Vector",
      params := [pv "icid-value" icid, pv "orig-ioi" ("Type3" ++ network)] }
  { start := .request "NOTIFY" target,
    headers := [hdr "Event" event, hdr "Subscription-State"
      (if final then "terminated" else "active"), v],
    bodies := body }

@[req "REQ-24229-5.11.4.2-001" "REQ-24229-5.11.4.2-002" "REQ-24229-5.11.4.2-003"
  "REQ-24229-5.11.4.2-004"]
def dialogNotify (target icid network : String) (dialogs : List String) (specific : Bool) : Msg :=
  ecscfNotify target "dialog" icid network
    [("application/dialog-info+xml", ",".intercalate dialogs)] (specific && dialogs.isEmpty)

@[req "REQ-24229-5.11.4.2-005" "REQ-24229-5.11.4.2-006" "REQ-24229-5.11.4.2-007"
  "REQ-24229-5.11.4.2-008"]
theorem ecscfNotify_shape (t e i n : String) (b : List (String × String)) :
    (ecscfNotify t e i n b true).has "Subscription-State" = true ∧
    ∀ h ∈ (ecscfNotify t e i n b true).headers, h.hasParam "term-ioi" = false := by
  refine ⟨rfl, ?_⟩
  intro h hh
  simp only [ecscfNotify, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl <;> simp [Header.hasParam, Header.param?, hdr, pv]

@[req "REQ-24229-5.11.4.2-009" "REQ-24229-5.11.4.4-011"]
def storeNotifyTerm (v : Header) : Option String := v.paramValue? "term-ioi"

/-- Admission of a presence subscription of an LRF for an emergency call. -/
@[req "REQ-24229-5.11.4.3-001" "REQ-24229-5.11.4.3-002" "REQ-24229-5.11.4.3-003"
  "REQ-24229-5.11.4.3-004"]
def presenceAdmit (authorised : Bool) (dialogs : List (String × String))
    (callId remoteTag : String) (recvInfo accept : Bool) : Option Nat :=
  if !authorised then some 403
  else if !dialogs.contains (callId, remoteTag) then some 481
  else if !(recvInfo && accept) then some 488
  else none

@[req "REQ-24229-5.11.4.3-005" "REQ-24229-5.11.4.3-006" "REQ-24229-5.11.4.3-007"]
theorem presenceAdmit_unknown (c t : String) (r a : Bool) :
    presenceAdmit true [] c t r a = some 481 := rfl

/-- The 200 (OK) of the presence subscription, linked to the emergency dialog; the location is
asked once for Expires 0, else continuously. -/
@[req "REQ-24229-5.11.4.3-008" "REQ-24229-5.11.4.3-009" "REQ-24229-5.11.4.3-010"
  "REQ-24229-5.11.4.3-011"]
def presenceOk (requested limit : Nat) (orig icid : Option String) (network : String) : Msg :=
  ecscfSubscribeOk requested limit orig icid network

/-- "Expires" is the requested value or a smaller one, and the charging vector echoes the
received "orig-ioi" and "icid-value" with a type 3 "term-ioi". -/
@[req "REQ-24229-5.11.4.3-012" "REQ-24229-5.11.4.3-013" "REQ-24229-5.11.4.3-014"]
theorem presenceOk_headers (r l : Nat) (o i n : String) :
    ∃ e ≤ r, (presenceOk r l (some o) (some i) n).headers =
      [hdr "Expires" (toString e),
       { name := "P-Charging-Vector",
         params := [pv "orig-ioi" o, pv "term-ioi" ("Type3" ++ n), pv "icid-value" i] }] :=
  ⟨min r l, Nat.min_le_left _ _, rfl⟩

/-- The dialog of the subscription is associated with that of the emergency call. -/
def associateSubscription (links : List (String × String)) (subscription call : String) :
    List (String × String) := (subscription, call) :: links

@[req "REQ-24229-5.11.4.3-015"]
theorem associateSubscription_lookup (l : List (String × String)) (s c : String) :
    (associateSubscription l s c).lookup s = some c := by
  simp [associateSubscription]

/-- What the E-CSCF asks the UE to do about its location. -/
inductive LocationRequest where
  | once
  | start
  | stop
  deriving DecidableEq, Repr

def locationRequestFor (expires : Nat) : LocationRequest :=
  if expires == 0 then .once else .start

@[req "REQ-24229-5.11.4.3-016" "REQ-24229-5.11.4.3-017" "REQ-24229-5.11.4.3-018"
  "REQ-24229-5.11.4.3-019"]
theorem locationRequest_cases (n : Nat) :
    locationRequestFor 0 = .once ∧ (0 < n → locationRequestFor n = .start) := by
  refine ⟨rfl, fun h => ?_⟩
  have : n ≠ 0 := by omega
  simp [locationRequestFor, this]

/-- Refreshes and unsubscriptions are accepted; an unsubscription stops the location
sending if the call still exists. -/
@[req "REQ-24229-5.11.4.3-020" "REQ-24229-5.11.4.3-021" "REQ-24229-5.11.4.3-022"]
def onUnsubscribe (callExists : Bool) : Nat × Option LocationRequest :=
  (200, if callExists then some .stop else none)

/-- A PUBLISH in the emergency dialog is turned into a NOTIFY with its PIDF body and access
network information; the end of the dialog ends the subscription. -/
@[req "REQ-24229-5.11.4.4-001" "REQ-24229-5.11.4.4-002" "REQ-24229-5.11.4.4-003"
  "REQ-24229-5.11.5.3-001"]
def onPublish (target icid network : String) (publish : Msg) : Msg :=
  let n := ecscfNotify target "presence" icid network
    (publish.bodies.filter (·.1 == "application/pidf+xml")) false
  n.add (publish.all "P-Access-Network-Info")

@[req "REQ-24229-5.11.4.4-004" "REQ-24229-5.11.4.4-007" "REQ-24229-5.11.4.4-008"
  "REQ-24229-5.11.4.4-009"]
def presenceTerminated (target icid network : String) : Msg :=
  ecscfNotify target "presence" icid network [] true

@[req "REQ-24229-5.11.4.4-005" "REQ-24229-5.11.4.4-006" "REQ-24229-5.11.4.4-010"]
theorem presenceTerminated_noTerm (t i n : String) :
    ∀ h ∈ (presenceTerminated t i n).headers, h.hasParam "term-ioi" = false :=
  (ecscfNotify_shape t "presence" i n []).2

/-- The in-dialog INFO asking for the location. -/
@[req "REQ-24229-5.11.5.2-001" "REQ-24229-5.11.5.2-002" "REQ-24229-5.11.5.2-003"]
def locationInfo (uri : String) (r : LocationRequest) : Msg :=
  { start := .request "INFO" uri,
    headers := [hdr "Info-Package" "g.3gpp.current-location-discovery"],
    bodies := [("application/vnd.3gpp.current-location-discovery+xml",
      match r with | .once => "once" | .start => "start" | .stop => "stop")] }

#guard ecscfAdmit false false = some 403
#guard locationRequestFor 0 = .once

/-! ## Location in the Contact of the 300 (Multiple Choices) response (clause 5.12.2) -/

/-- The location the LRF hands to the PSAP: by reference, or by value as a content identifier,
the body of the received request and the PIDF location object. -/
inductive LrfLocation where
  | byReference (uri : String)
  | byValue (contentId requestBody pidf : String)
  deriving DecidableEq, Repr

/-- The header fields encoded in the URI of a Contact. `multipart` builds and escapes the
multipart/mixed body from its parts. -/
def lrfUriHeaders (multipart : List String → String) : LrfLocation → List Header
  | .byReference u => [hdr "Geolocation-Routing" "yes", hdr "Geolocation" u]
  | .byValue cid body pidf =>
    [hdr "Geolocation-Routing" "yes", hdr "Geolocation" ("<cid:" ++ cid ++ ">"),
     hdr "body" (multipart [body, pidf]), hdr "Content-Type" "multipart/mixed"]

@[req "REQ-24229-5.12.2-014" "REQ-24229-5.12.2-015"]
theorem lrfUriHeaders_reference (mp : List String → String) (u : String) :
    lrfUriHeaders mp (.byReference u) =
      [hdr "Geolocation-Routing" "yes", hdr "Geolocation" u] := rfl

@[req "REQ-24229-5.12.2-016" "REQ-24229-5.12.2-017"]
theorem lrfUriHeaders_value (mp : List String → String) (c b p : String) :
    [hdr "Geolocation-Routing" "yes", hdr "Geolocation" ("<cid:" ++ c ++ ">")] <+:
      lrfUriHeaders mp (.byValue c b p) := ⟨_, rfl⟩

@[req "REQ-24229-5.12.2-018" "REQ-24229-5.12.2-019" "REQ-24229-5.12.2-020"]
theorem lrfUriHeaders_body (mp : List String → String) (c b p : String) :
    hdr "body" (mp [b, p]) ∈ lrfUriHeaders mp (.byValue c b p) ∧
      hdr "Content-Type" "multipart/mixed" ∈ lrfUriHeaders mp (.byValue c b p) := by
  simp [lrfUriHeaders]

/-! ## When the EATF is put in the path -/

/-- The E-CSCF URI on top of the route, an equipment identifier in Contact and an operator
policy. -/
def eatfApplies (ecscfRoute equipmentInstance policy : Bool) : Bool :=
  ecscfRoute && equipmentInstance && policy

@[req "REQ-24229-5.11.2-021" "REQ-24229-5.11.2-022"]
theorem eatfApplies_iff (r e p : Bool) :
    eatfApplies r e p = true ↔ r = true ∧ e = true ∧ p = true := by
  simp [eatfApplies, and_assoc]

/-- Header fields of the URI in the selected Contact replace or add to those of the request
only for the names the operator allows. -/
def applyUriHeaders (allowed : List String) (uriHeaders : List Header) (m : Msg) : Msg :=
  let taken := uriHeaders.filter fun h => allowed.contains h.name
  { m with headers :=
      taken ++ m.headers.filter fun h => !taken.any (·.name == h.name) }

@[req "REQ-24229-5.11.3-015"]
theorem applyUriHeaders_policy (allowed : List String) (us : List Header) (m : Msg) :
    ∀ h ∈ (applyUriHeaders allowed us m).headers, h ∈ m.headers ∨ h.name ∈ allowed := by
  intro h hh
  simp only [applyUriHeaders, List.mem_append, List.mem_filter] at hh
  rcases hh with ⟨_, ha⟩ | ⟨hm, _⟩
  · exact .inr (by simpa using ha)
  · exact .inl hm

end FiveGLean.TS24229
