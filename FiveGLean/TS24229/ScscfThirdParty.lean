/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.ScscfDeregister

/-!
# TS 24.229 clauses 5.4.1.6 to 5.4.1.8: re-authentication, third-party registration, profiles

Network-initiated re-authentication, the third-party REGISTER requests sent to application
servers with their bodies, and service profile updates.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Network-initiated re-authentication (clause 5.4.1.6) -/

/-- A contact element of the NOTIFY that asks for re-authentication. -/
structure ShortenedContact where
  uri : String
  aor : String
  state : String := "active"
  event : String := "shortened"
  expires : Nat
  deriving DecidableEq, Repr

/-- Every contact of every non-barred identity, active, with the event "shortened" and the
operator defined lifetime. -/
@[req "REQ-24229-5.4.1.6-006" "REQ-24229-5.4.1.6-007" "REQ-24229-5.4.1.6-011"
  "REQ-24229-5.4.1.6-015"]
def shortened (identities : List HssIdentity) (contacts : List String) (expires : Nat) :
    List ShortenedContact :=
  (notifiable identities).flatMap fun i =>
    contacts.map fun c => { uri := c, aor := i.uri, expires := expires }

@[req "REQ-24229-5.4.1.6-009" "REQ-24229-5.4.1.6-010"]
theorem shortened_events (i : List HssIdentity) (c : List String) (e : Nat) :
    ∀ x ∈ shortened i c e, x.state = "active" ∧ x.event = "shortened" ∧ x.expires = e := by
  intro x hx
  obtain ⟨id, _, h⟩ := List.mem_flatMap.mp hx
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, rfl, rfl⟩

/-- The NOTIFY goes to the saved route with the icid of the subscription and no
"term-ioi"; the registration lifetimes are shortened so that the user can re-authenticate. -/
@[req "REQ-24229-5.4.1.6-004" "REQ-24229-5.4.1.6-005" "REQ-24229-5.4.1.6-012"
  "REQ-24229-5.4.1.6-017"]
def reauthNotify (uri : String) (route : List String) (icid network body : String) : Msg :=
  deregistrationNotify uri route icid network body false

def shortenLifetime (now value : Nat) (b : ScscfBinding) : ScscfBinding :=
  { b with expiresAt := min b.expiresAt (now + value) }

theorem shortenLifetime_le (n v : Nat) (b : ScscfBinding) :
    (shortenLifetime n v b).expiresAt ≤ n + v := Nat.min_le_right _ _

/-! ## Third-party REGISTER (clause 5.4.1.7) -/

/-- The Filter Criteria of an application server for the REGISTER event. -/
structure RegisterTrigger where
  asUri : String
  serviceInfo : Option String := none
  includeRequest : Bool := false
  includeResponse : Bool := false
  trustDomain : Bool := true
  sameOperator : Bool := true
  /-- Default handling "SESSION_TERMINATED". -/
  terminateOnFailure : Bool := false
  deriving DecidableEq, Repr

/-- What the S-CSCF keeps from the registration for its third-party requests. -/
structure RegistrationData where
  scscfUri : String
  publicId : String
  granted : Nat
  icid : String
  network : String
  accessInfo : Option Header := none
  visited : Option Header := none
  chargingAddresses : List String := []
  userDatabase : Option String := none
  homeNetwork : Bool := true
  registrationToken : Option String := none
  deriving DecidableEq, Repr

/-- The kind of registration behind the request. -/
inductive RegisterEvent where
  | registration | deregistration
  deriving DecidableEq, Repr

/-- The header fields of a third-party REGISTER. -/
@[req "REQ-24229-5.4.1.7-004" "REQ-24229-5.4.1.7-005" "REQ-24229-5.4.1.7-006"
  "REQ-24229-5.4.1.7-009"]
def thirdPartyRegister (e : RegisterEvent) (t : RegisterTrigger) (d : RegistrationData) :
    Msg :=
  let contact : Header :=
    { name := "Contact", value := d.scscfUri
      params := (d.registrationToken.map (pv "+g.3gpp.registration-token")).toList }
  let vector : Header :=
    { name := "P-Charging-Vector"
      params := [pv "icid-value" d.icid, pv "orig-ioi" ("Type 3" ++ d.network)] }
  let access := if t.trustDomain then d.accessInfo.toList ++ d.visited.toList else []
  { start := .request "REGISTER" t.asUri,
    headers := [hdr "From" d.scscfUri, hdr "To" d.publicId, contact,
        hdr "Expires" (toString (if e = .registration then d.granted else 0))] ++ access ++
      (if e = .registration then
        vector :: (if d.homeNetwork then
          d.chargingAddresses.map (hdr "P-Charging-Function-Addresses") else [])
       else []) ++
      (if t.sameOperator then (d.userDatabase.map (hdr "P-User-Database")).toList else []) }

/-- The expiry of the third-party REGISTER is that of the 200 (OK), or zero when
deregistering. -/
@[req "REQ-24229-5.4.1.7-010" "REQ-24229-5.4.1.7-011"]
theorem thirdParty_expires (t : RegisterTrigger) (d : RegistrationData) :
    hdr "Expires" (toString d.granted) ∈ (thirdPartyRegister .registration t d).headers ∧
      hdr "Expires" "0" ∈ (thirdPartyRegister .deregistration t d).headers := by
  refine ⟨by simp [thirdPartyRegister], ?_⟩
  have h0 : toString
      (if RegisterEvent.deregistration = .registration then d.granted else 0) = "0" := by
    simp [toString, Nat.repr, Nat.toDigits, Nat.toDigitsCore, Nat.digitChar]
  simp only [thirdPartyRegister, h0]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))))

/-- Access network information only to the trust domain, and never in a response. -/
@[req "REQ-24229-5.4.1.7-002"]
def stripForUntrusted (trust : Bool) (m : Msg) : Msg :=
  if trust then m else (m.remove "P-Access-Network-Info").remove "P-Visited-Network-ID"

/-- The body for HSS provided data, the incoming request and response. -/
@[req "REQ-24229-5.4.1.7-012" "REQ-24229-5.4.1.7-013" "REQ-24229-5.4.1.7A-004"
  "REQ-24229-5.4.1.7A-012"]
def registerBodies (e : RegisterEvent) (t : RegisterTrigger) (request response : String) :
    List (String × String) :=
  if e = .deregistration then []
  else
    (t.serviceInfo.map fun s => ("application/3gpp-ims+xml",
      "<ims-3gpp version=\"1\"><service-info>" ++ s ++ "</service-info></ims-3gpp>")).toList ++
    (if t.includeRequest then [("message/sip", request)] else []) ++
    (if t.includeResponse then [("message/sip", response)] else [])

/-- The Content-Type: the single body's type, or "multipart/mixed" when there are several. -/
@[req "REQ-24229-5.4.1.7A-011"]
def contentType (bodies : List (String × String)) : Option String :=
  match bodies with
  | [] => none
  | [b] => some b.1
  | _ => some "multipart/mixed"

@[req "REQ-24229-5.4.1.7A-003"]
theorem registerBodies_service (t : RegisterTrigger) (q p s : String)
    (h : t.serviceInfo = some s) :
    (registerBodies .registration t q p).head?.map (·.1) = some "application/3gpp-ims+xml" := by
  simp [registerBodies, h]

@[req "REQ-24229-5.4.1.7A-005" "REQ-24229-5.4.1.7A-007" "REQ-24229-5.4.1.7A-008"
  "REQ-24229-5.4.1.7A-009"]
theorem registerBodies_sip (t : RegisterTrigger) (q p : String) (h : t.serviceInfo = none)
    (hq : t.includeRequest = true) (hp : t.includeResponse = true) :
    registerBodies .registration t q p = [("message/sip", q), ("message/sip", p)] := by
  simp [registerBodies, h, hq, hp]

@[req "REQ-24229-5.4.1.7A-006"]
theorem contentType_single (b : String × String) : contentType [b] = some b.1 := rfl

/-- The token, the same until deregistration, names this registration. -/
@[req "REQ-24229-5.4.1.7-019"]
def registrationTokenFor (supported : Bool) (current new : Option String) : Option String :=
  if supported then current.or new else none

theorem registrationToken_stable (t : String) (n : Option String) :
    registrationTokenFor true (some t) n = some t := rfl

/-- Later third-party requests go to the stored AS address; the "term-ioi" of a response is
kept. -/
@[req "REQ-24229-5.4.1.7-020"]
def asDestination (stored : Option String) (asUri : String) : String := stored.getD asUri

/-- A missing response, 408 or 5xx deregisters only with "SESSION_TERMINATED". -/
def deregisterOnFailure (t : RegisterTrigger) (code : Option Nat) : Bool :=
  t.terminateOnFailure &&
    (match code with
      | none => true
      | some c => c == 408 || (500 ≤ c && c < 600))

/-! ## Service profile updates (clause 5.4.1.8) -/

/-- The list of registered non-barred identities after a profile change, with the sessions
to release first. -/
def updateIdentities (registered added removed : List String) : List String :=
  (registered.filter (!removed.contains ·)) ++ added

#guard contentType [("a", "x"), ("b", "y")] = some "multipart/mixed"
#guard deregisterOnFailure { asUri := "as" } none = false

/-! ## Synchronising after a service profile change -/

/-- How the UE and the IM CN entities learn of the change. -/
inductive ProfileSync where
  | notifySubscribers
  /-- Reject a request of the UE with 504, saying restoration is supported. -/
  | rejectWithRestoration
  | shortenRegistration (seconds : Nat)
  deriving DecidableEq, Repr

/-- Notification by default; else the UE is made to register again, by rejection or by a
shorter lifetime as the operator configures. -/
def profileSync (byNotify rejectConfigured : Bool) (shortened : Nat) : ProfileSync :=
  if byNotify then .notifySubscribers
  else if rejectConfigured then .rejectWithRestoration
  else .shortenRegistration shortened

@[req "REQ-24229-5.4.1.8-003" "REQ-24229-5.4.1.8-004"]
theorem profileSync_options (n : Nat) :
    profileSync true false n = .notifySubscribers ∧
      profileSync false true n = .rejectWithRestoration ∧
      profileSync false false n = .shortenRegistration n := ⟨rfl, rfl, rfl⟩

/-- The NOTIFY for reauthentication has no "term-ioi". -/
@[req "REQ-24229-5.4.1.6-013"]
theorem reauthNotify_no_term_ioi (uri : String) (route : List String)
    (icid network body : String) :
    ∀ h ∈ (reauthNotify uri route icid network body).headers, h.name = "P-Charging-Vector" →
      h.hasParam "term-ioi" = false := by
  intro h hh hn
  simp [reauthNotify, deregistrationNotify, hdr] at hh
  rcases hh with ⟨r, _, rfl⟩ | rfl | rfl
  · exact absurd hn (by simp)
  · exact absurd hn (by simp)
  · simp [Header.hasParam, Header.param?, pv]

/-- Every contact gets the operator defined lifetime. -/
@[req "REQ-24229-5.4.1.6-016"]
theorem shortened_lifetime (ids : List HssIdentity) (contacts : List String) (e : Nat) :
    ∀ c ∈ shortened ids contacts e, c.expires = e := by
  intro c hc
  simp only [shortened, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨_, _, _, _, rfl⟩ := hc
  rfl

/-- Within the trust domain the access and visited network information are passed on. -/
@[req "REQ-24229-5.4.1.7-001"]
theorem thirdPartyRegister_access (e : RegisterEvent) (t : RegisterTrigger)
    (d : RegistrationData) (h : t.trustDomain = true) :
    ∀ x, d.accessInfo = some x ∨ d.visited = some x →
      x ∈ (thirdPartyRegister e t d).headers := by
  intro x hx
  rcases hx with hx | hx <;> simp [thirdPartyRegister, h, hx]

/-- On registration the vector has the received ICID and a new type 3 "orig-ioi" only. -/
@[req "REQ-24229-5.4.1.7-014" "REQ-24229-5.4.1.7-015" "REQ-24229-5.4.1.7-016"]
theorem thirdPartyRegister_vector (t : RegisterTrigger) (d : RegistrationData) :
    ({ name := "P-Charging-Vector",
       params := [pv "icid-value" d.icid, pv "orig-ioi" ("Type 3" ++ d.network)] } : Header) ∈
      (thirdPartyRegister .registration t d).headers := by
  simp [thirdPartyRegister]

/-- In the home network the charging function addresses of the HSS are passed on. -/
@[req "REQ-24229-5.4.1.7-017"]
theorem thirdPartyRegister_charging (t : RegisterTrigger) (d : RegistrationData)
    (h : d.homeNetwork = true) : ∀ a ∈ d.chargingAddresses,
      hdr "P-Charging-Function-Addresses" a ∈
        (thirdPartyRegister .registration t d).headers := by
  intro a ha
  refine List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr ?_)))
  simp only [h, ite_true]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem ha)

/-- Towards an AS of the same operator the received P-User-Database is passed on. -/
@[req "REQ-24229-5.4.1.7-018"]
theorem thirdPartyRegister_user_database (e : RegisterEvent) (t : RegisterTrigger)
    (d : RegistrationData) (h : t.sameOperator = true) (u : String)
    (hu : d.userDatabase = some u) :
    hdr "P-User-Database" u ∈ (thirdPartyRegister e t d).headers := by
  simp [thirdPartyRegister, h, hu]

/-- The service information is put in the "service-info" XML. -/
@[req "REQ-24229-5.4.1.7A-002"]
theorem registerBodies_service_info (t : RegisterTrigger) (s req rsp : String)
    (h : t.serviceInfo = some s) :
    ("application/3gpp-ims+xml",
      "<ims-3gpp version=\"1\"><service-info>" ++ s ++ "</service-info></ims-3gpp>") ∈
      registerBodies .registration t req rsp := by
  simp [registerBodies, h]

end FiveGLean.TS24229
