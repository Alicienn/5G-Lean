/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.ScscfRegister

/-!
# TS 24.229 clauses 5.4.1.2.1D to 5.4.1.2.2F: bundled and protected registration

NASS-IMS and GPRS-IMS-Bundled authentication, protected REGISTER with IMS AKA or SIP
digest, registration without authentication ("auth-done"), bindings and flows, and the
200 (OK) response.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Bindings and flows -/

/-- A registration binding of one public user identity. -/
structure ScscfBinding where
  impu : String
  privateId : String
  contact : String
  instanceId : Option String := none
  regId : Option Nat := none
  path : List String := []
  expiresAt : Nat := 0
  deriving DecidableEq, Repr

/-- The bindings replaced by a new registration without multiple registrations: every one of
the same private user identity with another contact address that has not expired. -/
@[req "REQ-24229-5.4.1.2.1D-003" "REQ-24229-5.4.1.2.1D-004" "REQ-24229-5.4.1.2.2E-007"
  "REQ-24229-5.4.1.2.2E-008"]
def oldContacts (bs : List ScscfBinding) (now : Nat) (new : ScscfBinding) :
    List ScscfBinding :=
  bs.filter fun b => b.privateId == new.privateId && b.contact != new.contact &&
    now < b.expiresAt

theorem oldContacts_other (bs : List ScscfBinding) (n : Nat) (new : ScscfBinding) :
    ∀ b ∈ oldContacts bs n new, b.contact ≠ new.contact := by
  intro b hb
  have h := (List.mem_filter.mp hb).2
  simp only [Bool.and_eq_true] at h
  exact bne_iff_ne.mp h.1.2

/-- What a registration of an existing flow (same instance and "reg-id") does. -/
inductive FlowUpdate where
  | create | refresh | replace
  deriving DecidableEq, Repr

@[req "REQ-24229-5.4.1.2.2-019" "REQ-24229-5.4.1.2.2-020" "REQ-24229-5.4.1.2.2A-013"
  "REQ-24229-5.4.1.2.2A-014"]
def flowUpdate (existing : Option String) (contact : String) : FlowUpdate :=
  match existing with
  | none => .create
  | some c => if c = contact then .refresh else .replace

/-- A replaced flow ends its dialogs with 480 and is reported to the subscribers. -/
@[req "REQ-24229-5.4.1.2.2-021" "REQ-24229-5.4.1.2.2-022" "REQ-24229-5.4.1.2.2A-015"
  "REQ-24229-5.4.1.2.2A-016"]
def onFlowUpdate (u : FlowUpdate) (dialogs subscribers : List String) : List Msg :=
  if u = .replace then replaceFlow dialogs subscribers else []

/-- The Path list is kept, in order, bound to the contact. -/
@[req "REQ-24229-5.4.1.2.1E-012" "REQ-24229-5.4.1.2.2-023" "REQ-24229-5.4.1.2.2A-018"
  "REQ-24229-5.4.1.2.2E-012"]
def preloadedRoutes (register : Msg) : List String := register.values "Path"

/-- The preloaded Route entries are exactly the values of the Path header fields of the
REGISTER request. -/
@[req "REQ-24229-5.4.1.2.2-025" "REQ-24229-5.4.1.2.2A-032"]
theorem mem_preloadedRoutes (register : Msg) (route : String) :
    route ∈ preloadedRoutes register ↔
      ∃ h ∈ register.headers, h.name = "Path" ∧ h.value = route := by
  simp [preloadedRoutes, Msg.values, Msg.all, and_assoc]

/-- The registration lifetime the S-CSCF grants: a request below the minimum gets 423, one
above the local maximum is reduced. -/
@[req "REQ-24229-5.4.1.2.1E-013" "REQ-24229-5.4.1.2.2-024" "REQ-24229-5.4.1.2.2A-019"
  "REQ-24229-5.4.1.2.2E-013"]
def grantLifetime (minimum maximum requested : Nat) : Nat ⊕ Nat :=
  if requested < minimum then .inl 423 else .inr (min requested maximum)

theorem grantLifetime_le (mn mx r g : Nat) (h : grantLifetime mn mx r = .inr g) :
    g ≤ r ∧ g ≤ mx := by
  unfold grantLifetime at h
  split at h
  · cases h
  · cases h
    exact ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-! ## NASS-IMS bundled authentication (clause 5.4.1.2.1D) -/

/-- The outcome of the line identifier check. -/
inductive LineCheck where
  | authenticated
  | reject403
  | error500
  deriving DecidableEq, Repr

/-- One of the line identifiers of the HSS must equal the location in the network-provided
P-Access-Network-Info; none from the HSS gives 500. -/
@[req "REQ-24229-5.4.1.2.1D-007" "REQ-24229-5.4.1.2.1D-008" "REQ-24229-5.4.1.2.1D-009"
  "REQ-24229-5.4.1.2.1D-010"]
def lineCheck (identifiers : List String) (location : Option String) : LineCheck :=
  if identifiers.isEmpty then .error500
  else if location.any identifiers.contains then .authenticated
  else .reject403

theorem lineCheck_authenticated (ids : List String) (l : Option String)
    (h : lineCheck ids l = .authenticated) : ∃ x ∈ ids, l = some x := by
  unfold lineCheck at h
  split at h
  · cases h
  · split at h
    · rename_i ha
      cases l with
      | none => simp at ha
      | some x => exact ⟨x, by simpa using ha, rfl⟩
    · cases h

/-- What a NASS-IMS bundled REGISTER leads to. -/
inductive NassStep where
  /-- The procedure of an unprotected REGISTER (line identifier check). -/
  | unprotectedProcedure
  /-- The 200 (OK) of clause 5.4.1.2.2F straight away. -/
  | respond200
  deriving DecidableEq, Repr

/-- A new contact of a registered identity goes through the unprotected procedure; a
registration of an existing contact ends with the 200 (OK) of clause 5.4.1.2.2F. -/
@[req "REQ-24229-5.4.1.2.1D-001" "REQ-24229-5.4.1.2.1D-002" "REQ-24229-5.4.1.2.1D-011"]
def nassCase (registered sameContact : Bool) : NassStep :=
  if registered && sameContact then .respond200 else .unprotectedProcedure

/-- One flow too many is refused with 403, in each procedure. -/
@[req "REQ-24229-5.4.1.2.1D-005" "REQ-24229-5.4.1.2.1D-006" "REQ-24229-5.4.1.2.1E-004"
  "REQ-24229-5.4.1.2.1E-005"]
def tooManyFlows (addsFlow : Bool) (flows maxFlows : Nat) : Option Nat :=
  if addsFlow && maxFlows ≤ flows then some 403 else none

@[req "REQ-24229-5.4.1.2.2-002" "REQ-24229-5.4.1.2.2-003" "REQ-24229-5.4.1.2.2A-002"
  "REQ-24229-5.4.1.2.2A-003"]
theorem tooManyFlows_iff (a : Bool) (f m : Nat) :
    tooManyFlows a f m = some 403 ↔ a = true ∧ m ≤ f := by
  cases a <;> simp [tooManyFlows]

/-! ## GPRS-IMS-Bundled authentication (clause 5.4.1.2.1E) -/

/-- The address compared: "received" of the Via entry when present, else "sent-by"; a prefix
when the HSS gave a prefix. -/
def viaAddress (received : Option String) (sentBy : String) : String := received.getD sentBy

/-- The stored address (or prefix) of the UE must match; on a mismatch the HSS is asked again
and the registration refused with 403 if it still does not. -/
@[req "REQ-24229-5.4.1.2.1E-006" "REQ-24229-5.4.1.2.1E-007" "REQ-24229-5.4.1.2.1E-008"
  "REQ-24229-5.4.1.2.1E-009"]
def gprsCheck (isPrefix : Bool) (stored : Option String) (fromHss : String) (address : String) :
    Option Nat :=
  let matches_ (s : String) := if isPrefix then address.startsWith s else address == s
  if stored.any matches_ then none
  else if matches_ fromHss then none
  else some 403

@[req "REQ-24229-5.4.1.2.1E-010" "REQ-24229-5.4.1.2.1E-011"]
theorem gprsCheck_refresh (s : Option String) (h a : String) (hs : s.any (a == ·) = false)
    (hh : (a == h) = false) : gprsCheck false s h a = some 403 := by
  simp [gprsCheck, hs, hh]

/-- Deregistration deletes the stored IP address of the user. -/
@[req "REQ-24229-5.4.1.2.1E-014"]
def forgetAddress (table : List (String × String)) (privateId : String) :
    List (String × String) := table.filter (·.1 != privateId)

/-! ## Protected REGISTER (clauses 5.4.1.2.2 and 5.4.1.2.2A) -/

/-- What the S-CSCF does with a protected REGISTER. -/
inductive ProtectedStep where
  | reauthenticate (stale : Bool)
  | deregister
  | reject403
  /-- 439 (First Hop Lacks Outbound Support). -/
  | reject439
  | register
  | registerNew
  /-- Not the answer to the last challenge: nothing happens. -/
  | ignore
  deriving DecidableEq, Repr

/-- A REGISTER with "integrity-protected" other than "yes" or "tls-connected" (for AKA) or
"tls-yes" (for digest) is always authenticated; others when the S-CSCF chooses. -/
@[req "REQ-24229-5.4.1.2.2-001" "REQ-24229-5.4.1.2.2-004" "REQ-24229-5.4.1.2.2-005"
  "REQ-24229-5.4.1.2.2A-001"]
def mustAuthenticate (aka : Bool) (integrity : String) (chooses : Bool) : Bool :=
  chooses || !(if aka then integrity == "yes" || integrity == "tls-connected"
    else integrity == "tls-yes")

/-- Without an ongoing authentication and without re-authentication. The 439 check is step 4B
of the clause: it applies both to a registered identity and to one not yet registered. -/
@[req "REQ-24229-5.4.1.2.2-006" "REQ-24229-5.4.1.2.2-007" "REQ-24229-5.4.1.2.2-008"
  "REQ-24229-5.4.1.2.2-009"]
def afterAuthentication (expires : Nat) (hasRegId outboundSupported pathOb newContact
    registered : Bool) : ProtectedStep :=
  if expires = 0 then .deregister
  else if !hasRegId && newContact then .reject403
  else if hasRegId && outboundSupported && !pathOb then .reject439
  else if !registered then .registerNew
  else .register

@[req "REQ-24229-5.4.1.2.2-010"]
theorem no_outbound_support (e : Nat) (h : e ≠ 0) (newContact registered : Bool) :
    afterAuthentication e true true false newContact registered = .reject439 := by
  simp [afterAuthentication, h]

/-- The challenge running: same Call-ID, timer stopped, then the response must match; the
nonce and the other digest fields must be those of the challenge. -/
structure AnswerCheck where
  callIdMatches : Bool
  usernameMatches : Bool
  algorithmOk : Bool
  response : Option String
  expected : String
  deriving DecidableEq, Repr

@[req "REQ-24229-5.4.1.2.2-011" "REQ-24229-5.4.1.2.2-012" "REQ-24229-5.4.1.2.2-013"
  "REQ-24229-5.4.1.2.2-014"]
def checkAnswer (c : AnswerCheck) : Bool :=
  c.callIdMatches && c.usernameMatches && c.algorithmOk && c.response == some c.expected

/-- Only a matching response authenticates the UE. -/
@[req "REQ-24229-5.4.1.2.2-015" "REQ-24229-5.4.1.2.2-016" "REQ-24229-5.4.1.2.2-017"
  "REQ-24229-5.4.1.2.2-018"]
theorem checkAnswer_sound (c : AnswerCheck) (h : checkAnswer c = true) :
    c.callIdMatches = true ∧ c.response = some c.expected := by
  simp only [checkAnswer, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, eq_of_beq h.2⟩

/-- A digest answer to re-authentication keeps the old challenge but says it is stale. -/
@[req "REQ-24229-5.4.1.2.2A-004" "REQ-24229-5.4.1.2.2A-005" "REQ-24229-5.4.1.2.2A-006"]
def reauthentication (hasDigestResponse : Bool) : ProtectedStep :=
  .reauthenticate hasDigestResponse

/-- With the reg-await-auth timer running (`stored` is the Call-ID of the 401 that carried
the last challenge) only a request with that Call-ID goes on, and the timer stops. `none`
means the request does not proceed; otherwise the new timer state. -/
def awaitedAnswer (stored : Option String) (callId : String) : Option (Option String) :=
  match stored with
  | some c => if c = callId then some none else none
  | none => some none

@[req "REQ-24229-5.4.1.2.2A-007" "REQ-24229-5.4.1.2.2A-008" "REQ-24229-5.4.1.2.2A-009"
  "REQ-24229-5.4.1.2.2A-010"]
theorem awaitedAnswer_running (c d : String) (t : Option String)
    (h : awaitedAnswer (some c) d = some t) : c = d ∧ t = none := by
  unfold awaitedAnswer at h
  split at h
  · rename_i x hx
    cases hx
    split at h
    · rename_i hc
      cases h
      exact ⟨hc, rfl⟩
    · cases h
  · rename_i hx
    cases hx

/-- The fields a digest answer must repeat for the SHA and MD5 algorithms. -/
def digestFieldsOk (challenge answer : Header) : Bool :=
  ["realm", "algorithm", "nonce"].all (fun p => answer.paramValue? p == challenge.paramValue? p)
    && answer.hasParam "cnonce" && answer.hasParam "nc"

/-- An accepted digest answer repeats the realm, algorithm and nonce of the challenge. -/
@[req "REQ-24229-5.4.1.2.2A-027" "REQ-24229-5.4.1.2.2A-028" "REQ-24229-5.4.1.2.2A-029"]
theorem digestFieldsOk_match (c a : Header) (h : digestFieldsOk c a = true) :
    a.paramValue? "realm" = c.paramValue? "realm" ∧
      a.paramValue? "algorithm" = c.paramValue? "algorithm" ∧
      a.paramValue? "nonce" = c.paramValue? "nonce" := by
  simp only [digestFieldsOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at h
  exact h.1.1

/-- It also carries a "cnonce" and a nonce count. -/
@[req "REQ-24229-5.4.1.2.2A-030" "REQ-24229-5.4.1.2.2A-031"]
theorem digestFieldsOk_counter (c a : Header) (h : digestFieldsOk c a = true) :
    a.hasParam "cnonce" = true ∧ a.hasParam "nc" = true := by
  simp only [digestFieldsOk, Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2⟩

/-- Without a challenge response in the request the authentication steps are not run. -/
@[req "REQ-24229-5.4.1.2.2A-011"]
theorem checkAnswer_needs_response (c : AnswerCheck) (h : c.response = none) :
    checkAnswer c = false := by
  simp [checkAnswer, h]

/-- With TLS the registration is marked "tls-protected". -/
@[req "REQ-24229-5.4.1.2.2A-012"]
def tlsState (integrity : String) : Option String :=
  if integrity = "tls-pending" ∨ integrity = "tls-yes" then some "tls-protected" else none

/-- The used nonce stays valid for a configured time; Authentication-Info carries
"nextnonce" when a new one is required, "qop", "rspauth", "cnonce" and "nc". -/
@[req "REQ-24229-5.4.1.2.2A-020" "REQ-24229-5.4.1.2.2A-021"]
def authenticationInfo (nextnonce : Option String) (qop rspauth cnonce nc : String) : Header :=
  { name := "Authentication-Info", value := "",
    params := (nextnonce.map (pv "nextnonce")).toList ++
      [pv "qop" qop, pv "rspauth" rspauth, pv "cnonce" cnonce, pv "nc" nc] }

@[req "REQ-24229-5.4.1.2.2A-023" "REQ-24229-5.4.1.2.2A-024" "REQ-24229-5.4.1.2.2A-025"
  "REQ-24229-5.4.1.2.2A-026"]
theorem authenticationInfo_echo (q r c n : String) :
    (authenticationInfo none q r c n).paramValue? "qop" = some q ∧
      (authenticationInfo none q r c n).paramValue? "rspauth" = some r ∧
      (authenticationInfo none q r c n).paramValue? "cnonce" = some c ∧
      (authenticationInfo none q r c n).paramValue? "nc" = some n := ⟨rfl, rfl, rfl, rfl⟩

/-- A used or newly given nonce is valid for this registration until a configured time. -/
@[req "REQ-24229-5.4.1.2.2A-017" "REQ-24229-5.4.1.2.2A-022"]
def storeNonce (now duration : Nat) (nonce : String) (valid : List (String × Nat)) :
    List (String × Nat) := (nonce, now + duration) :: valid

/-! ## Authentication already performed (clause 5.4.1.2.2E) -/

/-- With "auth-done" there is no authentication and no outbound registration: "reg-id" gets
403, expiry zero deregisters. -/
@[req "REQ-24229-5.4.1.2.2E-001" "REQ-24229-5.4.1.2.2E-002" "REQ-24229-5.4.1.2.2E-003"
  "REQ-24229-5.4.1.2.2E-004"]
def authDoneStep (expires : Nat) (hasRegId registered : Bool) : ProtectedStep :=
  if expires = 0 then .deregister
  else if hasRegId then .reject403
  else if registered then .register
  else .registerNew

@[req "REQ-24229-5.4.1.2.2E-005" "REQ-24229-5.4.1.2.2E-006" "REQ-24229-5.4.1.2.2E-009"
  "REQ-24229-5.4.1.2.2E-010"]
theorem authDone_never_authenticates (e : Nat) (r g s : Bool) :
    authDoneStep e r g ≠ .reauthenticate s := by
  unfold authDoneStep
  repeat' split
  all_goals simp

/-- A registered identity is refreshed, not registered anew. -/
@[req "REQ-24229-5.4.1.2.2E-011"]
theorem authDone_registered (e : Nat) (h : e ≠ 0) : authDoneStep e false true = .register := by
  simp [authDoneStep, h]

/-! ## The 200 (OK) response (clause 5.4.1.2.2F) -/

/-- A public user identity as supplied by the HSS. -/
structure HssIdentity where
  uri : String
  barred : Bool := false
  displayName : Option String := none
  deriving DecidableEq, Repr

/-- P-Associated-URI: the non barred identities in the HSS order, so the default one is
first, with display names. -/
@[req "REQ-24229-5.4.1.2.2F-003" "REQ-24229-5.4.1.2.2F-004" "REQ-24229-5.4.1.2.2F-005"
  "REQ-24229-5.4.1.2.2F-006"]
def associatedUris (ids : List HssIdentity) : List Header :=
  (ids.filter (!·.barred)).map fun i =>
    hdr "P-Associated-URI" (match i.displayName with
      | some d => d ++ " <" ++ i.uri ++ ">"
      | none => i.uri)

/-- A barred identity is not listed. -/
@[req "REQ-24229-5.4.1.2.2F-008" "REQ-24229-5.4.1.2.2F-009"]
theorem associatedUris_length (ids : List HssIdentity) :
    (associatedUris ids).length = (ids.filter (!·.barred)).length := by
  simp [associatedUris]

/-- The Service-Route: an S-CSCF URI of its own for each registration and flow, an IBCF first
when topology hiding is required. -/
@[req "REQ-24229-5.4.1.2.2F-010" "REQ-24229-5.4.1.2.2F-011" "REQ-24229-5.4.1.2.2F-012"]
def serviceRoute (scscfUri : String) (registration : Nat) (flow : Option Nat)
    (ibcf : Option String) (iotl : Bool) : List Header :=
  let own := scscfUri ++ ";orig;r=" ++ toString registration ++
    (flow.map fun f => ";f=" ++ toString f).getD "" ++
    (if iotl then ";iotl=visitedA-homeA" else "")
  (ibcf.toList ++ [own]).map (hdr "Service-Route")

/-- What the 200 (OK) carries besides: Path, charging data and a GRUU per instance. -/
structure OkInput where
  path : List Header
  identities : List HssIdentity
  chargingAddresses : List String
  sameNetwork : Bool
  origIoi : Option String
  icid : String
  network : String
  contacts : List Header
  outbound : Bool := false
  featureCaps : List Header := []
  deriving Repr

/-- The 200 (OK) of clause 5.4.1.2.2F. -/
@[req "REQ-24229-5.4.1.2.2F-001" "REQ-24229-5.4.1.2.2F-002" "REQ-24229-5.4.1.2.2F-007"
  "REQ-24229-5.4.1.2.2F-013"]
def successResponse (i : OkInput) (route : List Header) : Msg :=
  let vector : Header :=
    { name := "P-Charging-Vector"
      params := (i.origIoi.map (pv "orig-ioi")).toList ++
        [pv "term-ioi" i.network, pv "icid-value" i.icid] }
  { start := .response 200,
    headers := i.path ++ associatedUris i.identities ++ route ++
      (if i.sameNetwork then i.chargingAddresses.map (hdr "P-Charging-Function-Addresses")
       else []) ++ [vector] ++ i.contacts ++
      (if i.outbound then [hdr "Require" "outbound"] else []) ++ i.featureCaps }

/-- Third-party REGISTER requests follow (clause 5.4.1.7) and the registration lasts for the
granted time. -/
@[req "REQ-24229-5.4.1.2.2F-014" "REQ-24229-5.4.1.2.2F-015"]
def bindFor (now lifetime : Nat) (b : ScscfBinding) : ScscfBinding :=
  { b with expiresAt := now + lifetime }

#guard lineCheck [] none = .error500
#guard lineCheck ["a"] (some "a") = .authenticated
#guard grantLifetime 60 600000 30 = .inl 423
#guard authDoneStep 100 true false = .reject403

/-! ## Identity, stored data and lifetime at registration -/

/-- The private user identity of an unprotected REGISTER without Authorization: the public
one without scheme, port and URI parameters (header field parameters are not part of it). -/
def gprsPrivateId (publicId : String) : String :=
  let body := if publicId.startsWith "sip:" then (publicId.drop 4).toString
    else if publicId.startsWith "tel:" then (publicId.drop 4).toString
    else publicId
  let body := (body.splitOn ";").headD body
  (body.splitOn ":").headD body

@[req "REQ-24229-5.4.1.2.1E-001" "REQ-24229-5.4.1.2.1E-002" "REQ-24229-5.4.1.2.1E-003"]
def gprsIdentities (register : Msg) : Option (String × String) :=
  (register.header? "To").map fun t => (t.value, gprsPrivateId t.value)

#guard gprsPrivateId "sip:user@example.com:5060;transport=udp" = "user@example.com"
#guard gprsPrivateId "tel:+15551234" = "+15551234"

/-- An initial registration deletes what was stored for the identities registered before. -/
def dropPrevious (identities : List String) (bs : List ScscfBinding) : List ScscfBinding :=
  bs.filter fun b => !identities.contains b.impu

@[req "REQ-24229-5.4.1.2.1D-012" "REQ-24229-5.4.1.2.2E-014"]
theorem dropPrevious_removes (ids : List String) (bs : List ScscfBinding) :
    ∀ b ∈ dropPrevious ids bs, b.impu ∉ ids := by
  intro b hb
  simpa [dropPrevious] using (List.mem_filter.mp hb).2

/-- The Service-Route URI says which registration, and which flow, a later request used. -/
@[req "REQ-24229-5.4.1.2.2F-016"]
theorem serviceRoute_indication (uri : String) (r f : Nat) :
    serviceRoute uri r (some f) none false =
      [hdr "Service-Route" (uri ++ ";orig;r=" ++ toString r ++ (";f=" ++ toString f))] := by
  simp [serviceRoute, String.append_assoc]

/-- The local policy may bound the duration by the authentication mechanism used. -/
def grantByMechanism (minimum requested : Nat) (maximumFor : String → Nat)
    (mechanism : String) : Nat ⊕ Nat :=
  grantLifetime minimum (maximumFor mechanism) requested

@[req "REQ-24229-5.4.1.2.2-027" "REQ-24229-5.4.1.2.2A-034"]
theorem grantByMechanism_le (mn r g : Nat) (mx : String → Nat) (m : String)
    (h : grantByMechanism mn r mx m = .inr g) : g ≤ mx m :=
  (grantLifetime_le _ _ _ _ h).2

@[req "REQ-24229-5.4.1.2.2-028" "REQ-24229-5.4.1.2.2A-035"]
def registerIcid (register : Msg) : Option String :=
  (register.header? "P-Charging-Vector").bind (·.paramValue? "icid-value")

end FiveGLean.TS24229
