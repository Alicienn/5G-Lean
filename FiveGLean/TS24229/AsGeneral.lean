/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clauses 5.7.1.0 to 5.7.1.9: common AS procedures

Registration discovery and the reg event package, charging information, served user
determination, user identity verification, authorisation, number interpretation and the
GRUU, ICSI and IARI rules of application servers.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

@[req "REQ-24229-5.7.1.0-001"]
def asResponseSource (policy : Bool) (role feParam : String) (m : Msg) : Msg :=
  let source : Header :=
    { name := "Response-Source",
      params := [pv "fe" ("urn:3gpp:fe:as" ++ feParam), pv "role" role] }
  if policy then m.add [source] else m

/-! ## Registration status (clause 5.7.1.1) -/

/-- What an AS remembers from a third-party REGISTER. -/
structure AsRegistration where
  expiry : Nat
  chargingAddresses : List String
  icid : Option String
  origIoi : Option String
  token : Option String
  deriving DecidableEq, Repr

@[req "REQ-24229-5.7.1.1-004" "REQ-24229-5.7.1.1-005" "REQ-24229-5.7.1.1-006"
  "REQ-24229-5.7.1.1-002"]
def asStoreRegister (expiry : Nat) (m : Msg) : AsRegistration :=
  let v := m.header? "P-Charging-Vector"
  { expiry
    chargingAddresses := m.values "P-Charging-Function-Addresses"
    icid := v.bind (·.paramValue? "icid-value")
    origIoi := v.bind (·.paramValue? "orig-ioi")
    token := (m.header? "Contact").bind (·.paramValue? "+g.3gpp.registration-token") }

/-- The vector of a response: stored "orig-ioi" and "icid-value", a type 3 "term-ioi". -/
def asResponseVector (origIoi icid : Option String) (provider : String) : Header :=
  { name := "P-Charging-Vector",
    params := (origIoi.map fun o => [pv "orig-ioi" o]).getD [] ++
      [pv "term-ioi" ("Type 3" ++ provider)] ++
      (icid.map fun i => [pv "icid-value" i]).getD [] }

/-- The 200 (OK) echoes the expiration interval. -/
@[req "REQ-24229-5.7.1.1-003" "REQ-24229-5.7.1.1-007" "REQ-24229-5.7.1.1-008"]
def asRegisterOk (r : AsRegistration) (provider : String) : Msg :=
  { start := .response 200,
    headers := [hdr "Expires" (toString r.expiry),
      asResponseVector r.origIoi r.icid provider] }

theorem asRegisterOk_expires (r : AsRegistration) (p : String) :
    hdr "Expires" (toString r.expiry) ∈ (asRegisterOk r p).headers := by
  simp [asRegisterOk]

/-- Service information and "message/sip" bodies of the third-party REGISTER are used, and
the reg event package may be subscribed to. -/
@[req "REQ-24229-5.7.1.1-009" "REQ-24229-5.7.1.1-010"]
def asBody (type : String) (m : Msg) : Option String :=
  (m.bodies.find? (·.1 == type)).map (·.2)

/-- The SUBSCRIBE of the reg event package. -/
@[req "REQ-24229-5.7.1.1-012" "REQ-24229-5.7.1.1-013" "REQ-24229-5.7.1.1-014"
  "REQ-24229-5.7.1.1-015"]
def asRegSubscribe (publicId asUri icid provider : String) : Msg :=
  let v : Header :=
    { name := "P-Charging-Vector",
      params := [pv "icid-value" icid, pv "orig-ioi" ("Type 3" ++ provider)] }
  { start := .request "SUBSCRIBE" publicId,
    headers := [hdr "From" asUri, hdr "To" publicId, hdr "Event" "reg",
      hdr "P-Asserted-Identity" asUri, v] }

@[req "REQ-24229-5.7.1.1-016" "REQ-24229-5.7.1.1-018"]
theorem asRegSubscribe_shape (p a i pr : String) :
    (asRegSubscribe p a i pr).header? "Event" = some (hdr "Event" "reg") ∧
    ∀ h ∈ (asRegSubscribe p a i pr).headers, h.hasParam "term-ioi" = false := by
  refine ⟨rfl, ?_⟩
  intro h hh
  simp only [asRegSubscribe, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl <;> simp [Header.hasParam, Header.param?, hdr, pv]

/-- The stored data of the subscription dialog. -/
structure AsSubscription where
  dialog : String
  expiry : Nat
  termIoi : Option String := none
  origIoi : Option String := none
  deriving DecidableEq, Repr

/-- The expiry comes from "expires" of Subscription-State, else from the 2xx Expires. -/
@[req "REQ-24229-5.7.1.1-019" "REQ-24229-5.7.1.1-020" "REQ-24229-5.7.1.1-026"
  "REQ-24229-5.7.1.1-021"]
def asSubscriptionOf (dialog : String) (stateExpires : Option Nat) (responseExpires : Nat) :
    AsSubscription := { dialog, expiry := stateExpires.getD responseExpires }

theorem asSubscriptionOf_fallback (d : String) (n : Nat) :
    (asSubscriptionOf d none n).expiry = n := rfl

@[req "REQ-24229-5.7.1.1-023" "REQ-24229-5.7.1.1-027"]
def asStoreNotify (s : AsSubscription) (v : Header) : AsSubscription :=
  { s with termIoi := (v.paramValue? "term-ioi").or s.termIoi,
           origIoi := (v.paramValue? "orig-ioi").or s.origIoi }

/-- The response to the NOTIFY. -/
@[req "REQ-24229-5.7.1.1-028" "REQ-24229-5.7.1.1-029"]
def asNotifyOk (origIoi icid : Option String) (provider : String) : Msg :=
  { start := .response 200, headers := [asResponseVector origIoi icid provider] }

/-! ## Charging and access information (clauses 5.7.1.2 to 5.7.1.3B) -/

/-- Charging header fields are stored and retained, saved values inserted when sending. -/
@[req "REQ-24229-5.7.1.2-003"]
def asInsertCharging (vector : Header) (addresses : Option Header) (m : Msg) : Msg :=
  (m.remove "P-Charging-Vector").add (vector :: (addresses.map ([·])).getD [])

/-- Access and visited network information of a REGISTER, from header fields or the body. -/
def asAccessInfo (m : Msg) (fromBody : Option String) : Option String :=
  ((m.header? "P-Access-Network-Info").map (·.value)).or fromBody

/-- The served user: P-Served-User, else History-Info, else a fallback. -/
def servedBy (served history : Option String) (fallback : String) : String :=
  served.getD (history.getD fallback)

/-- The originating served user falls back to P-Asserted-Identity. -/
@[req "REQ-24229-5.7.1.3A.2-001" "REQ-24229-5.7.1.3A.2-002" "REQ-24229-5.7.1.3A.2-003"]
def asOriginatingUser (served history : Option String) (asserted : String) : String :=
  servedBy served history asserted

/-- The terminating served user falls back to the Request-URI. -/
@[req "REQ-24229-5.7.1.3A.3-001" "REQ-24229-5.7.1.3A.3-002" "REQ-24229-5.7.1.3A.3-003"]
def asTerminatingUser (served history : Option String) (ruri : String) : String :=
  servedBy served history ruri

/-- The Feature-Caps token identifies the registration and is removed when the request goes
elsewhere than the S-CSCF. -/
@[req "REQ-24229-5.7.1.3B-001"]
def asRegistrationOf (stored : List (String × String)) (token : String) : Option String :=
  (stored.find? (·.1 == token)).map (·.2)

@[req "REQ-24229-5.7.1.3B-002"]
def asStripToken (toScscf : Bool) (m : Msg) : Msg :=
  if toScscf then m
  else { m with headers := m.headers.map fun h =>
    if h.name == "Feature-Caps" then
      { h with params := h.params.filter (·.name != "+g.3gpp.registration-token") } else h }

/-! ## Identity verification and authorisation (clauses 5.7.1.4 and 5.7.1.5) -/

/-- Outcome of the verification of a request. -/
inductive Verification where
  | anonymous
  | verified (identity : String)
  | challenge
  deriving DecidableEq, Repr

/-- Privacy "id"/"user" means anonymous; P-Asserted-Identity is trusted; without either, an
anonymous From is accepted and others are challenged with 401. With credentials, correct ones
verify and wrong ones are challenged again or treated as anonymous. -/
@[req "REQ-24229-5.7.1.4-003" "REQ-24229-5.7.1.4-004" "REQ-24229-5.7.1.4-008"
  "REQ-24229-5.7.1.4-001"]
def verifyUser (privacy asserted : Option String) (credentials : Option (Option String))
    (fromAnonymous : Bool) (rechallenge : Bool) : Verification :=
  if privacy == some "id" || privacy == some "user" then .anonymous
  else match asserted, credentials with
    | some a, _ => .verified a
    | none, some (some identity) => .verified identity
    | none, some none => if rechallenge then .challenge else .anonymous
    | none, none => if fromAnonymous then .anonymous else .challenge

@[req "REQ-24229-5.7.1.4-002"]
theorem verifyUser_private (a c f r) :
    verifyUser (some "id") a c f r = .anonymous ∧
    verifyUser (some "user") a c f r = .anonymous := ⟨rfl, rfl⟩

@[req "REQ-24229-5.7.1.4-007"]
theorem verifyUser_asserted (a : String) (c f r) :
    verifyUser none (some a) c f r = .verified a := rfl

@[req "REQ-24229-5.7.1.4-011" "REQ-24229-5.7.1.4-012"]
theorem verifyUser_outsideTrust (r : Bool) :
    verifyUser none none none true r = .anonymous ∧
    verifyUser none none none false r = .challenge := ⟨rfl, rfl⟩

@[req "REQ-24229-5.7.1.4-013" "REQ-24229-5.7.1.4-014" "REQ-24229-5.7.1.4-015"
  "REQ-24229-5.7.1.4-016"]
theorem verifyUser_credentials (i : String) (f : Bool) :
    verifyUser none none (some (some i)) f false = .verified i ∧
    verifyUser none none (some none) f false = .anonymous ∧
    verifyUser none none (some none) f true = .challenge := ⟨rfl, rfl, rfl⟩

/-- Result of authorisation. -/
inductive Authorisation where
  | proceed
  | reject (code : Nat)
  | pretendGranted
  deriving DecidableEq, Repr

@[req "REQ-24229-5.7.1.5-001" "REQ-24229-5.7.1.5-002" "REQ-24229-5.7.1.5-003"
  "REQ-24229-5.7.1.5-004"]
def authorise (v : Verification) (anonymousOk : Bool) (allowed : String → Bool)
    (denyPolicy : Bool) : Authorisation :=
  let ok := match v with
    | .anonymous => anonymousOk
    | .verified i => allowed i
    | .challenge => false
  if ok then .proceed else if denyPolicy then .pretendGranted else .reject 403

theorem authorise_anonymous (a : String → Bool) :
    authorise .anonymous true a false = .proceed ∧
    authorise .anonymous false a false = .reject 403 ∧
    authorise .anonymous false a true = .pretendGranted := ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-5.7.1.6-001"]
def notifyAllowed (minimumGap now last : Nat) : Bool := decide (last + minimumGap ≤ now)

/-! ## Numbers in a non-international format (clause 5.7.1.7) -/

/-- The kind of number. -/
inductive AsNumberKind where
  | geoLocal
  | homeLocal
  | other
  deriving DecidableEq, Repr

/-- The interpretation: the "phone-context" (access technology or "geo-local." prefix for
geo-local, home domain for home-local) or the operator prefix; on a contradiction policy
drops one; with neither, policy decides. -/
@[req "REQ-24229-5.7.1.7.1-001" "REQ-24229-5.7.1.7.1-003" "REQ-24229-5.7.1.7.1-004"
  "REQ-24229-5.7.1.7.1-002"]
def interpretNumber (prefixKind contextKind : Option AsNumberKind) (preferPrefix : Bool)
    (default_ : AsNumberKind) : AsNumberKind :=
  match prefixKind, contextKind with
  | some p, some c => if preferPrefix then p else c
  | some p, none => p
  | none, some c => c
  | none, none => default_

/-- Visited network from "phone-context", else from P-Access-Network-Info. -/
@[req "REQ-24229-5.7.1.7.2-001" "REQ-24229-5.7.1.7.2-002"]
def visitedNetwork (context accessInfo : Option String) : Option String := context.or accessInfo

/-- Translation to a globally routeable URI; with loopback a geo-local number may be left to
the visited network, and on failure an error is sent or the URI is left unchanged. -/
def translateNumber (deferToVisited respondOnFailure : Bool) (translation : Option String)
    (ruri : String) : Option Nat × String :=
  if deferToVisited then (none, ruri)
  else match translation with
    | some t => (none, t)
    | none => if respondOnFailure then (some 404, ruri) else (none, ruri)

@[req "REQ-24229-5.7.1.7.2-010"]
theorem translateNumber_failure (r : String) :
    (translateNumber false false none r).2 = r ∧
    (translateNumber false true none r).1 = some 404 := ⟨rfl, rfl⟩

/-! ## GRUU (clause 5.7.1.8) -/

/-- Whether the AS may use a contact that is not a GRUU. -/
@[req "REQ-24229-5.7.1.8-003" "REQ-24229-5.7.1.8-006" "REQ-24229-5.7.1.8-007"]
def plainContactAllowed (routeingB2bua incomingIsGruu notifier reachable : Bool) : Bool :=
  if routeingB2bua then !incomingIsGruu else !notifier && reachable

/-- A routeing B2BUA forwards a GRUU Contact unchanged and adds a Record-Route. -/
@[req "REQ-24229-5.7.1.8-005"]
def forwardGruuContact (own : String) (m : Msg) : Msg := m.add [hdr "Record-Route" own]

/-- GRUUs stay valid while meaningful and are handled outside their dialog. -/
@[req "REQ-24229-5.7.1.8-002"]
def asHandlesGruu (valid : List String) (ruri : String) : Bool := valid.contains ruri

/-- A new terminating request to the public GRUU applies terminating services; a GRUU with
privacy does not reveal the identity. -/
@[req "REQ-24229-5.7.1.8-009"]
def asContactGruu (privacy : Bool) (publicGruu_ opaqueGruu : String) : String :=
  if privacy then opaqueGruu else publicGruu_

/-! ## ICSI and IARI (clause 5.7.1.9) -/

/-- The asserted or preferred service header field depends on trust. -/
@[req "REQ-24229-5.7.1.9-001" "REQ-24229-5.7.1.9-002" "REQ-24229-5.7.1.9-003"]
def asServiceHeader (trusted : Bool) (icsi : String) : Header :=
  hdr (if trusted then "P-Asserted-Service" else "P-Preferred-Service") icsi

/-- Accept-Contact or Contact tags for the ICSI and IARI values. -/
@[req "REQ-24229-5.7.1.9-005" "REQ-24229-5.7.1.9-006" "REQ-24229-5.7.1.9-013"
  "REQ-24229-5.7.1.9-012"]
def featureTags (icsi : Option String) (iaris : List String) : List Param :=
  (icsi.map fun i => [pv "g.3gpp.icsi-ref" i]).getD [] ++
    iaris.map (pv "g.3gpp.iari-ref")

/-- Received values are kept, replaced or removed, and new ones added. -/
@[req "REQ-24229-5.7.1.9-009" "REQ-24229-5.7.1.9-014" "REQ-24229-5.7.1.9-016"
  "REQ-24229-5.7.1.9-007"]
def rewriteTags (keep : Param → Bool) (new received : List Param) : List Param :=
  received.filter keep ++ new

@[req "REQ-24229-5.7.1.9-017" "REQ-24229-5.7.1.9-010"]
theorem rewriteTags_new (k : Param → Bool) (n r : List Param) :
    ∀ p ∈ n, p ∈ rewriteTags k n r := fun _ h => List.mem_append_right _ h

@[req "REQ-24229-5.7.1.9-008" "REQ-24229-5.7.1.9-015"]
theorem rewriteTags_keep (k : Param → Bool) (n r : List Param) :
    ∀ p ∈ r, k p = true → p ∈ rewriteTags k n r := fun _ h hk =>
  List.mem_append_left _ (List.mem_filter.mpr ⟨h, hk⟩)

/-- A Feature-Caps ICSI is inserted and repeated in target refreshes. -/
@[req "REQ-24229-5.7.1.9-018" "REQ-24229-5.7.1.9-019"]
def asFeatureCaps (icsi : String) : Header :=
  { name := "Feature-Caps", value := "*", params := [pv "+g.3gpp.icsi-ref" icsi] }

#guard verifyUser none none none false false = .challenge

/-! ## The SUBSCRIBE of an AS for the registration state -/

/-- Its charging vector: an "icid-value" and a type 3 "orig-ioi" naming the service
provider. -/
def asSubscribeVector (icid provider : String) : Header :=
  { name := "P-Charging-Vector",
    params := [pv "icid-value" icid, pv "orig-ioi" ("Type 3" ++ provider)] }

@[req "REQ-24229-5.7.1.1-031" "REQ-24229-5.7.1.1-032"]
theorem asSubscribeVector_params (i p : String) :
    (asSubscribeVector i p).paramValue? "icid-value" = some i ∧
      (asSubscribeVector i p).paramValue? "orig-ioi" = some ("Type 3" ++ p) := ⟨rfl, rfl⟩

/-- The AS asserts its own URI when it subscribes to "reg". -/
@[req "REQ-24229-5.7.1.1-017"]
theorem asRegSubscribe_asserted (publicId asUri icid provider : String) :
    hdr "P-Asserted-Identity" asUri ∈
      (asRegSubscribe publicId asUri icid provider).headers := by
  simp [asRegSubscribe]

/-- A request that is not authorised gets a 403 response, or a pretended success when the
policy asks for it. -/
@[req "REQ-24229-5.7.1.5-007" "REQ-24229-5.7.1.5-008"]
theorem authorise_denied (anonymousOk : Bool) (allowed : String → Bool) (deny : Bool) :
    authorise .challenge anonymousOk allowed deny =
      if deny then .pretendGranted else .reject 403 := by
  simp [authorise]

/-- A forwarded request keeps its Contact header field. -/
@[req "REQ-24229-5.7.1.8-004"]
theorem forwardGruuContact_contact (own : String) (m : Msg) :
    ∀ h ∈ m.headers, h.name = "Contact" → h ∈ (forwardGruuContact own m).headers := by
  intro h hh _
  simp [forwardGruuContact, Msg.add, hh]

end FiveGLean.TS24229
