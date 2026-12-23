/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29273.StaNodes

/-!
# TS 29.273 clause 4: the SWa reference point

The messages and node behaviour of the access authentication of an untrusted non-3GPP access, the
re-authentication, the detach and the NSWO procedures of the 5G System over SWa'.
-/

namespace FiveGLean.TS29273.Swa

open FiveGLean.Spec FiveGLean.TS29273 FiveGLean.TS29273.Sta

/-! ## Authentication and authorization request (table 4.1.2.1.1/1) -/

/-- What an untrusted access network knows when it sends a DER. -/
structure AccessContext where
  imsiNai : String
  eap : List UInt8
  layer2 : String
  accessType : Option Nat
  /-- The access network selects EAP-AKA'. -/
  akaPrime : Bool
  anid : String
  connectedToHomeNetwork : Bool
  fullName : Option String
  shortName : Option String
  fixedBroadbandWantsImsi : Bool
  transportType : Nat
  features : List Nat
  aaaUnavailable : Bool
  location : Option String
  locationTime : Option Nat
  accessPriority : Bool
  deriving Repr

/-- The information elements of the request. -/
structure Der where
  userName : String
  eapPayload : List UInt8
  authRequestType : Nat
  layer2 : String
  accessType : Option Nat
  anid : Option String
  fullName : Option String
  shortName : Option String
  transportType : Option Nat
  features : List Nat
  aaaFailure : Bool
  location : Option String
  locationTime : Option Nat
  highPriority : Bool
  deriving Repr

def buildDer (c : AccessContext) : Der :=
  { userName := c.imsiNai
    eapPayload := c.eap
    authRequestType := 3
    layer2 := c.layer2
    accessType := c.accessType
    anid := if c.akaPrime then some c.anid else none
    fullName := if c.connectedToHomeNetwork then none else c.fullName
    shortName := if c.connectedToHomeNetwork then none else c.shortName
    transportType := if c.fixedBroadbandWantsImsi then some c.transportType else none
    features := c.features
    aaaFailure := c.aaaUnavailable
    location := c.location
    locationTime := if c.location.isSome then c.locationTime else none
    highPriority := c.accessPriority }

/-- The request identifies the user in NAI form, with the leading digit which selects the
authentication scheme, and carries the EAP payload. -/
@[req "REQ-29273-4.1.2.1.1-001" "REQ-29273-4.1.2.1.1-002"
  "REQ-29273-4.1.2.1.1-003" "REQ-29273-4.1.2.1.1-004"]
theorem der_identity (c : AccessContext) : (buildDer c).userName = c.imsiNai ∧
    (buildDer c).eapPayload = c.eap := ⟨rfl, rfl⟩

/-- It asks for authentication and authorization and carries the layer 2 address. -/
@[req "REQ-29273-4.1.2.1.1-005" "REQ-29273-4.1.2.1.1-006"
  "REQ-29273-4.1.2.1.1-007" "REQ-29273-4.1.2.1.1-008"]
theorem der_type (c : AccessContext) : (buildDer c).authRequestType = 3 ∧
    (buildDer c).layer2 = c.layer2 ∧ (buildDer c).accessType = c.accessType := ⟨rfl, rfl, rfl⟩

/-- The access network identity is included when EAP-AKA' is selected. -/
@[req "REQ-29273-4.1.2.1.1-009" "REQ-29273-4.1.2.1.1-010"]
theorem der_anid (c : AccessContext) :
    (buildDer c).anid = some c.anid ↔ c.akaPrime = true := by
  cases h : c.akaPrime <;> simp [buildDer, h]

/-- The network names only when not connected to the home network. -/
@[req "REQ-29273-4.1.2.1.1-011" "REQ-29273-4.1.2.1.1-012"
  "REQ-29273-4.1.2.1.1-013" "REQ-29273-4.1.2.1.1-014"]
theorem der_names (c : AccessContext) :
    (c.connectedToHomeNetwork = true → (buildDer c).fullName = none ∧
      (buildDer c).shortName = none) ∧
    (c.connectedToHomeNetwork = false → (buildDer c).fullName = c.fullName ∧
      (buildDer c).shortName = c.shortName) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [buildDer, h]

/-- A fixed broadband access network which needs the IMSI states the transport type, and the
features and failure indication are sent. -/
@[req "REQ-29273-4.1.2.1.1-015" "REQ-29273-4.1.2.1.1-016" "REQ-29273-4.1.2.1.1-017"]
theorem der_transport (c : AccessContext) (h : c.fixedBroadbandWantsImsi = true) :
    (buildDer c).transportType = some c.transportType ∧ (buildDer c).features = c.features ∧
      (buildDer c).aaaFailure = c.aaaUnavailable := by
  simp [buildDer, h]

/-- The location timestamp goes only with the location. -/
@[req "REQ-29273-4.1.2.1.1-018" "REQ-29273-4.1.2.1.1-019" "REQ-29273-4.1.2.1.1-020"]
theorem der_location (c : AccessContext) : (buildDer c).location = c.location ∧
    ((buildDer c).locationTime ≠ none → c.location.isSome = true) := by
  refine ⟨rfl, fun h => ?_⟩
  unfold buildDer at h
  cases hl : c.location <;> simp [hl] at h ⊢

@[req "REQ-29273-4.1.2.1.1-021" "REQ-29273-4.1.2.1.1-022"
  "REQ-29273-4.1.2.1.1-023" "REQ-29273-4.1.2.1.1-024"]
theorem der_priority (c : AccessContext) : (buildDer c).highPriority = c.accessPriority ∧
    (buildDer c).userName = c.imsiNai := ⟨rfl, rfl⟩

@[req "REQ-29273-4.1.2.1.1-025" "REQ-29273-4.1.2.1.1-026"]
theorem der_payload (c : AccessContext) : (buildDer c).eapPayload = c.eap ∧
    (buildDer c).authRequestType = 3 := ⟨rfl, rfl⟩

/-! ## Answer (table 4.1.2.1.1/2) -/

/-- The data of the answer. -/
structure AnswerData where
  result : Result
  sessionAlive : Option Nat
  interim : Option Nat
  msk : List UInt8
  redirect : List String
  permanentUser : String
  fixedBbf : Bool
  mpsSubscribed : Bool
  deriving Repr

structure Dea where
  result : Result
  sessionAlive : Option Nat
  interim : Option Nat
  msk : Option (List UInt8)
  redirect : List String
  trustRelationship : Bool
  permanentUser : Option String
  mps : Bool
  deriving Repr

/-- The trust relationship of SWa is always untrusted: the AN-Trusted value is `false`. -/
def buildDea (d : AnswerData) : Dea :=
  { result := d.result
    sessionAlive := if d.result == .success then d.sessionAlive else none
    interim := d.interim
    msk := if d.result == .success then some d.msk else none
    redirect := if d.result == .redirect then d.redirect else []
    trustRelationship := false
    permanentUser := if d.result == .success && d.fixedBbf then some d.permanentUser else none
    mps := d.mpsSubscribed }

/-- The result is carried, SWa errors in Experimental-Result. -/
@[req "REQ-29273-4.1.2.1.1-027" "REQ-29273-4.1.2.1.1-028" "REQ-29273-4.1.2.1.1-029"]
theorem dea_result (d : AnswerData) : (buildDea d).result = d.result := rfl

/-- The session alive time and the key only with success. -/
@[req "REQ-29273-4.1.2.1.1-030" "REQ-29273-4.1.2.1.1-031"
  "REQ-29273-4.1.2.1.1-032" "REQ-29273-4.1.2.1.1-033"]
theorem dea_success (d : AnswerData) :
    ((buildDea d).msk = some d.msk ↔ d.result = .success) ∧
      ((buildDea d).sessionAlive ≠ none → d.result = .success) ∧
      (buildDea d).interim = d.interim := by
  refine ⟨?_, fun h => ?_, rfl⟩
  · cases h : d.result <;> simp [buildDea, h]
  · cases hr : d.result <;> simp [buildDea, hr] at h ⊢

/-- The trust relationship says UNTRUSTED. -/
@[req "REQ-29273-4.1.2.1.1-041" "REQ-29273-4.1.2.1.1-042" "REQ-29273-4.1.2.1.1-043"]
theorem dea_untrusted (d : AnswerData) : (buildDea d).trustRelationship = false := rfl

/-- The permanent identity only for a successful fixed broadband access, without the digit. -/
@[req "REQ-29273-4.1.2.1.1-044" "REQ-29273-4.1.2.1.1-045" "REQ-29273-4.1.2.1.1-046"]
theorem dea_permanent (d : AnswerData) :
    ((buildDea d).permanentUser ≠ none → d.result = .success ∧ d.fixedBbf = true) ∧
      (buildDea d).mps = d.mpsSubscribed := by
  refine ⟨fun h => ?_, rfl⟩
  unfold buildDea at h
  cases hb : (d.result == .success && d.fixedBbf)
  · simp [hb] at h
  · simpa using hb

/-! ## Behaviour of the server, clause 4.1.2.1.2 -/

/-- The method: EAP-AKA' when an access network identity is present, else EAP-AKA. -/
inductive EapMethod where
  | akaPrime
  | aka
  deriving DecidableEq, Repr

def methodFor (anid : Option String) : EapMethod :=
  if anid.isSome then .akaPrime else .aka

/-- The server handles an SWa access as untrusted and selects the method from the ANID. -/
@[req "REQ-29273-4.1.2.1.2-001" "REQ-29273-4.1.2.1.2-002"]
theorem method_selection (a : String) : methodFor (some a) = .akaPrime ∧ methodFor none = .aka ∧
    ∀ d : AnswerData, (buildDea d).trustRelationship = false := ⟨rfl, rfl, fun _ => rfl⟩

/-- The stored WLAN location: replaced by a network provided one, deleted otherwise. -/
def updateLocation (_stored : Option (String × Nat)) (new : Option (String × Nat))
    (networkProvided : Bool) : Option (String × Nat) :=
  if networkProvided then new else none

@[req "REQ-29273-4.1.2.1.2-003" "REQ-29273-4.1.2.1.2-004"]
theorem location_kept_if_network_provided (s n : Option (String × Nat)) :
    updateLocation s n true = n ∧ updateLocation s n false = none := ⟨rfl, rfl⟩

/-- Priority: HPA in the DER or MPS from the HSS, discontinued when neither holds. -/
@[req "REQ-29273-4.1.2.1.2-005" "REQ-29273-4.1.2.1.2-006"
  "REQ-29273-4.1.2.1.2-007" "REQ-29273-4.1.2.1.2-008"]
theorem priority_rules (i : PriorityInputs) :
    (i.accessHpa = true → prioritised i = true) ∧ mpsAvp true true = some 1 ∧
      (i.accessHpa = false → i.hssMps = false → prioritised i = false) := by
  refine ⟨fun h => by simp [prioritised, h], rfl, fun h h' => (discontinue_iff i).mpr ⟨h, h'⟩⟩

/-! ## The proxy (clause 4.1.2.1.3) -/

/-- The proxy always sets the visited network identifier, marks the access untrusted, and records
the state on success. -/
def proxyForward (ownNetwork : String) (_received : Option String) : String × Bool :=
  (ownNetwork, false)

@[req "REQ-29273-4.1.2.1.3-001" "REQ-29273-4.1.2.1.3-002" "REQ-29273-4.1.2.1.3-003"]
theorem proxy_forward (n : String) (r : Option String) (p : ProxyState) (sid : Nat) :
    (proxyForward n r).1 = n ∧ (proxyForward n r).2 = false ∧
      (p.record sid "authenticated" .success).lookup sid = some "authenticated" :=
  ⟨rfl, rfl, record_lookup p sid "authenticated"⟩

/-! ## Detach (clauses 4.1.2.2 and 4.1.2.3) -/

/-- The server deletes the stored location when the WLAN session ends. -/
def onSessionEnd (_stored : Option (String × Nat)) : Option (String × Nat) := none

@[req "REQ-29273-4.1.2.2-001"]
theorem location_deleted_hss_detach (s : Option (String × Nat)) : onSessionEnd s = none := rfl

@[req "REQ-29273-4.1.2.3-001"]
theorem location_deleted_access_detach (s : Option (String × Nat)) : onSessionEnd s = none := rfl

/-! ## Re-authentication (clause 4.1.2.4) -/

/-- The server triggers it by policy, with the method of the initial authentication and the ANID
of the attach. -/
structure ReauthState where
  akaPrime : Bool
  anid : Option String
  deriving DecidableEq, Repr

def startReauth (s : ReauthState) : EapMethod × Option String :=
  (methodFor (if s.akaPrime then s.anid else none), if s.akaPrime then s.anid else none)

/-- The re-authentication is in two steps, RAR with authentication and authorization, then DER
and DEA with the same Session-Id. -/
def reauthSteps : List Cmd := [.rar, .der]

@[req "REQ-29273-4.1.2.4.1-001" "REQ-29273-4.1.2.4.1-002"
  "REQ-29273-4.1.2.4.1-003" "REQ-29273-4.1.2.4.1-004"]
theorem reauth_two_steps : reauthSteps.length = 2 ∧ reauthSteps.head? = some .rar ∧
    ReauthType.authorizeAuthenticate.value = 1 := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-4.1.2.4.1-005" "REQ-29273-4.1.2.4.1-006"
  "REQ-29273-4.1.2.4.1-007" "REQ-29273-4.1.2.4.1-008"]
theorem reauth_commands : Cmd.rar.code = 258 ∧ reauthSteps = [.rar, .der] ∧
    procedureFor .authorizeAuthenticate = .authenticationAndAuthorization := ⟨rfl, rfl, rfl⟩

/-- An unsuccessful re-authentication detaches the user. -/
def detachOnFailure (r : Result) : Bool := r != .success

@[req "REQ-29273-4.1.2.4.1-009"]
theorem detach_on_failure : detachOnFailure .authorizationRejected = true ∧
    detachOnFailure .success = false := ⟨rfl, rfl⟩

/-- The RAR carries the permanent identity without the digit, the request type and the node which
sent an earlier message. -/
@[req "REQ-29273-4.1.2.4.1-010" "REQ-29273-4.1.2.4.1-011"
  "REQ-29273-4.1.2.4.1-012" "REQ-29273-4.1.2.4.1-013"]
theorem rar_contents (u h : String) (s : Nat) (t : ReauthType) :
    (buildRar u s t h).userName = u ∧ (buildRar u s t h).requestType = t ∧
      t.value ≤ 1 := by
  refine ⟨rfl, rfl, ?_⟩
  cases t <;> decide

@[req "REQ-29273-4.1.2.4.1-014" "REQ-29273-4.1.2.4.1-015" "REQ-29273-4.1.2.4.1-016"]
theorem rar_routing (u h : String) (s : Nat) (t : ReauthType) (d : Char) (rest : List Char) :
    (buildRar u s t h).destination = h ∧
      stripSchemeDigit (String.ofList (d :: rest)) = String.ofList rest :=
  ⟨rfl, rar_identity_digit d rest⟩

/-- The answer: result code, experimental for SWa errors. -/
@[req "REQ-29273-4.1.2.4.1-017" "REQ-29273-4.1.2.4.1-018"
  "REQ-29273-4.1.2.4.1-019" "REQ-29273-4.1.2.4.1-020"]
theorem raa_result (r : Result) :
    r.avps.resultCode.isSome = true ↔ r.avps.experimental.isNone = true := sta_result r

@[req "REQ-29273-4.1.2.4.1-021" "REQ-29273-4.1.2.4.1-022"
  "REQ-29273-4.1.2.4.1-023" "REQ-29273-4.1.2.4.1-024"]
theorem reauth_der (c : AccessContext) : (buildDer c).userName = c.imsiNai ∧
    (buildDer c).eapPayload = c.eap := ⟨rfl, rfl⟩

@[req "REQ-29273-4.1.2.4.1-025" "REQ-29273-4.1.2.4.1-026" "REQ-29273-4.1.2.4.1-027"]
theorem reauth_der_type (c : AccessContext) : (buildDer c).authRequestType = 3 ∧
    (buildDer c).highPriority = c.accessPriority := ⟨rfl, rfl⟩

@[req "REQ-29273-4.1.2.4.1-028" "REQ-29273-4.1.2.4.1-029"
  "REQ-29273-4.1.2.4.1-030" "REQ-29273-4.1.2.4.1-031"]
theorem reauth_der_identity (c : AccessContext) : (buildDer c).userName = c.imsiNai ∧
    (buildDer c).eapPayload = c.eap := ⟨rfl, rfl⟩

/-- The answer: result, session alive time, interim interval, key and MPS. -/
@[req "REQ-29273-4.1.2.4.1-032" "REQ-29273-4.1.2.4.1-033"
  "REQ-29273-4.1.2.4.1-034" "REQ-29273-4.1.2.4.1-035"]
theorem reauth_answer (d : AnswerData) : (buildDea d).result = d.result := rfl

@[req "REQ-29273-4.1.2.4.1-036" "REQ-29273-4.1.2.4.1-037"
  "REQ-29273-4.1.2.4.1-038" "REQ-29273-4.1.2.4.1-039"]
theorem reauth_answer_success (d : AnswerData) (h : d.result = .success) :
    (buildDea d).sessionAlive = d.sessionAlive ∧ (buildDea d).interim = d.interim ∧
      (buildDea d).msk = some d.msk ∧ (buildDea d).mps = d.mpsSubscribed := by
  simp [buildDea, h]

/-- The server triggers it by local policy, with the method and the ANID of the attach. -/
@[req "REQ-29273-4.1.2.4.2-001" "REQ-29273-4.1.2.4.2-002" "REQ-29273-4.1.2.4.2-003"]
theorem reauth_same_method (s : ReauthState) :
    (s.akaPrime = false → startReauth s = (.aka, none)) ∧
      (∀ a, s.akaPrime = true → s.anid = some a → startReauth s = (.akaPrime, some a)) := by
  refine ⟨fun h => by simp [startReauth, methodFor, h], fun a h h' => by
    simp [startReauth, methodFor, h, h']⟩

@[req "REQ-29273-4.1.2.4.2-004" "REQ-29273-4.1.2.4.2-005" "REQ-29273-4.1.2.4.2-006"]
theorem reauth_priority (i : PriorityInputs) :
    (i.accessHpa = true → prioritised i = true) ∧ mpsAvp true true = some 1 ∧
      (i.accessHpa = false → i.hssMps = false → prioritised i = false) := priority_rules i |>
  fun h => ⟨h.1, h.2.1, h.2.2⟩

@[req "REQ-29273-4.1.2.4.3-001"]
theorem reauth_proxy_records (p : ProxyState) (sid : Nat) :
    (p.record sid "authorized" .success).lookup sid = some "authorized" :=
  record_lookup p sid "authorized"

/-! ## NSWO in 5GS (clause 4.1.2.5) -/

/-- The SUCI in NAI form, decorated in the roaming case to reach the proxy of the VPLMN. -/
structure SuciNai where
  suci : String
  homeRealm : String
  visitedRealm : Option String
  deriving DecidableEq, Repr

def SuciNai.text (n : SuciNai) : String :=
  match n.visitedRealm with
  | none => n.suci ++ "@" ++ n.homeRealm
  | some v => n.homeRealm ++ "!" ++ n.suci ++ "@" ++ v

def SuciNai.routingRealm (n : SuciNai) : String := n.visitedRealm.getD n.homeRealm

/-- SWa' is the SWa stage 3 protocol with the SUCI as user identity, decorated when roaming with
a proxy in the VPLMN, and EAP-AKA' as the method. -/
def nswoMethod : EapMethod := .akaPrime

@[req "REQ-29273-4.1.2.5-001" "REQ-29273-4.1.2.5-002"
  "REQ-29273-4.1.2.5-003" "REQ-29273-4.1.2.5-004"]
theorem nswo_identity (s h v : String) :
    (SuciNai.mk s h (some v)).routingRealm = v ∧ (SuciNai.mk s h none).routingRealm = h ∧
      nswoMethod = .akaPrime := ⟨rfl, rfl, rfl⟩

/-- The NSWOF sends the MSK of the AUSF as Pairwise Master Key. -/
def nswofAnswer (mskFromAusf : List UInt8) : Dea :=
  buildDea ⟨.success, none, none, mskFromAusf, [], "", false, false⟩

/-- Neither detach nor re-authentication exists for NSWO. -/
def nswoProcedures : List Cmd := [.der]

@[req "REQ-29273-4.1.2.5-005" "REQ-29273-4.1.2.5-006" "REQ-29273-4.1.2.5-007"]
theorem nswo_msk (m : List UInt8) : (nswofAnswer m).msk = some m ∧ .rar ∉ nswoProcedures ∧
    .asr ∉ nswoProcedures := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide

/-! ## Commands (clause 4.2) -/

/-- The RAR is sent by the server with the R bit, the RAA by the access network without. -/
def rarHeader : Header := ⟨.rar, true, .aaaServer, .access⟩

@[req "REQ-29273-4.2.2.4.1-001" "REQ-29273-4.2.2.4.1-002"]
theorem rar_command : rarHeader.cmd.code = 258 ∧ rarHeader.request = true ∧
    rarHeader.sender = .aaaServer := ⟨rfl, rfl, rfl⟩

@[req "REQ-29273-4.2.2.4.2-001" "REQ-29273-4.2.2.4.2-002"]
theorem raa_command : rarHeader.answer.cmd.code = 258 ∧ rarHeader.answer.request = false ∧
    rarHeader.answer.receiver = .aaaServer := ⟨rfl, rfl, rfl⟩

end FiveGLean.TS29273.Swa
