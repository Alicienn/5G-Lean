/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.PcscfGeneral

/-!
# TS 24.229 clause 5.2.2: registration at the P-CSCF

Selection of the security mechanism, processing of the REGISTER request (Path, charging,
forwarding towards the home network with fallback to another node), IMS AKA security
associations, SIP digest with and without TLS, NASS-IMS and GPRS-IMS bundled authentication,
and what is stored on the 200 (OK).
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Listening ports and mechanism selection -/

/-- Unprotected REGISTER requests are accepted on the SIP default port and on the port
advertised at P-CSCF discovery. -/
@[req "REQ-24229-5.2.2.1-001" "REQ-24229-5.2.2.1-002"]
def acceptsUnprotectedOn (advertised : Option Nat) (port : Nat) : Bool :=
  port == 5060 || advertised == some port

/-- The access over which the REGISTER arrived. -/
inductive RegisterAccess where
  | threeGpp | nass | other
  deriving DecidableEq, Repr

/-- What of a REGISTER request selects the mechanism. -/
structure MechanismInput where
  /-- A signalling plane mechanism the P-CSCF selects from Security-Client, with "sec-agree"
  in Require and Proxy-Require. -/
  selected : Option String := none
  authorization : Bool
  akaV2 : Bool := false
  overTls : Bool := false
  isEPcscf : Bool := false
  access : RegisterAccess
  /-- The P-CSCF supports SIP digest, NASS bundled authentication. -/
  digest : Bool := true
  bundled : Bool := true
  nassQueryOk : Bool := true
  deriving DecidableEq, Repr

/-- The procedures the P-CSCF follows. -/
inductive PcscfMechanism where
  | ipsecAka | tlsDigest | gprsBundled | nassAndDigest | nassOnly | digestNoTls | eAka
  deriving DecidableEq, Repr

/-- The selection rules of clause 5.2.2.1. -/
@[req "REQ-24229-5.2.2.1-003" "REQ-24229-5.2.2.1-005" "REQ-24229-5.2.2.1-008"
  "REQ-24229-5.2.2.1-006"]
def selectMechanism (i : MechanismInput) : Option PcscfMechanism :=
  match i.selected with
  | some "ipsec-3gpp" => some .ipsecAka
  | some "tls" => some .tlsDigest
  | _ =>
    let nass := i.digest && i.bundled && i.nassQueryOk
    if !i.authorization then
      match i.access with
      | .threeGpp => some .gprsBundled
      | .nass =>
        if nass then some .nassAndDigest
        else if i.bundled && i.nassQueryOk then some .nassOnly
        else some .digestNoTls
      | .other => some .digestNoTls
    else if i.akaV2 && i.overTls && i.isEPcscf then some .eAka
    else match i.access with
      | .nass => if nass then some .nassAndDigest else some .digestNoTls
      | _ => some .digestNoTls

/-- When the P-CSCF selects no signalling plane mechanism, it follows neither IPsec nor TLS
with a negotiated security agreement. -/
theorem no_signalling_selection (i : MechanismInput) (h : i.selected = none) :
    selectMechanism i ≠ some .ipsecAka ∧ selectMechanism i ≠ some .tlsDigest := by
  unfold selectMechanism
  simp only [h]
  repeat' split
  all_goals simp

/-- If the NASS query fails only the digest steps are done. -/
@[req "REQ-24229-5.2.2.1-007" "REQ-24229-5.2.2.1-009"]
theorem nass_query_failure_digest (i : MechanismInput) (hs : i.selected = none)
    (ha : i.access = .nass) (hq : i.nassQueryOk = false) (hk : i.akaV2 = false) :
    selectMechanism i = some .digestNoTls := by
  cases h : i.authorization <;> simp [selectMechanism, hs, ha, hq, hk, h]

/-- Later registrations keep the mechanism of the first. -/
@[req "REQ-24229-5.2.2.1-010"]
def mechanismFor (stored new : Option PcscfMechanism) : Option PcscfMechanism := stored.or new

/-! ## Processing the REGISTER request -/

/-- The configuration of the P-CSCF used for Path and charging. -/
structure PcscfConfig where
  uri : String
  /-- Operator string identifying the sending network. -/
  network : String
  homeNetworkId : String
  visitedNetworkString : String := ""
  /-- Icid generated for this request (TS 32.260). -/
  icid : String := ""
  trafficLeg : Bool := false
  deriving DecidableEq, Repr

/-- The Path entry: the P-CSCF URI with the IMS flow token in the user part, "ob", and an
indication that requests on it are UE-terminating ("term"). -/
@[req "REQ-24229-5.2.2.1-012" "REQ-24229-5.2.2.1-013" "REQ-24229-5.2.2.1-017"]
def pathHeader (c : PcscfConfig) (token : String) (ob iotl : Bool) : Header :=
  { name := "Path", value := "sip:" ++ token ++ "@" ++ c.uri,
    params := [flag "term"] ++ (if ob then [flag "ob"] else []) ++
      (if iotl && c.trafficLeg then [pv "iotl" "homeB-visitedB"] else []) }

/-- The Path URI carries the flow token in its user part, and "ob" when asked. -/
@[req "REQ-24229-5.2.2.1-043"]
theorem pathHeader_token (c : PcscfConfig) (token : String) (iotl : Bool) :
    (pathHeader c token true iotl).value = "sip:" ++ token ++ "@" ++ c.uri ∧
      (pathHeader c token true iotl).hasParam "ob" = true := by
  cases h : iotl && c.trafficLeg <;> exact ⟨rfl, rfl⟩

/-- Whether the situation calls for "iotl" on the Path URI. -/
def pathIotl (roaming atHome localPolicy : Bool) : Bool := roaming && !atHome && localPolicy

/-- "iotl" is appended exactly when the traffic leg indication is supported, the UE is roaming,
the P-CSCF is not in the home network and local policy requires it. -/
@[req "REQ-24229-5.2.2.1-044" "REQ-24229-5.2.2.1-045" "REQ-24229-5.2.2.1-046"
  "REQ-24229-5.2.2.1-047"]
theorem pathHeader_iotl (c : PcscfConfig) (token : String) (ob roaming atHome policy : Bool) :
    (pathHeader c token ob (pathIotl roaming atHome policy)).hasParam "iotl" = true ↔
      c.trafficLeg = true ∧ roaming = true ∧ atHome = false ∧ policy = true := by
  cases ob <;> cases roaming <;> cases atHome <;> cases policy <;> cases h : c.trafficLeg <;>
    simp [pathIotl, pathHeader, h, Header.hasParam, Header.param?, flag, pv]

/-- Flow tokens: one per registration and one per flow; refreshes keep the URI of the
registration. -/
structure FlowTokens where
  next : Nat := 0
  /-- (private identity, flow) to token. -/
  assigned : List ((String × Nat) × Nat) := []
  deriving Repr

/-- The token of a registration flow, allocating a fresh one the first time. -/
@[req "REQ-24229-5.2.2.1-015" "REQ-24229-5.2.2.1-016"]
def FlowTokens.get (t : FlowTokens) (key : String × Nat) : Nat × FlowTokens :=
  match t.assigned.find? (·.1 == key) with
  | some p => (p.2, t)
  | none => (t.next, { next := t.next + 1, assigned := (key, t.next) :: t.assigned })

/-- A refresh uses the same token as the registration. -/
theorem FlowTokens.get_refresh (t : FlowTokens) (k : String × Nat) :
    ((t.get k).2.get k).1 = (t.get k).1 := by
  cases h : t.assigned.find? (·.1 == k) with
  | some p => simp [FlowTokens.get, h]
  | none => simp [FlowTokens.get, h]

/-- The charging vector: icid and a type 1 "orig-ioi" naming the sending network, never a
"term-ioi". -/
@[req "REQ-24229-5.2.2.1-018"]
def requestChargingVector (c : PcscfConfig) : Header :=
  { name := "P-Charging-Vector", value := "",
    params := [pv "icid-value" c.icid, pv "orig-ioi" ("Type 1" ++ c.network)] }

@[req "REQ-24229-5.2.2.1-019"]
theorem requestChargingVector_no_term (c : PcscfConfig) :
    (requestChargingVector c).hasParam "term-ioi" = false := rfl

/-- What the P-CSCF does to the Via header field of a REGISTER: "received" when the sent-by
is a domain name or differs from the source address. -/
@[req "REQ-24229-5.2.2.1-020" "REQ-24229-F.2.2.2-007"]
def addReceived (sentByIsFqdn : Bool) (sentBy source : String) (via : Header) : Header :=
  if sentByIsFqdn || sentBy != source then
    { via with params := via.params ++ [pv "received" source] }
  else via

/-- The "integrity-protected" parameter of the Authorization header field is never taken from
the UE. -/
def stripIntegrity (h : Header) : Header :=
  if h.name = "Authorization" then
    { h with params := h.params.filter (·.name != "integrity-protected") }
  else h

/-- The REGISTER forwarded towards the home network. Media plane only Security-Client header
fields are removed. -/
def forwardedRegister (c : PcscfConfig) (path : Header) (priority : Option String)
    (roaming : Bool) (m : Msg) : Msg :=
  let m := { m with headers := (m.headers.map stripIntegrity).filter fun h =>
    !(h.name == "Security-Client" && h.hasParam "mediasec") }
  m.add ([path, hdr "Require" "path", requestChargingVector c,
    hdr "P-Visited-Network-ID" (if roaming then c.visitedNetworkString else c.homeNetworkId)] ++
    priority.toList.map (hdr "Resource-Priority"))

/-- A priority request (clause 4.11) gets a Resource-Priority value when one is available. -/
@[req "REQ-24229-5.2.2.1-021"]
def registerPriority (prioritySupport isPriority : Bool) (value : Option String) :
    Option String := if prioritySupport && isPriority then value else none

/-- The media plane mechanisms announced by the UE are stored. -/
def storedUeMediaSecurity (m : Msg) : List String :=
  ((m.all "Security-Client").filter (·.hasParam "mediasec")).map (·.value)

/-! ## Forwarding towards the home network -/

/-- Where the P-CSCF forwards the request: depending on where it is and on local policy. -/
inductive NextHopKind where
  | exitPoint | entryPoint | icscf
  deriving DecidableEq, Repr

def nextHopKind (visited ibcfRequired : Bool) : NextHopKind :=
  if !visited then .icscf else if ibcfRequired then .exitPoint else .entryPoint

/-- The outcome of one forwarding attempt. -/
inductive Attempt where
  | noResponse
  | response (code : Nat)
  deriving DecidableEq, Repr

/-- Whether another node is to be tried. -/
def failedAttempt : Attempt → Bool
  | .noResponse => true
  | .response c => (300 ≤ c && c < 400) || c == 480

/-- Try the candidates (entry or exit points, ATCFs, I-CSCFs) in order; answer 504 when all
fail. -/
@[req "REQ-24229-5.2.2.1-022" "REQ-24229-5.2.2.1-024" "REQ-24229-5.2.2.1-025"
  "REQ-24229-5.2.2.1-026"]
def forwardTo (try_ : String → Attempt) : List String → Nat ⊕ String
  | [] => .inl 504
  | a :: rest => if failedAttempt (try_ a) then forwardTo try_ rest else .inr a

@[req "REQ-24229-5.2.2.1-027"]
theorem forwardTo_all_fail (t : String → Attempt) (l : List String)
    (h : ∀ a ∈ l, failedAttempt (t a) = true) : forwardTo t l = .inl 504 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [forwardTo, h a (List.mem_cons_self), ite_true]
    exact ih fun b hb => h b (List.mem_cons_of_mem a hb)

/-- A selected node is one that did not fail. -/
theorem forwardTo_selected (t : String → Attempt) (l : List String) (a : String)
    (h : forwardTo t l = .inr a) : failedAttempt (t a) = false := by
  induction l with
  | nil => cases h
  | cons b rest ih =>
    unfold forwardTo at h
    cases hb : failedAttempt (t b) with
    | true => rw [hb] at h; exact ih h
    | false => rw [hb] at h; cases h; exact hb

/-! ## The 200 (OK) response -/

/-- What the P-CSCF keeps about a registration. -/
structure PcscfRegistration where
  contact : String
  session : Nat
  serviceRoute : List String
  /-- Default public user identity first. -/
  identities : List String
  chargingAddresses : List String
  termIoi : Option String := none
  /-- The S-CSCF applied RFC 5626. -/
  outbound : Bool := false
  thigPath : Option String := none
  deriving DecidableEq, Repr

def PcscfRegistration.defaultIdentity (r : PcscfRegistration) : Option String :=
  r.identities.head?

/-- Whether a response conveys a registration (expiration different from zero). -/
@[req "REQ-24229-5.2.2.1-028"]
def isRegistration (expires : Nat) : Bool := expires != 0

/-- Store what the 200 (OK) carries; it replaces the list previously held for this contact. -/
@[req "REQ-24229-5.2.2.1-030" "REQ-24229-5.2.2.1-031" "REQ-24229-5.2.2.1-033"
  "REQ-24229-5.2.2.1-048"]
def storeRegistration (rs : List PcscfRegistration) (resp : Msg) (contact : String)
    (session : Nat) (visited : Bool) : List PcscfRegistration :=
  { contact := contact, session := session,
    serviceRoute := resp.values "Service-Route",
    identities := resp.values "P-Associated-URI",
    chargingAddresses := resp.values "P-Charging-Function-Addresses",
    termIoi := (resp.header? "P-Charging-Vector").bind (·.paramValue? "term-ioi"),
    outbound := resp.hasValue "Require" "outbound",
    thigPath := if visited then
      (resp.all "Feature-Caps").findSome? (·.paramValue? "+g.3gpp.thig-path") else none }
    :: rs.filter (·.contact != contact)

/-- The Service-Route and identities of the 200 (OK) are stored for the contact. -/
theorem storeRegistration_head (rs : List PcscfRegistration) (resp : Msg) (contact : String)
    (session : Nat) (visited : Bool) :
    (storeRegistration rs resp contact session visited).head?.map
        (fun r => (r.contact, r.serviceRoute, r.identities)) =
      some (contact, resp.values "Service-Route", resp.values "P-Associated-URI") := rfl

/-- Requests from the UE are checked against the stored Service-Route. -/
@[req "REQ-24229-5.2.2.1-032"]
def validRoute (r : PcscfRegistration) (route : List String) : Bool := route == r.serviceRoute

/-- With "outbound" confirmed, requests to the UE are routed as in RFC 5626, else RFC 3261. -/
def routesByFlow (r : PcscfRegistration) : Bool := r.outbound

/-- The response forwarded to the UE: barred identities beyond the first are removed by a
static policy in the home network, and the THIG path capability is never forwarded. A UE
behind NAT that offered "keep" gets a value. -/
@[req "REQ-24229-5.2.2.1-034" "REQ-24229-5.2.2.1-037" "REQ-24229-5.2.2.1-038"]
def responseToUe (onlyDefault behindNat : Bool) (keep : String) (resp : Msg) : Msg :=
  let first := (resp.values "P-Associated-URI").head?
  let headers := resp.headers.filter fun h =>
    !(onlyDefault && h.name == "P-Associated-URI" && some h.value != first)
  let headers := headers.map fun h =>
    if h.name = "Feature-Caps" then
      { h with params := h.params.filter (·.name != "+g.3gpp.thig-path") }
    else if h.name = "Via" ∧ behindNat ∧ h.hasParam "keep" then
      { h with params := h.params.map fun p =>
          if p.name = "keep" then pv "keep" keep else p }
    else h
  toUe { resp with headers := headers }

/-- A TCP connection of a UE behind NAT stays open during the registration. -/
@[req "REQ-24229-5.2.2.1-039"]
def mayCloseConnection (behindNat registered : Bool) : Bool := !(behindNat && registered)

/-! ## IMS AKA (clause 5.2.2.2) -/

/-- What the P-CSCF knows about how a REGISTER arrived. -/
inductive Reception where
  /-- Protected by the temporary set of the ongoing authentication, with a response. -/
  | temporaryWithResponse
  /-- Protected by the temporary set, without an authentication challenge response. -/
  | temporaryWithoutResponse
  /-- Protected by the set of the last successful authentication. -/
  | established
  | unprotected
  deriving DecidableEq, Repr

/-- The "integrity-protected" value inserted with IMS AKA. -/
@[req "REQ-24229-5.2.2.2-002"]
def akaIntegrity : Reception → String
  | .temporaryWithResponse | .established => "yes"
  | .temporaryWithoutResponse | .unprotected => "no"

/-- The two directions of the flow from the P-CSCF: its protected client port to the UE's
protected server port over UDP, and the reverse direction on its protected server port. -/
@[req "REQ-24229-5.2.2.2-005"]
def pcscfFlow (pcscfClient pcscfServer ueClient ueServer : Nat) :
    (Nat × Nat) × (Nat × Nat) := ((pcscfClient, ueServer), (ueClient, pcscfServer))

/-- Over TCP the connection is set up by the P-CSCF from its client port to the UE's server
port. -/
def pcscfTcpFlow (pcscfClient ueServer : Nat) : Nat × Nat := (pcscfClient, ueServer)

/-- "rport" and "received" from the source of an unprotected request. -/
@[req "REQ-24229-5.2.2.2-010" "REQ-24229-5.2.2.4-006"]
def stampSource (address port : String) (via : Header) : Header :=
  { via with params :=
      (via.params.map fun p => if p.name = "rport" then pv "rport" port else p) ++
      [pv "received" address] }

/-- What the P-CSCF does with the security agreement header fields of a REGISTER. -/
inductive SecCheck where
  | forward
  | reject4xx
  | reject403
  deriving DecidableEq, Repr

/-- The header fields of the request and what was exchanged before. -/
structure SecInput where
  reception : Reception
  client : Option String
  verify : Option String
  /-- Security-Server sent earlier and Security-Client of the challenged REGISTER. -/
  sentServer : String := ""
  challengedClient : String := ""
  privateId : String := ""
  challengedId : String := ""
  deriving DecidableEq, Repr

/-- Checks of a REGISTER with IMS AKA: Security-Client must be there; over a temporary
association Security-Verify and Security-Client must mirror what was exchanged; the private
user identity must be the one challenged. -/
@[req "REQ-24229-5.2.2.2-008" "REQ-24229-5.2.2.2-009" "REQ-24229-5.2.2.2-011"
  "REQ-24229-5.2.2.2-012"]
def akaCheck (i : SecInput) : SecCheck :=
  match i.reception with
  | .unprotected => if i.client.isSome then .forward else .reject4xx
  | .temporaryWithResponse | .temporaryWithoutResponse =>
    if i.verify != some i.sentServer || i.client != some i.challengedClient then .reject4xx
    else if i.privateId != i.challengedId then .reject403
    else .forward
  | .established =>
    if i.client.isNone then .reject4xx
    else if i.privateId != i.challengedId then .reject403
    else .forward

theorem akaCheck_mismatch (i : SecInput) (h : i.reception = .temporaryWithResponse)
    (hm : i.verify ≠ some i.sentServer) : akaCheck i = .reject4xx := by
  simp [akaCheck, h, bne_iff_ne.mpr hm]

/-- A request that passes over a temporary association names the challenged identity. -/
theorem akaCheck_identity (i : SecInput) (h : i.reception = .temporaryWithResponse)
    (hf : akaCheck i = .forward) : i.privateId = i.challengedId := by
  simp only [akaCheck, h] at hf
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · simp_all

/-- On an established association Security-Client is expected and the private identity must
not change. -/
@[req "REQ-24229-5.2.2.2-045"]
theorem akaCheck_established (i : SecInput) (h : i.reception = .established)
    (hf : akaCheck i = .forward) :
    i.client.isSome = true ∧ i.privateId = i.challengedId := by
  simp only [akaCheck, h] at hf
  split at hf
  · cases hf
  · split at hf
    · cases hf
    · rename_i hc hp
      refine ⟨?_, by simpa using hp⟩
      cases hcl : i.client <;> simp_all

/-- Security-Client and Security-Verify are removed (and stored) before forwarding. -/
@[req "REQ-24229-5.2.2.2-014" "REQ-24229-5.2.2.2-015" "REQ-24229-5.2.2.4-011"]
def removeAgreement (m : Msg) : Msg := (m.remove "Security-Client").remove "Security-Verify"

/-- What happens to a 401 (Unauthorized) from the registrar: "ck" and "ik" are taken out and
kept; only then is it forwarded, with a Security-Server header field. -/
structure Challenged where
  toUe : Msg
  ck : Option String
  ik : Option String
  deriving Repr

@[req "REQ-24229-5.2.2.2-022" "REQ-24229-5.2.2.2-023" "REQ-24229-F.2.2.2-030"
  "REQ-24229-K.2.2.2.2-029"]
def on401Aka (securityServer : String) (resp : Msg) : Challenged :=
  let auth := resp.header? "WWW-Authenticate"
  let headers := resp.headers.map fun h =>
    if h.name = "WWW-Authenticate" then
      { h with params := h.params.filter fun p => p.name != "ck" && p.name != "ik" }
    else h
  { toUe := toUe ({ resp with headers := headers }.add [hdr "Security-Server" securityServer]),
    ck := auth.bind (·.paramValue? "ck"), ik := auth.bind (·.paramValue? "ik") }

/-- The keys never reach the UE. -/
theorem on401Aka_no_keys (s : String) (resp : Msg) :
    ∀ h ∈ (on401Aka s resp).toUe.headers, h.name = "WWW-Authenticate" →
      h.hasParam "ck" = false ∧ h.hasParam "ik" = false := by
  intro h hm hn
  simp only [on401Aka, FiveGLean.TS24229.toUe, dropWhere, Msg.add, List.mem_filter,
    List.mem_append, List.mem_map, List.mem_singleton] at hm
  rcases hm.1 with ⟨x, _, hx⟩ | hx
  · by_cases hw : x.name = "WWW-Authenticate"
    · rw [ite_eq_left hw] at hx
      subst hx
      have gone : ∀ n, (n = "ck" ∨ n = "ik") → (x.params.filter fun p =>
          p.name != "ck" && p.name != "ik").find? (·.name == n) = none := by
        intro n hn
        rw [List.find?_eq_none]
        intro q hq heq
        have hq' := (List.mem_filter.mp hq).2
        rw [eq_of_beq heq] at hq'
        rcases hn with rfl | rfl <;> simp at hq'
      simp only [Header.hasParam, Header.param?]
      rw [gone "ck" (.inl rfl), gone "ik" (.inr rfl)]
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hw] at hx
      subst hx
      exact absurd hn hw
  · subst hx
    simp [hdr] at hn

/-- The security association support of the P-CSCF. -/
def pcscfSupportsIpsec (mechanisms : List String) (algorithms : List String) : Bool :=
  mechanisms.contains "ipsec-3gpp" && !algorithms.isEmpty

/-- A set of security associations and its SIP level lifetime (absolute end). -/
structure SaSet where
  id : Nat
  endsAt : Nat
  deriving DecidableEq, Repr

/-- The sets held towards one UE. -/
structure SaState where
  temporary : Option SaSet := none
  /-- Established and in use. -/
  current : Option SaSet := none
  /-- Established but not yet taken into use. -/
  fresh : Option SaSet := none
  deriving DecidableEq, Repr

/-- On a 401 a new temporary set replaces any previous one, with the reg-await-auth lifetime. -/
@[req "REQ-24229-5.2.2.2-020" "REQ-24229-5.2.2.2-026"]
def SaState.challenge (s : SaState) (id now awaitAuth : Nat) : SaState :=
  { s with temporary := some ⟨id, now + awaitAuth⟩ }

/-- Where a 401 is sent for an unprotected request: the "received" address and "rport" port
over UDP, the same connection over TCP. -/
@[req "REQ-24229-5.2.2.2-027" "REQ-24229-5.2.2.2-028" "REQ-24229-5.2.2.4-023"
  "REQ-24229-5.2.2.4-024"]
def challengeTarget (tcp : Bool) (received : String) (rport : Nat) (connection : String) :
    String ⊕ (String × Nat) := if tcp then .inl connection else .inr (received, rport)

/-- On the 200 (OK): the lifetime of the set becomes the longer of its previous one and the
registration plus 30 s. After an initial authentication the new set is used at once and the
rest deleted; after a re-authentication the old one stays in use until the new one is. -/
@[req "REQ-24229-5.2.2.2-035" "REQ-24229-5.2.2.2-039" "REQ-24229-5.2.2.2-041"]
def SaState.registered (s : SaState) (now registration : Nat) (initial : Bool) : SaState :=
  let lifetime (x : SaSet) : SaSet := { x with endsAt := max x.endsAt (now + registration + 30) }
  match s.temporary with
  | none => { s with current := s.current.map lifetime }
  | some t =>
    let longest := max ((s.current.map (·.endsAt)).getD 0) (now + registration + 30)
    let t : SaSet := { t with endsAt := longest }
    if initial then { current := some t } else { current := s.current, fresh := some t }

/-- A message received over the new set takes it into use; the old one is cut to 64*T1. -/
@[req "REQ-24229-5.2.2.2-031" "REQ-24229-5.2.2.2-032" "REQ-24229-5.2.2.2-033"]
def SaState.takeIntoUse (s : SaState) (now t1x64 : Nat) : SaState × Option SaSet :=
  match s.fresh with
  | none => (s, none)
  | some f =>
    ({ s with current := some f, fresh := none },
      s.current.map fun o => { o with endsAt := min o.endsAt (now + t1x64) })

/-- When the set in use has less than 64*T1 left and the new one is not yet used, use the new
one. -/
@[req "REQ-24229-5.2.2.2-034"]
def SaState.aboutToExpire (s : SaState) (now t1x64 : Nat) : SaState :=
  if (s.current.any fun c => c.endsAt - now < t1x64) && s.fresh.isSome then
    { s with current := s.fresh, fresh := none }
  else s

/-- Expired associations are deleted. -/
@[req "REQ-24229-5.2.2.2-042"]
def SaState.purge (s : SaState) (now : Nat) : SaState :=
  let live (x : Option SaSet) := x.filter fun a => now < a.endsAt
  { temporary := live s.temporary, current := live s.current, fresh := live s.fresh }

/-- Re-authentication keeps the set that carried the request in use. -/
@[req "REQ-24229-5.2.2.2-036" "REQ-24229-5.2.2.2-038" "REQ-24229-5.2.2.2-040"
  "REQ-24229-5.2.2.2-037"]
theorem reauth_keeps_current (s : SaState) (t : SaSet) (h : s.temporary = some t)
    (now r : Nat) : (s.registered now r false).current = s.current ∧
      (s.registered now r false).fresh.map (·.id) = some t.id := by
  simp [SaState.registered, h]

/-- A re-authentication does not touch the temporary set bookkeeping of the set in use. -/
theorem reauth_no_switch (s : SaState) (now r : Nat) (h : s.temporary = none) :
    (s.registered now r false).fresh = s.fresh := by
  simp [SaState.registered, h]

/-- The established lifetime covers the registration. -/
theorem registered_initial_covers (s : SaState) (t : SaSet) (h : s.temporary = some t)
    (now r : Nat) : ∀ c, (s.registered now r true).current = some c → now + r + 30 ≤ c.endsAt := by
  intro c hc
  simp only [SaState.registered, h, ite_true, Option.some.injEq] at hc
  subst hc
  exact Nat.le_max_right _ _

/-! ## SIP digest without TLS (clause 5.2.2.3) -/

/-- The "integrity-protected" value with SIP digest without TLS. -/
def digestIntegrity (mapped response : Bool) : Option String :=
  if mapped then some "ip-assoc-yes" else if response then some "ip-assoc-pending" else none

/-- An IP association: the source address and port, the sent-by and the identities. -/
structure IpAssociation where
  address : String
  port : Nat
  sentBy : String
  privateId : String
  publicIds : List String
  deriving DecidableEq, Repr

/-- A 500 or 504 to a REGISTER of an associated UE deletes the association. -/
@[req "REQ-24229-5.2.2.3-002"]
def onRegisterError (as_ : List IpAssociation) (code : Nat) (address : String) (port : Nat) :
    List IpAssociation :=
  if code = 500 ∨ code = 504 then
    as_.filter fun a => !(a.address == address && a.port == port)
  else as_

/-- A 401 gets the media plane Security-Server and goes back unprotected. -/
@[req "REQ-24229-5.2.2.3-004"]
def on401Digest (mediaMechanisms : List String) (resp : Msg) : Msg :=
  toUe (resp.add (mediaMechanisms.map fun m =>
    { name := "Security-Server", value := m, params := [flag "mediasec"] }))

/-- On the 200 (OK) the association is created, replacing any with the same address and port
(whatever its private user identity). -/
@[req "REQ-24229-5.2.2.3-007" "REQ-24229-5.2.2.3-008"]
def createAssociation (as_ : List IpAssociation) (expires : Nat) (new : IpAssociation) :
    List IpAssociation :=
  if expires = 0 then as_
  else new :: as_.filter fun a => !(a.address == new.address && a.port == new.port)

/-- After creation there is one association per address and port: the new one. -/
theorem createAssociation_unique (as_ : List IpAssociation) (e : Nat) (n a : IpAssociation)
    (he : e ≠ 0) (h : a ∈ createAssociation as_ e n) (ha : a.address = n.address)
    (hp : a.port = n.port) : a = n := by
  simp only [createAssociation, he, ite_false, List.mem_cons, List.mem_filter] at h
  rcases h with rfl | ⟨_, h⟩
  · rfl
  · simp [ha, hp] at h

/-! ## SIP digest with TLS (clause 5.2.2.4) -/

/-- Support of TLS and its ciphersuites (TS 33.203). -/
def pcscfSupportsTls (tls ciphersuites : Bool) : Bool := !tls || ciphersuites

/-- The TLS state under which a REGISTER is received. -/
inductive TlsReception where
  | unprotected
  /-- Session of an ongoing authentication, not yet bound to a private identity. -/
  | pending
  /-- Session of a previous authentication, bound to a private identity. -/
  | bound (privateId : String)
  deriving DecidableEq, Repr

/-- What the P-CSCF does with a REGISTER over TLS. -/
structure TlsResult where
  check : SecCheck
  integrity : Option String
  deriving DecidableEq, Repr

/-- The checks of clause 5.2.2.4. -/
@[req "REQ-24229-5.2.2.4-005" "REQ-24229-5.2.2.4-008" "REQ-24229-5.2.2.4-009"
  "REQ-24229-5.2.2.4-018"]
def tlsCheck (r : TlsReception) (i : SecInput) (hasResponse requireAgreement : Bool) :
    TlsResult :=
  match r with
  | .unprotected =>
    if requireAgreement && i.client.isNone then ⟨.reject4xx, none⟩ else ⟨.forward, none⟩
  | .pending =>
    if !hasResponse then ⟨.reject403, none⟩
    else if i.privateId != i.challengedId then ⟨.reject403, none⟩
    else if i.verify != some i.sentServer || i.client != some i.challengedClient then
      ⟨.reject4xx, none⟩
    else ⟨.forward, some "tls-pending"⟩
  | .bound p =>
    if i.privateId != p then ⟨.reject403, none⟩
    else if i.verify != some i.sentServer || i.client != some i.challengedClient then
      ⟨.reject4xx, none⟩
    else ⟨.forward, some "tls-yes"⟩

/-- A different private user identity is refused with 403. -/
@[req "REQ-24229-5.2.2.4-013"]
theorem tls_bound_other_identity (i : SecInput) (p : String) (h : i.privateId ≠ p)
    (a b : Bool) : (tlsCheck (.bound p) i a b).check = .reject403 := by
  simp [tlsCheck, bne_iff_ne.mpr h]

theorem tls_forward_has_integrity (i : SecInput) (p : String) (a b : Bool)
    (h : (tlsCheck (.bound p) i a b).check = .forward) :
    (tlsCheck (.bound p) i a b).integrity = some "tls-yes" := by
  revert h
  simp only [tlsCheck]
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · intro _; rfl

/-- A REGISTER passes on a session not yet bound only with a response, the challenged
identity and matching security header fields, and is then marked "tls-pending". -/
@[req "REQ-24229-5.2.2.4-028" "REQ-24229-5.2.2.4-029" "REQ-24229-5.2.2.4-030"]
theorem tls_pending_forward (i : SecInput) (hasResponse a : Bool)
    (h : (tlsCheck .pending i hasResponse a).check = .forward) :
    hasResponse = true ∧ i.privateId = i.challengedId ∧
      i.verify = some i.sentServer ∧ i.client = some i.challengedClient ∧
      (tlsCheck .pending i hasResponse a).integrity = some "tls-pending" := by
  revert h
  simp only [tlsCheck]
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split
      · intro h; cases h
      · rename_i hr hp hm
        intro _
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, ne_eq, Decidable.not_not] at hm
        exact ⟨by simpa using hr, by simpa using hp, hm.1, hm.2, rfl⟩

/-- Forwarding removes and stores Security-Client, removes Security-Verify, and an FQDN in
Contact must resolve to the address of the TLS session. -/
@[req "REQ-24229-5.2.2.4-012"]
def contactResolvesToSession (fqdn : Bool) (resolved session : String) : Bool :=
  !fqdn || resolved == session

/-- The 401 gets the selected mechanism in Security-Server and goes over the same TLS session
or connection, or to "received"/"rport" over UDP. -/
@[req "REQ-24229-5.2.2.4-020"]
def on401Tls (mediaMechanisms : List String) (resp : Msg) : Msg :=
  on401Digest mediaMechanisms (resp.add [hdr "Security-Server" "tls"])

/-- The TLS association of a registration. -/
structure TlsAssociation where
  address : String
  port : Nat
  sessionId : Nat
  privateId : String
  publicIds : List String
  deriving DecidableEq, Repr

@[req "REQ-24229-5.2.2.4-026"]
def createTlsAssociation (as_ : List TlsAssociation) (expires : Nat) (new : TlsAssociation) :
    List TlsAssociation :=
  if expires = 0 then as_ else new :: as_.filter (·.sessionId != new.sessionId)

/-! ## Bundled authentications (clauses 5.2.2.5 to 5.2.2.7) -/

/-- NASS-IMS bundled authentication: query the NASS; on success add access information; over
UDP with "received", add "rport" with the source port. -/
@[req "REQ-24229-5.2.2.5-003" "REQ-24229-5.2.2.6-005"]
def nassRegister (queryOk udp receivedAdded : Bool) (location : String) (port : String)
    (via : Header) (m : Msg) : Msg × Header :=
  (if queryOk then m.add [hdr "P-Access-Network-Info" location] else m,
    if udp && receivedAdded then { via with params := via.params ++ [pv "rport" port] }
    else via)

/-- An association of the source address and port with the registered identities and the
default identity (the first of P-Associated-URI). -/
structure BundledAssociation where
  address : String
  port : Nat
  identities : List String
  deriving DecidableEq, Repr

@[req "REQ-24229-5.2.2.5-005" "REQ-24229-5.2.2.5-006"]
def bundledAssociation (address : String) (port : Nat) (resp : Msg) : BundledAssociation :=
  ⟨address, port, resp.values "P-Associated-URI"⟩

@[req "REQ-24229-5.2.2.5-007" "REQ-24229-5.2.2.6-004"]
def BundledAssociation.defaultIdentity (a : BundledAssociation) : Option String :=
  a.identities.head?

/-- The 200 (OK) of a bundled registration carries the media plane Security-Server. -/
@[req "REQ-24229-5.2.2.5-008" "REQ-24229-5.2.2.6-006"]
def bundledOk (mediaMechanisms : List String) (resp : Msg) : Msg :=
  on401Digest mediaMechanisms resp

@[req "REQ-24229-5.2.2.6-002" "REQ-24229-5.2.2.6-003"]
def gprsAssociation (address : String) (port : Nat) (resp : Msg) : BundledAssociation :=
  bundledAssociation address port resp

/-- A P-CSCF reconfigured to refuse registrations answers 305 (Use Proxy). -/
@[req "REQ-24229-5.2.2.7-001"]
def registrationRedirect (refuses : Bool) : Option Nat := if refuses then some 305 else none

#guard selectMechanism { authorization := false, access := .threeGpp } = some .gprsBundled
#guard selectMechanism { authorization := false, access := .nass } = some .nassAndDigest
#guard akaIntegrity .unprotected = "no"
#guard forwardTo (fun a => if a == "a" then .response 480 else .response 200) ["a", "b"]
  = .inr "b"
#guard (SaState.challenge {} 1 100 30).temporary = some ⟨1, 130⟩

/-- The "rport" parameter of a protected REGISTER is ignored. -/
def ignoreRport (via : Header) : Header :=
  { via with params := via.params.filter (·.name != "rport") }

@[req "REQ-24229-5.2.2.2-046"]
theorem ignoreRport_none (v : Header) : (ignoreRport v).hasParam "rport" = false := by
  simp [ignoreRport, Header.hasParam, Header.param?]

/-- Temporary association: a mismatch of the agreement is rejected. -/
@[req "REQ-24229-5.2.2.2-013"]
theorem akaCheck_temporary_mismatch (i : SecInput)
    (h : i.reception = .temporaryWithResponse)
    (hm : i.verify ≠ some i.sentServer ∨ i.client ≠ some i.challengedClient) :
    akaCheck i = .reject4xx := by
  rcases hm with hm | hm <;> simp [akaCheck, h, hm]

/-- Temporary association: another private identity gets a 403. -/
@[req "REQ-24229-5.2.2.2-018"]
theorem akaCheck_temporary_identity (i : SecInput)
    (h : i.reception = .temporaryWithResponse) (hv : i.verify = some i.sentServer)
    (hc : i.client = some i.challengedClient) (hp : i.privateId ≠ i.challengedId) :
    akaCheck i = .reject403 := by
  simp [akaCheck, h, hv, hc, hp]

/-- On a TLS session a missing or different agreement header field gets a 4xx response. -/
@[req "REQ-24229-5.2.2.4-010" "REQ-24229-5.2.2.4-015" "REQ-24229-5.2.2.4-016"]
theorem tlsCheck_agreement_mismatch (i : SecInput) (req : Bool)
    (hm : i.verify ≠ some i.sentServer ∨ i.client ≠ some i.challengedClient) :
    (i.privateId = i.challengedId → (tlsCheck .pending i true req).check = .reject4xx) ∧
    (tlsCheck (.bound i.privateId) i true req).check = .reject4xx := by
  refine ⟨fun hp => ?_, ?_⟩
  · rcases hm with hm | hm <;> simp [tlsCheck, hp, hm]
  · rcases hm with hm | hm <;> simp [tlsCheck, hm]

/-- On a bound TLS session, a request without Security-Verify gets a 4xx response. -/
@[req "REQ-24229-5.2.2.4-014"]
theorem tlsCheck_no_security_verify (i : SecInput) (h req : Bool) (hv : i.verify = none) :
    (tlsCheck (.bound i.privateId) i h req).check = .reject4xx := by
  simp [tlsCheck, hv]

/-- During the pending authentication, another private identity than the challenged one is
rejected. -/
@[req "REQ-24229-5.2.2.4-007"]
theorem tls_pending_other_identity (i : SecInput) (h : i.privateId ≠ i.challengedId)
    (a : Bool) : (tlsCheck .pending i true a).check = .reject403 := by
  simp [tlsCheck, bne_iff_ne.mpr h]

/-- The 401 sent to the UE carries the Security-Server header field. -/
@[req "REQ-24229-F.2.2.2-043"]
theorem on401Aka_security_server (s : String) (resp : Msg) :
    hdr "Security-Server" s ∈ (on401Aka s resp).toUe.headers := by
  simp [on401Aka, toUe, dropWhere, Msg.add, chargingHeaders, hdr]

/-- A protected request is checked according to the security association that protected it:
temporary or established. -/
@[req "REQ-24229-5.2.2.2-043"]
def checkProtectingAssociation (i : SecInput) : SecCheck := akaCheck i

end FiveGLean.TS24229
