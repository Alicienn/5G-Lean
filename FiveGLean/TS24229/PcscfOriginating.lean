/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.PcscfRegister

/-!
# TS 24.229 clauses 5.2.6.2 and 5.2.6.3: UE-originated requests at the P-CSCF

Direction of a request, identification of the originator and served user, checks of the
Route header field against the saved Service-Route or Record-Route, P-Asserted-Identity and
private network indication, charging data, and the handling of responses.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Direction (clause 5.2.6.2) -/

inductive Direction where
  | originating | terminating
  deriving DecidableEq, Repr

/-- A request using the information put in the Path entry is UE-terminating. -/
@[req "REQ-24229-5.2.6.2-001" "REQ-24229-5.2.6.2-002" "REQ-24229-5.2.6.2-003"]
def direction (usesPathInformation : Bool) : Direction :=
  if usesPathInformation then .terminating else .originating

/-! ## Originator and served user (clause 5.2.6.3.1) -/

/-- A SIP URI as the P-CSCF compares it. -/
structure PreferredUri where
  /-- "sip", "tel" or other. -/
  scheme : String
  user : String
  host : String := ""
  userPhone : Bool := false
  deriving DecidableEq, Repr

/-- A "+" user part with "user=phone" is compared as a tel URI; the header field value
itself is not changed. -/
@[req "REQ-24229-5.2.6.3.1-007"]
def comparisonForm (u : PreferredUri) : String :=
  if u.scheme == "sip" && u.user.startsWith "+" && u.userPhone then "tel:" ++ u.user
  else if u.scheme == "tel" then "tel:" ++ u.user
  else u.scheme ++ ":" ++ u.user ++ "@" ++ u.host

/-- The registered identities of the sender. -/
structure Registered where
  defaultIdentity : String
  identities : List String
  /-- Matches a wildcarded public user identity. -/
  wildcard : String → Bool := fun _ => false

def Registered.has (r : Registered) (s : String) : Bool :=
  r.identities.contains s || r.wildcard s

/-- Who sends and who is served. -/
structure Parties where
  originator : String
  served : String
  alternative : Option String := none
  deriving DecidableEq, Repr

/-- A sender that is not privileged: the first P-Preferred-Identity names originator and
served user when all of them are registered, the second one the alternative identity. -/
@[req "REQ-24229-5.2.6.3.1-001" "REQ-24229-5.2.6.3.1-002" "REQ-24229-5.2.6.3.1-003"]
def identifyOrdinary (r : Registered) (preferred : List PreferredUri) : Parties :=
  match (preferred.map comparisonForm).filter r.has with
  | [] => ⟨r.defaultIdentity, r.defaultIdentity, none⟩
  | p :: rest => ⟨p, p, rest.head?⟩

/-- A privileged sender: the served user from P-Preferred-Identity, the originator from the
first P-Asserted-Identity, else the served user. -/
@[req "REQ-24229-5.2.6.3.1-004" "REQ-24229-5.2.6.3.1-005" "REQ-24229-5.2.6.3.1-006"
  "REQ-24229-5.2.6.3.1-009"]
def identifyPrivileged (r : Registered) (preferred : Option PreferredUri)
    (asserted : List String) : Parties :=
  let served := match (preferred.map comparisonForm).filter r.has with
    | some p => p
    | none => r.defaultIdentity
  ⟨asserted.head?.getD served, served, none⟩

/-- Without P-Asserted-Identity the originator is the served user. -/
@[req "REQ-24229-5.2.6.3.1-010"]
theorem privileged_default_originator (r : Registered) (p : Option PreferredUri) :
    (identifyPrivileged r p []).originator = (identifyPrivileged r p []).served := rfl

/-- An ordinary sender is always identified by a registered identity or the default one. -/
theorem identifyOrdinary_registered (r : Registered) (l : List PreferredUri) :
    (identifyOrdinary r l).served = r.defaultIdentity ∨
      r.has (identifyOrdinary r l).served = true := by
  unfold identifyOrdinary
  split
  · exact .inl rfl
  · rename_i p rest h
    have hp : p ∈ (l.map comparisonForm).filter r.has := h ▸ List.mem_cons_self
    exact .inr (List.mem_filter.mp hp).2

/-- "received" and "rport" in the UE's Via entry: with UDP the port is the protected server
port with IMS AKA, else the source port. -/
@[req "REQ-24229-5.2.6.3.1-011" "REQ-24229-5.2.6.3.1-012" "REQ-24229-5.2.6.3.1-013"
  "REQ-24229-5.2.6.3.1-014"]
def viaStamp (sentByIsFqdn : Bool) (sentBy source : String) (udp aka : Bool)
    (protectedServerPort sourcePort : String) (via : Header) : Header :=
  if sentByIsFqdn || sentBy != source then
    { via with params := via.params ++ [pv "received" source] ++
        (if udp then [pv "rport" (if aka then protectedServerPort else sourcePort)] else []) }
  else via

/-! ## SIP signalling logging and roaming -/

/-- Logging of a dialog (RFC 8497). -/
@[req "REQ-24229-5.2.6.3.1-015" "REQ-24229-5.2.6.3.1-016"]
def logging (inProgress startTrigger stopTrigger : Bool) : Bool :=
  if inProgress then !stopTrigger else startTrigger

/-- A roaming UE towards a P-CSCF outside the home network gets "iotl=visitedA-homeA" on the
bottommost Route entry, or on the second from the bottom when the last one is tokenized. -/
@[req "REQ-24229-5.2.6.3.1-018"]
def addIotl (apply : Bool) (route : List Header) : List Header :=
  if !apply then route
  else
    let add (h : Header) : Header :=
      if h.hasParam "iotl" then h
      else { h with params := h.params ++ [pv "iotl" "visitedA-homeA"] }
    match route.reverse with
    | [] => []
    | b :: rest =>
      if b.hasParam "tokenized-by" then
        match rest with
        | [] => route
        | s :: more => (b :: add s :: more).reverse
      else (add b :: rest).reverse

/-- A roaming UE calling a premium rate number may be marked in the Request-URI. -/
@[req "REQ-24229-5.2.6.3.1-019"]
def markPremium (supported roaming premium : Bool) (kind uri : String) : String :=
  if supported && roaming && premium then uri ++ ";premium-rate=" ++ kind else uri

/-! ## Abnormal cases (clause 5.2.6.3.2A) -/

/-- The 504 sent when the next hop is unreachable and S-CSCF restoration is supported. -/
@[req "REQ-24229-5.2.6.3.2A-003" "REQ-24229-5.2.6.3.2A-004" "REQ-24229-5.2.6.3.2A-005"
  "REQ-24229-5.2.6.3.2A-006"]
def restorationResponse (pathUri reason : String) : Msg :=
  { start := .response 504,
    headers := [hdr "Content-Type" "application/3gpp-ims+xml",
      hdr "P-Asserted-Identity" pathUri],
    bodies := [("application/3gpp-ims+xml",
      "<ims-3gpp version=\"1\"><alternative-service><type>restoration</type><reason>" ++
        reason ++ "</reason><action>initial-registration</action></alternative-service></ims-3gpp>")] }

/-- The XML body version assumed when the UE did not say. -/
@[req "REQ-24229-5.2.6.3.2A-002"]
def assumedXmlVersion (indicated : Option Nat) : Nat := indicated.getD 1

/-- The body asks for a restoration and a new initial registration. -/
theorem restoration_is_504 (p r : String) : (restorationResponse p r).code? = some 504 := rfl

/-- A request that maps to no IP association is silently discarded, unless it is an emergency
one or comes from a static mode network. -/
@[req "REQ-24229-5.2.6.3.2A-008"]
def discardWithoutAssociation (isRegister mapped emergency staticMode : Bool) : Bool :=
  !isRegister && !mapped && !emergency && !staticMode

/-! ## Route verification -/

/-- What to do with a request whose Route does not match. -/
inductive RouteOutcome where
  | forward (route : List String)
  | reject400
  | reject403
  deriving DecidableEq, Repr

/-- The Route list after removing the P-CSCF's own URI must equal the expected list, URI by
URI; else 400, or replace it by the expected list (local choice). -/
def verifyRoute (expected route : List String) (replace : Bool) : RouteOutcome :=
  if route = expected then .forward route
  else if replace then .forward expected
  else .reject400

/-- Whatever passes carries exactly the expected list. -/
theorem verifyRoute_forward (e r l : List String) (b : Bool)
    (h : verifyRoute e r b = .forward l) : l = e := by
  unfold verifyRoute at h
  split at h
  · rename_i hr
    cases h
    exact hr
  · split at h
    · cases h; rfl
    · cases h

/-- The preloaded route of an initial request or stand-alone request: own URI removed, then
checked against the Service-Route, or an I-CSCF inserted for a static mode network. -/
@[req "REQ-24229-5.2.6.3.3-002" "REQ-24229-5.2.6.3.3-003" "REQ-24229-5.2.6.3.3-004"]
def initialRoute (static : Bool) (icscf own : String) (serviceRoute route : List String)
    (replace : Bool) : RouteOutcome :=
  let route := if route.head? = some own then route.tail else route
  if static then .forward (icscf :: route) else verifyRoute serviceRoute route replace

@[req "REQ-24229-5.2.6.3.7-002" "REQ-24229-5.2.6.3.7-003"]
def standaloneRoute (static : Bool) (icscf own : String) (serviceRoute route : List String)
    (replace : Bool) : RouteOutcome :=
  initialRoute static icscf own serviceRoute route replace

/-- A preloaded route that does not match is rejected with 400, or replaced by the
Service-Route list. -/
@[req "REQ-24229-5.2.6.3.3-005" "REQ-24229-5.2.6.3.3-006" "REQ-24229-5.2.6.3.5-007"]
theorem verifyRoute_mismatch (e r : List String) (h : r ≠ e) :
    verifyRoute e r false = .reject400 ∧ verifyRoute e r true = .forward e := by
  simp [verifyRoute, h]

@[req "REQ-24229-5.2.6.3.7-004" "REQ-24229-5.2.6.3.7-005" "REQ-24229-5.2.6.3.7-006"]
theorem standaloneRoute_mismatch (icscf own : String) (sr r : List String)
    (hh : r.head? ≠ some own) (h : r ≠ sr) :
    standaloneRoute false icscf own sr r false = .reject400 ∧
      standaloneRoute false icscf own sr r true = .forward sr := by
  simp [standaloneRoute, initialRoute, verifyRoute, hh, h]

/-- The second entry: the ATCF used for the registration, else an IBCF when required. -/
def extraHop (atcf ibcf : Option String) (visited ibcfRequired : Bool)
    (route : List String) : List String :=
  match atcf with
  | some a => a :: route
  | none =>
    if visited && ibcfRequired then
      match ibcf with
      | some i => i :: route
      | none => route
    else route

/-- The own entry of Via and Record-Route names a port and a FQDN or an IP address. A flow
token and "ob" are added when the Contact has "ob". -/
@[req "REQ-24229-5.2.6.3.3-007"]
def ownRecordRoute (host : String) (port : Nat) (contactHasOb : Bool) (token : String) :
    String :=
  if contactHasOb then "sip:" ++ token ++ "@" ++ host ++ ":" ++ toString port ++ ";ob"
  else "sip:" ++ host ++ ":" ++ toString port

/-! ## Private network traffic and identities -/

/-- What was saved about private network traffic of this source. -/
structure PrivateNetwork where
  allowed : Bool := false
  alwaysPrivate : Bool := false
  domain : String := ""
  deriving DecidableEq, Repr

/-- P-Private-Network-Indication is kept only when allowed for the same domain; it is added
when the served user always sends private traffic. -/
@[req "REQ-24229-5.2.6.3.3-008" "REQ-24229-5.2.6.3.3-009" "REQ-24229-5.2.6.3.7-007"
  "REQ-24229-5.2.6.3.7-008"]
def privateNetworkIndication (p : PrivateNetwork) (received : Option String) : Option String :=
  if p.alwaysPrivate then some p.domain
  else received.filter fun d => p.allowed && d == p.domain

theorem privateNetworkIndication_domain (p : PrivateNetwork) (r : Option String) (d : String)
    (h : privateNetworkIndication p r = some d) : d = p.domain := by
  unfold privateNetworkIndication at h
  split at h
  · exact (Option.some.inj h).symm
  · have hf := (Option.filter_eq_some_iff.mp h).2
    exact eq_of_beq (Bool.and_eq_true_iff.mp hf).2

/-- The identities the P-CSCF asserts. A privileged sender keeps its own
P-Asserted-Identity; an ordinary one has it replaced; P-Preferred-Identity is removed. -/
def assertIdentities (privileged : Bool) (parties : Parties) (displayName : Option String)
    (m : Msg) : Msg :=
  let m := m.remove "P-Preferred-Identity"
  if privileged then
    let m := if m.has "P-Asserted-Identity" then m
      else m.add [hdr "P-Asserted-Identity" parties.originator]
    m.add [hdr "P-Served-User" parties.served]
  else
    let name (i : String) := match displayName with
      | some d => d ++ " <" ++ i ++ ">"
      | none => i
    (m.remove "P-Asserted-Identity").add
      (hdr "P-Asserted-Identity" (name parties.originator) ::
        parties.alternative.toList.map (hdr "P-Asserted-Identity"))

/-- The charging vector of a request: type 1 "orig-ioi" naming the sending network, no
"term-ioi", and by local policy an "fe-addr". -/
@[req "REQ-24229-5.2.6.3.3-010" "REQ-24229-5.2.6.3.3-012" "REQ-24229-5.2.6.3.7-009"]
def originatingVector (icid network : String) (feAddr : Option String) : Header :=
  { name := "P-Charging-Vector", value := "",
    params := [pv "icid-value" icid, pv "orig-ioi" ("Type 1" ++ network)] ++
      (feAddr.map fun a => pv "fe-identifier" ("fe-addr=" ++ a)).toList }

@[req "REQ-24229-5.2.6.3.7-010" "REQ-24229-5.2.6.3.11-007" "REQ-24229-5.2.6.3.11-008"
  "REQ-24229-5.2.6.3.3-011"]
theorem originatingVector_ioi (i n : String) (f : Option String) :
    (originatingVector i n f).paramValue? "orig-ioi" = some ("Type 1" ++ n) ∧
      (originatingVector i n f).hasParam "term-ioi" = false := by
  cases f <;> exact ⟨rfl, rfl⟩

/-- The "fe-addr" element added by local policy. -/
@[req "REQ-24229-5.2.6.3.7-011" "REQ-24229-5.2.6.3.11-009"]
theorem originatingVector_feAddr (i n a : String) :
    (originatingVector i n (some a)).paramValue? "fe-identifier" = some ("fe-addr=" ++ a) := rfl

/-- Contact GRUUs and dialog data saved so that the P-CSCF can release the session. -/
@[req "REQ-24229-5.2.6.3.3-013" "REQ-24229-5.2.6.3.5-013" "REQ-24229-5.2.6.4.4-020"
  "REQ-24229-5.2.6.4.6-008"]
def saveGruu (saved : List (String × String)) (gruu : Option String) (contact : String) :
    List (String × String) :=
  match gruu with
  | some g => (contact, g) :: saved.filter (·.1 != contact)
  | none => saved

/-- A static mode network tries another I-CSCF after no answer, a 3xx or a 480, and gets 504
when none works. -/
@[req "REQ-24229-5.2.6.3.3-014" "REQ-24229-5.2.6.3.3-015" "REQ-24229-5.2.6.3.7-012"
  "REQ-24229-5.2.6.3.7-013"]
def tryIcscfs (try_ : String → Attempt) (icscfs : List String) : Nat ⊕ String :=
  forwardTo try_ icscfs

/-! ## Responses (clauses 5.2.6.3.4, 5.2.6.3.6, 5.2.6.3.8) -/

/-- What the P-CSCF keeps about a dialog. -/
structure PcscfDialog where
  dialogId : String
  privateId : String
  publicId : String
  recordRoute : List String
  contact : Option String := none
  cseq : Option Nat := none
  chargingAddresses : List String := []
  icid : String := ""
  deriving DecidableEq, Repr

/-- A 1xx or 2xx to an initial request is stored. -/
@[req "REQ-24229-5.2.6.3.4-002" "REQ-24229-5.2.6.3.4-003" "REQ-24229-5.2.6.3.4-004"]
def storeDialog (id privateId publicId icid : String) (resp : Msg) : PcscfDialog :=
  { dialogId := id, privateId := privateId, publicId := publicId, icid := icid,
    recordRoute := resp.values "Record-Route",
    contact := (resp.header? "Contact").map (·.value),
    chargingAddresses := resp.values "P-Charging-Function-Addresses" }

/-- The P-CSCF's own Record-Route entry towards the UE: the protected server port when there
is a security association or TLS session, else an unprotected one. -/
@[req "REQ-24229-5.2.6.3.4-005" "REQ-24229-5.2.6.3.4-006"]
def ueRecordRoute (host : String) (protectedPort : Option Nat) (plainPort : Nat) : String :=
  "sip:" ++ host ++ ":" ++ toString (protectedPort.getD plainPort)

/-- Where a response goes: over TCP the connection of the REGISTER, over UDP "received" and
"rport". -/
@[req "REQ-24229-5.2.6.3.4-007" "REQ-24229-5.2.6.3.4-008" "REQ-24229-5.2.6.3.8-003"
  "REQ-24229-5.2.6.3.8-004"]
def responseTarget (tcp : Bool) (registerConnection received : String) (rport : Option Nat) :
    String ⊕ (String × Option Nat) :=
  if tcp then .inl registerConnection else .inr (received, rport)

@[req "REQ-24229-5.2.6.3.8-001" "REQ-24229-5.2.6.3.8-002" "REQ-24229-5.2.6.3.6-002"]
def updateDialog (d : PcscfDialog) (resp : Msg) : PcscfDialog :=
  { d with
    contact := ((resp.header? "Contact").map (·.value)).or d.contact
    chargingAddresses := match resp.values "P-Charging-Function-Addresses" with
      | [] => d.chargingAddresses
      | l => l }

/-! ## Requests within a dialog (clauses 5.2.6.3.5 and 5.2.6.3.9) -/

/-- The expected Route of a request in a dialog: the stored Record-Route list inverted,
without the P-CSCF's own entry. -/
def dialogRoute (own : String) (recordRoute : List String) : List String :=
  recordRoute.reverse.filter (· != own)

/-- A request of a dialog the originator is not in gets 403 and is not forwarded. -/
@[req "REQ-24229-5.2.6.3.5-002" "REQ-24229-5.2.6.3.5-003" "REQ-24229-5.2.6.3.5-005"
  "REQ-24229-5.2.6.3.5-006"]
def inDialogRoute (dialogs : List PcscfDialog) (dialogId publicId own : String)
    (route : List String) (replace : Bool) : RouteOutcome :=
  match dialogs.find? fun d => d.dialogId == dialogId && d.publicId == publicId with
  | none => .reject403
  | some d =>
    let route := if route.head? = some own then route.tail else route
    verifyRoute (dialogRoute own d.recordRoute) route replace

theorem unknown_dialog_403 (i p o : String) (r : List String) (b : Bool) :
    inDialogRoute [] i p o r b = .reject403 := rfl

@[req "REQ-24229-5.2.6.3.5-008"]
theorem inDialogRoute_forward (ds : List PcscfDialog) (i p o : String) (r l : List String)
    (b : Bool) (h : inDialogRoute ds i p o r b = .forward l) :
    ∃ d ∈ ds, d.dialogId = i ∧ l = dialogRoute o d.recordRoute := by
  unfold inDialogRoute at h
  split at h
  · cases h
  · rename_i d hd
    have hp := List.find?_some hd
    exact ⟨d, List.mem_of_find?_eq_some hd, eq_of_beq (Bool.and_eq_true_iff.mp hp).1,
      verifyRoute_forward _ _ _ _ h⟩

@[req "REQ-24229-5.2.6.3.9-005" "REQ-24229-5.2.6.3.9-006" "REQ-24229-5.2.6.3.9-007"
  "REQ-24229-5.2.6.3.9-002"]
def subsequentRoute (dialogs : List PcscfDialog) (dialogId publicId own : String)
    (route : List String) (replace : Bool) : RouteOutcome :=
  inDialogRoute dialogs dialogId publicId own route replace

/-- A request in a dialog uses the icid of the initial request and its sending network. -/
def inDialogVector (d : PcscfDialog) (network : String) : Header :=
  originatingVector d.icid network none

/-- A request of a dialog that passes has its Route replaced by the reversed Record-Route list
of the dialog. -/
@[req "REQ-24229-5.2.6.3.9-008"]
theorem subsequentRoute_replaced (ds : List PcscfDialog) (i p o : String) (r l : List String)
    (b : Bool) (h : subsequentRoute ds i p o r b = .forward l) :
    ∃ d ∈ ds, l = dialogRoute o d.recordRoute := by
  obtain ⟨d, hd, _, hl⟩ := inDialogRoute_forward ds i p o r l b h
  exact ⟨d, hd, hl⟩

/-- The Via entry the P-CSCF adds to a request of a dialog: its FQDN or IP address. -/
def inDialogVia (host : String) (m : Msg) : Msg :=
  { m with headers := hdr "Via" host :: m.headers }

@[req "REQ-24229-5.2.6.3.5-009" "REQ-24229-5.2.6.3.5-010" "REQ-24229-5.2.6.3.5-011"]
theorem inDialogVia_top (host : String) (m : Msg) :
    (inDialogVia host m).values "Via" = host :: m.values "Via" := by
  simp [inDialogVia, Msg.values, Msg.all, hdr]

/-- The Feature-Caps inserted in the initial request are inserted again into a target refresh
request forwarded in the same direction. -/
def refreshFeatureCaps (inserted : List Header) (sameDirection : Bool) (m : Msg) : Msg :=
  if sameDirection then m.add inserted else m

@[req "REQ-24229-5.2.6.3.5-014"]
theorem refreshFeatureCaps_same (l : List Header) (m : Msg) :
    ∀ h ∈ l, h ∈ (refreshFeatureCaps l true m).headers := by
  intro h hh
  simp [refreshFeatureCaps, Msg.add, hh]

/-- The charging vector of a request of a dialog carries no "term-ioi". -/
@[req "REQ-24229-5.2.6.3.5-016" "REQ-24229-5.2.6.3.9-011"]
theorem inDialogVector_noTerm (d : PcscfDialog) (n : String) :
    (inDialogVector d n).hasParam "term-ioi" = false := rfl

@[req "REQ-24229-5.2.6.3.9-009" "REQ-24229-5.2.6.3.9-010"]
theorem inDialogVector_subsequent (d : PcscfDialog) (n : String) :
    (inDialogVector d n).paramValue? "icid-value" = some d.icid ∧
      (inDialogVector d n).paramValue? "orig-ioi" = some ("Type 1" ++ n) := ⟨rfl, rfl⟩

def onTargetRefresh (d : PcscfDialog) (contact : String) (cseq : Nat) : PcscfDialog :=
  { d with contact := some contact, cseq := some cseq }

def onSubsequent (d : PcscfDialog) (cseq : Nat) : PcscfDialog := { d with cseq := some cseq }

/-! ## Unknown methods outside a dialog (clause 5.2.6.3.11) -/

/-- The Service-Route list must appear in order within the preloaded route. -/
@[req "REQ-24229-5.2.6.3.11-003" "REQ-24229-5.2.6.3.11-004" "REQ-24229-5.2.6.3.11-005"]
def unknownMethodRoute (serviceRoute route : List String) (replace : Bool) : RouteOutcome :=
  if serviceRoute.isSublist route then .forward route
  else if replace then .forward serviceRoute
  else .reject400

/-- The other steps are those of a stand-alone request. -/
@[req "REQ-24229-5.2.6.3.11-006"]
def unknownMethodHops (atcf ibcf : Option String) (visited ibcfRequired : Bool)
    (route : List String) : List String := extraHop atcf ibcf visited ibcfRequired route

@[req "REQ-24229-5.2.6.3.11-010" "REQ-24229-5.2.6.3.11-011"]
def unknownMethodFailure (try_ : String → Attempt) (icscfs : List String) : Nat ⊕ String :=
  forwardTo try_ icscfs

#guard comparisonForm { scheme := "sip", user := "+33", host := "h", userPhone := true }
  = "tel:+33"
#guard verifyRoute ["a"] ["b"] false = .reject400
#guard unknownMethodRoute ["a", "b"] ["x", "a", "y", "b"] false = .forward ["x", "a", "y", "b"]
#guard privateNetworkIndication { allowed := true, domain := "d" } (some "e") = none

/-! ## Charging of in-dialog requests, restoration action and per URI checks -/

@[req "REQ-24229-5.2.6.3.5-015" "REQ-24229-5.2.6.3.5-017"]
theorem inDialogVector_params (d : PcscfDialog) (n : String) :
    (inDialogVector d n).paramValue? "icid-value" = some d.icid ∧
      (inDialogVector d n).paramValue? "orig-ioi" = some ("Type 1" ++ n) := ⟨rfl, rfl⟩

/-- The restoration body asks for a new initial registration. -/
@[req "REQ-24229-5.2.6.3.2A-009"]
theorem restoration_action (p r : String) :
    ∃ before : String, (restorationResponse p r).bodies.map (·.2) =
      [before ++ "</reason><action>initial-registration</action></alternative-service></ims-3gpp>"] :=
  ⟨_, rfl⟩

/-- A route is accepted unchanged exactly when each of its URIs equals the Service-Route URI
at the same position. -/
@[req "REQ-24229-5.2.6.3.3-016" "REQ-24229-5.2.6.3.3-017" "REQ-24229-5.2.6.3.7-014"
  "REQ-24229-5.2.6.3.7-015"]
theorem verifyRoute_per_uri (e r : List String) :
    verifyRoute e r false = .forward r ↔ ∀ i : Nat, r[i]? = e[i]? := by
  have key : verifyRoute e r false = .forward r ↔ r = e := by
    unfold verifyRoute
    split
    · simp [*]
    · simp [*]
  rw [key]
  exact ⟨fun h i => h ▸ rfl, fun h => List.ext_getElem? h⟩

/-- For a request from a static mode network only the presence, in order, of the Service-Route
URIs is required. -/
def verifyIncluded (serviceRoute route : List String) : Bool :=
  serviceRoute.isSublist route

@[req "REQ-24229-5.2.6.3.11-012" "REQ-24229-5.2.6.3.11-013"]
theorem verifyIncluded_iff (sr route : List String) :
    verifyIncluded sr route = true ↔ sr.Sublist route := List.isSublist_iff_sublist

/-- The restoration body carries the operator reason. -/
@[req "REQ-24229-5.2.6.3.2A-007"]
theorem restorationResponse_reason (path reason : String) :
    (restorationResponse path reason).bodies = [("application/3gpp-ims+xml",
      "<ims-3gpp version=\"1\"><alternative-service><type>restoration</type><reason>" ++
        reason ++
        "</reason><action>initial-registration</action></alternative-service></ims-3gpp>")] :=
  rfl

/-- A subsequent request of an unknown dialog is answered with 403, hence not forwarded. -/
@[req "REQ-24229-5.2.6.3.9-003"]
theorem subsequentRoute_unknown_dialog (ds : List PcscfDialog) (i p own : String)
    (route : List String) (r : Bool) (h : ∀ d ∈ ds, ¬(d.dialogId = i ∧ d.publicId = p)) :
    subsequentRoute ds i p own route r = .reject403 := by
  have : ds.find? (fun d => d.dialogId == i && d.publicId == p) = none := by
    rw [List.find?_eq_none]
    intro d hd
    simpa using h d hd
  simp [subsequentRoute, inDialogRoute, this]

end FiveGLean.TS24229
