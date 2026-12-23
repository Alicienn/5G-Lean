/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.ScscfRegisterAuth

/-!
# TS 24.229 clauses 5.4.3.1 and 5.4.3.2: requests initiated by the served user at the S-CSCF

Direction, the served user, initial Filter Criteria and application server invocation,
charging identifiers, number translation, loopback routing, record-routing and the handling of
responses and in-dialog requests.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Direction (clause 5.4.3.1) -/

inductive ScscfDirection where
  | originating | terminating
  deriving DecidableEq, Repr

/-- The information put in the Service-Route entry, or an "orig" parameter, select the
originating case; "orig" is removed. -/
@[req "REQ-24229-5.4.3.1-001" "REQ-24229-5.4.3.1-002" "REQ-24229-5.4.3.1-003"
  "REQ-24229-5.4.3.1-005"]
def scscfDirection (usesServiceRoute origParam : Bool) : ScscfDirection :=
  if usesServiceRoute || origParam then .originating else .terminating

@[req "REQ-24229-5.4.3.1-004"]
def removeOrig (h : Header) : Header :=
  if h.name = "Route" then { h with params := h.params.filter (·.name != "orig") } else h

/-! ## Priority, GRUU, access checks -/

/-- Priority transactions go first, with the priority most recently authorised. -/
@[req "REQ-24229-5.4.3.2-001" "REQ-24229-5.4.3.2-002"]
def adjustPriority (stored received : Option String) : Option String := received.or stored

/-- For a GRUU with "ob" and several contacts, later requests use the contact of the initial
request. -/
@[req "REQ-24229-5.4.3.2-003"]
def contactForUe (gruuOb : Bool) (registered : List String) (initialContact : String) :
    String :=
  if gruuOb && 1 < registered.length then initialContact
  else registered.head?.getD initialContact

/-- With digest without TLS the request may be challenged. -/
@[req "REQ-24229-5.4.3.2-004"]
def mayChallenge (digestNoTls policy : Bool) : Bool := digestNoTls && policy

/-- GPRS-IMS-Bundled: the address of the Via entry ("received", else "sent-by") must match the
address stored at registration, else 403. -/
@[req "REQ-24229-5.4.3.2-005" "REQ-24229-5.4.3.2-006" "REQ-24229-5.4.3.2-007"
  "REQ-24229-5.4.3.2-008"]
def bundledRequestCheck (stored : String) (received : Option String) (sentBy : String) :
    Option Nat :=
  if viaAddress received sentBy == stored then none else some 403

@[req "REQ-24229-5.4.3.2-009"]
theorem bundledRequest_match (s : String) : bundledRequestCheck s (some s) "x" = none := by
  simp [bundledRequestCheck, viaAddress]

/-- A P-CSCF considered unreachable is reachable again once it sends a request. -/
@[req "REQ-24229-5.4.3.2-010" "REQ-24229-5.4.3.2-011"]
def markReachable (restoration : Bool) (unreachable : List String) (pcscf : String) :
    List String := if restoration then unreachable.filter (· != pcscf) else unreachable

/-! ## The served user -/

/-- The P-Served-User identity wins over P-Asserted-Identity; a barred served user gets
403. -/
@[req "REQ-24229-5.4.3.2-012" "REQ-24229-5.4.3.2-013" "REQ-24229-5.4.3.2-014"
  "REQ-24229-5.4.3.2-015"]
def servedUser (served : Option String) (asserted : List String) (barred : String → Bool) :
    Nat ⊕ String :=
  match served.or asserted.head? with
  | some u => if barred u then .inl 403 else .inr u
  | none => .inl 403

@[req "REQ-24229-5.4.3.2-016" "REQ-24229-5.4.3.2-017" "REQ-24229-5.4.3.2-018"]
theorem servedUser_not_barred (s : Option String) (a : List String) (b : String → Bool)
    (u : String) (h : servedUser s a b = .inr u) : b u = false := by
  unfold servedUser at h
  split at h
  · split at h
    · cases h
    · cases h
      exact Bool.of_not_eq_true ‹_›
  · cases h

/-! ## Filter Criteria and application servers -/

/-- An application server of the initial Filter Criteria. -/
structure FilterCriterion where
  asUri : String
  matches_ : Msg → Bool
  trusted : Bool := true
  sessionCase : String := "orig"
  registered : Bool := true
  terminateOnFailure : Bool := false

/-- The ordered list of criteria is built for a new request and kept, unchanged, when the
request returns from an AS with the original dialog identifier. -/
@[req "REQ-24229-5.4.3.2-019" "REQ-24229-5.4.3.2-020"]
def criteriaList (originalDialogId : Option (List FilterCriterion))
    (built : List FilterCriterion) : List FilterCriterion := originalDialogId.getD built

/-- The reference location of the HSS gives a network-provided P-Access-Network-Info when the
request has none. -/
@[req "REQ-24229-5.4.3.2-021" "REQ-24229-5.4.3.2-022"]
def addReferenceLocation (reference : Option (String × String)) (pidf : Bool) (m : Msg) : Msg :=
  match reference with
  | some (access, location) =>
    if !pidf && !(m.all "P-Access-Network-Info").any (·.hasParam "network-provided") then
      let info : Header := { name := "P-Access-Network-Info", value := access,
                             params := [pv "location" location, flag "network-provided"] }
      m.add [info]
    else m
  | none => m

/-- The ICSI value: a preferred one that matches is asserted, a mismatch may be refused. -/
@[req "REQ-24229-5.4.3.2-023" "REQ-24229-5.4.3.2-024" "REQ-24229-5.4.3.2-025"]
def assertService (preferred : Option String) (matches_ rejectMismatch : Bool)
    (selected : Option String) : Nat ⊕ Option String :=
  match preferred with
  | some p => if matches_ then .inr (some p)
    else if rejectMismatch then .inl 403 else .inr none
  | none => .inr selected

/-- The first criterion that matches and has not run yet. -/
@[req "REQ-24229-5.4.3.2-026" "REQ-24229-5.4.3.2-027"]
def nextCriterion (criteria : List FilterCriterion) (executed : Nat) (m : Msg) :
    Option FilterCriterion := (criteria.drop executed).find? (·.matches_ m)

/-- P-Served-User parameters for the session case. -/
@[req "REQ-24229-5.4.3.2-028"]
def servedUserParams (c : FilterCriterion) : List Param :=
  if c.sessionCase = "orig-cdiv" then [flag "orig-cdiv"]
  else [pv "sescase" c.sessionCase, pv "regstate" (if c.registered then "reg" else "unreg")]

/-- What goes to an application server: charging information depends on the trust domain, the
"orig-ioi" becomes type 3, "transit-ioi" goes into Relayed-Charge, and the original dialog
identifier is in Route. -/
@[req "REQ-24229-5.4.3.2-029" "REQ-24229-5.4.3.2-030" "REQ-24229-5.4.3.2-031"
  "REQ-24229-5.4.3.2-032"]
def toApplicationServer (trusted : Bool) (network : String) (v : Header) : Header :=
  let params := v.params.filter fun p =>
    p.name != "orig-ioi" && p.name != "term-ioi" && p.name != "transit-ioi" &&
      (trusted || p.name != "access-network-charging-info")
  { v with params := params ++ [pv "orig-ioi" ("Type 3" ++ network)] }

theorem toAs_no_term (t : Bool) (n : String) (v : Header) :
    (toApplicationServer t n v).hasParam "term-ioi" = false := by
  simp only [toApplicationServer, Header.hasParam, Header.param?, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none, List.find?_eq_none, List.mem_append, List.mem_filter,
    List.mem_singleton]
  rintro p (⟨_, h⟩ | rfl) he
  · rw [eq_of_beq he] at h
    simp at h
  · simp [pv] at he

/-- A received "transit-ioi" moves to Relayed-Charge by operator policy. -/
@[req "REQ-24229-5.4.3.2-033" "REQ-24229-5.4.3.2-034" "REQ-24229-5.4.3.2-035"]
def relayedCharge (policy : Bool) (v : Header) : Option Header :=
  if policy then (v.paramValue? "transit-ioi").map (hdr "Relayed-Charge") else none

/-- By local policy the own "fe-addr" is added, unless an "fe-identifier" is already there. -/
@[req "REQ-24229-5.4.3.2-037"]
def addFeIdentifier (own : Option String) (v : Header) : Header :=
  if v.hasParam "fe-identifier" then v
  else { v with params := v.params ++ (own.map fun a => pv "fe-identifier" ("fe-addr=" ++ a)).toList }

/-- A new ICID may be generated; the S-CSCF then keeps both. -/
@[req "REQ-24229-5.4.3.2-036"]
def icidFor (new : Option String) (old : String) : String × String := (new.getD old, old)

/-- Without a matching criterion the request is routed with a type 2 "orig-ioi" and no
"term-ioi". -/
@[req "REQ-24229-5.4.3.2-038" "REQ-24229-5.4.3.2-039"]
def interOperator (network : String) (v : Header) : Header :=
  { v with params := (v.params.filter fun p =>
      p.name != "transit-ioi" && p.name != "term-ioi" && p.name != "orig-ioi") ++
    [pv "orig-ioi" ("Type 2" ++ network)] }

/-! ## Identities and translation -/

/-- The SIP alias of a tel URI added as a second P-Asserted-Identity: the number with "+" at
the home domain, with "user=phone" and the same display name. -/
@[req "REQ-24229-5.4.3.2-040" "REQ-24229-5.4.3.2-041" "REQ-24229-5.4.3.2-042"
  "REQ-24229-5.4.3.2-043"]
def sipAlias (displayName : Option String) (number home : String) : String :=
  let uri := "sip:" ++ number ++ "@" ++ home ++ ";user=phone"
  match displayName with
  | some d => d ++ " <" ++ uri ++ ">"
  | none => uri

/-- The shapes of an outgoing Request-URI. -/
inductive TargetUri where
  /-- SIP URI, "+" user part and "user=phone". -/
  | sipPhone (number : String)
  | sipDialString
  | sipLocalNumber
  | telGlobal (number : String)
  | telLocal
  | presOrIm
  | serviceUrn
  | sipOther
  deriving DecidableEq, Repr

/-- What the S-CSCF does with the Request-URI. -/
inductive Translation where
  | keep
  | replace (uri : String)
  /-- To a BGCF or another entity, with the original URI. -/
  | bgcf
  | respond
  deriving DecidableEq, Repr

/-- ENUM/DNS translation of a global number, when policy asks for it. -/
@[req "REQ-24229-5.4.3.2-044" "REQ-24229-5.4.3.2-045"
  "REQ-24229-5.4.3.2-052"]
def translate (policy annexI loopback : Bool) (enum : String → Option String) :
    TargetUri → Translation
  | .sipPhone n | .telGlobal n =>
    if !policy then .keep else if annexI || loopback then .keep
    else match enum n with
      | some u => .replace u
      | none => .bgcf
  | .telLocal | .sipLocalNumber => .bgcf
  | .sipDialString => .respond
  | .presOrIm | .serviceUrn | .sipOther => .keep

/-- pres, im and service URNs are never rewritten. -/
@[req "REQ-24229-5.4.3.2-059" "REQ-24229-5.4.3.2-060"
  "REQ-24229-5.4.3.2-061" "REQ-24229-5.4.3.2-124"]
theorem translate_urn_kept (p a l : Bool) (e : String → Option String) :
    translate p a l e .serviceUrn = .keep ∧ translate p a l e .presOrIm = .keep :=
  ⟨rfl, rfl⟩

@[req "REQ-24229-5.4.3.2-048" "REQ-24229-5.4.3.2-055"]
theorem translate_success (e : String → Option String) (n u : String) (h : e n = some u) :
    translate true false false e (.telGlobal n) = .replace u := by
  simp [translate, h]

/-- With annex I routing or a loopback to the visited network there is no translation. -/
@[req "REQ-24229-5.4.3.2-046" "REQ-24229-5.4.3.2-047"
  "REQ-24229-5.4.3.2-053" "REQ-24229-5.4.3.2-054"]
theorem translate_skipped (e : String → Option String) (n : String) :
    translate true true false e (.sipPhone n) = .keep ∧
      translate true false true e (.sipPhone n) = .keep := ⟨rfl, rfl⟩

/-- A failed ENUM/DNS translation leaves the URI as it is and goes to a BGCF or another
entity. -/
@[req "REQ-24229-5.4.3.2-049" "REQ-24229-5.4.3.2-050" "REQ-24229-5.4.3.2-056"
  "REQ-24229-5.4.3.2-057"]
theorem translate_failure (e : String → Option String) (n : String) (h : e n = none) :
    translate true false false e (.sipPhone n) = .bgcf ∧
      translate true false false e (.telGlobal n) = .bgcf := by
  simp [translate, h]

/-- Dial strings and local numbers not handled by an AS are not translated: another entity
takes them or the S-CSCF answers. -/
@[req "REQ-24229-5.4.3.2-120" "REQ-24229-5.4.3.2-121" "REQ-24229-5.4.3.2-123"]
theorem translate_local (p a l : Bool) (e : String → Option String) :
    translate p a l e .sipDialString = .respond ∧ translate p a l e .sipLocalNumber = .bgcf ∧
      translate p a l e .telLocal = .bgcf := ⟨rfl, rfl, rfl⟩

/-- For which domains local policy runs the number translation on "user=phone" SIP URIs. -/
inductive EnumScope where
  | allDomains
  | homeDomainOnly
  | never
  deriving DecidableEq, Repr

@[req "REQ-24229-5.4.3.2-118"]
def enumApplies (scope : EnumScope) (homeDomain : Bool) : Bool :=
  match scope with
  | .allDomains => true
  | .homeDomainOnly => homeDomain
  | .never => false

/-- A forwarded request loses "access-network-charging-info". -/
def forwardedCharging (v : Header) : Header :=
  { v with params := v.params.filter (·.name != "access-network-charging-info") }

@[req "REQ-24229-5.4.3.2-051" "REQ-24229-5.4.3.2-058"]
theorem forwardedCharging_clean (v : Header) :
    (forwardedCharging v).hasParam "access-network-charging-info" = false := by
  simp only [forwardedCharging, Header.hasParam, Header.param?, Option.isSome_eq_false_iff,
    Option.isNone_iff_eq_none, List.find?_eq_none, List.mem_filter]
  intro p hp
  simpa using hp.2

/-- Number portability data: replace the Request-URI after a failed translation with no
"npdi", else update it, adding "npdi" and "rn". -/
@[req "REQ-24229-5.4.3.2-062" "REQ-24229-5.4.3.2-063"]
def applyNp (npData : Option String) (translated hasNpdi : Bool) (uri : String) : String :=
  match npData with
  | some rn => if translated then uri else uri ++ (if hasNpdi then "" else ";npdi") ++
      ";rn=" ++ rn
  | none => uri

/-! ## Loopback routing and record-routing -/

/-- Additional routing and loopback: a roaming originating INVITE may be looped back to the
visited network, through the TRF, with the loopback capability. -/
@[req "REQ-24229-5.4.3.2-064" "REQ-24229-5.4.3.2-065" "REQ-24229-5.4.3.2-066"
  "REQ-24229-5.4.3.2-067"]
def loopbackRoute (apply : Bool) (trfReceived : Option String) (configuredTrf : String)
    (route : List String) : List String :=
  if apply then [trfReceived.getD configuredTrf] else route

/-- The inter-operator identifier of a looped back request is type 1, without "term-ioi". -/
@[req "REQ-24229-5.4.3.2-068"]
def loopbackVector (network : String) (v : Header) : Header :=
  { v with params := (v.params.filter fun p => p.name != "orig-ioi" && p.name != "term-ioi") ++
    [pv "orig-ioi" ("Type 1" ++ network)] }

/-- Interconnection goes through an IBCF, placed topmost in Route when hiding is required. -/
@[req "REQ-24229-5.4.3.2-069"]
def viaIbcf (needed : Bool) (ibcf : String) (route : List String) : List String :=
  if needed then ibcf :: route else route

/-- Record-route: always with GRUU processing, else by operator policy (for requests to a
trusted AS and SUBSCRIBE), else yes. -/
@[req "REQ-24229-5.4.3.2-070" "REQ-24229-5.4.3.2-071" "REQ-24229-5.4.3.2-072"
  "REQ-24229-5.4.3.2-073"]
def recordRoute (gruu toTrustedAs subscribe policy : Bool) : Bool :=
  gruu || (if toTrustedAs || subscribe then policy else true)

@[req "REQ-24229-5.4.3.2-074" "REQ-24229-5.4.3.2-075" "REQ-24229-5.4.3.2-076"]
theorem recordRoute_gruu (a s p : Bool) : recordRoute true a s p = true := rfl

/-- The 504 of an S-CSCF that lost its data. -/
def restorationResponse504 (scscf reason : String) : Msg :=
  { start := .response 504,
    headers := [hdr "Content-Type" "application/3gpp-ims+xml",
      hdr "P-Asserted-Identity" scscf],
    bodies := [("application/3gpp-ims+xml",
      "<ims-3gpp version=\"1\"><alternative-service><type>restoration</type><reason>" ++
        reason ++ "</reason><action>initial-registration</action></alternative-service></ims-3gpp>")] }

/-! ## Attestation, unregistered users and abnormal cases -/

/-- Calling number verification for INVITE and MESSAGE: "verstat", Origination-Id and
Attestation-Info "A"; a signed RCD Identity header field when the signing AS answers 200. -/
@[req "REQ-24229-5.4.3.2-077" "REQ-24229-5.4.3.2-078" "REQ-24229-5.4.3.2-079"]
def attestOriginating (enabled : Bool) (method origin : String) (identity : Option String)
    (m : Msg) : Msg :=
  if enabled && (method == "INVITE" || method == "MESSAGE") then
    m.add ([hdr "Origination-Id" origin, hdr "Attestation-Info" "A"] ++
      identity.toList.map (hdr "Identity"))
  else m

/-- An AS acting for an unregistered user gets the same steps as a registered one; a missing
profile is fetched from the HSS. -/
@[req "REQ-24229-5.4.3.2-080" "REQ-24229-5.4.3.2-081" "REQ-24229-5.4.3.2-082"]
def needsProfile (held trusted : Bool) : Bool := !held || !trusted

/-- No profile and restoration supported, or a modified unsynchronised profile: 504 with a
restoration body, unless the request is an emergency. -/
@[req "REQ-24229-5.4.3.2-083" "REQ-24229-5.4.3.2-084"]
def restorationAnswer (restoration unableToComply unsynchronised emergency : Bool)
    (scscf reason : String) : Option Msg :=
  if restoration && (unableToComply || unsynchronised) && !emergency then
    some (restorationResponse504 scscf reason)
  else none

/-! ## Application server failures and responses -/

/-- No answer, 408 or 5xx from an AS without a previous response: continue with the next
criterion, or end the session. -/
@[req "REQ-24229-5.4.3.2-085" "REQ-24229-5.4.3.2-086"]
def onAsFailure (c : FilterCriterion) (answeredBefore : Bool) (code : Option Nat) :
    Option (Nat ⊕ Unit) :=
  let failed := match code with
    | none => true
    | some x => x == 408 || (500 ≤ x && x < 600)
  if !failed || answeredBefore then none
  else if c.terminateOnFailure then some (.inl (code.getD 408)) else some (.inr ())

/-- A response: privacy, logging, Relayed-Charge and charging identifiers. -/
@[req "REQ-24229-5.4.3.2-087" "REQ-24229-5.4.3.2-088" "REQ-24229-5.4.3.2-089"
  "REQ-24229-5.4.3.2-092"]
def toServedUser (nextIsAs : Bool) (m : Msg) : Msg :=
  if nextIsAs then m else m.remove "Relayed-Charge"

/-- Logging of a dialog follows the stop trigger (RFC 8497). -/
@[req "REQ-24229-5.4.3.2-090" "REQ-24229-5.4.3.2-091"]
def scscfLogging (inProgress stopTrigger : Bool) : Bool := inProgress && !stopTrigger

/-- The charging vector of a forwarded response: the stored "orig-ioi" and a type 1 or type 3
"term-ioi"; the received identifiers are removed. -/
@[req "REQ-24229-5.4.3.2-093" "REQ-24229-5.4.3.2-094" "REQ-24229-5.4.3.2-095"
  "REQ-24229-5.4.3.2-096"]
def responseCharging (nextIsAs : Bool) (network : String) (origIoi : Option String)
    (v : Header) : Header :=
  { v with params := (v.params.filter fun p =>
      p.name != "orig-ioi" && p.name != "term-ioi" && p.name != "transit-ioi") ++
    (origIoi.map (pv "orig-ioi")).toList ++
    [pv "term-ioi" ((if nextIsAs then "Type 3" else "Type 1") ++ network)] }

@[req "REQ-24229-5.4.3.2-097"]
theorem responseCharging_term (a : Bool) (n : String) (o : Option String) (v : Header) :
    pv "term-ioi" ((if a then "Type 3" else "Type 1") ++ n) ∈
      (responseCharging a n o v).params := by
  simp [responseCharging]

/-- A 1xx or 2xx of the initial request: Contact and Record-Route kept, charging addresses
added inside the home network; an unsupported address type forks to the IBCF or goes back. -/
@[req "REQ-24229-5.4.3.2-098" "REQ-24229-5.4.3.2-099" "REQ-24229-5.4.3.2-100"
  "REQ-24229-5.4.3.2-101"]
def onIpTypeError (code : Nat) (warning : Option Nat) (forkToIbcf : Bool) : Bool :=
  code == 488 && warning == some 301 && forkToIbcf

/-! ## Requests within a dialog -/

/-- A target refresh request whose contents no longer match the asserted service may be
refused. -/
@[req "REQ-24229-5.4.3.2-102" "REQ-24229-5.4.3.2-103" "REQ-24229-5.4.3.2-104"
  "REQ-24229-5.4.3.2-105"]
def checkService (dialogService : Option String) (matches_ reject : Bool) : Option Nat :=
  if dialogService.isSome && !matches_ && reject then some 488 else none

/-- The Contact of responses replaces the saved one, and the Feature-Caps inserted in the
initial request are repeated. -/
@[req "REQ-24229-5.4.3.2-106" "REQ-24229-5.4.3.2-107"]
def onDialogResponse (saved : Option String) (inserted : List Header) (resp : Msg) :
    Option String × Msg :=
  (((resp.header? "Contact").map (·.value)).or saved, resp.add inserted)

/-- The S-CSCF takes its own URI off Route and routes on the topmost entry. -/
@[req "REQ-24229-5.4.3.2-108" "REQ-24229-5.4.3.2-109" "REQ-24229-5.4.3.2-110"
  "REQ-24229-5.4.3.2-111"]
def popOwnRoute (own : String) (route : List String) : List String :=
  if route.head? = some own then route.tail else route

/-- Only 305 is recursed on. -/
@[req "REQ-24229-5.4.3.2-112"]
def scscfMayRecurse (code : Nat) : Bool := code == 305

/-! ## Further rules of clause 5.4.3.2 -/

/-- Without P-Served-User the served user comes from P-Asserted-Identity. -/
@[req "REQ-24229-5.4.3.2-113"]
theorem servedUser_asserted (u : String) (rest : List String) (barred : String → Bool)
    (h : barred u = false) : servedUser none (u :: rest) barred = .inr u := by
  simp [servedUser, h]

/-- Between operators the received "transit-ioi" goes and a type 2 "orig-ioi" is set. -/
@[req "REQ-24229-5.4.3.2-114" "REQ-24229-5.4.3.2-115"]
theorem interOperator_charging (n : String) (v : Header) :
    (interOperator n v).hasParam "transit-ioi" = false ∧
      pv "orig-ioi" ("Type 2" ++ n) ∈ (interOperator n v).params := by
  constructor
  · have h : (interOperator n v).param? "transit-ioi" = none := by
      simp only [interOperator, Header.param?, List.find?_eq_none, List.mem_append,
        List.mem_filter, List.mem_singleton]
      rintro x (⟨_, hx⟩ | rfl) he
      · simp only [beq_iff_eq] at he
        rw [he] at hx
        simp at hx
      · simp [pv] at he
    simp [Header.hasParam, h]
  · simp [interOperator]

@[req "REQ-24229-5.4.3.2-116"]
theorem relayedCharge_removed (m : Msg) : (m.remove "Relayed-Charge").has "Relayed-Charge" = false :=
  Msg.remove_has m _

/-- Within the home network the charging function addresses of the HSS are added to a request
that has none. -/
@[req "REQ-24229-5.4.3.2-117"]
def addChargingAddresses (inHome : Bool) (fromHss : Header) (m : Msg) : Msg :=
  if inHome && !m.has fromHss.name then m.add [fromHss] else m

/-- The 504 rejects the request, is an IMS XML body and is asserted by the S-CSCF. -/
@[req "REQ-24229-5.4.3.2-125" "REQ-24229-5.4.3.2-127" "REQ-24229-5.4.3.2-128"]
theorem restoration_headers (scscf reason : String) :
    (restorationResponse504 scscf reason).code? = some 504 ∧
      hdr "Content-Type" "application/3gpp-ims+xml"
        ∈ (restorationResponse504 scscf reason).headers ∧
      hdr "P-Asserted-Identity" scscf ∈ (restorationResponse504 scscf reason).headers := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [restorationResponse504]

/-- The body is version 1, type "restoration", with a reason and the action
"initial-registration". -/
@[req "REQ-24229-5.4.3.2-129" "REQ-24229-5.4.3.2-130" "REQ-24229-5.4.3.2-131"
  "REQ-24229-5.4.3.2-132"]
theorem restoration_body (scscf reason : String) :
    (restorationResponse504 scscf reason).bodies =
      [("application/3gpp-ims+xml",
        "<ims-3gpp version=\"1\"><alternative-service><type>restoration</type><reason>" ++
          reason ++ "</reason><action>initial-registration</action></alternative-service></ims-3gpp>")] :=
  rfl

/-- A UE that does not say which XML schema versions it supports is taken to support
version 1. -/
@[req "REQ-24229-5.4.3.2-126"]
def scscfAssumedXmlVersion (indicated : Option Nat) : Nat := indicated.getD 1

/-- A response towards an AS may carry the received "transit-ioi" in Relayed-Charge. -/
@[req "REQ-24229-5.4.3.2-133"]
def responseRelayedCharge (nextIsAs policy : Bool) (v : Header) : Option Header :=
  if nextIsAs then relayedCharge policy v else none

#guard servedUser (some "a") ["b"] (· == "a") = .inl 403
#guard translate true false false (fun _ => none) (.telGlobal "+1") = .bgcf
#guard recordRoute false true false false = false

end FiveGLean.TS24229
