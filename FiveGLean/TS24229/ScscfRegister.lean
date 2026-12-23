/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clauses 5.4.0 to 5.4.1.2.1B: the S-CSCF as registrar, unprotected REGISTER

Selection of the authentication procedure from the REGISTER request, processing of an
initial registration, and the 401 (Unauthorized) challenges with IMS AKA and SIP digest.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## General (clause 5.4.0) -/

/-- Where the S-CSCF supports emergency calls, clause 5.4.8 applies first. -/
@[req "REQ-24229-5.4.0-001"]
def emergencyFirst (supported emergency : Bool) : Bool := supported && emergency

/-- The IP address of an AS kept for a public user identity and AS URI. -/
@[req "REQ-24229-5.4.0-002"]
def storeAsAddress (table : List ((String × String) × String)) (impu asUri ip : String) :
    List ((String × String) × String) :=
  ((impu, asUri), ip) :: table.filter (·.1 != (impu, asUri))

/-- A failure response may carry Response-Source with fe-id "s-cscf" and the side. -/
@[req "REQ-24229-5.4.0-003"]
def scscfResponseSource (policy originating : Bool) (resp : Msg) : Msg :=
  if policy then
    resp.add [{ name := "Response-Source",
                params := [pv "fe"
                  ("urn:3gpp:fe:s-cscf." ++ if originating then "orig" else "term")] }]
  else resp

/-! ## Which procedure (clause 5.4.1.1) -/

/-- The access type of a network-provided P-Access-Network-Info. -/
inductive AccessKind where
  | threeGpp
  /-- xDSL, Ethernet or Fiber. -/
  | fixedLine
  | other
  deriving DecidableEq, Repr

/-- What of a REGISTER request decides the authentication procedure. -/
structure AuthSelection where
  authorization : Bool
  /-- "integrity-protected" of the Authorization header field. -/
  integrity : Option String := none
  akaV2Sha256 : Bool := false
  hasResponse : Bool := false
  /-- Access type when there is a network-provided P-Access-Network-Info. -/
  access : Option AccessKind := none
  nassSupported : Bool := false
  digestSupported : Bool := false
  gprsSupported : Bool := false
  ipsecLessAka : Bool := false
  /-- What the HSS answers when asked with an unknown scheme: SIP digest or NASS bundled. -/
  hssNass : Bool := false
  pcscfTispanHome : Bool := false
  deriving DecidableEq, Repr

/-- The procedure the S-CSCF applies. -/
inductive RegisterProcedure where
  | akaInitial | akaProtected | digestInitial | digestProtected | authDone
  | nassInitial | gprsInitial | reject403
  deriving DecidableEq, Repr

/-- The HSS decides between SIP digest and NASS-IMS bundled authentication. -/
@[req "REQ-24229-5.4.1.1-012" "REQ-24229-5.4.1.1-013"]
def fromHss (i : AuthSelection) : RegisterProcedure :=
  if i.hssNass && i.pcscfTispanHome then .nassInitial else .digestInitial

/-- With no Authorization header field the network-provided access type and the supported
mechanisms decide. -/
@[req "REQ-24229-5.4.1.1-008" "REQ-24229-5.4.1.1-009" "REQ-24229-5.4.1.1-010"
  "REQ-24229-5.4.1.1-011"]
def withoutAuthorization (i : AuthSelection) : RegisterProcedure :=
  match i.access with
  | none | some .threeGpp => if i.gprsSupported then .gprsInitial else .reject403
  | some k =>
    if i.nassSupported && i.digestSupported then
      if k = .fixedLine then fromHss i else .digestInitial
    else if i.nassSupported && k = .fixedLine then .nassInitial
    else if i.digestSupported then .digestInitial
    else .reject403

/-- The rules of clause 5.4.1.1. -/
@[req "REQ-24229-5.4.1.1-001" "REQ-24229-5.4.1.1-002" "REQ-24229-5.4.1.1-003"
  "REQ-24229-5.4.1.1-004"]
def selectProcedure (i : AuthSelection) : RegisterProcedure :=
  if !i.authorization then withoutAuthorization i
  else match i.integrity with
    | none => fromHss i
    | some "no" => .akaInitial
    | some "yes" => .akaProtected
    | some "tls-connected" =>
      if i.akaV2Sha256 && i.ipsecLessAka then
        if i.hasResponse then .akaProtected else .akaInitial
      else .reject403
    | some "tls-pending" | some "tls-yes" | some "ip-assoc-pending" | some "ip-assoc-yes" =>
      .digestProtected
    | some "auth-done" => .authDone
    | some _ => .reject403

@[req "REQ-24229-5.4.1.1-014" "REQ-24229-5.4.1.1-015" "REQ-24229-5.4.1.1-016"]
theorem authorization_without_integrity (i : AuthSelection) (h : i.authorization = true)
    (hn : i.integrity = none) : selectProcedure i = fromHss i := by
  simp [selectProcedure, h, hn]

theorem protected_digest (i : AuthSelection) (h : i.authorization = true)
    (hi : i.integrity = some "tls-yes") : selectProcedure i = .digestProtected := by
  simp [selectProcedure, h, hi]

/-- The private user identity derived from a public one: no scheme, port, parameters. -/
@[req "REQ-24229-5.4.1.1-006"]
def derivePrivateId (user host : String) : String := user ++ "@" ++ host

/-- WebRTC: a barred WAF or WWSF named by the token gets 403. -/
@[req "REQ-24229-5.4.1.1-019" "REQ-24229-5.4.1.1-020"]
def webRtcCheck (supported authorised : Bool) (claim : Option String) (barred : List String) :
    Option Nat :=
  if supported && authorised && claim.any barred.contains then some 403 else none

/-- The S-CSCF is a registrar, never a redirect server; emergency and priority registrations
go first. -/
@[req "REQ-24229-5.4.1.1-022"]
def registrationPriority (emergency prioritySupport authorised : Bool) : Bool :=
  emergency || (prioritySupport && authorised)

def scscfSupportedHeaders : List String := ["Path", "Service-Route", "Require", "Supported"]

/-- A P-CSCF considered non-working is working again once it registers somebody. -/
@[req "REQ-24229-5.4.1.1-026" "REQ-24229-5.4.1.1-027"]
def markWorking (restoration : Bool) (nonWorking : List String) (pcscf : String) :
    List String :=
  if restoration then nonWorking.filter (· != pcscf) else nonWorking

/-- NAT traversal rewrites apply only with "reg-id" and "+sip.instance". -/
@[req "REQ-24229-5.4.1.1-028"]
def mayModifyForNat (contact : Header) : Bool :=
  contact.hasParam "reg-id" && contact.hasParam "+sip.instance"

/-! ## Unprotected REGISTER (clause 5.4.1.2.1) -/

/-- A registration of a user identity: a flow of a private identity and instance. -/
structure ScscfFlow where
  impu : String
  privateId : String
  instanceId : Option String
  regId : Option Nat
  contact : String
  deriving DecidableEq, Repr

/-- What the initial registration does before challenging. -/
inductive InitialOutcome where
  | reject403
  | challenge
  deriving DecidableEq, Repr

/-- A private identity reserved for MSC servers, or one flow too many, gets 403. -/
@[req "REQ-24229-5.4.1.2.1-001" "REQ-24229-5.4.1.2.1-003" "REQ-24229-5.4.1.2.1-004"]
def initialOutcome (mscReserved addsFlow : Bool) (flows maxFlows : Nat) : InitialOutcome :=
  if mscReserved then .reject403
  else if addsFlow && maxFlows ≤ flows then .reject403
  else .challenge

/-- After a successful authentication of a new registration: without multiple registrations
every identity registered with another contact is deregistered; with them the flow of the
same instance and "reg-id" is replaced. -/
@[req "REQ-24229-5.4.1.2.1-007"]
def superseded (flows : List ScscfFlow) (new : ScscfFlow) : List ScscfFlow :=
  match new.regId with
  | none => flows.filter fun f => f.privateId == new.privateId && f.contact != new.contact
  | some _ => flows.filter fun f => f.privateId == new.privateId && f.impu == new.impu &&
      f.instanceId == new.instanceId && f.regId == new.regId

/-- The requests sent for a replaced flow: its dialogs are terminated with 480 in the Reason
of the BYE, and subscribers are notified. -/
@[req "REQ-24229-5.4.1.2.1-008" "REQ-24229-5.4.1.2.1-009"
  "REQ-24229-5.4.1.2.2-020"
  "REQ-24229-5.4.1.2.2A-014"]
def replaceFlow (dialogCallIds subscribers : List String) : List Msg :=
  let reason : Header := { name := "Reason", value := "SIP", params := [pv "cause" "480"] }
  let bye (c : String) : Msg := { start := .request "BYE" c, headers := [reason] }
  let notify (w : String) : Msg :=
    { start := .request "NOTIFY" w, headers := [hdr "Event" "reg"] }
  dialogCallIds.map bye ++ subscribers.map notify

/-- With "integrity-protected" "no" a non-empty response is ignored. -/
@[req "REQ-24229-5.4.1.2.1-010"]
def responseUsed (integrity : Option String) (response : Option String) : Option String :=
  if integrity = some "no" then none else response

/-- A new registration identifies the public user identity from To, the private one from the
Authorization header field, and the visited network if given. -/
@[req "REQ-24229-5.4.1.2.1-012" "REQ-24229-5.4.1.2.1-013" "REQ-24229-5.4.1.2.2-001"
  "REQ-24229-5.4.1.2.2A-001"]
def identifyRegistrant (m : Msg) : Option String × Option String × Option String :=
  ((m.header? "To").map (·.value),
    (m.header? "Authorization").bind (·.paramValue? "username"),
    (m.header? "P-Visited-Network-ID").map (·.value))

/-- What is kept while waiting for the answer to a challenge. -/
structure ChallengeState where
  rand : String
  regAwaitAuth : Bool
  icid : Option String := none
  deriving DecidableEq, Repr

/-- Authentication vector selection (the HSS is asked when none is held). -/
@[req "REQ-24229-5.4.1.2.1-014" "REQ-24229-5.4.1.2.1-015"]
def selectVector {α : Type} (held fromHss : List α) : Option α :=
  held.head?.or fromHss.head?

/-- The 401 stores the icid, adds "Require: outbound" when the first Path URI has "ob", and
starts reg-await-auth. -/
def challengeState (rand : String) (request : Msg) : ChallengeState :=
  { rand := rand, regAwaitAuth := true,
    icid := (request.header? "P-Charging-Vector").bind (·.paramValue? "icid-value") }

def challengeResponse (pathOb : Bool) (challenges : List Header) : Msg :=
  { start := .response 401,
    headers := challenges ++ (if pathOb then [hdr "Require" "outbound"] else []) }

/-! ## Challenges (clauses 5.4.1.2.1A and 5.4.1.2.1B) -/

/-- An authentication vector (TS 33.203). -/
structure AkaVector where
  rand : String
  autn : String
  ik : String
  ck : String
  deriving DecidableEq, Repr

/-- The WWW-Authenticate header field with IMS AKA: keys for the P-CSCF with
"integrity-protected" "no", none with IPsec-less AKAv2. -/
@[req "REQ-24229-5.4.1.2.1A-001" "REQ-24229-5.4.1.2.1A-002" "REQ-24229-5.4.1.2.1A-003"
  "REQ-24229-5.4.1.2.1A-004"]
def akaChallengeHeader (realm algorithm : String) (keysForPcscf : Bool) (v : AkaVector) :
    Header :=
  { name := "WWW-Authenticate", value := "Digest",
    params := [pv "realm" realm, pv "nonce" (v.rand ++ v.autn)] ++
      (if keysForPcscf then [pv "algorithm" algorithm, pv "ik" v.ik, pv "ck" v.ck]
       else [pv "algorithm" "AKAv2-SHA-256"]) }

/-- With keys for the P-CSCF the challenge carries "ik" and "ck"; with IPsec-less AKAv2 it
only names the algorithm. -/
@[req "REQ-24229-5.4.1.2.1A-007" "REQ-24229-5.4.1.2.1A-008" "REQ-24229-5.4.1.2.1A-009"]
theorem akaChallengeHeader_keys (realm algorithm : String) (v : AkaVector) :
    (akaChallengeHeader realm algorithm true v).paramValue? "ik" = some v.ik ∧
      (akaChallengeHeader realm algorithm true v).paramValue? "ck" = some v.ck ∧
      (akaChallengeHeader realm algorithm false v).paramValue? "algorithm" =
        some "AKAv2-SHA-256" := ⟨rfl, rfl, rfl⟩

/-- The most recent RAND is kept for resynchronisation. -/
@[req "REQ-24229-5.4.1.2.1A-005" "REQ-24229-5.4.1.2.1A-006"]
def storeRand (s : ChallengeState) (v : AkaVector) : ChallengeState := { s with rand := v.rand }

theorem storeRand_latest (s : ChallengeState) (v w : AkaVector) :
    (storeRand (storeRand s v) w).rand = w.rand := rfl

/-- With SIP digest one WWW-Authenticate per algorithm, in order of preference; "qop" is
"auth" when the vector has none. -/
@[req "REQ-24229-5.4.1.2.1B-001" "REQ-24229-5.4.1.2.1B-002" "REQ-24229-5.4.1.2.1B-003"
  "REQ-24229-5.4.1.2.1B-004"]
def digestChallengeHeaders (algorithms : List String) (realm nonce : String)
    (qop : Option String) : List Header :=
  algorithms.map fun a =>
    { name := "WWW-Authenticate", value := "Digest",
      params := [pv "realm" realm, pv "nonce" nonce, pv "algorithm" a,
        pv "qop" (qop.getD "auth")] }

@[req "REQ-24229-5.4.1.2.1B-005" "REQ-24229-5.4.1.2.1B-007"]
theorem digestChallenge_order (l : List String) (r n : String) (q : Option String) :
    (digestChallengeHeaders l r n q).map (·.paramValue? "algorithm") = l.map some := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [digestChallengeHeaders, List.map_cons] at ih ⊢
    rw [ih]
    rfl

/-- Without a "qop" in the vector the challenge carries "auth". -/
@[req "REQ-24229-5.4.1.2.1B-006"]
theorem digestChallenge_qop (a r n : String) :
    ∀ h ∈ digestChallengeHeaders [a] r n none, h.paramValue? "qop" = some "auth" := by
  intro h hh
  simp only [digestChallengeHeaders, List.map_cons, List.map_nil, List.mem_singleton] at hh
  subst hh
  rfl

#guard selectProcedure { authorization := false, gprsSupported := true } = .gprsInitial
#guard selectProcedure { authorization := true, integrity := some "no" } = .akaInitial
#guard initialOutcome false true 2 2 = .reject403

/-- The public identity is taken from To and the private identity from the Authorization
username, when there is one. -/
@[req "REQ-24229-5.4.1.1-005" "REQ-24229-5.4.1.2.1D-008" "REQ-24229-5.4.1.2.2E-003"]
theorem identifyRegistrant_identities (m : Msg) :
    (identifyRegistrant m).1 = (m.header? "To").map (·.value) ∧
    (identifyRegistrant m).2.1 = (m.header? "Authorization").bind (·.paramValue? "username") :=
  ⟨rfl, rfl⟩

/-- TLS and IP association values of "integrity-protected" give the protected digest
procedures. -/
@[req "REQ-24229-5.4.1.1-017"]
theorem selectProcedure_digest_protected (i : AuthSelection) (h : i.authorization = true)
    (v : String) (hv : v ∈ ["tls-pending", "tls-yes", "ip-assoc-pending", "ip-assoc-yes"])
    (hi : i.integrity = some v) : selectProcedure i = .digestProtected := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl <;> simp [selectProcedure, h, hi]

/-- "auth-done" gives the procedures of clause 5.4.1.2.2E. -/
@[req "REQ-24229-5.4.1.1-018"]
theorem selectProcedure_auth_done (i : AuthSelection) (h : i.authorization = true)
    (hi : i.integrity = some "auth-done") : selectProcedure i = .authDone := by
  simp [selectProcedure, h, hi]

end FiveGLean.TS24229
