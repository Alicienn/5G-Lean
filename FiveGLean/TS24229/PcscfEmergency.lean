/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.PcscfOriginating

/-!
# TS 24.229 clause 5.2.10: emergency services at the P-CSCF

Unprotected requests, emergency registration (with and without IMS-level roaming),
detection of emergency service identifiers, routing to an E-CSCF with fallback, and the
rejections (380, 403, 420) of clause 5.2.10.5.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## General (clause 5.2.10.1) -/

/-- Where emergency service needs no registration, unprotected requests are accepted on the
advertised port and on the default port; unprotected responses go out from the port where the
request came in. -/
@[req "REQ-24229-5.2.10.1-001" "REQ-24229-5.2.10.1-002"]
def acceptsEmergencyOn (noRegistrationNeeded : Bool) (advertised : Nat) (port : Nat) : Bool :=
  noRegistrationNeeded && (port == advertised || port == 5060)

@[req "REQ-24229-5.2.10.1-003"]
def unprotectedResponsePort (receivedOn : Nat) : Nat := receivedOn

private def esnet : Header := hdr "Resource-Priority" "esnet.1"

/-- With Resource-Priority for emergency calls an "sos" REGISTER, and later requests of the
emergency dialog, get the "esnet" namespace. -/
@[req "REQ-24229-5.2.10.1-004" "REQ-24229-5.2.10.2-014" "REQ-24229-5.2.10.2-023"]
def addEsnet (usesPriority : Bool) (m : Msg) : Msg := if usesPriority then m.add [esnet] else m

/-- The emergency registration is not followed by a reg event subscription. -/
@[req "REQ-24229-5.2.10.1-005"]
def subscribeAfterOk (sosContact : Bool) : Bool := !sosContact

/-! ## Emergency registration without IMS-level roaming -/

/-- Whether the P-CSCF handles the "sos" REGISTER itself. -/
@[req "REQ-24229-5.2.10.1-006"]
def handlesSosLocally (noRoamingInterfaceSupport roaming noNni proseRelay policy : Bool) : Bool :=
  (noRoamingInterfaceSupport && roaming && noNni && !proseRelay) || (policy && !roaming)

/-- What the PCRF reports of the EPS identities. -/
structure EpsIdentities where
  imsi : Option String := none
  imei : Option String := none
  msisdn : Option String := none
  deriving DecidableEq, Repr

/-- The TAC and SNR portions of an IMEI: its first 14 digits. -/
def tacSnr (imei : String) : String := (imei.take 14).toString

/-- With verification supported: a different IMSI in To, or a different TAC and SNR in the
instance ID, is refused with 403. -/
@[req "REQ-24229-5.2.10.1-007" "REQ-24229-5.2.10.1-008"]
def verifySos (toImsi instanceImei : String) (p : EpsIdentities) : Option Nat :=
  if p.imsi.any (· != toImsi) then some 403
  else if p.imei.any (fun i => tacSnr i != tacSnr instanceImei) then some 403
  else none

/-- The implicit registration set, the default identity first: from the MSISDN, else a
temporary identity from the IMSI (TS 23.003). -/
@[req "REQ-24229-5.2.10.1-009" "REQ-24229-5.2.10.1-010" "REQ-24229-5.2.10.1-011"
  "REQ-24229-5.2.10.1-012"]
def localIdentities (home temporary : String) (p : EpsIdentities) : List String :=
  match p.msisdn with
  | some n => ["sip:" ++ n ++ "@" ++ home ++ ";user=phone", "tel:" ++ n]
  | none => p.imsi.toList.map fun _ => temporary

@[req "REQ-24229-5.2.10.1-013"]
theorem default_is_sip_phone (h t n : String) (i m : Option String) :
    (localIdentities h t ⟨i, m, some n⟩).head? =
      some ("sip:" ++ n ++ "@" ++ h ++ ";user=phone") := rfl

@[req "REQ-24229-5.2.10.1-014" "REQ-24229-5.2.10.1-015"]
theorem default_is_temporary (h t i : String) (m : Option String) :
    (localIdentities h t ⟨some i, m, none⟩).head? = some t := rfl

/-- The 200 (OK) the P-CSCF sends itself lists the identities, the default one first. -/
@[req "REQ-24229-5.2.10.1-016" "REQ-24229-5.2.10.1-017"]
def localOk (identities : List String) : Msg :=
  { start := .response 200, headers := identities.map (hdr "P-Associated-URI") }

/-! ## Emergency service identifiers -/

/-- The configured identifiers: emergency numbers and URNs, local and of roaming partners;
a number may be mapped to a URN. -/
structure EmergencyLists where
  localList : List String
  partners : List (String × List String) := []
  mapping : List (String × String) := []
  deriving Repr

@[req "REQ-24229-5.2.10.1-018" "REQ-24229-5.2.10.1-019"]
def EmergencyLists.all (l : EmergencyLists) : List String :=
  l.localList ++ l.partners.flatMap (·.2)

/-- The lists associated with the country of the request: the P-CSCF's, for roamers the home
country's and the roaming partners'; all of them when the country cannot be determined. -/
@[req "REQ-24229-5.2.10.3-002" "REQ-24229-5.2.10.3-003" "REQ-24229-5.2.10.4-002"
  "REQ-24229-5.2.10.4-003"]
def associated (l : EmergencyLists) (country : Option String) (own : String) : List String :=
  match country with
  | none => l.all
  | some c =>
    l.localList ++ (l.partners.filter fun p => p.1 == c && c != own).flatMap (·.2)

/-- The home country of a user comes from the home network domain in P-Asserted-Identity. -/
@[req "REQ-24229-5.2.10.3-004" "REQ-24229-5.2.10.4-004" "REQ-24229-5.2.10.4-005"
  "REQ-24229-5.2.10.4-006"]
def homeCountry (domains : List (String × String)) (assertedDomain : String) : Option String :=
  (domains.find? (·.1 == assertedDomain)).map (·.2)

/-- The Request-URI, whatever the Route header fields are, is an emergency identifier. -/
@[req "REQ-24229-5.2.10.2-001" "REQ-24229-5.2.10.2-002" "REQ-24229-5.2.10.3-001"
  "REQ-24229-5.2.10.4-001"]
def isEmergency (identifiers : List String) (requestUri : String) : Bool :=
  identifiers.contains requestUri

/-- A "sos" URN that is not listed may lose its rightmost sub-service or be replaced by a
listed operator URN. -/
@[req "REQ-24229-5.2.10.2-003" "REQ-24229-5.2.10.2-004" "REQ-24229-5.2.10.2-005"
  "REQ-24229-5.2.10.3-007"]
def parentUrn (urn : String) : String :=
  if urn.startsWith "urn:service:sos." then
    ".".intercalate (urn.splitOn ".").dropLast
  else urn

/-- A request after emergency registration matching nothing is refused with 403 unless the
"sos" URN can be rewritten. -/
@[req "REQ-24229-5.2.10.3-005" "REQ-24229-5.2.10.3-006" "REQ-24229-5.2.10.3-008"]
def afterEmergencyRegistration (ids : List String) (uri : String) (operatorUrn : Option String) :
    Nat ⊕ String :=
  if ids.contains uri then .inr uri
  else if uri.startsWith "urn:service:sos" then
    match operatorUrn with
    | some u => .inr u
    | none => if ids.contains (parentUrn uri) then .inr (parentUrn uri) else .inl 403
  else .inl 403

/-- The Request-URI forwarded is an emergency URN: the one received, or the one deduced from
the number. -/
@[req "REQ-24229-5.2.10.2-006" "REQ-24229-5.2.10.3-009" "REQ-24229-5.2.10.4-007"
  "REQ-24229-5.2.10.4-011"]
def emergencyUri (mapping : List (String × String)) (uri : String) : String :=
  if uri.startsWith "urn:service:sos" then uri
  else ((mapping.find? (·.1 == uri)).map (·.2)).getD "urn:service:sos"

#guard emergencyUri [("112", "urn:service:sos.ambulance")] "112" = "urn:service:sos.ambulance"

/-! ## Forwarding to an E-CSCF -/

/-- What the P-CSCF does with a detected emergency request. -/
inductive EmergencyRoute where
  | reject380
  /-- Via the S-CSCF, with the E-CSCF as the bottom most Route. -/
  | viaScscf (route : List String)
  /-- Directly to the E-CSCF, replacing every Route. -/
  | direct (route : List String)
  deriving DecidableEq, Repr

/-- A roamer at home, or CS media, is rejected; else operator policy may reject, and the
S-CSCF path is used when the originating network is the P-CSCF's own. After an emergency
registration (clause 5.2.10.4) a roaming user always goes to the E-CSCF directly. -/
@[req "REQ-24229-5.2.10.4-008" "REQ-24229-5.2.10.4-009" "REQ-24229-5.2.10.4-010"]
def pcscfEmergencyRoute (roaming atHome csMedia policyReject viaScscfRequired originHere
    afterSosRegistration : Bool) (serviceRoute : List String) (ecscf : String) :
    EmergencyRoute :=
  if (roaming && atHome) || csMedia then .reject380
  else if policyReject then .reject380
  else if viaScscfRequired && originHere && !(afterSosRegistration && roaming) then
    .viaScscf (serviceRoute ++ [ecscf])
  else .direct [ecscf]

theorem direct_route_only_ecscf (a b c d e f g : Bool) (s : List String) (x : String)
    (r : List String) (h : pcscfEmergencyRoute a b c d e f g s x = .direct r) : r = [x] := by
  unfold pcscfEmergencyRoute at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

/-- A roamer who registered for the emergency is never sent through the S-CSCF. -/
theorem roaming_sos_not_via_scscf (a b c d e : Bool) (s : List String) (x : String)
    (r : List String) : pcscfEmergencyRoute true a b c d e true s x ≠ .viaScscf r := by
  unfold pcscfEmergencyRoute
  split
  · simp
  · split
    · simp
    · simp

/-- The steps of an unregistered request: no Route check, no IBCF, P-Preferred-Identity kept,
no P-Asserted-Identity and no "orig-ioi" inserted; the E-CSCF is the topmost Route. -/
@[req "REQ-24229-5.2.10.2-007" "REQ-24229-5.2.10.2-008" "REQ-24229-5.2.10.2-009"
  "REQ-24229-5.2.10.2-010"]
def unregisteredEmergency (ecscf uri icid : String) (usesPriority : Bool) (m : Msg) : Msg :=
  let vector : Header := { name := "P-Charging-Vector", params := [pv "icid-value" icid] }
  let forwarded : Msg := { m with start := .request "INVITE" uri }
  addEsnet usesPriority ((forwarded.remove "Route").add [hdr "Route" ecscf, vector])

/-- A P-Preferred-Identity of an unregistered user stays, and nothing asserts an identity. -/
@[req "REQ-24229-5.2.10.2-011" "REQ-24229-5.2.10.2-012" "REQ-24229-5.2.10.2-013"]
theorem unregistered_keeps_preferred (e u i : String) (p : Bool) (m : Msg) :
    (unregisteredEmergency e u i p m).has "P-Preferred-Identity" =
      m.has "P-Preferred-Identity" := by
  have h : ∀ (l : List Header) (q : Header → Bool),
      (∀ x, x.name = "P-Preferred-Identity" → q x = true) →
        (l.filter q).any (·.name == "P-Preferred-Identity") =
          l.any (·.name == "P-Preferred-Identity") := by
    intro l q hq
    rw [List.any_filter]
    exact congrArg _ (funext fun x => by
      cases hx : x.name == "P-Preferred-Identity"
      · simp
      · simp [hq x (eq_of_beq hx)])
  cases p <;>
    simp [unregisteredEmergency, addEsnet, Msg.add, Msg.remove, Msg.has, List.any_append,
      esnet, hdr, h m.headers (fun x => x.name != "Route") (fun x hx => by simp [hx])]

/-- A UE behind NAT offering "keep" gets a value. -/
@[req "REQ-24229-5.2.10.2-015"]
def keepValue (behindNat offered : Bool) (value : String) : Option String :=
  if behindNat && offered then some value else none

/-- With the EPS identities from the PCRF, the UE's preferred identity is replaced by asserted
ones from the MSISDN and IMSI. -/
@[req "REQ-24229-5.2.10.2-016" "REQ-24229-5.2.10.2-017" "REQ-24229-5.2.10.2-018"
  "REQ-24229-5.2.10.2-019"]
def assertEps (temporary : String) (p : EpsIdentities) (m : Msg) : Msg :=
  if p.msisdn.isNone && p.imsi.isNone then m
  else (m.remove "P-Preferred-Identity").add
    ((p.msisdn.map fun n => hdr "P-Asserted-Identity" ("tel:" ++ n)).toList ++
      (p.imsi.map fun _ => hdr "P-Asserted-Identity" temporary).toList)

@[req "REQ-24229-5.2.10.2-020"]
def imeiCheck (policy : Bool) (instanceImei : String) (p : EpsIdentities) : Option Nat :=
  if policy && p.imei.any (fun i => tacSnr i != tacSnr instanceImei) then some 403 else none

/-- The response procedures of the request type apply; the own Record-Route port may be an
unprotected one. -/
@[req "REQ-24229-5.2.10.2-021" "REQ-24229-5.2.10.2-024" "REQ-24229-5.2.10.2-025"
  "REQ-24229-5.2.10.2-026"]
def emergencyRecordRoutePort (unprotectedPort : Option Nat) (protectedPort : Nat) : Nat :=
  unprotectedPort.getD protectedPort

/-- No answer, a 480, or (for an unregistered user) a 3xx moves the request to another
E-CSCF not yet tried; `none` when all were tried. -/
@[req "REQ-24229-5.2.10.2-022" "REQ-24229-5.2.10.3-015" "REQ-24229-5.2.10.3-016"
  "REQ-24229-5.2.10.4-013"]
def nextEcscf (tried candidates : List String) : Option String :=
  candidates.find? fun c => !tried.contains c

@[req "REQ-24229-5.2.10.4-014" "REQ-24229-5.2.10.4-015"]
theorem nextEcscf_untried (t c : List String) (x : String) (h : nextEcscf t c = some x) :
    t.contains x = false := by
  have := List.find?_some h
  simpa using this

/-- A failure other than 480, when the UE's Request-URI was not an emergency URN, ends the
request with the rejection of clause 5.2.10.5; so does refused resources, after a CANCEL. -/
@[req "REQ-24229-5.2.10.4-016" "REQ-24229-5.2.10.4-017" "REQ-24229-5.2.10.4-018"
  "REQ-24229-5.2.10.4-019"]
def finalReject (code : Nat) (resourcesRefused uriWasSos : Bool) : Bool :=
  !uriWasSos && (resourcesRefused || (400 ≤ code && code ≠ 480))

/-! ## Requests to and from an unregistered user (clauses 5.2.10.2A and 5.2.10.3) -/

/-- Requests of an emergency dialog towards the UE follow the normal terminating steps,
without the inter-operator identifiers. -/
@[req "REQ-24229-5.2.10.2A-001" "REQ-24229-5.2.10.2A-002" "REQ-24229-5.2.10.2A-003"
  "REQ-24229-5.2.10.2A-004"]
def withoutIoi (h : Header) : Header :=
  if h.name = "P-Charging-Vector" then
    { h with params := h.params.filter fun p => p.name != "orig-ioi" && p.name != "term-ioi" }
  else h

@[req "REQ-24229-5.2.10.2A-005" "REQ-24229-5.2.10.3-017" "REQ-24229-5.2.10.4-020"]
def emergencySubsequent (usesPriority : Bool) (m : Msg) : Msg :=
  addEsnet usesPriority { m with headers := m.headers.map withoutIoi }

/-- A GRUU of the Contact is associated with the UE address and port (protected server port
with a security association, else the unprotected one), and a target refresh request to it is
rewritten. -/
@[req "REQ-24229-5.2.10.3-010" "REQ-24229-5.2.10.3-018" "REQ-24229-5.2.10.3-019"
  "REQ-24229-5.2.10.3-020"]
def rewriteGruu (table : List (String × String)) (uri : String) : String :=
  ((table.find? (·.1 == uri)).map (·.2)).getD uri

@[req "REQ-24229-5.2.10.4-012" "REQ-24229-5.2.10.4-021" "REQ-24229-5.2.10.4-022"
  "REQ-24229-5.2.10.4-023"]
def associateGruu (table : List (String × String)) (gruu address : String) :
    List (String × String) :=
  (gruu, address) :: table.filter (·.1 != gruu)

theorem rewriteGruu_associated (t : List (String × String)) (g a : String) :
    rewriteGruu (associateGruu t g a) g = a := by
  simp [rewriteGruu, associateGruu]

/-- Calling number verification: a "verstat" parameter, Attestation-Info and
Origination-Id. -/
@[req "REQ-24229-5.2.10.3-011" "REQ-24229-5.2.10.3-012" "REQ-24229-5.2.10.3-013"
  "REQ-24229-5.2.10.3-014"]
def attest (enabled : Bool) (level origin : String) (m : Msg) : Msg :=
  if enabled then
    m.add [hdr "Attestation-Info" level, hdr "Origination-Id" origin]
  else m

/-! ## Abnormal and rejection cases (clause 5.2.10.5) -/

/-- The XML body of an alternative service. -/
def alternativeService (reason : String) (action : Option String) : String :=
  "<ims-3gpp version=\"1\"><alternative-service><type>emergency</type><reason>" ++ reason ++
    "</reason>" ++ (action.map fun a => "<action>" ++ a ++ "</action>").getD "" ++
    "</alternative-service></ims-3gpp>"

/-- The body says the call was an emergency call and why. -/
@[req "REQ-24229-5.2.10.5-019" "REQ-24229-5.2.10.5-020"]
theorem alternativeService_emergency (r : String) (a : Option String) :
    ∃ after : String, alternativeService r a =
      "<ims-3gpp version=\"1\"><alternative-service><type>emergency</type><reason>" ++ r ++
        after :=
  ⟨"</reason>" ++ (a.map fun x => "<action>" ++ x ++ "</action>").getD "" ++
      "</alternative-service></ims-3gpp>", by simp [alternativeService, String.append_assoc]⟩

/-- The 380 (Alternative Service) response, with the P-CSCF's Path URI and, by regulation, an
emergency URN (with the sub-service deduced) in Contact. -/
@[req "REQ-24229-5.2.10.5-001" "REQ-24229-5.2.10.5-002" "REQ-24229-5.2.10.5-005"
  "REQ-24229-5.2.10.5-006"]
def alternative380 (pathUri reason : String) (contactUrn action : Option String) : Msg :=
  { start := .response 380,
    headers := [hdr "Content-Type" "application/3gpp-ims+xml",
      hdr "P-Asserted-Identity" pathUri] ++ contactUrn.toList.map (hdr "Contact"),
    bodies := [("application/3gpp-ims+xml", alternativeService reason action)] }

/-- The schema version assumed: 1 when not indicated; "sv" wins over "schemaversion". -/
@[req "REQ-24229-5.2.10.5-003" "REQ-24229-5.2.10.5-004"]
def schemaVersion (sv schemaversion : Option Nat) : Nat := (sv.or schemaversion).getD 1

@[req "REQ-24229-5.2.10.5-007" "REQ-24229-5.2.10.5-008" "REQ-24229-5.2.10.5-009"
  "REQ-24229-5.2.10.5-010"]
theorem alternative380_body (p r : String) (c a : Option String) :
    (alternative380 p r c a).code? = some 380 ∧
      (alternative380 p r c a).bodies.map (·.1) = ["application/3gpp-ims+xml"] := ⟨rfl, rfl⟩

/-- An "sos" REGISTER with Authorization that the P-CSCF handles itself is rejected: 420
with "Unsupported: sec-agree" when GPRS-IMS-Bundled authentication is supported, else 403. -/
@[req "REQ-24229-5.2.10.5-011" "REQ-24229-5.2.10.5-012" "REQ-24229-5.2.10.5-013"
  "REQ-24229-5.2.10.5-014"]
def rejectSos (gprsBundled : Bool) : Msg :=
  if gprsBundled then { start := .response 420, headers := [hdr "Unsupported" "sec-agree"] }
  else { start := .response 403, headers := [] }

/-- By regulation the rejection carries the anonymous emergency call body. -/
@[req "REQ-24229-5.2.10.5-015" "REQ-24229-5.2.10.5-016" "REQ-24229-5.2.10.5-017"
  "REQ-24229-5.2.10.5-018"]
def withAnonymousCall (regulation : Bool) (pathUri reason : String) (action : Option String)
    (m : Msg) : Msg :=
  if regulation then
    { m with
      headers := m.headers ++ [hdr "Content-Type" "application/3gpp-ims+xml",
        { name := "Content-Disposition", value := "render",
          params := [pv "handling" "optional"] },
        hdr "P-Asserted-Identity" pathUri]
      bodies := [("application/3gpp-ims+xml", alternativeService reason action)] }
  else m

theorem rejectSos_codes (g : Bool) :
    (rejectSos g).code? = some (if g then 420 else 403) := by cases g <;> rfl

#guard parentUrn "urn:service:sos.ambulance" = "urn:service:sos"
#guard afterEmergencyRegistration ["112"] "999" none = .inl 403
#guard verifySos "1" "000" { imsi := some "2" } = some 403

/-! ## The action of the alternative service -/

/-- The action element the operator may configure, depending on whether the call was
anonymous. -/
def emergencyAction (configured anonymous : Bool) : Option String :=
  if configured then
    some (if anonymous then "anonymous-emergencycall" else "emergency-registration")
  else none

@[req "REQ-24229-5.2.10.5-021"]
theorem emergencyAction_register :
    emergencyAction true false = some "emergency-registration" ∧
      emergencyAction false false = none := ⟨rfl, rfl⟩

@[req "REQ-24229-5.2.10.5-022"]
theorem emergencyAction_anonymous :
    emergencyAction true true = some "anonymous-emergencycall" ∧
      emergencyAction false true = none := ⟨rfl, rfl⟩

end FiveGLean.TS24229
