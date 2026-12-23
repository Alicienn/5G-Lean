/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.PcscfRegister

/-!
# TS 24.229 annex F: hosted NAT traversal

The UE and P-CSCF procedures when a NAT sits between them: addresses in Contact and Via,
detection of the NAT from the 401 (Unauthorized) response, UDP encapsulated IPsec,
P-CSCF address binding and registration handling, and media address latching.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## UE registration behind a NAT (annex F.2.1) -/

/-- What a UE behind a NAT puts in its REGISTER requests. -/
structure NatUe where
  privateHost : String
  publicHost : String
  /-- The instance ID, when the UE supports GRUU. -/
  instanceId : Option String := none
  icsi : List String := []
  iari : List String := []
  keepConfiguredOff : Bool := false
  udp : Bool := true
  deriving DecidableEq, Repr

/-- Contact and Via carry the private address while unprotected and the public address once
the request is integrity protected. -/
def natRegisterHost (integrityProtected : Bool) (u : NatUe) : String :=
  if integrityProtected then u.publicHost else u.privateHost

/-- The Contact of a REGISTER. -/
def natRegisterContact (integrityProtected : Bool) (u : NatUe) : Header :=
  { name := "Contact", value := "sip:" ++ natRegisterHost integrityProtected u,
    params := (u.instanceId.toList.map (pv "+sip.instance")) ++
      [pv "+g.3gpp.icsi-ref" (",".intercalate u.icsi),
       pv "+g.3gpp.iari-ref" (",".intercalate u.iari)] }

/-- The Via of a REGISTER, with "keep" unless keep-alives are configured off. -/
def natRegisterVia (integrityProtected : Bool) (u : NatUe) : Header :=
  { name := "Via", value := natRegisterHost integrityProtected u,
    params := (if u.udp then [flag "rport"] else []) ++
      if u.keepConfiguredOff then [] else [flag "keep"] }

/-- The UE supports symmetric response routeing: its Via asks for "rport" over UDP. -/
@[req "REQ-24229-F.2.1.1-001"]
theorem ue_asks_rport (p : Bool) (u : NatUe) (h : u.udp = true) :
    flag "rport" ∈ (natRegisterVia p u).params := by
  simp [natRegisterVia, h]

@[req "REQ-24229-F.2.1.2.2-001" "REQ-24229-F.2.1.2.2-002" "REQ-24229-F.2.1.2.2-003"]
theorem unprotected_contact_private (u : NatUe) :
    (natRegisterContact false u).value = "sip:" ++ u.privateHost := rfl

@[req "REQ-24229-F.2.1.2.2-004" "REQ-24229-F.2.1.2.2-007"]
theorem contact_instance (p : Bool) (u : NatUe) (i : String) (h : u.instanceId = some i) :
    pv "+sip.instance" i ∈ (natRegisterContact p u).params := by
  simp [natRegisterContact, h]

@[req "REQ-24229-F.2.1.2.2-005"]
theorem protected_contact_public (u : NatUe) :
    (natRegisterContact true u).value = "sip:" ++ u.publicHost := rfl

/-- An FQDN is used only when it resolves to the public address of the NAT. -/
def publicSentByHost (fqdn : Option String) (resolves : String → Bool) (publicIp : String) :
    String :=
  match fqdn with
  | some f => if resolves f then f else publicIp
  | none => publicIp

@[req "REQ-24229-F.2.1.2.2-006" "REQ-24229-F.2.1.2.2-011"]
theorem publicSentByHost_resolves (f : Option String) (res : String → Bool) (ip : String)
    (h : publicSentByHost f res ip ≠ ip) :
    ∃ n, f = some n ∧ res n = true ∧ publicSentByHost f res ip = n := by
  cases f with
  | none => exact absurd rfl h
  | some n =>
    cases hr : res n
    · exact absurd (by simp [publicSentByHost, hr]) h
    · exact ⟨n, rfl, hr, by simp [publicSentByHost, hr]⟩

@[req "REQ-24229-F.2.1.2.2-008"]
theorem contact_tags (p : Bool) (u : NatUe) :
    pv "+g.3gpp.icsi-ref" (",".intercalate u.icsi) ∈ (natRegisterContact p u).params ∧
      pv "+g.3gpp.iari-ref" (",".intercalate u.iari) ∈ (natRegisterContact p u).params := by
  simp [natRegisterContact]

@[req "REQ-24229-F.2.1.2.2-009" "REQ-24229-F.2.1.2.2-010"]
theorem via_sent_by (u : NatUe) :
    (natRegisterVia false u).value = u.privateHost ∧
      (natRegisterVia true u).value = u.publicHost := ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.1.2.2-012"]
theorem via_keep (p : Bool) (u : NatUe) (h : u.keepConfiguredOff = false) :
    flag "keep" ∈ (natRegisterVia p u).params := by
  simp [natRegisterVia, h]

/-! ### IMS AKA behind a NAT -/

/-- With IMS AKA the Security-Client header field offers two pairs of security associations,
with the "ipsec-3gpp" mechanism, the integrity and encryption algorithms (syntax of annex H
of TS 33.203), and both transport and UDP encapsulated tunnel modes. -/
@[req "REQ-24229-F.2.1.2.2-016"]
structure NatSecurityClient where
  mechanism : String := "ipsec-3gpp"
  saPairs : Nat := 2
  modes : List String := ["trans", "UDP-enc-tun"]
  algorithmsAnnounced : Bool := true
  deriving DecidableEq, Repr

def natSecurityClient : NatSecurityClient := {}

@[req "REQ-24229-F.2.1.2.2-013" "REQ-24229-F.2.1.2.2-014" "REQ-24229-F.2.1.2.2-015"
  "REQ-24229-F.2.1.2.2-017"]
theorem security_client_offer :
    natSecurityClient.mechanism = "ipsec-3gpp" ∧ natSecurityClient.saPairs = 2 := ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.1.2.2-018" "REQ-24229-F.2.1.2.2-019"]
theorem offers_both_modes :
    natSecurityClient.algorithmsAnnounced = true ∧
      natSecurityClient.modes = ["trans", "UDP-enc-tun"] := ⟨rfl, rfl⟩

/-! ### NAT detection -/

/-- The UE's reaction to the 401 (Unauthorized) response to its REGISTER request. -/
inductive NatChallengeAction where
  | plainProcedures
  | storePublicIp (ip : String)
  | abort
  deriving DecidableEq, Repr

/-- The "received" parameter differing from the sent-by value reveals a NAT, which then
requires the Security-Server header field to select "UDP-enc-tun". -/
def natOnChallenge (received sentBy : String) (selectedMode : String) : NatChallengeAction :=
  if received = sentBy then .plainProcedures
  else if selectedMode = "UDP-enc-tun" then .storePublicIp received else .abort

@[req "REQ-24229-F.2.1.2.2-020" "REQ-24229-F.2.1.2.2-021"]
theorem no_nat_plain (ip m : String) : natOnChallenge ip ip m = .plainProcedures := by
  simp [natOnChallenge]

@[req "REQ-24229-F.2.1.2.2-022" "REQ-24229-F.2.1.2.2-023" "REQ-24229-F.2.1.2.2-024"]
theorem behind_nat (r s m : String) (h : r ≠ s) :
    natOnChallenge r s m = if m = "UDP-enc-tun" then .storePublicIp r else .abort := by
  simp [natOnChallenge, h]

/-- Behind a NAT the protected REGISTER may ask for TCP in its Contact. -/
@[req "REQ-24229-F.2.1.2.2-025" "REQ-24229-F.2.1.2.4-006"]
def natContactTransport (behindNat useTcp : Bool) : Option String :=
  if behindNat && useTcp then some "tcp" else none

/-- A 401, protected or not, leads to the authentication procedures of annex F.2.1.2.5. -/
@[req "REQ-24229-F.2.1.2.2-026"]
def natUnauthorizedClause (_integrityProtected : Bool) : String := "F.2.1.2.5"

/-- A 400 with warning 301 "incompatible network address format" makes the UE pick new ports
and register again. -/
@[req "REQ-24229-F.2.1.2.2-027" "REQ-24229-F.2.1.2.4-010"]
def onIncompatibleAddress (behindNat challengeAnswered : Bool) : List String :=
  if !behindNat then []
  else if challengeAnswered then ["new-client-port", "resend-register"]
  else ["new-server-port", "new-client-port", "initial-register"]

/-! ## Reregistration (annex F.2.1.2.4) -/

@[req "REQ-24229-F.2.1.2.4-001" "REQ-24229-F.2.1.2.4-002" "REQ-24229-F.2.1.2.4-003"
  "REQ-24229-F.2.1.2.4-005"]
theorem reregister_contact (u : NatUe) :
    (natRegisterContact true u).value = "sip:" ++ u.publicHost ∧
      u.instanceId.toList.map (pv "+sip.instance") <+: (natRegisterContact true u).params ∧
      pv "+g.3gpp.icsi-ref" (",".intercalate u.icsi) ∈ (natRegisterContact true u).params := by
  refine ⟨rfl, List.prefix_append _ _, ?_⟩
  simp [natRegisterContact]

@[req "REQ-24229-F.2.1.2.4-004" "REQ-24229-F.2.1.2.4-008"]
theorem reregister_unresolved_fqdn (f ip : String) :
    publicSentByHost (some f) (fun _ => false) ip = ip := rfl

/-- The Via of a reregistration carries the public address and keeps "keep". -/
@[req "REQ-24229-F.2.1.2.4-007" "REQ-24229-F.2.1.2.4-009"]
theorem reregister_via (u : NatUe) (h : u.keepConfiguredOff = false) :
    (natRegisterVia true u).value = u.publicHost ∧
      flag "keep" ∈ (natRegisterVia true u).params :=
  ⟨rfl, via_keep true u h⟩

/-! ## Authentication (annex F.2.1.2.5) -/

/-- The header fields of the REGISTER that answers the challenge. -/
structure NatChallengeAnswer where
  callId : String
  privateId : String
  securityClient : String
  securityVerify : String
  temporaryAssociation : Bool := true
  deriving DecidableEq, Repr

def natChallengeAnswer (challengeCallId privateId previousClient server : String) :
    NatChallengeAnswer :=
  { callId := challengeCallId, privateId, securityClient := previousClient,
    securityVerify := server }

@[req "REQ-24229-F.2.1.2.5.1-001" "REQ-24229-F.2.1.2.5.1-002" "REQ-24229-F.2.1.2.5.1-003"
  "REQ-24229-F.2.1.2.5.1-004"]
theorem answer_on_temporary (c i p s : String) :
    (natChallengeAnswer c i p s).temporaryAssociation = true ∧
      (natChallengeAnswer c i p s).privateId = i := ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.1.2.5.1-005" "REQ-24229-F.2.1.2.5.1-006" "REQ-24229-F.2.1.2.5.1-007"]
theorem answer_keeps_call_id (c i p s : String) :
    (natChallengeAnswer c i p s).securityClient = p ∧
      (natChallengeAnswer c i p s).securityVerify = s ∧
      (natChallengeAnswer c i p s).callId = c := ⟨rfl, rfl, rfl⟩

/-- A lost or forbidden answer fails the registration; the temporary associations are dropped
and the old ones kept. -/
def onFailedAnswer (status : Option Nat) (oldSetActive : Bool) : List String :=
  if status = some 200 then []
  else ["delete-temporary-sa", "keep-old-sa"] ++
    (if oldSetActive then [] else ["unprotected-register"])

@[req "REQ-24229-F.2.1.2.5.1-008" "REQ-24229-F.2.1.2.5.1-009"]
theorem forbidden_fails : onFailedAnswer (some 403) true = ["delete-temporary-sa", "keep-old-sa"] ∧
    onFailedAnswer none true = ["delete-temporary-sa", "keep-old-sa"] := ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.1.2.5.1-010"]
theorem inactive_old_set_restarts :
    "unprotected-register" ∈ onFailedAnswer (some 403) false := by decide

/-! ## Deregistration (annex F.2.1.2.6) -/

/-- Deregistration uses "*" or the UE's URIs in Contact. -/
def natDeregisterContact (star : Bool) (uris : List String) : List String :=
  if star then ["*"] else uris

@[req "REQ-24229-F.2.1.2.6-001" "REQ-24229-F.2.1.2.6-002" "REQ-24229-F.2.1.2.6-003"]
theorem deregister_contacts (uris : List String) :
    natDeregisterContact true uris = ["*"] ∧ natDeregisterContact false uris = uris := ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.1.2.6-004" "REQ-24229-F.2.1.2.6-006"]
theorem deregister_unresolved_fqdn (ip : String) (f : String) :
    publicSentByHost (some f) (fun _ => false) ip = ip := rfl

@[req "REQ-24229-F.2.1.2.6-005"]
theorem deregister_via (u : NatUe) : (natRegisterVia true u).value = u.publicHost := rfl

def natOnRegistrationEvent (event : String) : List String :=
  "remove-registration" :: (if event == "deactivated" then ["initial-register"]
    else if event == "rejected" then ["release-dialogs"] else [])

@[req "REQ-24229-F.2.1.2.6-007" "REQ-24229-F.2.1.2.6-008" "REQ-24229-F.2.1.2.6-009"]
theorem registration_events :
    natOnRegistrationEvent "deactivated" = ["remove-registration", "initial-register"] ∧
      natOnRegistrationEvent "rejected" = ["remove-registration", "release-dialogs"] := by
  decide

/-! ## UE requests behind a NAT (annex F.2.1.4) -/

/-- The Contact of a request: within a dialog the GRUU used before, else the temporary GRUU
when privacy is wanted and the public one otherwise; without a GRUU the public address and
protected server port. -/
def natContact (pubGruu tempGruu : Option String) (privacy inDialog : Bool)
    (previous : Option String) (publicIp : String) (port : Nat) : String :=
  match (if inDialog then previous else if privacy then tempGruu else pubGruu) with
  | some g => g
  | none => publicIp ++ ":" ++ toString port

@[req "REQ-24229-F.2.1.4.1-004"]
theorem contact_in_dialog (p t : Option String) (priv : Bool) (g ip : String) (n : Nat) :
    natContact p t priv true (some g) ip n = g := rfl

@[req "REQ-24229-F.2.1.4.1-003" "REQ-24229-F.2.1.4.2-001" "REQ-24229-F.2.1.4.2-002"]
theorem contact_with_privacy (p : Option String) (t ip : String) (n : Nat) :
    natContact p (some t) true false none ip n = t := rfl

@[req "REQ-24229-F.2.1.4.1-005" "REQ-24229-F.2.1.4.2-003" "REQ-24229-F.2.1.4.2-004"]
theorem contact_without_gruu (priv dlg : Bool) (ip : String) (n : Nat) :
    natContact none none priv dlg none ip n = ip ++ ":" ++ toString n := by
  cases priv <;> cases dlg <;> rfl

/-- Via of a request: the public address and protected server port. -/
def natRequestVia (publicIp : String) (port : Nat) : Header :=
  hdr "Via" (publicIp ++ ":" ++ toString port)

@[req "REQ-24229-F.2.1.4.1-001" "REQ-24229-F.2.1.4.1-002"]
theorem request_via (ip : String) (n : Nat) :
    (natRequestVia ip n).value = ip ++ ":" ++ toString n := rfl

@[req "REQ-24229-F.2.1.4.1-006" "REQ-24229-F.2.1.4.2-005"]
theorem request_unresolved_fqdn (ip : String) :
    publicSentByHost none (fun _ => true) ip = ip := rfl

/-- Messages that are not integrity protected are discarded outside registration. -/
def natDiscards (integrityProtected inRegistration : Bool) : Bool :=
  !integrityProtected && !inRegistration

@[req "REQ-24229-F.2.1.4.1-007" "REQ-24229-F.2.1.4.2-006"]
theorem unprotected_discarded (p r : Bool) :
    natDiscards p r = true ↔ p = false ∧ r = false := by
  cases p <;> cases r <;> decide

/-- A transaction timeout may be treated as the expiry of timer F. -/
@[req "REQ-24229-F.2.1.4.1-008"]
def natOnTransactionTimeout (asTimerF : Bool) : Option String :=
  if asTimerF then some "timer-f-procedures" else none

/-! ## P-CSCF: unprotected REGISTER (annex F.2.2) -/

/-- The protected ports of a registered UE behind a NAT. -/
structure NatBinding where
  publicIp : String
  serverPort : Nat
  clientPort : Nat
  deriving DecidableEq, Repr

/-- Two UEs behind the same NAT must not share a protected port. -/
def portClash (registered : List NatBinding) (b : NatBinding) : Bool :=
  registered.any fun r =>
    r.publicIp == b.publicIp && (r.serverPort == b.serverPort || r.clientPort == b.clientPort)

/-- An unprotected REGISTER. -/
structure UnprotectedRegister where
  hasSecurityClient : Bool
  udpEncTun : Bool
  sentByIsFqdn : Bool
  sentBy : String
  source : String
  binding : NatBinding
  deriving DecidableEq, Repr

inductive NatRegisterAction where
  | reject (status : Nat)
  | silentlyDrop
  | forward (addReceived : Bool)
  deriving DecidableEq, Repr

def pcscfUnprotected (registered : List NatBinding) (r : UnprotectedRegister) :
    NatRegisterAction :=
  if !r.hasSecurityClient then .reject 400
  else if !r.udpEncTun then
    if !r.sentByIsFqdn && r.sentBy != r.source then .silentlyDrop else .forward false
  else if portClash registered r.binding then .reject 400
  else .forward (r.sentByIsFqdn || r.sentBy != r.source)

@[req "REQ-24229-F.2.2.2-001" "REQ-24229-F.2.2.2-002" "REQ-24229-F.2.2.2-003"
  "REQ-24229-F.2.2.2-004"]
theorem missing_security_client (regs : List NatBinding) (r : UnprotectedRegister)
    (h : r.hasSecurityClient = false) : pcscfUnprotected regs r = .reject 400 := by
  simp [pcscfUnprotected, h]

/-- With UDP encapsulation and a sent-by that is an FQDN or differs from the source, the
forwarded request gets "received". -/
@[req "REQ-24229-F.2.2.2-005" "REQ-24229-F.2.2.2-006" "REQ-24229-F.2.2.2-007"
  "REQ-24229-F.2.2.2-011"]
theorem unprotected_forwarded (regs : List NatBinding) (r : UnprotectedRegister)
    (h1 : r.hasSecurityClient = true) (h2 : r.udpEncTun = true)
    (h3 : portClash regs r.binding = false) :
    pcscfUnprotected regs r = .forward (r.sentByIsFqdn || r.sentBy != r.source) := by
  simp [pcscfUnprotected, h1, h2, h3]

/-- The "received" and "rport" parameters the P-CSCF adds to the Via. -/
def viaParameters (natDetected rportPresent : Bool) (source : String) (port : Nat) :
    List (String × String) :=
  (if natDetected then [("received", source)] else []) ++
    (if rportPresent then [("rport", toString port)] else [])

@[req "REQ-24229-F.2.2.2-008"]
theorem rport_is_source_port (n : Bool) (s : String) (p : Nat) :
    ("rport", toString p) ∈ viaParameters n true s p := by
  simp [viaParameters]

@[req "REQ-24229-F.2.2.2-009" "REQ-24229-F.2.2.2-010"]
theorem clash_is_rejected (regs : List NatBinding) (r : UnprotectedRegister)
    (h1 : r.hasSecurityClient = true) (h2 : r.udpEncTun = true)
    (h3 : portClash regs r.binding = true) : pcscfUnprotected regs r = .reject 400 := by
  simp [pcscfUnprotected, h1, h2, h3]

/-! ## P-CSCF: protected REGISTER (annex F.2.2.2) -/

/-- A REGISTER received integrity protected. -/
structure ProtectedRegister where
  temporarySa : Bool
  securityVerify : Option String
  securityClient : Option String
  sentServer : String
  challengedClient : String
  clashes : Bool := false
  deriving DecidableEq, Repr

/-- On a temporary association the two security header fields must mirror what was sent and
received; on an established one new Security-Client values must be present and clash free. -/
def pcscfProtected (r : ProtectedRegister) : NatRegisterAction :=
  if r.temporarySa then
    match r.securityVerify, r.securityClient with
    | some v, some c =>
      if v == r.sentServer && c == r.challengedClient then .forward false else .reject 400
    | _, _ => .reject 400
  else match r.securityClient with
    | some _ => if r.clashes then .reject 400 else .forward false
    | none => .reject 400

@[req "REQ-24229-F.2.2.2-012" "REQ-24229-F.2.2.2-014" "REQ-24229-F.2.2.2-015"
  "REQ-24229-F.2.2.2-016"]
theorem temporary_needs_both (r : ProtectedRegister) (h : r.temporarySa = true)
    (hm : r.securityVerify = none ∨ r.securityClient = none) :
    pcscfProtected r = .reject 400 := by
  rcases hm with hm | hm
  · simp [pcscfProtected, h, hm]
  · cases hv : r.securityVerify <;> simp [pcscfProtected, h, hm, hv]

@[req "REQ-24229-F.2.2.2-013" "REQ-24229-F.2.2.2-017" "REQ-24229-F.2.2.2-018"]
theorem mismatch_is_rejected (r : ProtectedRegister) (v c : String) (h : r.temporarySa = true)
    (hv : r.securityVerify = some v) (hc : r.securityClient = some c) (hne : v ≠ r.sentServer) :
    pcscfProtected r = .reject 400 := by
  simp [pcscfProtected, h, hv, hc, hne]

/-- Security-Verify and Security-Client do not go on to the S-CSCF. -/
def pcscfStripped (securityHeaders : List String) : List String :=
  securityHeaders.filter fun h => h != "Security-Verify" && h != "Security-Client"

@[req "REQ-24229-F.2.2.2-019" "REQ-24229-F.2.2.2-021" "REQ-24229-F.2.2.2-025"]
theorem stripped_headers (hs : List String) :
    "Security-Verify" ∉ pcscfStripped hs ∧ "Security-Client" ∉ pcscfStripped hs := by
  simp [pcscfStripped, List.mem_filter]

@[req "REQ-24229-F.2.2.2-020" "REQ-24229-F.2.2.2-022"]
theorem established_needs_client (r : ProtectedRegister) (h : r.temporarySa = false)
    (hc : r.securityClient = none) : pcscfProtected r = .reject 400 := by
  simp [pcscfProtected, h, hc]

@[req "REQ-24229-F.2.2.2-023" "REQ-24229-F.2.2.2-024"]
theorem established_clash (r : ProtectedRegister) (h : r.temporarySa = false)
    (c : String) (hc : r.securityClient = some c) (hk : r.clashes = true) :
    pcscfProtected r = .reject 400 := by
  simp [pcscfProtected, h, hc, hk]

/-! ### The 401 (Unauthorized) response (annex F.2.2.2) -/

/-- What decides whether a 401 is handled with UDP encapsulation. -/
structure ChallengeFacts where
  toUnprotected : Bool
  receivedParam : Bool
  rportParam : Bool
  tcp : Bool
  udpEncTunIndicated : Bool
  oldSaUdpEncap : Bool := false
  deriving DecidableEq, Repr

def usesUdpEncapsulation (f : ChallengeFacts) : Bool :=
  if f.toUnprotected then
    f.receivedParam && (f.tcp || f.rportParam) && f.udpEncTunIndicated
  else f.oldSaUdpEncap

/-- Without a sign of the NAT the procedures of clause 5.2.2.2 apply. -/
@[req "REQ-24229-F.2.2.2-051"]
theorem no_received_plain (f : ChallengeFacts) (h : f.toUnprotected = true)
    (h2 : f.receivedParam = false) : usesUdpEncapsulation f = false := by
  simp [usesUdpEncapsulation, h, h2]

/-- What the P-CSCF does on a 401 with UDP encapsulation. -/
structure ChallengeReply where
  deleteTemporary : Bool := true
  mechanism : String := "ipsec-3gpp"
  modes : List String := ["UDP-enc-tun"]
  lifetime : Nat
  portUenc : Option Nat
  /-- Sent over the old security associations; unprotected otherwise. -/
  overOldSa : Bool
  deriving DecidableEq, Repr

def challengeReply (oldPort : Option Nat) (regAwaitAuth : Nat) : ChallengeReply :=
  { lifetime := regAwaitAuth, portUenc := oldPort, overOldSa := oldPort.isSome }

/-- The 401 goes on as without a NAT: "ck" and "ik" are removed and kept, and a
Security-Server header field is added. -/
def forwardChallenge (securityServer : String) (resp : Msg) : Challenged :=
  on401Aka securityServer resp

/-- The keys never reach the UE. -/
@[req "REQ-24229-F.2.2.2-028" "REQ-24229-F.2.2.2-029" "REQ-24229-F.2.2.2-041"
  "REQ-24229-F.2.2.2-042"]
theorem forwardChallenge_no_keys (s : String) (resp : Msg) :
    ∀ h ∈ (forwardChallenge s resp).toUe.headers, h.name = "WWW-Authenticate" →
      h.hasParam "ck" = false ∧ h.hasParam "ik" = false := on401Aka_no_keys s resp

/-- To an unprotected REGISTER: new temporary associations with an open port_Uenc. -/
@[req "REQ-24229-F.2.2.2-026" "REQ-24229-F.2.2.2-027" "REQ-24229-F.2.2.2-030"
  "REQ-24229-F.2.2.2-031"]
theorem unprotected_reply_setup (t : Nat) :
    (challengeReply none t).deleteTemporary = true ∧
      (challengeReply none t).mechanism = "ipsec-3gpp" := ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.2.2-032" "REQ-24229-F.2.2.2-033" "REQ-24229-F.2.2.2-034"
  "REQ-24229-F.2.2.2-035"]
theorem unprotected_reply_leaves_port (t : Nat) :
    (challengeReply none t).modes = ["UDP-enc-tun"] ∧ (challengeReply none t).portUenc = none :=
  ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.2.2-036" "REQ-24229-F.2.2.2-037"]
theorem unprotected_reply_lifetime (t : Nat) :
    (challengeReply none t).lifetime = t ∧ (challengeReply none t).overOldSa = false :=
  ⟨rfl, rfl⟩

/-- To a REGISTER protected by an old UDP encapsulated set: same port_Uenc, sent over the old
set. -/
@[req "REQ-24229-F.2.2.2-039" "REQ-24229-F.2.2.2-040" "REQ-24229-F.2.2.2-043"
  "REQ-24229-F.2.2.2-044"]
theorem protected_reply_setup (p t : Nat) :
    (challengeReply (some p) t).deleteTemporary = true ∧
      (challengeReply (some p) t).mechanism = "ipsec-3gpp" := ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.2.2-045" "REQ-24229-F.2.2.2-046" "REQ-24229-F.2.2.2-047"
  "REQ-24229-F.2.2.2-048"]
theorem protected_reply_keeps_port (p t : Nat) :
    (challengeReply (some p) t).modes = ["UDP-enc-tun"] ∧
      (challengeReply (some p) t).portUenc = some p := ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.2.2-049" "REQ-24229-F.2.2.2-050"]
theorem protected_reply_over_old (p t : Nat) :
    (challengeReply (some p) t).lifetime = t ∧ (challengeReply (some p) t).overOldSa = true :=
  ⟨rfl, rfl⟩

/-- The response goes back to the "received" address and "rport" port; over TCP the
connection of the request is reused. -/
def natResponseTarget (tcp : Bool) (received : String) (rport : Nat) : Option (String × Nat) :=
  if tcp then none else some (received, rport)

/-- The P-CSCF supports symmetric response routeing. -/
@[req "REQ-24229-F.2.2.1-001" "REQ-24229-F.2.2.2-038"]
theorem udp_response_to_source (r : String) (p : Nat) :
    natResponseTarget false r p = some (r, p) := rfl

/-! ## P-CSCF registration handling (annex F.4.2) -/

@[req "REQ-24229-F.4.2-001" "REQ-24229-F.4.2-002"]
theorem received_added (rp : Bool) (s : String) (p : Nat) :
    ("received", s) ∈ viaParameters true rp s p ∧
      (rp = true → ("rport", toString p) ∈ viaParameters true rp s p) := by
  constructor
  · simp [viaParameters]
  · rintro rfl
    simp [viaParameters]

/-- Keep-alive support is indicated back to a UE that offered it. -/
@[req "REQ-24229-F.4.2-003"]
def pcscfOffersKeep (ueSupportsKeep : Bool) : Bool := ueSupportsKeep

/-- A refresh is not forwarded while the P-CSCF timer is in its first half, unless it changes
capabilities. -/
def pcscfForwardsRefresh (timerRunning inHalfTime changesCapabilities : Bool) : Bool :=
  !timerRunning || !inHalfTime || changesCapabilities

@[req "REQ-24229-F.4.2-004"]
theorem early_refresh_held : pcscfForwardsRefresh true true false = false := rfl

/-- A refresh that is not forwarded is answered from the previous 200 (OK). -/
@[req "REQ-24229-F.4.2-005"]
def localRefreshResponse (previous : Msg) (callId : String) : Msg :=
  { previous with headers := (previous.remove "Call-ID").headers ++ [hdr "Call-ID" callId] }

/-- A forwarded refresh asks for the interval of the previous 200 (OK). -/
@[req "REQ-24229-F.4.2-006"]
def forwardedExpires (previousGranted : Nat) : Header :=
  hdr "Expires" (toString previousGranted)

/-- The expiry given back to the UE depends on the transport. -/
@[req "REQ-24229-F.4.2-007"]
def ueExpires (udp : Bool) (granted udpValue : Nat) : Nat :=
  if udp then min granted udpValue else granted

/-- The P-CSCF registration timer: 600 s when the S-CSCF value exceeds 1200 s, else half. -/
def pcscfRegistrationTimer (granted : Nat) : Nat :=
  if 1200 < granted then 600 else granted / 2

@[req "REQ-24229-F.4.2-008"]
theorem registration_timer_bounds (g : Nat) : pcscfRegistrationTimer g ≤ 600 := by
  unfold pcscfRegistrationTimer
  split <;> omega

/-- With several IP contacts the one with the highest qvalue is kept, or one chosen by local
policy when the qvalues do not decide. -/
@[req "REQ-24229-F.4.2-009" "REQ-24229-F.4.2-010" "REQ-24229-F.4.2-011"]
def natChosenContact (contacts : List (String × Nat)) (policyChoice : String) : String :=
  match contacts with
  | [] => policyChoice
  | c :: cs =>
    let best := cs.foldl (fun a b => if b.2 > a.2 then b else a) c
    if contacts.countP (·.2 == best.2) == 1 then best.1 else policyChoice

#guard natChosenContact [("10.0.0.1", 5), ("10.0.0.2", 8)] "x" = "10.0.0.2"
#guard natChosenContact [("10.0.0.1", 5), ("10.0.0.2", 5)] "10.0.0.1" = "10.0.0.1"

@[req "REQ-24229-F.4.2-012" "REQ-24229-F.4.2-013"]
theorem register_response_udp (r : String) (p : Nat) :
    natResponseTarget false r p = some (r, p) := rfl

@[req "REQ-24229-F.4.2-014" "REQ-24229-F.4.2-015"]
theorem tcp_reuses_connection (r : String) (p : Nat) : natResponseTarget true r p = none := rfl

/-! ## P-CSCF dialogs behind a NAT (annex F.4.3) -/

/-- The private address bound to a dialog: that of the request's Contact if it is an IP
address, else (a GRUU) that of the REGISTER Contact. -/
def natBindingAddress (contactIp : Option (String × Nat)) (saved : String × Nat) : String × Nat :=
  contactIp.getD saved

@[req "REQ-24229-F.4.3.2-001" "REQ-24229-F.4.3.2-002" "REQ-24229-F.4.3.2-003"]
theorem binding_from_contact (a saved : String × Nat) : natBindingAddress (some a) saved = a := rfl

@[req "REQ-24229-F.4.3.2-004"]
theorem binding_from_register (saved : String × Nat) : natBindingAddress none saved = saved := rfl

@[req "REQ-24229-F.4.3.2-005" "REQ-24229-F.4.3.2-006" "REQ-24229-F.4.3.2-007"
  "REQ-24229-F.4.3.2-008"]
theorem dialog_response_target (tcp : Bool) (r : String) (p : Nat) :
    natResponseTarget tcp r p = if tcp then none else some (r, p) := rfl

@[req "REQ-24229-F.4.3.2-009" "REQ-24229-F.4.3.2-010" "REQ-24229-F.4.3.2-011"
  "REQ-24229-F.4.3.2-012"]
theorem subsequent_via (rp : Bool) (s : String) (p : Nat) :
    ("received", s) ∈ viaParameters true rp s p := by
  simp [viaParameters]

/-- A request for a private address goes to the NAT address bound to it, over the TCP
connection when there is one. -/
def natDeliver (tcpAvailable : Bool) (bindings : List ((String × Nat) × (String × Nat)))
    (privateAddress : String × Nat) : Option (String × Nat) :=
  if tcpAvailable then none else bindings.lookup privateAddress

@[req "REQ-24229-F.4.3.2-013" "REQ-24229-F.4.3.2-015" "REQ-24229-F.4.3.2-016"
  "REQ-24229-F.4.3.2-017"]
theorem deliver_uses_binding (p q : String × Nat) :
    natDeliver false [(p, q)] p = some q := by
  simp [natDeliver]

@[req "REQ-24229-F.4.3.2-014" "REQ-24229-F.4.3.3-002" "REQ-24229-F.4.3.3-011"]
theorem deliver_over_tcp (b : List ((String × Nat) × (String × Nat))) (p : String × Nat) :
    natDeliver true b p = none := rfl

@[req "REQ-24229-F.4.3.3-001" "REQ-24229-F.4.3.3-003" "REQ-24229-F.4.3.3-004"
  "REQ-24229-F.4.3.3-005"]
theorem terminating_deliver (b : List ((String × Nat) × (String × Nat))) (p q : String × Nat) :
    natDeliver false ((p, q) :: b) p = some q := by
  simp [natDeliver]

@[req "REQ-24229-F.4.3.3-006" "REQ-24229-F.4.3.3-007" "REQ-24229-F.4.3.3-008"
  "REQ-24229-F.4.3.3-009"]
theorem terminating_via (rp : Bool) (s : String) (p : Nat) :
    viaParameters true rp s p =
      ("received", s) :: if rp then [("rport", toString p)] else [] := rfl

@[req "REQ-24229-F.4.3.3-010" "REQ-24229-F.4.3.3-012" "REQ-24229-F.4.3.3-013"
  "REQ-24229-F.4.3.3-014"]
theorem subsequent_deliver_only_bound (b : List ((String × Nat) × (String × Nat)))
    (p q : String × Nat) (h : natDeliver false b p = some q) : b.lookup p = some q := h

/-! ## Media (annex F.5) -/

/-- The ports of a UDP media stream: the UE sends from the port it receives on. -/
@[req "REQ-24229-F.5-001"]
def natMediaPorts (port : Nat) : Nat × Nat := (port, port)

/-- Keep-alives start on each UDP media stream once an offer or answer is received. -/
def natMediaKeepalives (sdpReceived : Bool) (udpStreams : List Nat) : List Nat :=
  if sdpReceived then udpStreams else []

@[req "REQ-24229-F.5-002" "REQ-24229-F.5-003"]
theorem every_stream_kept_alive (streams : List Nat) :
    natMediaKeepalives true streams = streams := rfl

end FiveGLean.TS24229
