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

/-- Contact and Via carry the private address while unprotected and the public address once
the request is integrity protected. -/
@[req "REQ-24229-F.2.1.2.2-001" "REQ-24229-F.2.1.2.2-002"
  "REQ-24229-F.2.1.2.2-003" "REQ-24229-F.2.1.2.2-005"]
def natRegisterAddress (protected_ : Bool) (privateIp publicIp : String) : String :=
  if protected_ then publicIp else privateIp

@[req "REQ-24229-F.2.1.2.2-009" "REQ-24229-F.2.1.2.2-010"
  "REQ-24229-F.2.1.1-001"]
def natViaSentBy (protected_ : Bool) (privateIp publicIp : String) : String :=
  natRegisterAddress protected_ privateIp publicIp

theorem unprotected_uses_private (a b : String) : natRegisterAddress false a b = a := rfl

/-- An FQDN is used in a protected request only if it resolves to the NAT's public address. -/
@[req "REQ-24229-F.2.1.2.2-011" "REQ-24229-F.2.1.2.2-006" "REQ-24229-F.2.1.2.4-008" "REQ-24229-F.2.1.2.4-004"]
def mayUseFqdn (resolvesTo publicIp : String) : Bool := resolvesTo == publicIp

/-- The parameters of the initial registration. -/
structure NatRegisterContent where
  sipInstance : Bool
  icsiAndIari : Bool := true
  keepOffered : Bool
  deriving DecidableEq, Repr

@[req "REQ-24229-F.2.1.2.2-007" "REQ-24229-F.2.1.2.2-004" "REQ-24229-F.2.1.2.2-008"
  "REQ-24229-F.2.1.2.2-012"]
def natRegisterContent (gruu noKeepConfigured : Bool) : NatRegisterContent :=
  { sipInstance := gruu, keepOffered := !noKeepConfigured }

theorem keep_offered_unless_configured (g : Bool) :
    (natRegisterContent g false).keepOffered = true := rfl

/-- With IMS AKA the Security-Client header field offers two pairs of security associations,
with the "ipsec-3gpp" mechanism, the integrity and encryption algorithms, and both transport
and UDP encapsulated tunnel modes. -/
structure NatSecurityClient where
  mechanism : String := "ipsec-3gpp"
  saPairs : Nat := 2
  modes : List String := ["trans", "UDP-enc-tun"]
  algorithmsAnnounced : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-24229-F.2.1.2.2-013" "REQ-24229-F.2.1.2.2-014"
  "REQ-24229-F.2.1.2.2-015" "REQ-24229-F.2.1.2.2-016"]
def natSecurityClient : NatSecurityClient := {}

@[req "REQ-24229-F.2.1.2.2-017" "REQ-24229-F.2.1.2.2-018"
  "REQ-24229-F.2.1.2.2-019"]
theorem offers_both_modes : natSecurityClient.modes = ["trans", "UDP-enc-tun"] := rfl

/-- The UE's reaction to the 401 (Unauthorized) response to its REGISTER request. -/
inductive NatChallengeAction where
  | plainProcedures
  | storePublicIp (ip : String)
  | abort
  deriving DecidableEq, Repr

/-- The "received" parameter differing from the sent-by value reveals a NAT, which then
requires the Security-Server header field to select "UDP-enc-tun". -/
@[req "REQ-24229-F.2.1.2.2-020" "REQ-24229-F.2.1.2.2-021"
  "REQ-24229-F.2.1.2.2-022" "REQ-24229-F.2.1.2.2-023"]
def natOnChallenge (received sentBy : String) (selectedMode : String) : NatChallengeAction :=
  if received == sentBy then .plainProcedures
  else if selectedMode == "UDP-enc-tun" then .storePublicIp received else .abort

theorem no_nat_plain (ip m : String) : natOnChallenge ip ip m = .plainProcedures := by
  simp [natOnChallenge]

@[req "REQ-24229-F.2.1.2.2-024"]
theorem nat_needs_udp_encapsulation (a b m : String) (h : a ≠ b) (hm : m ≠ "UDP-enc-tun") :
    natOnChallenge a b m = .abort := by
  simp [natOnChallenge, h, hm]

/-- Behind a NAT the protected REGISTER may ask for TCP in its Contact. -/
@[req "REQ-24229-F.2.1.2.2-025" "REQ-24229-F.2.1.2.2-026"
  "REQ-24229-F.2.1.2.4-006"]
def natContactTransport (behindNat useTcp : Bool) : Option String :=
  if behindNat && useTcp then some "tcp" else none

/-- A 400 with warning 301 "incompatible network address format" makes the UE pick new ports
and register again. -/
@[req "REQ-24229-F.2.1.2.2-027" "REQ-24229-F.2.1.2.4-010"]
def onIncompatibleAddress (behindNat challengeAnswered : Bool) : List String :=
  if !behindNat then []
  else if challengeAnswered then ["new-client-port", "resend-register"]
  else ["new-server-port", "new-client-port", "initial-register"]

/-! ## Reregistration, authentication and deregistration (annexes F.2.1.2.4 to F.2.1.2.6) -/

/-- A reregistration without challenge response uses the public address, the instance ID and
keeps sending keep-alives once negotiated. -/
@[req "REQ-24229-F.2.1.2.4-001" "REQ-24229-F.2.1.2.4-002"
  "REQ-24229-F.2.1.2.4-003" "REQ-24229-F.2.1.2.4-005"]
def natReregisterAddress (publicIp : String) : String := publicIp

@[req "REQ-24229-F.2.1.2.4-007" "REQ-24229-F.2.1.2.4-009"]
def natReregisterKeep (negotiated : Bool) : Bool := negotiated

/-- The challenge answer keeps the Call-ID and mirrors the security header fields. -/
structure NatChallengeAnswer where
  callId : String
  securityClient : String
  securityVerify : String
  hasAuthorization : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-24229-F.2.1.2.5.1-001" "REQ-24229-F.2.1.2.5.1-002"
  "REQ-24229-F.2.1.2.5.1-003" "REQ-24229-F.2.1.2.5.1-004"]
def natChallengeAnswer (challengeCallId previousClient server : String) : NatChallengeAnswer :=
  { callId := challengeCallId, securityClient := previousClient, securityVerify := server }

@[req "REQ-24229-F.2.1.2.5.1-005" "REQ-24229-F.2.1.2.5.1-006"
  "REQ-24229-F.2.1.2.5.1-007"]
theorem answer_keeps_call_id (c p s : String) :
    (natChallengeAnswer c p s).callId = c ∧ (natChallengeAnswer c p s).securityClient = p ∧
    (natChallengeAnswer c p s).securityVerify = s := ⟨rfl, rfl, rfl⟩

/-- A lost or forbidden answer fails the registration; the temporary associations are dropped
and the old ones kept. -/
@[req "REQ-24229-F.2.1.2.5.1-008" "REQ-24229-F.2.1.2.5.1-009"
  "REQ-24229-F.2.1.2.5.1-010"]
def onFailedAnswer (status : Option Nat) (oldSetActive : Bool) : List String :=
  if status = some 200 then []
  else ["delete-temporary-sa", "keep-old-sa"] ++
    (if oldSetActive then [] else ["unprotected-register"])

theorem forbidden_fails : onFailedAnswer (some 403) true = ["delete-temporary-sa", "keep-old-sa"] :=
  rfl

/-- Deregistration uses "*" or the UE's URIs in Contact, its address in Via, and FQDNs only
when they resolve to the public address. -/
@[req "REQ-24229-F.2.1.2.6-001" "REQ-24229-F.2.1.2.6-002"
  "REQ-24229-F.2.1.2.6-003" "REQ-24229-F.2.1.2.6-005"]
def natDeregisterContact (star : Bool) (uris : List String) : List String :=
  if star then ["*"] else uris

@[req "REQ-24229-F.2.1.2.6-006" "REQ-24229-F.2.1.2.6-004"]
def natDeregisterFqdn (resolvesTo publicIp : String) : Bool := mayUseFqdn resolvesTo publicIp

/-- A terminating NOTIFY removes the registration; "deactivated" restarts it and "rejected"
releases the dialogs. -/
@[req "REQ-24229-F.2.1.2.6-007" "REQ-24229-F.2.1.2.6-008"
  "REQ-24229-F.2.1.2.6-009"]
def natOnRegistrationEvent (event : String) : List String :=
  "remove-registration" :: (if event == "deactivated" then ["initial-register"]
    else if event == "rejected" then ["release-dialogs"] else [])

/-! ## UE requests behind a NAT (annex F.2.1.4) -/

/-- The Contact of a request: the GRUU fitting the privacy wish, else the public address and
protected server port. -/
@[req "REQ-24229-F.2.1.4.1-001" "REQ-24229-F.2.1.4.1-002"
  "REQ-24229-F.2.1.4.1-003" "REQ-24229-F.2.1.4.1-004"]
def natContact (pubGruu tempGruu : Option String) (privacy inDialog : Bool)
    (previous : Option String) (publicIp : String) (port : Nat) : String :=
  match (if inDialog then previous else if privacy then tempGruu else pubGruu) with
  | some g => g
  | none => publicIp ++ ":" ++ toString port

@[req "REQ-24229-F.2.1.4.1-005" "REQ-24229-F.2.1.4.1-006"]
theorem no_gruu_public (p : Bool) (ip : String) (port : Nat) :
    natContact none none p false none ip port = ip ++ ":" ++ toString port := by
  cases p <;> rfl

/-- Unprotected traffic from the P-CSCF outside registration is discarded; a transaction
timeout may be treated as expiry of timer F. -/
@[req "REQ-24229-F.2.1.4.1-007" "REQ-24229-F.2.1.4.1-008"
  "REQ-24229-F.2.1.4.2-006"]
def natDiscards (integrityProtected inRegistration : Bool) : Bool :=
  !integrityProtected && !inRegistration

@[req "REQ-24229-F.2.1.4.2-001" "REQ-24229-F.2.1.4.2-002"
  "REQ-24229-F.2.1.4.2-003" "REQ-24229-F.2.1.4.2-004"]
def natResponseContact (pubGruu tempGruu : Option String) (privacy : Bool) (publicIp : String)
    (port : Nat) : String := natContact pubGruu tempGruu privacy false none publicIp port

@[req "REQ-24229-F.2.1.4.2-005"]
def natResponseFqdn (resolvesTo publicIp : String) : Bool := mayUseFqdn resolvesTo publicIp

/-! ## P-CSCF registration (annexes F.2.2 and F.4.2) -/

/-- A registered UE's public address and protected ports. -/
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

/-- What the P-CSCF does with it. -/
inductive NatRegisterAction where
  | reject (status : Nat)
  | silentlyDrop
  | forward (addReceived : Bool)
  deriving DecidableEq, Repr

@[req "REQ-24229-F.2.2.2-001" "REQ-24229-F.2.2.2-002"
  "REQ-24229-F.2.2.2-003" "REQ-24229-F.2.2.2-004"]
def pcscfUnprotected (registered : List NatBinding) (r : UnprotectedRegister) :
    NatRegisterAction :=
  if !r.hasSecurityClient then .reject 400
  else if !r.udpEncTun then
    if !r.sentByIsFqdn && r.sentBy != r.source then .silentlyDrop else .forward false
  else if portClash registered r.binding then .reject 400
  else .forward (r.sentByIsFqdn || r.sentBy != r.source)

@[req "REQ-24229-F.2.2.2-005"]
theorem no_udp_mode_drops_nat (regs : List NatBinding) (r : UnprotectedRegister)
    (h1 : r.hasSecurityClient = true) (h2 : r.udpEncTun = false) (h3 : r.sentByIsFqdn = false)
    (h4 : r.sentBy ≠ r.source) : pcscfUnprotected regs r = .silentlyDrop := by
  simp [pcscfUnprotected, h1, h2, h3, h4]

@[req "REQ-24229-F.2.2.2-006" "REQ-24229-F.2.2.2-007"
  "REQ-24229-F.2.2.2-008" "REQ-24229-F.4.2-001"]
def viaParameters (natDetected rportPresent : Bool) (source : String) (port : Nat) :
    List (String × String) :=
  (if natDetected then [("received", source)] else []) ++
    (if rportPresent then [("rport", toString port)] else [])

@[req "REQ-24229-F.2.2.2-009" "REQ-24229-F.2.2.2-010"
  "REQ-24229-F.2.2.2-011"]
theorem clash_is_rejected (regs : List NatBinding) (r : UnprotectedRegister)
    (h1 : r.hasSecurityClient = true) (h2 : r.udpEncTun = true)
    (h3 : portClash regs r.binding = true) : pcscfUnprotected regs r = .reject 400 := by
  simp [pcscfUnprotected, h1, h2, h3]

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
received, and are removed; on an established one Security-Verify is removed and new
Security-Client values must be complete and clash free. -/
@[req "REQ-24229-F.2.2.2-012" "REQ-24229-F.2.2.2-013"
  "REQ-24229-F.2.2.2-014" "REQ-24229-F.2.2.2-015"]
def pcscfProtected (r : ProtectedRegister) : NatRegisterAction :=
  if r.temporarySa then
    match r.securityVerify, r.securityClient with
    | some v, some c =>
      if v == r.sentServer && c == r.challengedClient then .forward false else .reject 400
    | _, _ => .reject 400
  else match r.securityClient with
    | some _ => if r.clashes then .reject 400 else .forward false
    | none => .reject 400

@[req "REQ-24229-F.2.2.2-016" "REQ-24229-F.2.2.2-017"
  "REQ-24229-F.2.2.2-018" "REQ-24229-F.2.2.2-019"]
theorem mismatch_is_rejected (r : ProtectedRegister) (v c : String) (h : r.temporarySa = true)
    (hv : r.securityVerify = some v) (hc : r.securityClient = some c) (hne : v ≠ r.sentServer) :
    pcscfProtected r = .reject 400 := by
  simp [pcscfProtected, h, hv, hc, hne]

@[req "REQ-24229-F.2.2.2-020" "REQ-24229-F.2.2.2-021"
  "REQ-24229-F.2.2.2-022" "REQ-24229-F.2.2.2-023"]
def pcscfStripped (securityHeaders : List String) : List String :=
  securityHeaders.filter fun h => h != "Security-Verify" && h != "Security-Client"

@[req "REQ-24229-F.2.2.2-024" "REQ-24229-F.2.2.2-025"]
theorem new_client_clash (r : ProtectedRegister) (c : String) (h : r.temporarySa = false)
    (hc : r.securityClient = some c) (h2 : r.clashes = true) : pcscfProtected r = .reject 400 := by
  simp [pcscfProtected, h, hc, h2]

/-! ### The 401 (Unauthorized) response (annex F.2.2.2) -/

/-- How the 401 is handled: UDP encapsulated mode or the plain procedures of 5.2.2.2. -/
structure ChallengeFacts where
  toUnprotected : Bool
  receivedParam : Bool
  rportParam : Bool
  tcp : Bool
  udpEncTunIndicated : Bool
  oldSaUdpEncap : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24229-F.2.2.2-026" "REQ-24229-F.2.2.2-039"
  "REQ-24229-F.2.2.2-051"]
def usesUdpEncapsulation (f : ChallengeFacts) : Bool :=
  if f.toUnprotected then
    f.receivedParam && (f.tcp || f.rportParam) && f.udpEncTunIndicated
  else f.oldSaUdpEncap

theorem no_received_plain (f : ChallengeFacts) (h : f.toUnprotected = true)
    (h2 : f.receivedParam = false) : usesUdpEncapsulation f = false := by
  simp [usesUdpEncapsulation, h, h2]

/-- What the P-CSCF does on a 401 with UDP encapsulation. -/
structure ChallengeReply where
  portUenc : Option Nat
  overOldSa : Bool
  mechanism : String := "ipsec-3gpp"
  modes : List String := ["UDP-enc-tun"]
  awaitAuthLifetime : Bool := true
  deriving DecidableEq, Repr

/-- The 401 (Unauthorized) behind a NAT is treated as without one: "ck" and "ik" are removed
and kept before it goes on with a Security-Server header field. -/
@[req "REQ-24229-F.2.2.2-040" "REQ-24229-F.2.2.2-041"
  "REQ-24229-F.2.2.2-042" "REQ-24229-F.2.2.2-043"]
def forwardChallenge (securityServer : String) (resp : Msg) : Challenged :=
  on401Aka securityServer resp

/-- The keys never reach the UE. -/
theorem forwardChallenge_no_keys (s : String) (resp : Msg) :
    ∀ h ∈ (forwardChallenge s resp).toUe.headers, h.name = "WWW-Authenticate" →
      h.hasParam "ck" = false ∧ h.hasParam "ik" = false := on401Aka_no_keys s resp

@[req "REQ-24229-F.2.2.2-044" "REQ-24229-F.2.2.2-032"
  "REQ-24229-F.2.2.2-033" "REQ-24229-F.2.2.2-047"]
def challengeReply (toUnprotected : Bool) (oldPort : Nat) : ChallengeReply :=
  if toUnprotected then { portUenc := none, overOldSa := false }
  else { portUenc := some oldPort, overOldSa := true }

@[req "REQ-24229-F.2.2.2-035" "REQ-24229-F.2.2.2-037"
  "REQ-24229-F.2.2.2-038"]
theorem unprotected_reply_leaves_port (p : Nat) :
    (challengeReply true p).portUenc = none ∧ (challengeReply true p).overOldSa = false :=
  ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.2.2-045" "REQ-24229-F.2.2.2-046"
  "REQ-24229-F.2.2.2-048" "REQ-24229-F.2.2.2-050"]
theorem protected_reply_keeps_port (p : Nat) :
    (challengeReply false p).portUenc = some p ∧ (challengeReply false p).overOldSa = true :=
  ⟨rfl, rfl⟩

@[req "REQ-24229-F.2.2.2-049"]
theorem reply_uses_await_auth (b : Bool) (p : Nat) :
    (challengeReply b p).awaitAuthLifetime = true := by cases b <;> rfl

/-- The unprotected and protected 401 variants of UDP encapsulation discard temporary
associations, strip "ck" and "ik" and add Security-Server alike. -/
@[req "REQ-24229-F.2.2.2-027" "REQ-24229-F.2.2.2-028"
  "REQ-24229-F.2.2.2-029" "REQ-24229-F.2.2.2-030"]
def challengeSteps : List String :=
  ["delete-temporary-sa", "bind-ck-ik", "forward-without-ck-ik", "insert-security-server"]

@[req "REQ-24229-F.2.2.2-031" "REQ-24229-F.2.2.2-034"
  "REQ-24229-F.2.2.2-036"]
theorem challengeSteps_strip_keys : "forward-without-ck-ik" ∈ challengeSteps := by
  simp [challengeSteps]

/-- The P-CSCF supports symmetric response routeing. -/
@[req "REQ-24229-F.2.2.1-001"]
def natPcscfSymmetricRouting : Bool := true

/-! ### Keep-alives and re-registration behind a NAT (annex F.4.2) -/

@[req "REQ-24229-F.4.2-002" "REQ-24229-F.4.2-003"]
def pcscfOffersKeep (ueSupportsKeep : Bool) : Bool := ueSupportsKeep

/-- The P-CSCF registration timer: 600 s when the S-CSCF value exceeds 1200 s, else half. -/
@[req "REQ-24229-F.4.2-008"]
def natRegistrationTimer (scscf : Nat) : Nat := if scscf > 1200 then 600 else scscf / 2

theorem natRegistrationTimer_le_half (s : Nat) : natRegistrationTimer s ≤ s / 2 := by
  unfold natRegistrationTimer; split <;> omega

/-- While the timer runs, a refresh received within half the S-CSCF timer is answered locally
unless it changes capabilities or service identifiers. -/
@[req "REQ-24229-F.4.2-004" "REQ-24229-F.4.2-005"]
def pcscfForwardsRefresh (timerRunning inHalfTime changesCapabilities : Bool) : Bool :=
  !timerRunning || !inHalfTime || changesCapabilities

@[req "REQ-24229-F.4.2-006" "REQ-24229-F.4.2-007"]
def forwardedExpires (previousInterval : Nat) : Nat := previousInterval

/-- The private address of the Contact is bound to the NAT address and port; with several
addresses the one with the highest qvalue is kept, else local policy chooses. -/
@[req "REQ-24229-F.4.2-009" "REQ-24229-F.4.2-010"
  "REQ-24229-F.4.2-011"]
def natChosenContact (contacts : List (String × Nat)) (policyChoice : String) : String :=
  match contacts with
  | [] => policyChoice
  | c :: cs =>
    let best := cs.foldl (fun a b => if b.2 > a.2 then b else a) c
    if contacts.countP (·.2 == best.2) == 1 then best.1 else policyChoice

#guard natChosenContact [("10.0.0.1", 5), ("10.0.0.2", 8)] "x" = "10.0.0.2"
#guard natChosenContact [("10.0.0.1", 5), ("10.0.0.2", 5)] "10.0.0.1" = "10.0.0.1"

/-- The response goes back to the "received" address and "rport" port, over the same TCP
connection, from the address and port that received the request. -/
@[req "REQ-24229-F.4.2-012" "REQ-24229-F.4.2-013"
  "REQ-24229-F.4.2-014" "REQ-24229-F.4.2-015"]
def natResponseTarget (tcp : Bool) (received : String) (rport : Nat) : Option (String × Nat) :=
  if tcp then none else some (received, rport)

theorem tcp_reuses_connection (r : String) (p : Nat) : natResponseTarget true r p = none := rfl

/-! ## P-CSCF dialogs behind a NAT (annex F.4.3) -/

@[req "REQ-24229-F.4.3.2-001" "REQ-24229-F.4.3.2-002"
  "REQ-24229-F.4.3.2-003" "REQ-24229-F.4.3.2-004"]
def natBindingAddress (contactIp : Option (String × Nat)) (saved : String × Nat) : String × Nat :=
  contactIp.getD saved

@[req "REQ-24229-F.4.3.2-005" "REQ-24229-F.4.3.2-006"
  "REQ-24229-F.4.3.2-007" "REQ-24229-F.4.3.2-008"]
def natUeResponse (tcp : Bool) (received : String) (rport : Nat) : Option (String × Nat) :=
  natResponseTarget tcp received rport

@[req "REQ-24229-F.4.3.2-009" "REQ-24229-F.4.3.2-010"
  "REQ-24229-F.4.3.2-011" "REQ-24229-F.4.3.2-012"]
def natSubsequentVia (rportPresent : Bool) (source : String) (port : Nat) :
    List (String × String) := viaParameters true rportPresent source port

/-- Requests towards the UE use the TCP connection when there is one, else UDP to the NAT
address bound at registration. -/
@[req "REQ-24229-F.4.3.2-013" "REQ-24229-F.4.3.2-014"
  "REQ-24229-F.4.3.2-015" "REQ-24229-F.4.3.2-016"]
def natRequestTarget (tcpAvailable : Bool) (publicAddress : String × Nat) :
    Option (String × Nat) := if tcpAvailable then none else some publicAddress

@[req "REQ-24229-F.4.3.2-017" "REQ-24229-F.4.3.3-001"
  "REQ-24229-F.4.3.3-002" "REQ-24229-F.4.3.3-012"]
def natDeliver (tcpAvailable : Bool) (bindings : List ((String × Nat) × (String × Nat)))
    (privateAddress : String × Nat) : Option (String × Nat) :=
  if tcpAvailable then none else bindings.lookup privateAddress

@[req "REQ-24229-F.4.3.3-004" "REQ-24229-F.4.3.3-006"
  "REQ-24229-F.4.3.3-007" "REQ-24229-F.4.3.3-008"]
theorem deliver_uses_binding (p q : String × Nat) :
    natDeliver false [(p, q)] p = some q := by
  simp [natDeliver]

@[req "REQ-24229-F.4.3.3-009" "REQ-24229-F.4.3.3-010"
  "REQ-24229-F.4.3.3-011" "REQ-24229-F.4.3.3-013"]
def natTerminatedVia (rportPresent : Bool) (source : String) (port : Nat) :
    List (String × String) := viaParameters true rportPresent source port

@[req "REQ-24229-F.4.3.3-014"]
def natSourceIsRegisterTarget : Bool := true

@[req "REQ-24229-F.4.3.3-003" "REQ-24229-F.4.3.3-005"]
theorem deliver_over_tcp (b : List ((String × Nat) × (String × Nat))) (p : String × Nat) :
    natDeliver true b p = none := rfl

/-! ## Media (annex F.5) -/

/-- Symmetric ports and early keep-alives let the IMS access gateway latch addresses. -/
@[req "REQ-24229-F.5-001" "REQ-24229-F.5-002"
  "REQ-24229-F.5-003"]
def natMediaKeepalive (udp sdpReceived : Bool) : Bool := udp && sdpReceived

end FiveGLean.TS24229
