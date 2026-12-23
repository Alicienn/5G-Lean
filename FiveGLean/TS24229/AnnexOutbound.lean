/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.AnnexNat

/-!
# TS 24.229 annex K: NAT traversal with SIP outbound and ICE

The additions to the UE and P-CSCF procedures with the outbound mechanism (RFC 5626),
flow maintenance, emergency procedures, and keep-alives and ICE for media. What annex K
shares with annex F is reused.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Initial registration (annex K.2.1.2.2.1) -/

/-- What an outbound UE behind a NAT puts in its REGISTER requests. -/
structure OutboundUe where
  /-- Private IP address or FQDN. -/
  privateHost : String
  instanceId : String
  regId : Nat
  icsi : List String := []
  iari : List String := []
  udp : Bool := true
  deriving DecidableEq, Repr

/-- The Contact of a REGISTER: private address, instance ID, "reg-id" and feature tags. -/
def outboundRegisterContact (u : OutboundUe) : Header :=
  { name := "Contact", value := "sip:" ++ u.privateHost,
    params := [pv "+sip.instance" u.instanceId, pv "reg-id" (toString u.regId),
      pv "+g.3gpp.icsi-ref" (",".intercalate u.icsi),
      pv "+g.3gpp.iari-ref" (",".intercalate u.iari)] }

/-- The Via of an initial REGISTER: private address, and "rport" over UDP. -/
def outboundRegisterVia (u : OutboundUe) : Header :=
  { name := "Via", value := u.privateHost, params := if u.udp then [flag "rport"] else [] }

/-- The Contact of the initial REGISTER carries the private address of the UE. -/
@[req "REQ-24229-K.2.1.2.2.1-001" "REQ-24229-K.2.1.2.2.1-002" "REQ-24229-K.2.1.2.2.1-003"]
theorem outboundContact_private (u : OutboundUe) :
    (outboundRegisterContact u).value = "sip:" ++ u.privateHost := rfl

@[req "REQ-24229-K.2.1.2.2.1-004"]
theorem outboundContact_flow (u : OutboundUe) :
    (outboundRegisterContact u).paramValue? "+sip.instance" = some u.instanceId ∧
      (outboundRegisterContact u).paramValue? "reg-id" = some (toString u.regId) := ⟨rfl, rfl⟩

@[req "REQ-24229-K.2.1.2.2.1-005"]
theorem outboundContact_tags (u : OutboundUe) :
    (outboundRegisterContact u).paramValue? "+g.3gpp.icsi-ref" = some (",".intercalate u.icsi) ∧
      (outboundRegisterContact u).paramValue? "+g.3gpp.iari-ref" =
        some (",".intercalate u.iari) := ⟨rfl, rfl⟩

@[req "REQ-24229-K.2.1.2.2.1-006" "REQ-24229-K.2.1.2.2.1-007"]
theorem outboundVia_private (u : OutboundUe) :
    (outboundRegisterVia u).value = u.privateHost ∧
      (outboundRegisterVia u).hasParam "rport" = u.udp := by
  cases h : u.udp <;> simp [outboundRegisterVia, h, Header.hasParam, Header.param?, flag]

/-! ### The 401 and NAT detection -/

/-- The next step on the 401 (Unauthorized) response. -/
inductive OutboundChallengeStep where
  /-- The authentication procedures of annex K.2.1.2.5. -/
  | authenticate
  | plainProcedures
  /-- Authenticate and remember "received" as the public address. -/
  | storePublicIp (ip : String)
  | abort
  deriving DecidableEq, Repr

/-- An integrity protected 401 goes straight to authentication; otherwise "received" is
compared with the sent-by value, and behind a NAT the mechanism of Security-Server must work
through it. -/
def outboundOnChallenge (integrityProtected : Bool) (received sentBy mechanism mode : String) :
    OutboundChallengeStep :=
  if integrityProtected then .authenticate
  else if received = sentBy then .plainProcedures
  else if mechanism = "tls" ∨ (mechanism = "ipsec-3gpp" ∧ mode = "UDP-enc-tun") then
    .storePublicIp received
  else .abort

@[req "REQ-24229-K.2.1.2.2.1-008"]
theorem challenge_protected (r s m md : String) :
    outboundOnChallenge true r s m md = .authenticate := rfl

@[req "REQ-24229-K.2.1.2.2.1-009" "REQ-24229-K.2.1.2.2.1-010"]
theorem challenge_no_nat (ip m md : String) :
    outboundOnChallenge false ip ip m md = .plainProcedures := by
  simp [outboundOnChallenge]

@[req "REQ-24229-K.2.1.2.2.1-011" "REQ-24229-K.2.1.2.2.1-012" "REQ-24229-K.2.1.2.2.1-013"]
theorem challenge_behind_nat (r s m md : String) (h : r ≠ s) :
    outboundOnChallenge false r s m md =
      if m = "tls" ∨ (m = "ipsec-3gpp" ∧ md = "UDP-enc-tun") then .storePublicIp r
      else .abort := by
  simp [outboundOnChallenge, h]

/-- Keep-alives start when the 200 (OK) requires "outbound"; without it local configuration
or an "ob" parameter in Path may show the support. -/
def startsKeepalive (requireOutbound configured pathHasOb : Bool) : Bool :=
  requireOutbound || configured || pathHasOb

@[req "REQ-24229-K.2.1.2.2.1-014" "REQ-24229-K.2.1.2.2.1-017"]
theorem required_outbound_starts (c p : Bool) : startsKeepalive true c p = true := rfl

@[req "REQ-24229-K.2.1.2.2.1-015" "REQ-24229-K.2.1.2.2.1-016"]
theorem keepalive_without_tag (c p : Bool) : startsKeepalive false c p = (c || p) := by
  simp [startsKeepalive]

/-! ## The protected initial REGISTER (annex K.2.1.2.2.2) -/

/-- With IMS AKA a protected UDP Via carries the public address and the protected server
port; over TCP only the address. -/
def outboundProtectedSentBy (udp : Bool) (publicIp : String) (port : Nat) : String :=
  if udp then publicIp ++ ":" ++ toString port else publicIp

@[req "REQ-24229-K.2.1.2.2.2-001" "REQ-24229-K.2.1.2.2.2-002" "REQ-24229-K.2.1.2.2.2-003"]
theorem protectedSentBy_cases (ip : String) (p : Nat) :
    outboundProtectedSentBy true ip p = ip ++ ":" ++ toString p ∧
      outboundProtectedSentBy false ip p = ip := ⟨rfl, rfl⟩

def outboundSecurityClient : NatSecurityClient := natSecurityClient

/-- Security-Client offers "ipsec-3gpp" for two pairs of security associations. -/
@[req "REQ-24229-K.2.1.2.2.2-004" "REQ-24229-K.2.1.2.2.2-005" "REQ-24229-K.2.1.2.2.2-007"]
theorem outbound_security_client :
    outboundSecurityClient.mechanism = "ipsec-3gpp" ∧ outboundSecurityClient.saPairs = 2 :=
  ⟨rfl, rfl⟩

/-- It announces the algorithms and both the transport and the UDP encapsulated mode. -/
@[req "REQ-24229-K.2.1.2.2.2-008" "REQ-24229-K.2.1.2.2.2-009"]
theorem outbound_offers_udp_encap :
    outboundSecurityClient.algorithmsAnnounced = true ∧
      outboundSecurityClient.modes = ["trans", "UDP-enc-tun"] := ⟨rfl, rfl⟩

/-! ## Reregistration and flow failure (annex K.2.1.2.4) -/

/-- An FQDN is used only when it resolves to the public address of the NAT. -/
def publicSentByHost (fqdn : Option String) (resolves : String → Bool) (publicIp : String) :
    String :=
  match fqdn with
  | some f => if resolves f then f else publicIp
  | none => publicIp

@[req "REQ-24229-K.2.1.2.4.1-007" "REQ-24229-K.2.1.2.4.1-009"]
theorem publicSentByHost_fqdn (f : Option String) (res : String → Bool) (ip : String)
    (h : publicSentByHost f res ip ≠ ip) :
    ∃ n, f = some n ∧ res n = true ∧ publicSentByHost f res ip = n := by
  cases f with
  | none => exact absurd rfl h
  | some n =>
    cases hr : res n
    · exact absurd (by simp [publicSentByHost, hr]) h
    · exact ⟨n, rfl, hr, by simp [publicSentByHost, hr]⟩

/-- A reregistration keeps the private Contact of the flow and sends the public address in
Via, with "rport" over UDP. -/
def outboundReregisterHeaders (u : OutboundUe) (publicHost : String) : List Header :=
  [outboundRegisterContact u,
   { name := "Via", value := publicHost, params := if u.udp then [flag "rport"] else [] }]

@[req "REQ-24229-K.2.1.2.4.1-001" "REQ-24229-K.2.1.2.4.1-002" "REQ-24229-K.2.1.2.4.1-003"
  "REQ-24229-K.2.1.2.4.1-004"]
theorem reregister_contact (u : OutboundUe) (ip : String) :
    (outboundReregisterHeaders u ip).head? = some (outboundRegisterContact u) := rfl

@[req "REQ-24229-K.2.1.2.4.1-005" "REQ-24229-K.2.1.2.4.1-006" "REQ-24229-K.2.1.2.4.1-008"]
theorem reregister_via (u : OutboundUe) (ip : String) :
    (outboundReregisterHeaders u ip)[1]? =
      some { name := "Via", value := ip, params := if u.udp then [flag "rport"] else [] } := rfl

/-- What the UE does when timer F expires. -/
inductive FlowFailureStep where
  | stopDialogs
  | releaseMedia
  | formNewFlow
  /-- The flow recovery of RFC 5626 after a failed attempt. -/
  | flowRecovery
  deriving DecidableEq, Repr

def onTimerFExpiry (newFlowFailed : Bool) : List FlowFailureStep :=
  [.stopDialogs, .releaseMedia, .formNewFlow] ++
    if newFlowFailed then [.flowRecovery] else []

/-- Dialogs stop and media are released before the new flow is formed. -/
@[req "REQ-24229-K.2.1.2.4.1-010" "REQ-24229-K.2.1.2.4.1-011" "REQ-24229-K.2.1.2.4.1-012"]
theorem expiry_order (f : Bool) :
    (onTimerFExpiry f).take 3 = [.stopDialogs, .releaseMedia, .formNewFlow] := by
  cases f <;> rfl

@[req "REQ-24229-K.2.1.2.4.1-013"]
theorem failed_flow_recovers : FlowFailureStep.flowRecovery ∈ onTimerFExpiry true := by
  decide

/-! ## Authentication (annexes K.2.1.2.5 and K.2.1.2.5A) -/

/-- The credentials computed for the challenge follow the algorithm. -/
inductive ResponseScheme where
  | aka
  | sipDigest
  deriving DecidableEq, Repr

def responseScheme (algorithm : String) : Option ResponseScheme :=
  if algorithm = "AKAv1-MD5" ∨ algorithm = "AKAv2-SHA-256" then some .aka
  else if algorithm = "MD5" ∨ algorithm = "SHA-256" then some .sipDigest
  else none

@[req "REQ-24229-K.2.1.2.5.1-005"]
theorem digest_scheme :
    responseScheme "MD5" = some .sipDigest ∧ responseScheme "SHA-256" = some .sipDigest := by
  decide

/-- The Authorization header field naming the private user identity. -/
def outboundAuthorization (privateId : String) : Header :=
  { name := "Authorization", value := "Digest", params := [pv "username" privateId] }

/-- The REGISTER that answers the challenge. -/
def outboundAnswer (privateId callId client server : String) : Msg :=
  { start := .request "REGISTER" "home-domain",
    headers := [outboundAuthorization privateId, hdr "Call-ID" callId,
      hdr "Security-Client" client, hdr "Security-Verify" server] }

@[req "REQ-24229-K.2.1.2.5.1-001" "REQ-24229-K.2.1.2.5.1-002" "REQ-24229-K.2.1.2.5.1-003"
  "REQ-24229-K.2.1.2.5.1-004"]
theorem outboundAnswer_identity (i c cl s : String) :
    (outboundAnswer i c cl s).start = .request "REGISTER" "home-domain" ∧
      outboundAuthorization i ∈ (outboundAnswer i c cl s).headers ∧
      (outboundAuthorization i).paramValue? "username" = some i :=
  ⟨rfl, List.mem_cons_self .., rfl⟩

/-- Security-Client repeats the challenged request, Security-Verify mirrors Security-Server,
and the Call-ID is that of the 401. -/
@[req "REQ-24229-K.2.1.2.5.1-006" "REQ-24229-K.2.1.2.5.1-007" "REQ-24229-K.2.1.2.5.1-008"]
theorem outboundAnswer_security (i c cl s : String) :
    hdr "Security-Client" cl ∈ (outboundAnswer i c cl s).headers ∧
      hdr "Security-Verify" s ∈ (outboundAnswer i c cl s).headers ∧
      hdr "Call-ID" c ∈ (outboundAnswer i c cl s).headers := by
  simp [outboundAnswer]

/-- A lost or forbidden answer drops the temporary associations and keeps the old ones. -/
@[req "REQ-24229-K.2.1.2.5.1-009" "REQ-24229-K.2.1.2.5.1-010"]
theorem failed_answer_keeps_old (status : Option Nat) (active : Bool)
    (h : status ≠ some 200) :
    ["delete-temporary-sa", "keep-old-sa"] <+: onFailedAnswer status active := by
  simp [onFailedAnswer, h]

@[req "REQ-24229-K.2.1.2.5.1-011"]
theorem failed_answer_unprotected :
    "unprotected-register" ∈ onFailedAnswer (some 403) false := by decide

/-- A 403 fails the registration; SIP digest with TLS starts again once the session is gone. -/
def outboundOnForbidden (digestWithTls sessionActive : Bool) : List String :=
  "registration-failed" ::
    if digestWithTls && !sessionActive then ["initial-register"] else []

@[req "REQ-24229-K.2.1.2.5.5-001"]
theorem forbidden_registration_failed (t a : Bool) :
    (outboundOnForbidden t a).head? = some "registration-failed" := rfl

@[req "REQ-24229-K.2.1.2.5.5-002"]
theorem forbidden_new_register :
    "initial-register" ∈ outboundOnForbidden true false := by decide

/-- Network initiated re-authentication starts with a reregistration when required. -/
@[req "REQ-24229-K.2.1.2.5A-001" "REQ-24229-K.2.1.2.5A-002" "REQ-24229-K.2.1.2.5A-003"]
def outboundOnReauth (required : Bool) : Option String :=
  if required then some "reregister" else none

/-! ## Deregistration (annexes K.2.1.2.6 and K.2.1.2.7) -/

/-- The deregistering REGISTER: "*" or the UE's URIs in Contact, the public address in Via. -/
def outboundDeregisterHeaders (star : Bool) (uris : List String) (publicHost : String)
    (udp : Bool) : List Header :=
  (natDeregisterContact star uris).map (hdr "Contact") ++
    [{ name := "Via", value := publicHost, params := if udp then [flag "rport"] else [] }]

@[req "REQ-24229-K.2.1.2.6.1-001" "REQ-24229-K.2.1.2.6.1-002" "REQ-24229-K.2.1.2.6.1-003"]
theorem deregister_star (uris : List String) (h : String) (u : Bool) :
    (outboundDeregisterHeaders true uris h u).head? = some (hdr "Contact" "*") := rfl

@[req "REQ-24229-K.2.1.2.6.1-005" "REQ-24229-K.2.1.2.6.1-006" "REQ-24229-K.2.1.2.6.1-008"]
theorem deregister_via (s : Bool) (uris : List String) (h : String) (u : Bool) :
    { name := "Via", value := h, params := if u then [flag "rport"] else [] }
      ∈ outboundDeregisterHeaders s uris h u := by
  simp [outboundDeregisterHeaders]

/-- The FQDN rule holds for the deregistration too. -/
@[req "REQ-24229-K.2.1.2.6.1-004" "REQ-24229-K.2.1.2.6.1-007" "REQ-24229-K.2.1.2.6.1-009"]
theorem deregister_unresolved_fqdn (f ip : String) :
    publicSentByHost (some f) (fun _ => false) ip = ip := rfl

/-- The reaction to the registration events "deactivated" and "rejected". -/
@[req "REQ-24229-K.2.1.2.7-001"]
theorem event_removes (e : String) :
    (natOnRegistrationEvent e).head? = some "remove-registration" := rfl

@[req "REQ-24229-K.2.1.2.7-002" "REQ-24229-K.2.1.2.7-003"]
theorem event_followups :
    "initial-register" ∈ natOnRegistrationEvent "deactivated" ∧
      "release-dialogs" ∈ natOnRegistrationEvent "rejected" := by decide

/-! ## UE requests (annex K.2.1.4) -/

/-- The Contact of a request: with a GRUU the instance ID and "ob", else the public address
and protected server port. -/
def outboundRequestContact (gruu : Option String) (instanceId publicHost : String)
    (port : Nat) : Header :=
  match gruu with
  | some g =>
    { name := "Contact", value := g, params := [pv "+sip.instance" instanceId, flag "ob"] }
  | none => hdr "Contact" ("sip:" ++ publicHost ++ ":" ++ toString port)

@[req "REQ-24229-K.2.1.4.1-007"]
theorem requestContact_gruu (g i h : String) (p : Nat) :
    (outboundRequestContact (some g) i h p).paramValue? "+sip.instance" = some i ∧
      (outboundRequestContact (some g) i h p).hasParam "ob" = true := ⟨rfl, rfl⟩

@[req "REQ-24229-K.2.1.4.1-008" "REQ-24229-K.2.1.4.2-001" "REQ-24229-K.2.1.4.2-002"]
theorem requestContact_public (i h : String) (p : Nat) :
    (outboundRequestContact none i h p).value = "sip:" ++ h ++ ":" ++ toString p := rfl

/-- Via carries the public address (protected server port over UDP) and "rport". -/
def outboundRequestVia (udp : Bool) (publicHost : String) (port : Nat) : Header :=
  { name := "Via", value := outboundProtectedSentBy udp publicHost port,
    params := [flag "rport"] }

@[req "REQ-24229-K.2.1.4.1-001" "REQ-24229-K.2.1.4.1-002" "REQ-24229-K.2.1.4.1-003"
  "REQ-24229-K.2.1.4.1-005"]
theorem requestVia (h : String) (p : Nat) :
    (outboundRequestVia true h p).value = h ++ ":" ++ toString p ∧
      (outboundRequestVia false h p).value = h ∧
      (outboundRequestVia true h p).hasParam "rport" = true := ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-K.2.1.4.1-004" "REQ-24229-K.2.1.4.1-006" "REQ-24229-K.2.1.4.1-009"
  "REQ-24229-K.2.1.4.2-003"]
theorem request_unresolved_fqdn (ip : String) :
    publicSentByHost none (fun _ => true) ip = ip := rfl

/-- Unprotected messages from the P-CSCF outside registration are discarded once a security
association or TLS session exists. -/
def outboundDiscards (hasAssociation integrityProtected inRegistration : Bool) : Bool :=
  hasAssociation && natDiscards integrityProtected inRegistration

@[req "REQ-24229-K.2.1.4.1-010"]
theorem unprotected_response_discarded : outboundDiscards true false false = true := rfl

@[req "REQ-24229-K.2.1.4.2-004"]
theorem unprotected_request_discarded (a r : Bool) :
    outboundDiscards a true r = false := by
  simp [outboundDiscards, natDiscards]

/-- A transaction timeout may be treated as the expiry of timer F. -/
@[req "REQ-24229-K.2.1.4.1-011"]
def onTransactionTimeout (asTimerF : Bool) : List FlowFailureStep :=
  if asTimerF then onTimerFExpiry false else []

/-! ## Maintaining flows (annex K.2.1.5) -/

/-- The keep-alive of a flow: STUN over connectionless transport, CRLF over connections,
none with UDP encapsulated IPsec or without a NAT. -/
inductive Keepalive where
  | stun
  | crlf
  | none_
  deriving DecidableEq, Repr

def flowKeepalive (connectionOriented udpEncapIpsec natKnownAbsent : Bool) : Keepalive :=
  if natKnownAbsent || udpEncapIpsec then .none_
  else if connectionOriented then .crlf else .stun

@[req "REQ-24229-K.2.1.5-001" "REQ-24229-K.2.1.5-003"]
theorem keepalive_kind (c : Bool) :
    flowKeepalive c false false = if c then .crlf else .stun := by
  cases c <;> rfl

@[req "REQ-24229-K.2.1.5-002"]
theorem udp_encap_no_keepalive (c n : Bool) : flowKeepalive c true n = .none_ := by
  cases n <;> rfl

@[req "REQ-24229-K.2.1.5-005" "REQ-24229-K.2.1.5-006"]
theorem no_nat_no_keepalive (c u : Bool) : flowKeepalive c u true = .none_ := rfl

/-- A missing reply or a new public address invalidates the flow. -/
@[req "REQ-24229-K.2.1.5-004"]
def onFlowCheck (replied addressChanged : Bool) : List String :=
  if !replied || addressChanged then ["drop-flow", "drop-sa", "initial-register"] else []

/-! ## Emergency (annex K.2.1.6) -/

/-- Unprotected emergency signalling uses one port for both directions. -/
@[req "REQ-24229-K.2.1.6.1-001"]
def emergencyUnprotectedPorts (port : Nat) : Nat × Nat := (port, port)

/-- The emergency registration procedures are those of the normal ones. -/
@[req "REQ-24229-K.2.1.6.2-001" "REQ-24229-K.2.1.6.4-001" "REQ-24229-K.2.1.6.5-001"]
def emergencyRegistrationClauses : List String := ["K.2.1.2.2", "K.2.1.2.4", "K.2.1.2.5"]

@[req "REQ-24229-K.2.1.6.8.3-001" "REQ-24229-K.2.1.6.8.4-001"]
def emergencySessionClauses : List String := ["K.2.1.4", "5.1.3", "5.1.4"]

/-! ## P-CSCF: unprotected and protected REGISTER (annex K.2.2.2.2) -/

def outboundUnprotected (required hasSecurityClient udpEncTun : Bool) (sentBy source : String) :
    NatRegisterAction :=
  if required && !hasSecurityClient then .reject 400
  else if !udpEncTun && sentBy != source then .silentlyDrop
  else .forward false

@[req "REQ-24229-K.2.2.2.2-001" "REQ-24229-K.2.2.2.2-002"]
theorem missing_security_client (e : Bool) (a b : String) :
    outboundUnprotected true false e a b = .reject 400 := rfl

/-- With Security-Client present the request is not refused for its absence. -/
@[req "REQ-24229-K.2.2.2.2-003"]
theorem with_security_client (r e : Bool) (a : String) :
    outboundUnprotected r true e a a = .forward false := by
  simp [outboundUnprotected]

def outboundProtected (r : ProtectedRegister) : NatRegisterAction := pcscfProtected r

/-- On a temporary association both security header fields are needed. -/
@[req "REQ-24229-K.2.2.2.2-004" "REQ-24229-K.2.2.2.2-006" "REQ-24229-K.2.2.2.2-007"
  "REQ-24229-K.2.2.2.2-008"]
theorem temporary_needs_both (r : ProtectedRegister) (h : r.temporarySa = true)
    (hm : r.securityVerify = none ∨ r.securityClient = none) :
    outboundProtected r = .reject 400 := by
  rcases hm with hm | hm
  · simp [outboundProtected, pcscfProtected, h, hm]
  · cases hv : r.securityVerify <;> simp [outboundProtected, pcscfProtected, h, hm, hv]

/-- A request passes on a temporary association only when both header fields match. -/
@[req "REQ-24229-K.2.2.2.2-005" "REQ-24229-K.2.2.2.2-009" "REQ-24229-K.2.2.2.2-010"]
theorem temporary_forward_matches (r : ProtectedRegister) (h : r.temporarySa = true) (p : Bool)
    (hf : outboundProtected r = .forward p) :
    r.securityVerify = some r.sentServer ∧ r.securityClient = some r.challengedClient := by
  simp only [outboundProtected, pcscfProtected, h, ite_true] at hf
  split at hf
  · rename_i v c hv hc
    split at hf
    · rename_i hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hm
      exact ⟨hm.1 ▸ hv, hm.2 ▸ hc⟩
    · cases hf
  · cases hf

@[req "REQ-24229-K.2.2.2.2-011"]
theorem matched_headers_removed (hs : List String) :
    "Security-Verify" ∉ pcscfStripped hs ∧ "Security-Client" ∉ pcscfStripped hs := by
  simp [pcscfStripped, List.mem_filter]

/-! ## P-CSCF: the 401 behind a NAT (annex K.2.2.2.2) -/

/-- The old set of security associations that protected the challenged request. -/
structure OldAssociation where
  udpEncapsulated : Bool
  portUenc : Nat
  deriving DecidableEq, Repr

/-- How the P-CSCF answers a UE behind a NAT. -/
structure NatChallengeReply where
  deleteTemporary : Bool := true
  mechanism : String := "ipsec-3gpp"
  saPairs : Nat := 2
  modes : List String := ["UDP-enc-tun"]
  lifetime : Nat
  portUenc : Option Nat
  /-- Sent over the old security associations; unprotected otherwise. -/
  overOld : Bool
  deriving DecidableEq, Repr

/-- The special procedures apply to an unprotected REGISTER whose response shows the NAT, and
to a protected one whose old set was UDP encapsulated; else the main body applies. -/
def natChallengeApplies (old : Option OldAssociation) (hasReceived hasRport udp : Bool) : Bool :=
  match old with
  | some o => o.udpEncapsulated
  | none => hasReceived && (hasRport || !udp)

def natChallengeReplyOf (old : Option OldAssociation) (regAwaitAuth : Nat) :
    NatChallengeReply :=
  { lifetime := regAwaitAuth, portUenc := old.map (·.portUenc), overOld := old.isSome }

@[req "REQ-24229-K.2.2.2.2-037" "REQ-24229-K.2.2.2.2-038" "REQ-24229-K.2.2.2.2-039"]
theorem main_body_applies (r u : Bool) (p : Nat) :
    natChallengeApplies none false r u = false ∧
      natChallengeApplies none true false true = false ∧
      natChallengeApplies (some ⟨false, p⟩) true true true = false := ⟨rfl, rfl, rfl⟩

/-- Unprotected case: temporary associations replaced, UDP encapsulation only. -/
@[req "REQ-24229-K.2.2.2.2-012" "REQ-24229-K.2.2.2.2-013" "REQ-24229-K.2.2.2.2-015"
  "REQ-24229-K.2.2.2.2-016"]
theorem unprotected_reply_setup (t : Nat) :
    (natChallengeReplyOf none t).deleteTemporary = true ∧
      (natChallengeReplyOf none t).saPairs = 2 := ⟨rfl, rfl⟩

@[req "REQ-24229-K.2.2.2.2-017" "REQ-24229-K.2.2.2.2-018" "REQ-24229-K.2.2.2.2-019"]
theorem unprotected_reply_mode (t : Nat) :
    (natChallengeReplyOf none t).mechanism = "ipsec-3gpp" ∧
      (natChallengeReplyOf none t).modes = ["UDP-enc-tun"] := ⟨rfl, rfl⟩

@[req "REQ-24229-K.2.2.2.2-020" "REQ-24229-K.2.2.2.2-021" "REQ-24229-K.2.2.2.2-022"]
theorem unprotected_reply_temporary (t : Nat) :
    (natChallengeReplyOf none t).lifetime = t ∧
      (natChallengeReplyOf none t).portUenc = none := ⟨rfl, rfl⟩

/-- The response goes to "received", and the "rport" port over UDP or the request's source
port over TCP. -/
def natChallengeDestination (udp : Bool) (received : String) (rport sourcePort : Nat) :
    String × Nat :=
  (received, if udp then rport else sourcePort)

@[req "REQ-24229-K.2.2.2.2-023" "REQ-24229-K.2.2.2.2-024"]
theorem unprotected_reply_destination (ip : String) (rp sp : Nat) :
    natChallengeDestination true ip rp sp = (ip, rp) ∧
      natChallengeDestination false ip rp sp = (ip, sp) ∧
      (natChallengeReplyOf none 0).overOld = false := ⟨rfl, rfl, rfl⟩

/-- The 401 goes on only without the keys meant for the P-CSCF. -/
def forwardChallengeHeader (h : Header) : Header :=
  { h with params := h.params.filter fun p => p.name != "ck" && p.name != "ik" }

@[req "REQ-24229-K.2.2.2.2-014" "REQ-24229-K.2.2.2.2-027" "REQ-24229-K.2.2.2.2-028"]
theorem forwarded_challenge_no_keys (h : Header) :
    (forwardChallengeHeader h).hasParam "ck" = false ∧
      (forwardChallengeHeader h).hasParam "ik" = false := by
  have key : ∀ n, n = "ck" ∨ n = "ik" → (forwardChallengeHeader h).param? n = none := by
    intro n hn
    simp only [forwardChallengeHeader, Header.param?, List.find?_eq_none, List.mem_filter]
    rintro x ⟨_, hx⟩ he
    simp only [beq_iff_eq] at he
    simp only [he, Bool.and_eq_true, bne_iff_ne] at hx
    rcases hn with rfl | rfl
    · exact hx.1 rfl
    · exact hx.2 rfl
  simp [Header.hasParam, key]

/-- Protected case: the old port is kept and the response goes over the old set. -/
@[req "REQ-24229-K.2.2.2.2-025" "REQ-24229-K.2.2.2.2-026" "REQ-24229-K.2.2.2.2-029"
  "REQ-24229-K.2.2.2.2-030"]
theorem protected_reply_setup (o : OldAssociation) (t : Nat) :
    (natChallengeReplyOf (some o) t).deleteTemporary = true ∧
      (natChallengeReplyOf (some o) t).mechanism = "ipsec-3gpp" := ⟨rfl, rfl⟩

@[req "REQ-24229-K.2.2.2.2-031" "REQ-24229-K.2.2.2.2-032" "REQ-24229-K.2.2.2.2-033"
  "REQ-24229-K.2.2.2.2-034"]
theorem protected_reply_port (o : OldAssociation) (t : Nat) :
    (natChallengeReplyOf (some o) t).modes = ["UDP-enc-tun"] ∧
      (natChallengeReplyOf (some o) t).portUenc = some o.portUenc := ⟨rfl, rfl⟩

@[req "REQ-24229-K.2.2.2.2-035" "REQ-24229-K.2.2.2.2-036"]
theorem protected_reply_lifetime (o : OldAssociation) (t : Nat) :
    (natChallengeReplyOf (some o) t).lifetime = t ∧
      (natChallengeReplyOf (some o) t).overOld = true := ⟨rfl, rfl⟩

/-! ## P-CSCF requests (annexes K.2.2.3 and K.2.2.5) -/

/-- A request towards the UE goes over a flow of the flow set denoted for it. -/
def flowOfSet (flows : List (Nat × Nat)) (set : Nat) : Option Nat := flows.lookup set

/-- Signalling of a dialog created over a flow set stays on a flow of that set. -/
@[req "REQ-24229-K.2.2.3.1.1-001" "REQ-24229-K.2.2.5.2-001"]
theorem flow_of_own_set (s f : Nat) : flowOfSet [(s, f)] s = some f := by simp [flowOfSet]

@[req "REQ-24229-K.2.2.3.2.3-001" "REQ-24229-K.2.2.3.2.3-002" "REQ-24229-K.2.2.3.2.5-001"
  "REQ-24229-K.2.2.3.2.5-002"]
theorem flow_of_denoted_set (flows : List (Nat × Nat)) (s f : Nat) :
    flowOfSet ((s, f) :: flows) s = some f := by
  simp [flowOfSet]

/-- A flow of another set is never chosen. -/
@[req "REQ-24229-K.2.2.3.2.7-001" "REQ-24229-K.2.2.3.2.7-002" "REQ-24229-K.2.2.3.2.9-001"
  "REQ-24229-K.2.2.3.2.9-002"]
theorem flow_from_set (flows : List (Nat × Nat)) (s f : Nat)
    (h : flowOfSet flows s = some f) : (s, f) ∈ flows := by
  induction flows with
  | nil => simp [flowOfSet] at h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    simp only [flowOfSet, List.lookup_cons] at h
    split at h
    · rename_i hk
      simp only [beq_iff_eq] at hk
      cases h
      simp [hk]
    · exact List.mem_cons_of_mem _ (ih h)

/-- The emergency URN placed in the Request-URI is the one received or deduced from it. -/
def outboundEmergencyUri (received : String) (deduced : String) (isUrn : Bool) : String :=
  if isUrn then received else deduced

@[req "REQ-24229-K.2.2.5.3-001" "REQ-24229-K.2.2.5.3-002" "REQ-24229-K.2.2.5.3-003"]
theorem emergencyUri_choice (r d : String) (u : Bool) :
    outboundEmergencyUri r d u = r ∨ outboundEmergencyUri r d u = d := by
  cases u
  · exact .inr rfl
  · exact .inl rfl

/-- The same rule applies when the UE did not mark the request as an emergency. -/
@[req "REQ-24229-K.2.2.5.4-001" "REQ-24229-K.2.2.5.4-002" "REQ-24229-K.2.2.5.4-003"]
theorem emergencyUri_received (r d : String) : outboundEmergencyUri r d true = r := rfl

/-! ## Media keep-alives and ICE (annex K.5) -/

/-- A UE without STUN sends an empty RTP packet of payload type 20, or another unused static
type when 20 has been negotiated. -/
def mediaKeepalivePayload (negotiated : List Nat) (unused : List Nat) : Option Nat :=
  if !negotiated.contains 20 then some 20
  else unused.find? fun p => !negotiated.contains p

@[req "REQ-24229-K.5.2.1-001" "REQ-24229-K.5.2.1-002"]
theorem keepalive_type_20 (n u : List Nat) (h : n.contains 20 = false) :
    mediaKeepalivePayload n u = some 20 := by
  simp only [mediaKeepalivePayload, h, Bool.not_false, ite_true]

@[req "REQ-24229-K.5.2.1-003"]
theorem keepalive_type_unused (n u : List Nat) (p : Nat) (h : n.contains 20 = true)
    (hp : mediaKeepalivePayload n u = some p) : p ∈ u ∧ n.contains p = false := by
  simp only [mediaKeepalivePayload, h, Bool.not_true, Bool.false_eq_true, ite_false] at hp
  exact ⟨List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp⟩

/-- The keep-alive packet keeps the SSRC and timestamp of the negotiated stream. -/
@[req "REQ-24229-K.5.2.1-004"]
def keepalivePacket (ssrc timestamp : Nat) : Nat × Nat × List UInt8 := (ssrc, timestamp, [])

/-- Candidate types, from the least preferred to the most preferred. -/
inductive IceCandidateKind where
  | relayed
  | stun
  | local_
  deriving DecidableEq, Repr

def IceCandidateKind.preference : IceCandidateKind → Nat
  | .relayed => 0
  | .stun => 1
  | .local_ => 2

@[req "REQ-24229-K.5.2.2-003" "REQ-24229-K.5.2.3-003"]
theorem candidate_order :
    IceCandidateKind.relayed.preference < IceCandidateKind.stun.preference ∧
    IceCandidateKind.stun.preference < IceCandidateKind.local_.preference := by decide

/-- IPv6 candidates may get the higher local preference by operator policy. -/
@[req "REQ-24229-K.5.2.2-004" "REQ-24229-K.5.2.3-012"]
def localPreference (preferV6 isV6 : Bool) : Nat := if preferV6 && isV6 then 1 else 0

/-- The roles an ICE capable UE implements. -/
inductive IceRole where
  | iceAgent
  | stunAgent
  | turnClient
  deriving DecidableEq, Repr

@[req "REQ-24229-K.5.2.2-001" "REQ-24229-K.5.2.2-002" "REQ-24229-K.5.2.3-001"
  "REQ-24229-K.5.2.3-002"]
def iceRoles : List IceRole := [.iceAgent, .stunAgent, .turnClient]

/-- The initial address in the m and c lines of the SDP. -/
def initialMediaAddress (turn stun : Option String) (local_ : String) : String :=
  turn.getD (stun.getD local_)

/-- A TURN address is used when a TURN server is available. -/
@[req "REQ-24229-K.5.2.2-005" "REQ-24229-K.5.2.3-004"]
theorem turn_preferred (t : String) (s : Option String) (l : String) :
    initialMediaAddress (some t) s l = t := rfl

@[req "REQ-24229-K.5.2.2-006" "REQ-24229-K.5.2.3-005"]
theorem stun_without_turn (s l : String) : initialMediaAddress none (some s) l = s := rfl

/-- On receiving candidates the UE checks each of them as a STUN client, whether or not it
gathers candidates itself. -/
@[req "REQ-24229-K.5.2.2-007" "REQ-24229-K.5.2.2-008" "REQ-24229-K.5.2.3-006"
  "REQ-24229-K.5.2.3-007"]
def connectivityChecks (remoteCandidates : List String) : List (IceRole × String) :=
  remoteCandidates.map (IceRole.stunAgent, ·)

/-- Media is sent on a pair whose check succeeded. -/
@[req "REQ-24229-K.5.2.2-009" "REQ-24229-K.5.2.3-008"]
def mediaPair (checked : List (String × Bool)) : Option String :=
  (checked.find? (·.2)).map (·.1)

def answerMediaAddress (turn stun : Option String) (local_ : String) : String :=
  initialMediaAddress turn stun local_

/-- The terminating UE behind a NAT answers with a reachable address and lists it as a
candidate. -/
def answerCandidates (turn stun : Option String) (local_ : String) : List String :=
  answerMediaAddress turn stun local_ ::
    (match turn, stun with
     | some _, some s => [s]
     | _, _ => [])

@[req "REQ-24229-K.5.2.3-009" "REQ-24229-K.5.2.3-010"]
theorem answer_reachable (s l : String) :
    (answerCandidates none (some s) l).head? = some (answerMediaAddress none (some s) l) := rfl

@[req "REQ-24229-K.5.2.3-011"]
theorem answer_adds_public (t s l : String) : s ∈ answerCandidates (some t) (some s) l := by
  simp [answerCandidates]

end FiveGLean.TS24229
