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

/-! ## Registration with outbound (annex K.2.1.2) -/

/-- The registration Contact holds a private address, the instance ID and the reg-id; the Via
carries the private address and "rport" over UDP. -/
structure OutboundRegister where
  contactHost : String
  sipInstance : Bool := true
  regId : Nat
  viaHost : String
  rport : Bool
  deriving DecidableEq, Repr

@[req "REQ-24229-K.2.1.2.2.1-001" "REQ-24229-K.2.1.2.2.1-002"
  "REQ-24229-K.2.1.2.2.1-003" "REQ-24229-K.2.1.2.2.1-004"]
def outboundRegister (privateIp : String) (regId : Nat) (udp : Bool) : OutboundRegister :=
  { contactHost := privateIp, regId := regId, viaHost := privateIp, rport := udp }

@[req "REQ-24229-K.2.1.2.2.1-005" "REQ-24229-K.2.1.2.2.1-006"
  "REQ-24229-K.2.1.2.2.1-007"]
theorem udp_asks_rport (ip : String) (n : Nat) : (outboundRegister ip n true).rport = true := rfl

/-- The 401 reveals a NAT by comparing "received" with the sent-by value; behind a NAT the
security mechanism must be TLS or UDP encapsulated IPsec. -/
@[req "REQ-24229-K.2.1.2.2.1-008" "REQ-24229-K.2.1.2.2.1-009"
  "REQ-24229-K.2.1.2.2.1-010" "REQ-24229-K.2.1.2.2.1-011"]
def outboundOnChallenge (received sentBy mechanism mode : String) : NatChallengeAction :=
  if received == sentBy then .plainProcedures
  else if mechanism == "tls" || (mechanism == "ipsec-3gpp" && mode == "UDP-enc-tun") then
    .storePublicIp received
  else .abort

@[req "REQ-24229-K.2.1.2.2.1-012" "REQ-24229-K.2.1.2.2.1-013"]
theorem tls_behind_nat (a b m : String) (h : a ≠ b) :
    outboundOnChallenge a b "tls" m = .storePublicIp a := by
  simp [outboundOnChallenge, h]

/-- The P-CSCF supports outbound when the 200 (OK) requires it or says so otherwise. -/
@[req "REQ-24229-K.2.1.2.2.1-014" "REQ-24229-K.2.1.2.2.1-015"
  "REQ-24229-K.2.1.2.2.1-016" "REQ-24229-K.2.1.2.2.1-017"]
def startsKeepalive (requireOutbound configured pathHasOb : Bool) : Bool :=
  requireOutbound || configured || pathHasOb

theorem required_outbound_starts (c p : Bool) : startsKeepalive true c p = true := rfl

/-- With IMS AKA a protected UDP Via carries the public address and the protected server
port. -/
@[req "REQ-24229-K.2.1.2.2.2-001" "REQ-24229-K.2.1.2.2.2-002"
  "REQ-24229-K.2.1.2.2.2-003"]
def outboundProtectedSentBy (udp : Bool) (publicIp : String) (port : Nat) : String :=
  if udp then publicIp ++ ":" ++ toString port else publicIp

@[req "REQ-24229-K.2.1.2.2.2-004" "REQ-24229-K.2.1.2.2.2-005"
  "REQ-24229-K.2.1.2.2.2-006"]
def outboundSecurityClient : NatSecurityClient := natSecurityClient

@[req "REQ-24229-K.2.1.2.2.2-007" "REQ-24229-K.2.1.2.2.2-008"
  "REQ-24229-K.2.1.2.2.2-009"]
theorem outbound_offers_udp_encap : "UDP-enc-tun" ∈ outboundSecurityClient.modes := by
  simp [outboundSecurityClient, natSecurityClient]

/-! ## Reregistration and flow failure (annexes K.2.1.2.4 and K.2.1.5) -/

/-- A reregistration reuses the instance ID and the reg-id of the first registration of the
flow, private address in Contact, public in Via. -/
@[req "REQ-24229-K.2.1.2.4.1-001" "REQ-24229-K.2.1.2.4.1-002"
  "REQ-24229-K.2.1.2.4.1-003" "REQ-24229-K.2.1.2.4.1-004"]
def outboundReregister (privateIp publicIp : String) (regId : Nat) (udp : Bool) :
    OutboundRegister :=
  { contactHost := privateIp, regId := regId, viaHost := publicIp, rport := udp }

@[req "REQ-24229-K.2.1.2.4.1-005" "REQ-24229-K.2.1.2.4.1-006"
  "REQ-24229-K.2.1.2.4.1-007" "REQ-24229-K.2.1.2.4.1-008"]
theorem reregister_keeps_reg_id (a b : String) (n : Nat) (u : Bool) :
    (outboundReregister a b n u).regId = n ∧ (outboundReregister a b n u).viaHost = b :=
  ⟨rfl, rfl⟩

@[req "REQ-24229-K.2.1.2.4.1-009"]
def outboundMayUseFqdn (resolvesTo publicIp : String) : Bool := mayUseFqdn resolvesTo publicIp

/-- On expiry of timer F the UE stops the dialogs, releases media bearers and forms a new
flow. -/
@[req "REQ-24229-K.2.1.2.4.1-010" "REQ-24229-K.2.1.2.4.1-011"
  "REQ-24229-K.2.1.2.4.1-012" "REQ-24229-K.2.1.2.4.1-013"]
def onTimerFExpiry : List String :=
  ["stop-dialogs", "release-media-bearers", "form-new-flow"]

theorem expiry_forms_new_flow : "form-new-flow" ∈ onTimerFExpiry := by simp [onTimerFExpiry]

/-! ### Authentication (annexes K.2.1.2.5 and K.2.1.2.5A) -/

/-- The credentials computed for the challenge follow the algorithm. -/
inductive ResponseScheme where
  | aka
  | sipDigest
  deriving DecidableEq, Repr

@[req "REQ-24229-K.2.1.2.5.1-001" "REQ-24229-K.2.1.2.5.1-002"
  "REQ-24229-K.2.1.2.5.1-003" "REQ-24229-K.2.1.2.5.1-004"]
def responseScheme (algorithm : String) : Option ResponseScheme :=
  if algorithm == "AKAv1-MD5" || algorithm == "AKAv2-SHA-256" then some .aka
  else if algorithm == "MD5" || algorithm == "SHA-256" then some .sipDigest
  else none

#guard responseScheme "AKAv2-SHA-256" = some .aka
#guard responseScheme "SHA-256" = some .sipDigest

@[req "REQ-24229-K.2.1.2.5.1-005" "REQ-24229-K.2.1.2.5.1-006"
  "REQ-24229-K.2.1.2.5.1-007" "REQ-24229-K.2.1.2.5.1-008"]
def outboundAnswer (callId client server : String) : NatChallengeAnswer :=
  natChallengeAnswer callId client server

@[req "REQ-24229-K.2.1.2.5.1-009" "REQ-24229-K.2.1.2.5.1-010"
  "REQ-24229-K.2.1.2.5.1-011"]
def outboundOnFailedAnswer (status : Option Nat) (oldSetActive : Bool) : List String :=
  onFailedAnswer status oldSetActive

/-- SIP digest without TLS: a 403 fails the registration; with TLS a new initial REGISTER
follows once the session is gone. -/
@[req "REQ-24229-K.2.1.2.5.5-001" "REQ-24229-K.2.1.2.5.5-002"]
def onDigestForbidden (withTls sessionActive : Bool) : List String :=
  "registration-failed" :: (if withTls && !sessionActive then ["initial-register"] else [])

@[req "REQ-24229-K.2.1.2.5A-001" "REQ-24229-K.2.1.2.5A-002"
  "REQ-24229-K.2.1.2.5A-003"]
def outboundOnReauth (required : Bool) : Option String :=
  if required then some "reregister" else none

/-! ### Deregistration (annexes K.2.1.2.6 and K.2.1.2.7) -/

@[req "REQ-24229-K.2.1.2.6.1-001" "REQ-24229-K.2.1.2.6.1-002"
  "REQ-24229-K.2.1.2.6.1-003" "REQ-24229-K.2.1.2.6.1-004"]
def outboundDeregisterContact (star : Bool) (uris : List String) : List String :=
  natDeregisterContact star uris

@[req "REQ-24229-K.2.1.2.6.1-005" "REQ-24229-K.2.1.2.6.1-006"
  "REQ-24229-K.2.1.2.6.1-007" "REQ-24229-K.2.1.2.6.1-008"]
def outboundDeregisterViaRport (udp : Bool) : Bool := udp

@[req "REQ-24229-K.2.1.2.6.1-009"]
def outboundDeregisterFqdn (resolvesTo publicIp : String) : Bool :=
  mayUseFqdn resolvesTo publicIp

@[req "REQ-24229-K.2.1.2.7-001" "REQ-24229-K.2.1.2.7-002"
  "REQ-24229-K.2.1.2.7-003"]
def outboundOnRegistrationEvent (event : String) : List String := natOnRegistrationEvent event

/-! ## UE requests (annex K.2.1.4) -/

/-- Via carries the public address (protected server port over UDP, "rport"); a dialog
Contact adds the instance ID and "ob". -/
structure OutboundContact where
  host : String
  sipInstance : Bool := true
  ob : Bool := true
  deriving DecidableEq, Repr

@[req "REQ-24229-K.2.1.4.1-001" "REQ-24229-K.2.1.4.1-002"
  "REQ-24229-K.2.1.4.1-003" "REQ-24229-K.2.1.4.1-004"]
def outboundSentBy (udp : Bool) (publicIp : String) (port : Nat) : String × Bool :=
  (outboundProtectedSentBy udp publicIp port, udp)

@[req "REQ-24229-K.2.1.4.1-005" "REQ-24229-K.2.1.4.1-006"
  "REQ-24229-K.2.1.4.1-007" "REQ-24229-K.2.1.4.1-008"]
def outboundContact (gruu : Option String) (publicIp : String) (port : Nat) : OutboundContact :=
  { host := gruu.getD (publicIp ++ ":" ++ toString port) }

@[req "REQ-24229-K.2.1.4.1-009" "REQ-24229-K.2.1.4.1-010"
  "REQ-24229-K.2.1.4.1-011"]
theorem contact_has_instance_and_ob (g : Option String) (ip : String) (p : Nat) :
    (outboundContact g ip p).sipInstance = true ∧ (outboundContact g ip p).ob = true :=
  ⟨rfl, rfl⟩

@[req "REQ-24229-K.2.1.4.2-001" "REQ-24229-K.2.1.4.2-002"
  "REQ-24229-K.2.1.4.2-003" "REQ-24229-K.2.1.4.2-004"]
def outboundTerminatingDiscards (integrityProtected inRegistration : Bool) : Bool :=
  natDiscards integrityProtected inRegistration

/-! ## Maintaining flows (annex K.2.1.5) -/

/-- The keep-alive of a flow: STUN over connectionless transport, CRLF over connections,
none with UDP encapsulated IPsec or without a NAT. -/
inductive Keepalive where
  | stun
  | crlf
  | none_
  deriving DecidableEq, Repr

@[req "REQ-24229-K.2.1.5-001" "REQ-24229-K.2.1.5-002"
  "REQ-24229-K.2.1.5-003" "REQ-24229-K.2.1.5-005"]
def flowKeepalive (connectionOriented udpEncapIpsec natKnownAbsent : Bool) : Keepalive :=
  if natKnownAbsent || udpEncapIpsec then .none_
  else if connectionOriented then .crlf else .stun

@[req "REQ-24229-K.2.1.5-006"]
theorem no_nat_no_keepalive (c u : Bool) : flowKeepalive c u true = .none_ := rfl

/-- A missing reply or a new public address invalidates the flow and its security
associations; the UE registers anew. -/
@[req "REQ-24229-K.2.1.5-004"]
def onFlowCheck (replied addressChanged : Bool) : List String :=
  if !replied || addressChanged then ["drop-flow", "drop-sa", "initial-register"] else []

/-! ## Emergency (annex K.2.1.6) -/

@[req "REQ-24229-K.2.1.6.1-001"]
def samePortUnprotected (send receive : Nat) : Bool := send == receive

/-- Emergency registration, reregistration, authentication and sessions reuse annexes
K.2.1.2 and K.2.1.4. -/
@[req "REQ-24229-K.2.1.6.2-001" "REQ-24229-K.2.1.6.4-001"
  "REQ-24229-K.2.1.6.5-001"]
def emergencyRegistrationClauses : List String := ["K.2.1.2.2", "K.2.1.2.4", "K.2.1.2.5"]

@[req "REQ-24229-K.2.1.6.8.3-001" "REQ-24229-K.2.1.6.8.4-001"]
def emergencySessionClauses : List String := ["K.2.1.4", "5.1.3", "5.1.4"]

/-! ## P-CSCF (annex K.2.2) -/

@[req "REQ-24229-K.2.2.2.2-001" "REQ-24229-K.2.2.2.2-002"
  "REQ-24229-K.2.2.2.2-003"]
def outboundUnprotected (required hasSecurityClient udpEncTun : Bool) (sentBy source : String) :
    NatRegisterAction :=
  if required && !hasSecurityClient then .reject 400
  else if !udpEncTun && sentBy != source then .silentlyDrop
  else .forward false

theorem missing_security_client (e : Bool) (a b : String) :
    outboundUnprotected true false e a b = .reject 400 := rfl

@[req "REQ-24229-K.2.2.2.2-004" "REQ-24229-K.2.2.2.2-005"
  "REQ-24229-K.2.2.2.2-006" "REQ-24229-K.2.2.2.2-007"]
def outboundProtected (r : ProtectedRegister) : NatRegisterAction := pcscfProtected r

@[req "REQ-24229-K.2.2.2.2-008" "REQ-24229-K.2.2.2.2-009"
  "REQ-24229-K.2.2.2.2-010" "REQ-24229-K.2.2.2.2-011"]
theorem outbound_mismatch (r : ProtectedRegister) (v c : String) (h : r.temporarySa = true)
    (hv : r.securityVerify = some v) (hc : r.securityClient = some c) (hne : v ≠ r.sentServer) :
    outboundProtected r = .reject 400 := mismatch_is_rejected r v c h hv hc hne

@[req "REQ-24229-K.2.2.2.2-012" "REQ-24229-K.2.2.2.2-025"
  "REQ-24229-K.2.2.2.2-037" "REQ-24229-K.2.2.2.2-038"]
def outboundUsesUdpEncapsulation (natDetected udpEncTunIndicated oldSaUdpEncap : Bool)
    (toUnprotected : Bool) : Bool :=
  natDetected && (if toUnprotected then udpEncTunIndicated else oldSaUdpEncap)

@[req "REQ-24229-K.2.2.2.2-039"]
theorem without_nat_plain (e o u : Bool) : outboundUsesUdpEncapsulation false e o u = false := rfl

@[req "REQ-24229-K.2.2.2.2-015" "REQ-24229-K.2.2.2.2-016"
  "REQ-24229-K.2.2.2.2-018" "REQ-24229-K.2.2.2.2-019"]
def outboundChallengeSteps : List String := challengeSteps

@[req "REQ-24229-K.2.2.2.2-021" "REQ-24229-K.2.2.2.2-023"
  "REQ-24229-K.2.2.2.2-024" "REQ-24229-K.2.2.2.2-026"]
def outboundChallengeReply (toUnprotected : Bool) (oldPort : Nat) : ChallengeReply :=
  challengeReply toUnprotected oldPort

@[req "REQ-24229-K.2.2.2.2-027" "REQ-24229-K.2.2.2.2-028"
  "REQ-24229-K.2.2.2.2-029" "REQ-24229-K.2.2.2.2-030"]
theorem outbound_reply_keeps_port (p : Nat) : (outboundChallengeReply false p).portUenc = some p :=
  rfl

@[req "REQ-24229-K.2.2.2.2-031" "REQ-24229-K.2.2.2.2-032"
  "REQ-24229-K.2.2.2.2-033" "REQ-24229-K.2.2.2.2-034"]
theorem outbound_reply_mode (b : Bool) (p : Nat) :
    (outboundChallengeReply b p).modes = ["UDP-enc-tun"] := by cases b <;> rfl

@[req "REQ-24229-K.2.2.2.2-035" "REQ-24229-K.2.2.2.2-036"]
def outboundReplyTarget (udp : Bool) (received : String) (rport : Option Nat) :
    String × Option Nat := (received, if udp then rport else none)

@[req "REQ-24229-K.2.2.2.2-013" "REQ-24229-K.2.2.2.2-014" "REQ-24229-K.2.2.2.2-017" "REQ-24229-K.2.2.2.2-020"]
theorem challenge_strips_keys : "forward-without-ck-ik" ∈ outboundChallengeSteps :=
  challengeSteps_strip_keys

@[req "REQ-24229-K.2.2.2.2-022"]
theorem outbound_reply_unprotected (p : Nat) :
    (outboundChallengeReply true p).overOldSa = false := rfl

/-! ### Flows towards the UE (annexes K.2.2.3 and K.2.2.5) -/

/-- Signalling of a dialog stays on the flow set of the request that created it. -/
@[req "REQ-24229-K.2.2.3.1.1-001" "REQ-24229-K.2.2.5.2-001"]
def dialogFlowSet (creatingFlowSet : Nat) : Nat := creatingFlowSet

/-- A request towards the UE goes over a flow of the flow set denoted for it. -/
@[req "REQ-24229-K.2.2.3.2.3-001" "REQ-24229-K.2.2.3.2.3-002"
  "REQ-24229-K.2.2.3.2.5-001" "REQ-24229-K.2.2.3.2.5-002"]
def flowOfSet (flows : List (Nat × Nat)) (set : Nat) : Option Nat := flows.lookup set

@[req "REQ-24229-K.2.2.3.2.7-001" "REQ-24229-K.2.2.3.2.7-002"
  "REQ-24229-K.2.2.3.2.9-001" "REQ-24229-K.2.2.3.2.9-002"]
theorem flow_of_own_set (s f : Nat) : flowOfSet [(s, f)] s = some f := by simp [flowOfSet]

/-- The emergency URN placed in the Request-URI is the one received or deduced from it. -/
@[req "REQ-24229-K.2.2.5.3-001" "REQ-24229-K.2.2.5.3-002"
  "REQ-24229-K.2.2.5.3-003"]
def outboundEmergencyUri (received : String) (deduced : String) (isUrn : Bool) : String :=
  if isUrn then received else deduced

@[req "REQ-24229-K.2.2.5.4-001" "REQ-24229-K.2.2.5.4-002"
  "REQ-24229-K.2.2.5.4-003"]
def outboundNonEmergencyUri (received : String) (deduced : String) (isUrn : Bool) : String :=
  outboundEmergencyUri received deduced isUrn

/-! ## Media keep-alives and ICE (annex K.5) -/

/-- A UE without STUN sends an empty RTP packet of payload type 20, or another unused static
type when 20 has been negotiated, keeping SSRC and timestamp. -/
@[req "REQ-24229-K.5.2.1-001" "REQ-24229-K.5.2.1-002"
  "REQ-24229-K.5.2.1-003" "REQ-24229-K.5.2.1-004"]
def mediaKeepalivePayload (negotiated : List Nat) (unused : List Nat) : Option Nat :=
  if !negotiated.contains 20 then some 20
  else unused.find? fun p => !negotiated.contains p

#guard mediaKeepalivePayload [0, 8] [19, 72] = some 20
#guard mediaKeepalivePayload [20] [19, 72] = some 19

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

@[req "REQ-24229-K.5.2.2-001" "REQ-24229-K.5.2.2-002"
  "REQ-24229-K.5.2.2-003" "REQ-24229-K.5.2.2-004"]
theorem candidate_order :
    IceCandidateKind.relayed.preference < IceCandidateKind.stun.preference ∧
    IceCandidateKind.stun.preference < IceCandidateKind.local_.preference := by decide

/-- The initial address in the m and c lines: TURN when available, else STUN. -/
@[req "REQ-24229-K.5.2.2-005" "REQ-24229-K.5.2.2-006"]
def initialMediaAddress (turn stun : Option String) (local_ : String) : String :=
  turn.getD (stun.getD local_)

@[req "REQ-24229-K.5.2.2-007" "REQ-24229-K.5.2.2-008"
  "REQ-24229-K.5.2.2-009"]
theorem turn_preferred (t : String) (s : Option String) (l : String) :
    initialMediaAddress (some t) s l = t := rfl

@[req "REQ-24229-K.5.2.3-001" "REQ-24229-K.5.2.3-002"
  "REQ-24229-K.5.2.3-003"]
def answersWithIce (supports : Bool) : Bool := supports

@[req "REQ-24229-K.5.2.3-004" "REQ-24229-K.5.2.3-005"]
def answerMediaAddress (turn stun : Option String) (local_ : String) : String :=
  initialMediaAddress turn stun local_

/-- Behind a NAT the answer holds a STUN or TURN address; with TURN it also lists the server
reflexive candidate. -/
@[req "REQ-24229-K.5.2.3-006" "REQ-24229-K.5.2.3-007"
  "REQ-24229-K.5.2.3-008" "REQ-24229-K.5.2.3-009"]
def answerCandidates (turn stun : Option String) (local_ : String) : List String :=
  answerMediaAddress turn stun local_ ::
    (match turn, stun with
     | some _, some s => [s]
     | _, _ => [])

@[req "REQ-24229-K.5.2.3-010" "REQ-24229-K.5.2.3-011"]
theorem turn_adds_reflexive (t s l : String) :
    answerCandidates (some t) (some s) l = [t, s] := rfl

end FiveGLean.TS24229
