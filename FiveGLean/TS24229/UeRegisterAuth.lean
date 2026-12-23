/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.UeRegister

/-!
# TS 24.229 clauses 5.1.1.2.2 to 5.1.1.2.6: registration per security mechanism

Each security mechanism adds header fields to the REGISTER request of clause 5.1.1.2.1 and
states what the UE does on the 200 (OK) and on a 401 (Unauthorized) response. The IPsec and TLS
algorithms themselves are TS 33.203 and are only announced here.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- The Authorization header field with empty nonce and response, as sent before any
challenge. -/
@[req "REQ-24229-5.1.1.2.2-002" "REQ-24229-5.1.1.2.2-003" "REQ-24229-5.1.1.2.2-004"]
def emptyAuthorization (ids : Identities) : Header :=
  { name := "Authorization", value := "Digest",
    params := [pv "username" ids.privateId, pv "realm" ids.homeDomain,
      pv "uri" ("sip:" ++ ids.homeDomain), pv "nonce" "", pv "response" ""] }

/-- The signalling plane mechanism the UE names in Security-Client, if any. -/
@[req "REQ-24229-5.1.1.2.2-008" "REQ-24229-5.1.1.2.4-003" "REQ-24229-5.1.1.2.4-005"
  "REQ-24229-5.1.1.2.6-003"]
def signallingMechanism : SecurityScheme → Option String
  | .imsAka => some "ipsec-3gpp"
  | .sipDigestTls => some "tls"
  | _ => none

def securityClientSignalling (s : SecurityScheme) : List Header :=
  (signallingMechanism s).toList.map (hdr "Security-Client")

/-- The Authorization header field of each mechanism. -/
@[req "REQ-24229-5.1.1.2.2-001" "REQ-24229-5.1.1.2.3-001" "REQ-24229-5.1.1.2.4-002"
  "REQ-24229-5.1.1.2.6-002"]
def authorizationFor (s : SecurityScheme) (ids : Identities) : List Header :=
  match s with
  | .imsAka | .sipDigestNoTls | .sipDigestTls => [emptyAuthorization ids]
  | .nassBundled =>
    [{ name := "Authorization", value := "Digest", params := [pv "username" ids.privateId] }]
  | .gprsBundled => []

/-- Port information added to Contact and Via. -/
structure Ports where
  /-- Port where the UE expects subsequent requests. -/
  contact : Nat
  /-- Port where the UE expects responses. -/
  via : Nat
  deriving DecidableEq, Repr

/-- With IPsec the protected server port goes in both header fields, but only when the request
is protected by a security association; SIP digest without TLS and GPRS-IMS-Bundled use an
unprotected port. -/
@[req "REQ-24229-5.1.1.2.3-007" "REQ-24229-5.1.1.2.3-008" "REQ-24229-5.1.1.2.6-006"
  "REQ-24229-5.1.1.2.6-007"]
def registerPorts (s : SecurityScheme) (protectedServer unprotected : Nat)
    (protectedRequest : Bool) : Option Ports :=
  match s with
  | .imsAka => if protectedRequest then some ⟨protectedServer, protectedServer⟩ else none
  | .sipDigestNoTls | .gprsBundled => some ⟨unprotected, unprotected⟩
  | .sipDigestTls | .nassBundled => none

/-- The complete REGISTER request for a security mechanism. GPRS-IMS-Bundled registers the
temporary public user identity of TS 23.003. -/
@[req "REQ-24229-5.1.1.2.4-001" "REQ-24229-5.1.1.2.5-001" "REQ-24229-5.1.1.2.6-001"
  "REQ-24229-5.1.1.2.6-004"]
def buildSecureRegister (c : UeConfig) (ids : Identities) (impu temporary : String)
    (protectedSession : Bool) : Msg :=
  let impu := if c.scheme = .gprsBundled then temporary else impu
  (buildRegister c ids impu protectedSession).add
    (authorizationFor c.scheme ids ++ securityClientSignalling c.scheme)

/-- Capabilities a UE supporting a mechanism must have: the mechanisms of TS 33.203 and, with
IMS AKA, two pairs of security associations. -/
structure SecuritySupport where
  saPairs : Nat
  ipsec3gpp : Bool
  ipsecAlgorithms : Bool
  tls : Bool
  tlsCiphersuites : Bool
  deriving DecidableEq, Repr

/-- Whether the support declared matches what the mechanism requires. -/
@[req "REQ-24229-5.1.1.2.2-007" "REQ-24229-5.1.1.2.2-009" "REQ-24229-5.1.1.2.4-004"
  "REQ-24229-5.1.1.2.4-006"]
def supportsMechanism (s : SecurityScheme) (u : SecuritySupport) : Bool :=
  match s with
  | .imsAka => decide (2 ≤ u.saPairs) && u.ipsec3gpp && u.ipsecAlgorithms
  | .sipDigestTls => u.tls && u.tlsCiphersuites
  | _ => true

/-- The unidirectional flows of a bidirectional flow over UDP (RFC 5626): the first carries
what the UE sends, the second what it receives. -/
@[req "REQ-24229-5.1.1.2.2-012" "REQ-24229-5.1.1.2.2-013" "REQ-24229-5.1.1.2.2-014"
  "REQ-24229-5.1.1.2.2-015"]
def udpFlowPorts (ueClient ueServer pcscfClient pcscfServer : Nat) :
    (Nat × Nat) × (Nat × Nat) :=
  ((ueClient, pcscfServer), (pcscfClient, ueServer))

/-- The single TCP connection, established by the UE from its protected client port to the
P-CSCF's protected server port. -/
@[req "REQ-24229-5.1.1.2.2-016" "REQ-24229-5.1.1.2.2-017"]
def tcpFlowPorts (ueClient pcscfServer : Nat) : Nat × Nat := (ueClient, pcscfServer)

/-- After a 200 (OK) the association or TLS session lives as long as the longer of the old
lifetime and the registration expiry plus 30 seconds. -/
@[req "REQ-24229-5.1.1.2.2-018" "REQ-24229-5.1.1.2.4-008" "REQ-24229-5.1.1.2.2-010"
  "REQ-24229-5.1.1.2.4-007"]
def sessionLifetime (previous : Option Nat) (registration : Nat) : Nat :=
  max (previous.getD 0) (registration + 30)

/-- The bidirectional flow of RFC 5626 is used when the 200 (OK) confirms "outbound" for a
request that asked for it. -/
@[req "REQ-24229-5.1.1.2.2-011"]
def usesOutboundFlow (request response : Msg) : Bool :=
  ((request.header? "Contact").any fun h => h.hasParam "+sip.instance" && h.hasParam "reg-id")
    && request.hasValue "Supported" "outbound" && response.hasValue "Require" "outbound"

/-- The clause that handles a 401 (Unauthorized) response to a REGISTER. -/
inductive ChallengeClause where
  | c51151 | c51154 | c51156
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.1.2.2-019" "REQ-24229-5.1.1.2.3-010" "REQ-24229-5.1.1.2.4-010"]
def challengeClause : SecurityScheme → Option ChallengeClause
  | .imsAka => some .c51151
  | .sipDigestNoTls => some .c51154
  | .sipDigestTls => some .c51156
  | _ => none

/-- Before any challenge the nonce and response are empty. -/
@[req "REQ-24229-5.1.1.2.2-005" "REQ-24229-5.1.1.2.2-006" "REQ-24229-5.1.1.2.3-005"
  "REQ-24229-5.1.1.2.3-006"]
theorem emptyAuthorization_unchallenged (ids : Identities) :
    (emptyAuthorization ids).paramValue? "nonce" = some "" ∧
      (emptyAuthorization ids).paramValue? "response" = some "" := ⟨rfl, rfl⟩

/-- SIP digest names the private identity, the home domain as realm and its SIP URI. -/
@[req "REQ-24229-5.1.1.2.3-002" "REQ-24229-5.1.1.2.3-003" "REQ-24229-5.1.1.2.3-004"
  "REQ-24229-5.1.1.2.3-009"]
theorem digest_authorization (ids : Identities) :
    ∀ h ∈ authorizationFor .sipDigestNoTls ids,
      h.paramValue? "username" = some ids.privateId ∧
      h.paramValue? "realm" = some ids.homeDomain ∧
      h.paramValue? "uri" = some ("sip:" ++ ids.homeDomain) := by
  intro h hh
  simp only [authorizationFor, List.mem_singleton] at hh
  subst hh
  exact ⟨rfl, rfl, rfl⟩

/-- With NASS-IMS bundled authentication the Authorization header field only names the
private user identity. -/
@[req "REQ-24229-5.1.1.2.5-002"]
theorem nass_authorization (ids : Identities) :
    ∀ h ∈ authorizationFor .nassBundled ids,
      h.params = [pv "username" ids.privateId] := by
  intro h hh
  simp only [authorizationFor, List.mem_singleton] at hh
  subst hh
  rfl

/-- A TLS UE supports the ciphersuites of TS 33.203. -/
@[req "REQ-24229-5.1.1.2.4-009"]
theorem tls_needs_ciphersuites (u : SecuritySupport)
    (h : supportsMechanism .sipDigestTls u = true) : u.tlsCiphersuites = true := by
  simp [supportsMechanism] at h
  exact h.2

/-- With GPRS-IMS-Bundled authentication From and To carry the temporary identity. -/
@[req "REQ-24229-5.1.1.2.6-005"]
theorem gprs_uses_temporary (c : UeConfig) (ids : Identities) (impu t : String) (p : Bool)
    (h : c.scheme = .gprsBundled) :
    (buildSecureRegister c ids impu t p).values "To" =
      (buildRegister c ids t p).values "To" := by
  simp [buildSecureRegister, h, Msg.add, Msg.values, Msg.all, authorizationFor,
    securityClientSignalling, signallingMechanism]

/-- The registration lifetime is always covered by the session lifetime. -/
theorem sessionLifetime_covers (p : Option Nat) (r : Nat) : r + 30 ≤ sessionLifetime p r :=
  Nat.le_max_right _ _

/-- An existing, longer lifetime is not shortened. -/
theorem sessionLifetime_ge_previous (p r : Nat) : p ≤ sessionLifetime (some p) r := by
  simp [sessionLifetime, Nat.le_max_left]

/-- Without TLS, a digest registration carries no signalling plane security mechanism. -/
theorem digestNoTls_omits_signalling (c : UeConfig) (ids : Identities) (impu t : String)
    (p : Bool) (h : c.scheme = .sipDigestNoTls) :
    omitsSignallingSecurity (buildSecureRegister c ids impu t p) = true := by
  have hmedia : (securityClientMedia c).all (fun h =>
      !(["Security-Client", "Security-Verify", "Security-Server"].contains h.name) ||
        h.hasParam "mediasec") = true := by
    simp [securityClientMedia, Header.hasParam, Header.param?, flag]
  have hgin : (ginHeaders c).all (fun h =>
      !(["Security-Client", "Security-Verify", "Security-Server"].contains h.name) ||
        h.hasParam "mediasec") = true := by
    unfold ginHeaders
    split <;> simp [hdr]
  have hacc : (match c.accessInfo with
      | some a => if p = true then [hdr "P-Access-Network-Info" a] else []
      | none => []).all (fun h =>
      !(["Security-Client", "Security-Verify", "Security-Server"].contains h.name) ||
        h.hasParam "mediasec") = true := by
    split
    · split <;> simp [hdr]
    · rfl
  simp only [omitsSignallingSecurity, buildSecureRegister, h, Msg.add, buildRegister,
    authorizationFor, securityClientSignalling, signallingMechanism, Option.toList_none,
    List.map_nil, List.append_nil, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, hacc⟩, hmedia⟩, hgin⟩, ?_⟩
  · simp [hdr, contactHeader, viaHeader]
  · simp [hdr]
  · simp [emptyAuthorization]

#guard sessionLifetime (some 100) 600 = 630
#guard authorizationFor .gprsBundled exampleIds = []
#guard (securityClientSignalling .imsAka).map (·.value) = ["ipsec-3gpp"]

/-- A protected REGISTER with IMS AKA carries the protected server port in Contact and Via. -/
@[req "REQ-24229-5.1.1.2.2-020" "REQ-24229-5.1.1.2.2-021"]
theorem register_protected_ports (ps u : Nat) :
    registerPorts .imsAka ps u true = some ⟨ps, ps⟩ := rfl

/-- And offers "ipsec-3gpp" in Security-Client (syntax of annex H of TS 33.203). -/
@[req "REQ-24229-5.1.1.2.2-022" "REQ-24229-5.1.1.2.2-023"]
theorem register_security_client :
    securityClientSignalling .imsAka = [hdr "Security-Client" "ipsec-3gpp"] := rfl

end FiveGLean.TS24229
