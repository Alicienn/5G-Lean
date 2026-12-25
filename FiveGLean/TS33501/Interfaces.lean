/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Interworking
import FiveGLean.TS29222.Security

/-!
# TS 33.501 clauses 9 and 12: protection of non-SBA interfaces and of the NEF

Each interface has a set of security mechanisms it must support and the
properties the transport must have. The theorems check that every mechanism
listed gives integrity, confidentiality and replay protection.
-/

namespace FiveGLean.TS33501

inductive Mechanism where
  | ipsecEspIkev2
  | dtls
  | tls
  deriving DecidableEq, Repr

structure Protection where
  integrity : Bool
  confidentiality : Bool
  antiReplay : Bool
  deriving DecidableEq, Repr

def Protection.full : Protection := ⟨true, true, true⟩

/-- The documents that profile a mechanism. -/
def profiles : Mechanism → List String
  | .ipsecEspIkev2 => ["RFC 4303", "TS 33.210", "TS 33.310"]
  | .dtls => ["RFC 6083", "TS 33.210 6.2", "TS 33.310 6.1.3a"]
  | .tls => ["TS 33.210 6.2", "TS 33.310 6.1.3a"]

inductive Interface where
  | n2 | n3 | xnC | xnU | diameterGtp | f1C | f1U | e1
  | internal5gc | interPlmnNotN32 | w5gan | nefAf
  /-- the user plane interface for location services (annex Q) -/
  | lcsUp
  /-- DNS between the UE and the (V-)EASDF (annex T) -/
  | ueEasdf
  /-- the interfaces of the messaging framework adaptor function (annex X) -/
  | mfaf
  deriving DecidableEq, Repr

/-- Mechanisms that must be supported on each interface. -/
@[req "REQ-33501-9.2-003" "REQ-33501-9.4-002" "REQ-33501-9.4-003"]
def mandatory : Interface → List Mechanism
  | .n2 | .xnC | .f1C | .e1 => [.ipsecEspIkev2, .dtls]
  | .n3 | .xnU | .f1U | .diameterGtp | .internal5gc | .interPlmnNotN32 | .w5gan => [.ipsecEspIkev2]
  | .nefAf => [.tls]
  | .lcsUp => [.tls]
  | .ueEasdf => [.tls]
  | .mfaf => [.tls]

/-- IPsec ESP with IKEv2 is mandatory on F1-U, F1-C and E1, and DTLS as well on F1-C and
E1. -/
@[req "REQ-33501-9.8.2-004"]
theorem f1_e1_mechanisms :
    .ipsecEspIkev2 ∈ mandatory .f1U ∧ .ipsecEspIkev2 ∈ mandatory .f1C ∧ .dtls ∈ mandatory .f1C ∧
      .ipsecEspIkev2 ∈ mandatory .e1 := by
  decide

@[req "REQ-33501-9.8.3-002"]
theorem e1_dtls : .dtls ∈ mandatory .e1 := by decide

/-- What the transport on an interface must provide. -/
def required (_ : Interface) : Protection := .full

/-- What each mechanism provides. -/
def Mechanism.gives : Mechanism → Protection
  | .ipsecEspIkev2 | .dtls | .tls => .full

/-- What a node implements on an interface: the mechanisms, and whether its IKEv2
authenticates with certificates. -/
structure InterfaceSupport where
  mechanisms : List Mechanism
  ikeCertificates : Bool
  deriving DecidableEq, Repr

/-- On F1, E1, the internal non-SBA interfaces and the interfaces between PLMNs other than
N32, IPsec ESP and IKEv2 with certificate-based authentication are supported; the mechanism
gives confidentiality, integrity and replay protection. -/
@[req "REQ-33501-9.8.2-001" "REQ-33501-9.8.2-002" "REQ-33501-9.8.3-001" "REQ-33501-9.9-003"]
def ipsecCertificatesSupported (i : Interface) (s : InterfaceSupport) : Bool :=
  if i == .f1U || i == .f1C || i == .e1 || i == .internal5gc || i == .interPlmnNotN32 then
    s.mechanisms.contains .ipsecEspIkev2 && s.ikeCertificates &&
      decide (Mechanism.ipsecEspIkev2.gives = .full)
  else true

#guard ipsecCertificatesSupported .f1U ⟨[.ipsecEspIkev2], true⟩
#guard !ipsecCertificatesSupported .e1 ⟨[.ipsecEspIkev2], false⟩
#guard !ipsecCertificatesSupported .internal5gc ⟨[.dtls], true⟩

/-- Where another protection, for example physical security, is in place, the NDS/IP
mechanism may be left unused on the interfaces of clauses 9.5 and 9.9. -/
def useMechanism (i : Interface) (otherwiseProtected : Bool) : List Mechanism :=
  if otherwiseProtected && (i == .diameterGtp || i == .internal5gc || i == .interPlmnNotN32)
  then [] else mandatory i

/-- On the DIAMETER and GTP interfaces the NDS/IP mechanism, IPsec ESP with IKEv2, is used unless
security is provided by other means, for example physical security. -/
@[req "REQ-33501-9.5-001"]
theorem diameter_gtp_protected_by_nds_ip (otherwiseProtected : Bool) :
    useMechanism .diameterGtp otherwiseProtected =
      if otherwiseProtected then [] else [.ipsecEspIkev2] := by
  cases otherwiseProtected <;> rfl

/-- On the non-SBA interfaces internal to the 5GC and between PLMNs (except N32), IPsec ESP with
IKEv2 is used unless security is provided by other means, for example physical security. -/
@[req "REQ-33501-9.9-004"]
theorem non_sba_ipsec_used_unless_otherwise_protected (i : Interface)
    (nonSba : i = .internal5gc ∨ i = .interPlmnNotN32) (otherwiseProtected : Bool) :
    useMechanism i otherwiseProtected =
      if otherwiseProtected then [] else [.ipsecEspIkev2] := by
  rcases nonSba with rfl | rfl <;> cases otherwiseProtected <;> rfl

/-- Without other means of security, a mechanism that gives integrity, confidentiality and
replay protection is in use on every interface. -/
theorem transport_protected (i : Interface) :
    useMechanism i false ≠ [] ∧ ∀ m ∈ useMechanism i false, m.gives = required i := by
  refine ⟨by cases i <;> decide, fun m _ => by cases m <;> rfl⟩

/-- On N3 a mechanism is in use, whatever other protection there is, and every mechanism in
use gives integrity, confidentiality and replay protection. -/
@[req "REQ-33501-9.3-001"]
theorem n3_user_plane_protected (otherwiseProtected : Bool) :
    useMechanism .n3 otherwiseProtected ≠ [] ∧
      ∀ m ∈ useMechanism .n3 otherwiseProtected,
        m.gives.integrity = true ∧ m.gives.confidentiality = true ∧ m.gives.antiReplay = true := by
  refine ⟨?_, fun m _ => by cases m <;> exact ⟨rfl, rfl, rfl⟩⟩
  cases otherwiseProtected <;> decide

/-- On Xn-C and Xn-U a mechanism is in use, whatever other protection there is, and every
mechanism in use gives integrity, confidentiality and replay protection. -/
@[req "REQ-33501-9.4-001"]
theorem xn_transport_protected (i : Interface) (xn : i = .xnC ∨ i = .xnU)
    (otherwiseProtected : Bool) :
    useMechanism i otherwiseProtected ≠ [] ∧
      ∀ m ∈ useMechanism i otherwiseProtected,
        m.gives.integrity = true ∧ m.gives.confidentiality = true ∧ m.gives.antiReplay = true := by
  refine ⟨?_, fun m _ => by cases m <;> exact ⟨rfl, rfl, rfl⟩⟩
  rcases xn with rfl | rfl <;> cases otherwiseProtected <;> decide

/-- On the non-SBA interfaces internal to the 5GC, such as N4 and N9, a mechanism is in use
when nothing else protects them, and it gives confidentiality, integrity and replay
protection. -/
@[req "REQ-33501-9.9-001"]
theorem internal_non_sba_interfaces_protected :
    useMechanism .internal5gc (otherwiseProtected := false) ≠ [] ∧
      ∀ m ∈ useMechanism .internal5gc (otherwiseProtected := false),
        m.gives.integrity = true ∧ m.gives.confidentiality = true ∧ m.gives.antiReplay = true := by
  refine ⟨by decide, fun m _ => by cases m <;> exact ⟨rfl, rfl, rfl⟩⟩

/-- On N2 a mechanism is in use, whatever other protection there is, and every mechanism in
use gives integrity, confidentiality and replay protection. -/
@[req "REQ-33501-9.2-001"]
theorem n2_control_plane_protected (otherwiseProtected : Bool) :
    useMechanism .n2 otherwiseProtected ≠ [] ∧
      ∀ m ∈ useMechanism .n2 otherwiseProtected,
        m.gives.integrity = true ∧ m.gives.confidentiality = true ∧ m.gives.antiReplay = true := by
  refine ⟨?_, fun m _ => by cases m <;> exact ⟨rfl, rfl, rfl⟩⟩
  cases otherwiseProtected <;> decide

/-- Unless security is provided otherwise, the mandatory mechanism is used. -/
theorem used_unless_otherwise_protected (i : Interface) : useMechanism i false = mandatory i := by
  cases i <;> decide

/-- On the roaming and interconnect interfaces between PLMNs, other than N32, a mechanism is
in use when nothing else protects them, and it gives confidentiality, integrity and replay
protection. -/
@[req "REQ-33501-9.9-002"]
theorem interconnect_interfaces_protected :
    useMechanism .interPlmnNotN32 (otherwiseProtected := false) ≠ [] ∧
      ∀ m ∈ useMechanism .interPlmnNotN32 (otherwiseProtected := false),
        m.gives.integrity = true ∧ m.gives.confidentiality = true ∧ m.gives.antiReplay = true := by
  refine ⟨by decide, fun m _ => by cases m <;> exact ⟨rfl, rfl, rfl⟩⟩

@[req "REQ-33501-5.9.2.3-002"]
theorem nef_af_uses_tls : mandatory .nefAf = [.tls] ∧ Mechanism.tls.gives = .full :=
  ⟨rfl, rfl⟩

/-- The NEF - AF interface uses TLS, which gives integrity, replay and confidentiality
protection. -/
@[req "REQ-33501-12.3-001"]
theorem nef_af_tls_gives_the_three_protections :
    mandatory .nefAf = [.tls] ∧ Mechanism.tls.gives.integrity = true ∧
      Mechanism.tls.gives.antiReplay = true ∧ Mechanism.tls.gives.confidentiality = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem air_side_never_skipped (p : Bool) : useMechanism .n2 p = mandatory .n2 := by
  cases p <;> decide

/-- A security gateway may end the tunnel on the core network or CU side. -/
def segAllowed : Interface → Bool
  | .xnC | .xnU | .nefAf => false
  | _ => true

/-- A security gateway may terminate the IPsec tunnel of N2 on the core network side. -/
@[req "REQ-33501-9.2-002"]
theorem n2_tunnel_may_end_on_seg : segAllowed .n2 = true := rfl

/-- A security gateway may terminate the IPsec tunnel of N3 on the core network side. -/
@[req "REQ-33501-9.3-002"]
theorem n3_tunnel_may_end_on_seg : segAllowed .n3 = true := rfl

/-- A security gateway may terminate the NDS/IP tunnels of the DIAMETER and GTP interfaces. -/
@[req "REQ-33501-9.5-004"]
theorem diameter_gtp_tunnel_may_end_on_seg : segAllowed .diameterGtp = true := rfl

/-- On the gNB-CU side a security gateway may terminate the IPsec tunnel of F1-C and F1-U. -/
@[req "REQ-33501-9.8.2-003"]
theorem f1_tunnel_may_end_on_seg : segAllowed .f1C = true ∧ segAllowed .f1U = true :=
  ⟨rfl, rfl⟩

/-- A security gateway may terminate the tunnels of the non-SBA interfaces internal to the
5GC and between PLMNs. -/
@[req "REQ-33501-9.9-005"]
theorem non_sba_tunnels_may_end_on_seg :
    segAllowed .internal5gc = true ∧ segAllowed .interPlmnNotN32 = true :=
  ⟨rfl, rfl⟩

@[req "REQ-33501-9.10-001" "REQ-33501-9.8.3-006"]
theorem seg_on_these : segAllowed .w5gan ∧ segAllowed .f1C ∧ segAllowed .e1 := by decide

/-- End entity certificate identities drive authentication and policy checks, and
mutual authentication uses DTLS and/or IKEv2. -/
structure PeerCheck where
  certificateIdentity : String
  chainValid : Bool
  deriving DecidableEq, Repr

@[req "REQ-33501-9.2-005" "REQ-33501-9.4-005" "REQ-33501-9.8.3-004"]
def acceptPeer (allowed : List String) (c : PeerCheck) : Bool :=
  c.chainValid && allowed.contains c.certificateIdentity

@[req "REQ-33501-9.8.2-006"]
def mutualAuthentication (allowedA allowedB : List String) (a b : PeerCheck) : Bool :=
  acceptPeer allowedB a && acceptPeer allowedA b

/-- The mechanisms with which the two ends of N2, Xn, F1-C and E1 authenticate each other. -/
def mutualAuthMechanisms : Interface → List Mechanism
  | .n2 | .xnC | .f1C | .e1 => [.dtls, .ipsecEspIkev2]
  | .xnU => [.ipsecEspIkev2]
  | _ => []

/-- Mutual authentication over one of these interfaces, with DTLS or IKEv2. -/
def mutualAuthOn (i : Interface) (m : Mechanism) (allowedA allowedB : List String)
    (a b : PeerCheck) : Bool :=
  (mutualAuthMechanisms i).contains m && mutualAuthentication allowedA allowedB a b

theorem mutual_needs_both (x y : List String) (a b : PeerCheck)
    (h : mutualAuthentication x y a b = true) : a.chainValid = true ∧ b.chainValid = true := by
  simp [mutualAuthentication, acceptPeer] at h
  exact ⟨h.1.1, h.2.1⟩

/-- Two peers with acceptable certificates authenticate each other on N2, F1-C and E1 with
DTLS as well as with IKEv2. -/
@[req "REQ-33501-9.2-006" "REQ-33501-9.8.2-007" "REQ-33501-9.8.3-005"]
theorem mutual_auth_on_n2_f1c_e1 (i : Interface) (signalling : i = .n2 ∨ i = .f1C ∨ i = .e1)
    (allowedA allowedB : List String) (a b : PeerCheck)
    (accepted : mutualAuthentication allowedA allowedB a b = true) :
    mutualAuthOn i .dtls allowedA allowedB a b = true ∧
      mutualAuthOn i .ipsecEspIkev2 allowedA allowedB a b = true := by
  rcases signalling with rfl | rfl | rfl <;>
    simp [mutualAuthOn, mutualAuthMechanisms, accepted]

/-- Two NG-RAN nodes with acceptable certificates authenticate each other over Xn: with DTLS
or IKEv2 on Xn-C, and with IKEv2 on Xn-U. -/
@[req "REQ-33501-9.4-006"]
theorem mutual_auth_over_xn (allowedA allowedB : List String) (a b : PeerCheck)
    (accepted : mutualAuthentication allowedA allowedB a b = true) :
    mutualAuthOn .xnC .dtls allowedA allowedB a b = true ∧
      mutualAuthOn .xnC .ipsecEspIkev2 allowedA allowedB a b = true ∧
      mutualAuthOn .xnU .ipsecEspIkev2 allowedA allowedB a b = true := by
  simp [mutualAuthOn, mutualAuthMechanisms, accepted]

/-- A cipher suite of a DIAMETER implementation. -/
structure DiameterSuite where
  name : String
  fromRfc6733 : Bool
  deriving DecidableEq, Repr

/-- The cipher suites a node offers on a DIAMETER interface: none of those of RFC 6733. -/
@[req "REQ-33501-9.5-003"]
def diameterSupportedSuites (implemented : List DiameterSuite) : List DiameterSuite :=
  implemented.filter fun suite => !suite.fromRfc6733

/-- Traffic classes with different outer DSCPs use distinct Child SAs, so that
reordering between classes does not trip the anti-replay window. -/
@[req "REQ-33501-9.1.3-002"]
def childSaFor (dscp : Nat) (classes : List Nat) : Nat := classes.idxOf dscp

theorem distinct_classes_distinct_sa (a b : Nat) (l : List Nat) (ha : a ∈ l)
    (h : childSaFor a l = childSaFor b l) : a = b := by
  unfold childSaFor at h
  have h1 : l.idxOf a < l.length := List.idxOf_lt_length_of_mem ha
  have h2 : l.idxOf b < l.length := h ▸ h1
  have e1 := List.getElem_idxOf h1
  have e2 := List.getElem_idxOf h2
  rw [← e1, ← e2]
  simp only [h]

/-! ## NEF exposure (clause 12) -/

/-- NEF and an external AF authenticate each other with certificates over TLS. -/
@[req "REQ-33501-5.9.2.3-003"]
def nefAfAuthentication (nefAllowed afAllowed : List String) (nef af : PeerCheck) : Bool :=
  mutualAuthentication nefAllowed afAllowed nef af

/-- AF requests are authorized with OAuth; with CAPIF the core function picks the
CAPIF-2e method. -/
def nefServes (authenticated tokenValid : Bool) : Bool := authenticated && tokenValid

/-- What the NEF does with a request of an AF. -/
inductive NefAfReply where
  | served
  | refused
  deriving DecidableEq, Repr

/-- The NEF serves an operation of an external AF after the mutual authentication, and its
policy, which lists the permitted operations per certificate identity, allows it. -/
def nefAdmitsAfOperation (nefAllowed afAllowed : List String)
    (permitted : List (String × String)) (nef af : PeerCheck) (operation : String) :
    NefAfReply :=
  if nefAfAuthentication nefAllowed afAllowed nef af &&
      permitted.contains (af.certificateIdentity, operation) then .served
  else .refused

/-- An operation is served only if the identities of the two end entity certificates passed the
authentication and the identity of the AF certificate passed the policy check. -/
@[req "REQ-33501-12.2-003"]
theorem certificate_identities_authenticate_and_pass_policy (nefAllowed afAllowed : List String)
    (permitted : List (String × String)) (nef af : PeerCheck) (operation : String)
    (served : nefAdmitsAfOperation nefAllowed afAllowed permitted nef af operation = .served) :
    af.certificateIdentity ∈ nefAllowed ∧ nef.certificateIdentity ∈ afAllowed ∧
      (af.certificateIdentity, operation) ∈ permitted := by
  unfold nefAdmitsAfOperation at served
  split at served
  · rename_i h
    simp only [nefAfAuthentication, mutualAuthentication, acceptPeer, Bool.and_eq_true,
      List.contains_eq_mem, decide_eq_true_eq] at h
    exact ⟨h.1.2.2, h.1.1.2, h.2⟩
  · cases served

/-- An OAuth 2.0 (RFC 6749) access token that the authorization server issued to an AF. -/
structure AfAccessToken where
  clientId : String
  scope : List String
  expiry : Nat
  deriving DecidableEq, Repr

/-- The NEF authorizes a request of an AF with the access token it presents: one that the
authorization server issued, to this AF, with the operation in its scope, and not expired. -/
def nefAuthorizesAfRequest (issued : List AfAccessToken) (now : Nat) (afId operation : String)
    (token : AfAccessToken) : NefAfReply :=
  if issued.contains token && token.clientId == afId && token.scope.contains operation &&
      decide (now < token.expiry) then .served
  else .refused

@[req "REQ-33501-12.4-001"]
theorem nef_serves_only_with_oauth_token (issued : List AfAccessToken) (now : Nat)
    (afId operation : String) (token : AfAccessToken)
    (served : nefAuthorizesAfRequest issued now afId operation token = .served) :
    token ∈ issued ∧ token.clientId = afId ∧ operation ∈ token.scope ∧ now < token.expiry := by
  unfold nefAuthorizesAfRequest at served
  split at served
  · rename_i h
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases served

/-- Between the NEF and an AF outside the operator domain, TLS is used after mutual
authentication with client and server certificates; `none` when that authentication fails. -/
def nefExternalAfChannel (nefAllowed afAllowed : List String) (nef af : PeerCheck) :
    Option (List Mechanism) :=
  if nefAfAuthentication nefAllowed afAllowed nef af then some (mandatory .nefAf) else none

/-- The NEF and an AF outside the operator domain use TLS, and only after each side has accepted
the certificate of the other (valid chain and allowed identity). -/
@[req "REQ-33501-12.2-001"]
theorem nef_external_af_mutual_certificates_over_tls (nefAllowed afAllowed : List String)
    (nef af : PeerCheck) :
    nefExternalAfChannel nefAllowed afAllowed nef af =
      if acceptPeer afAllowed nef && acceptPeer nefAllowed af then some [.tls] else none := rfl

/-- The NEF determines whether the AF may interact with a network function. -/
@[req "REQ-33501-5.9.2.3-006"]
def nefAfMayReach (grants : String → List String) (applicationFunction networkFunction : String) :
    Bool :=
  (grants applicationFunction).contains networkFunction

/-- Exposure of time synchronisation to an AF uses the security of clause 12: the mutual
authentication and TLS of the NEF - AF interface, and the authorization of the request. -/
@[req "REQ-33501-L.4-001"]
def timeSyncExposureChannel (nefAllowed afAllowed : List String) (nef af : PeerCheck)
    (authenticated tokenValid : Bool) : Option (List Mechanism) :=
  if nefServes authenticated tokenValid then
    nefExternalAfChannel nefAllowed afAllowed nef af
  else none

/-- When the NEF supports CAPIF, the CAPIF core function chooses the security method of the
NEF - AF interface. -/
@[req "REQ-33501-12.5-001"]
def capifSecurityMethodFor (nefSupportsCapif : Bool) (core : FiveGLean.TS29222.Ccf)
    (cfg : FiveGLean.TS29222.Cfg) (info : FiveGLean.TS29222.SecurityInformation) :
    Option FiveGLean.TS29222.SecurityMethod :=
  if nefSupportsCapif then (core.selectFor cfg info).selSecurityMethod else none

/-- A NEF that exposes through CAPIF gets the method from the CAPIF core function: one that
the AF prefers and the interface supports. -/
theorem capif_core_chooses (core : FiveGLean.TS29222.Ccf) (cfg : FiveGLean.TS29222.Cfg)
    (info : FiveGLean.TS29222.SecurityInformation) (m : FiveGLean.TS29222.SecurityMethod)
    (h : (core.selectFor cfg info).selSecurityMethod = some m) :
    m ∈ info.prefSecurityMethods ∧ m ∈ core.methodsOf info :=
  FiveGLean.TS29222.negotiate_selects_preferred core cfg info m h

/-- The NEF exposes the NIDD API of clause 6.16.3 over the NEF to AF interface, protected
with TLS. -/
@[req "REQ-33501-6.16.3-002"]
theorem nidd_uses_tls : .tls ∈ mandatory .nefAf := by decide

/-- Every mechanism of F1-C, F1-U and E1 gives integrity, confidentiality and
replay protection, and each of the three has one. -/
@[req "REQ-33501-5.3.9-001" "REQ-33501-5.3.9-003"]
theorem f1_e1_fully_protected :
    ∀ i ∈ [Interface.f1C, .f1U, .e1], mandatory i ≠ [] ∧ ∀ m ∈ mandatory i, m.gives = .full := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  refine ⟨?_, fun m _ => by cases m <;> rfl⟩
  rcases hi with rfl | rfl | rfl <;> decide

/-- E1 is protected in every deployment: a mechanism is in use even where other protection
exists, and it gives integrity, confidentiality and replay protection. -/
@[req "REQ-33501-5.3.10-001"]
theorem e1_always_protected (otherwiseProtected : Bool) :
    useMechanism .e1 otherwiseProtected ≠ [] ∧
      ∀ m ∈ useMechanism .e1 otherwiseProtected, m.gives = .full := by
  refine ⟨by cases otherwiseProtected <;> decide, fun m _ => by cases m <;> rfl⟩

/-- A TLS based mechanism is supported on the location services user plane. -/
@[req "REQ-33501-Q.2-001"]
theorem lcs_up_uses_tls : mandatory .lcsUp = [.tls] ∧ Mechanism.tls.gives = .full := ⟨rfl, rfl⟩

end FiveGLean.TS33501
