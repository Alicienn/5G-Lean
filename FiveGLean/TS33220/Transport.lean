/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33220.KeyStore
import FiveGLean.TS33220.Variants

/-!
# TS 33.220: security of Zn and Zn', the Zn-Proxy, and Ua with DTLS and OSCORE

Clauses 4.2.2, 4.4.6, 4.4.9, 4.4.12, Annexes E, O and P. The cryptographic
protection of TLS, NDS/IP, DTLS and OSCORE is defined elsewhere; what is modelled
is which mechanism, certificate and key each interface may use.
-/

namespace FiveGLean.TS33220

/-! ## Securing Zn and Zn' (clause 4.4.6 and Annex E) -/

inductive ZnSecurity where
  | ndsIp | tlsMutual | none_
  deriving DecidableEq, Repr

/-- The mechanisms allowed: NDS/IP or TLS for Diameter inside one operator, TLS for
Zn' between operators and for HTTP. -/
@[req "REQ-33220-4.4.6-001" "REQ-33220-4.4.6-002" "REQ-33220-4.4.6-003" "REQ-33220-4.4.6-004"]
def znAllowed (sameOperator http : Bool) : ZnSecurity → Bool
  | .tlsMutual => true
  | .ndsIp => sameOperator && !http
  | .none_ => false

theorem zn_always_protected (s h : Bool) : znAllowed s h .none_ = false := rfl

theorem zn_interoperator_tls (h : Bool) (m : ZnSecurity) (hm : znAllowed false h m = true) :
    m = .tlsMutual := by
  cases m <;> simp [znAllowed] at hm ⊢

/-- A DNS name as labels. -/
abbrev DnsName := List String

/-- RFC 2818 clause 3.1: a `*` matches any single label or label fragment. -/
def labelMatch : List Char → List Char → Bool
  | [], s => s.isEmpty
  | '*' :: p, s => (List.range (s.length + 1)).any fun k => labelMatch p (s.drop k)
  | c :: p, d :: s => c == d && labelMatch p s
  | _ :: _, [] => false

theorem labelMatch_self : ∀ s : List Char, labelMatch s s = true
  | [] => rfl
  | c :: s => by
    by_cases h : c = '*'
    · subst h
      simp only [labelMatch, List.any_eq_true, List.mem_range]
      exact ⟨1, by simp, by simpa using labelMatch_self s⟩
    · simp [labelMatch, labelMatch_self s]

/-- The certificate name matches the server name label by label. -/
@[req "REQ-33220-E-005" "REQ-33220-I.6.2-002"]
def dnsMatch : DnsName → DnsName → Bool
  | [], [] => true
  | p :: ps, n :: ns => labelMatch p.toList n.toList && dnsMatch ps ns
  | _, _ => false

theorem dnsMatch_self (n : DnsName) : dnsMatch n n = true := by
  induction n with
  | nil => rfl
  | cons a n ih => simp [dnsMatch, labelMatch_self, ih]

theorem dnsMatch_length (p n : DnsName) (h : dnsMatch p n = true) : p.length = n.length := by
  induction p generalizing n with
  | nil => cases n <;> simp_all [dnsMatch]
  | cons a p ih =>
    cases n with
    | nil => simp [dnsMatch] at h
    | cons b n =>
      simp only [dnsMatch, Bool.and_eq_true] at h
      simp [ih n h.2]

/-- The Zn-Proxy certificate: the subjectAltName dNSName entries. -/
structure ProxyCert where
  sanDnsNames : List DnsName
  deriving Repr

/-- The certificate has at least one dNSName and covers every NAF that may use the
proxy. -/
@[req "REQ-33220-E-002" "REQ-33220-E-004" "REQ-33220-E-006"]
def ProxyCert.valid (c : ProxyCert) (nafs : List DnsName) : Bool :=
  !c.sanDnsNames.isEmpty && nafs.all fun n => c.sanDnsNames.any fun p => dnsMatch p n

theorem ProxyCert.covers (c : ProxyCert) (nafs : List DnsName) (n : DnsName) (h : c.valid nafs = true)
    (hn : n ∈ nafs) : ∃ p ∈ c.sanDnsNames, dnsMatch p n = true := by
  simp only [ProxyCert.valid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  exact h.2 n hn

/-! ## The Zn-Proxy (clause 4.2.2) -/

structure ZnProxy where
  /-- Visited NAF names authorised to use GBA. -/
  authorisedNafs : List DnsName
  /-- The GBA user profiles each NAF may request. -/
  profiles : List (DnsName × Nat)
  securityLevel : Nat
  deriving Repr

/-- The proxy forwards a request only for an authorised NAF asking for profiles it
may request, asserting the NAF's DNS name to the home BSF. -/
@[req "REQ-33220-4.2.2-009" "REQ-33220-4.2.2-010" "REQ-33220-4.2.2-011" "REQ-33220-4.2.2-012"]
def ZnProxy.forward (p : ZnProxy) (naf : DnsName) (apps : List Nat) : Option DnsName :=
  if p.authorisedNafs.contains naf && apps.all (fun a => p.profiles.contains (naf, a)) then
    some naf
  else none

theorem ZnProxy.forward_sound (p : ZnProxy) (naf n : DnsName) (apps : List Nat)
    (h : p.forward naf apps = some n) :
    n = naf ∧ naf ∈ p.authorisedNafs ∧ ∀ a ∈ apps, (naf, a) ∈ p.profiles := by
  unfold ZnProxy.forward at h
  split at h
  · rename_i c
    simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true] at c
    exact ⟨(Option.some.inj h).symm, c.1, c.2⟩
  · simp at h

/-- The physical security of the proxy is at least that of the NAFs behind it. -/
@[req "REQ-33220-4.2.2-013"]
def ZnProxy.physicallyAdequate (p : ZnProxy) (nafLevels : List Nat) : Prop :=
  ∀ l ∈ nafLevels, l ≤ p.securityLevel

/-- A visited NAF goes through the Zn-Proxy, a home NAF straight to the BSF. -/
@[req "REQ-33220-4.2.2-008" "REQ-33220-4.4.3-002"]
def znRoute (nafPlmn homePlmn : Nat) : Bool := nafPlmn != homePlmn

/-! ## Ua (clause 4.4.9) -/

/-- What an application needs to know about which key to use over Ua: indicated in
the protocol (generic protocols) or implicit (application specific). -/
inductive KeyAgreementMode where
  | indicated (k : KeyChoice)
  | implicit (k : KeyChoice)
  deriving DecidableEq, Repr

@[req "REQ-33220-4.4.9-002" "REQ-33220-4.4.9-003" "REQ-33220-4.4.9-004" "REQ-33220-4.4.9-005"]
def agreedKey : KeyAgreementMode → KeyChoice
  | .indicated k => k
  | .implicit k => k

/-- Without agreement in GBA_U the default is `Ks_ext_NAF`, which MEs and NAFs
unaware of GBA_U also use. -/
def keyOverUa (agreed : Option KeyAgreementMode) : KeyChoice :=
  (agreed.map agreedKey).getD .ext

/-- What a NAF tells the UE in a Ua message. -/
inductive NafIndication where
  /-- Use a GBA-based shared secret. -/
  | useGba (digestAcceptable : Bool)
  /-- The current secret has expired, use a newer one. -/
  | expired
  deriving DecidableEq, Repr

/-- The UE starting point: a NAF indication makes the UE bootstrap when it has no
valid key; a NAF can say that GBA_Digest is acceptable. -/
@[req "REQ-33220-4.4.9-008" "REQ-33220-4.4.9-009" "REQ-33220-M.6.2-002" "REQ-33220-M.6.3-001"]
def onIndication (i : NafIndication) (m : Me) (now : Nat) : Bool :=
  match i with
  | .useGba _ => mustBootstrap m.ks now false
  | .expired => true

theorem expired_forces_bootstrap (m : Me) (now : Nat) : onIndication .expired m now = true := rfl

/-! ## DTLS (Annex O) and OSCORE (Annex P) as Ua protocols -/

/-- Where the client of the Ua protocol runs. -/
inductive ClientPlace where
  | me | uicc
  deriving DecidableEq, Repr

/-- A client in the ME uses `Ks(ext)NAF`, one in the UICC `Ks_int_NAF`. -/
@[req "REQ-33220-O.2.2-001" "REQ-33220-O.2.2-002" "REQ-33220-P.2.2-003" "REQ-33220-P.2.2-004"]
def keyForPlace : ClientPlace → KeyChoice
  | .me => .ext
  | .uicc => .int

/-- The Key Indicator for Service Selection bits. -/
structure Kiss where
  /-- `0x01`: AKA-based `Ks(ext)NAF`. -/
  ext : Bool
  /-- `0x02`: `Ks_int_NAF`. -/
  int : Bool
  /-- `0x04`: GBA_Digest-based `Ks_NAF`. -/
  digest : Bool
  deriving DecidableEq, Repr

@[req "REQ-33220-P.3.2-008" "REQ-33220-P.3.2-009" "REQ-33220-P.3.2-010"]
def Kiss.octet (k : Kiss) : UInt8 :=
  (if k.ext then 0x01 else 0) ||| (if k.int then 0x02 else 0) ||| (if k.digest then 0x04 else 0)

theorem Kiss.octet_injective (a b : Kiss) (h : a.octet = b.octet) : a = b := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  revert h
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- The NAF picks one of the indicated keys. The USS key indication, if present,
overrules the NAF's local restriction. -/
@[req "REQ-33220-P.2.3-002" "REQ-33220-P.2.3-003" "REQ-33220-P.3.2-016" "REQ-33220-O.1.2-002"]
def nafSelectKiss (offered : Kiss) (usses : List Uss) (localPolicy : KeyChoice) : Option KeyChoice :=
  let want := nafKeyChoice usses localPolicy
  match want with
  | .ext => if offered.ext then some .ext else none
  | .int => if offered.int then some .int else none

theorem nafSelectKiss_offered (o : Kiss) (u : List Uss) (l c : KeyChoice)
    (h : nafSelectKiss o u l = some c) :
    c = nafKeyChoice u l ∧ (c = .ext → o.ext = true) ∧ (c = .int → o.int = true) := by
  unfold nafSelectKiss at h
  dsimp only at h
  cases hw : nafKeyChoice u l <;> simp only [hw] at h <;> split at h <;> simp at h <;>
    subst h <;> simp [*]

/-- The CoAP Application Request of OSCORE and its payload. -/
@[req "REQ-33220-P.3.2-018" "REQ-33220-P.3.5-005" "REQ-33220-P.3.2-002" "REQ-33220-P.3.2-004"]
structure OscoreRequest where
  /-- CoAP security protocol identifier: `"01"` for OSCORE. -/
  protocol : UInt8 := 0x01
  btid : Btid
  kiss : Kiss
  n1 : Octets
  nafSid : Octets
  oscInp : Option Octets := none
  deriving DecidableEq, Repr

@[req "REQ-33220-P.3.2-013" "REQ-33220-P.3.5-006"]
structure OscoreResponse where
  selected : KeyChoice
  n2 : Octets
  ueSid : Octets
  deriving DecidableEq, Repr

/-- The request carries the OSCORE identifier and is a POST to the `/gba` resource
of the NAF. -/
@[req "REQ-33220-P.3.2-001" "REQ-33220-P.3.2-003" "REQ-33220-P.3.2-005" "REQ-33220-P.3.2-006"]
def oscoreRequestOk (method path : String) (r : OscoreRequest) : Bool :=
  method == "POST" && path == "/gba" && r.protocol == 0x01

/-- The OSCORE security context of one end (clause P.3.3). -/
structure OscoreContext where
  masterSecret : Octets
  masterSalt : Octets
  senderId : Octets
  recipientId : Octets
  deriving DecidableEq, Repr

/-- `OMS = HKDF (Ks(int/ext)NAF, "GBA-OSCORE")`; HKDF is RFC 5869, a parameter. -/
@[req "REQ-33220-P.3.3-001" "REQ-33220-P.3.3-002" "REQ-33220-P.3.3-006"]
def oscoreSecret (hkdf : Octets → String → Octets) (ksNaf : Octets) : Octets :=
  hkdf ksNaf "GBA-OSCORE"

/-- The context of the UE: Master Salt is the request payload followed by the
response payload; the UE sends with `UE-SID` and the NAF with `NAF-SID`. -/
@[req "REQ-33220-P.3.3-003" "REQ-33220-P.3.3-004" "REQ-33220-P.3.3-005" "REQ-33220-P.3.2-017"]
def ueContext (hkdf : Octets → String → Octets) (ks reqPayload respPayload : Octets)
    (q : OscoreRequest) (r : OscoreResponse) : OscoreContext :=
  { masterSecret := oscoreSecret hkdf ks, masterSalt := reqPayload ++ respPayload,
    senderId := r.ueSid, recipientId := q.nafSid }

def nafContext (hkdf : Octets → String → Octets) (ks reqPayload respPayload : Octets)
    (q : OscoreRequest) (r : OscoreResponse) : OscoreContext :=
  { masterSecret := oscoreSecret hkdf ks, masterSalt := reqPayload ++ respPayload,
    senderId := q.nafSid, recipientId := r.ueSid }

/-- With the same `Ks(int/ext)NAF` the two contexts mirror each other. -/
theorem oscore_contexts_mirror (hkdf : Octets → String → Octets) (ks a b : Octets)
    (q : OscoreRequest) (r : OscoreResponse) :
    (ueContext hkdf ks a b q r).masterSecret = (nafContext hkdf ks a b q r).masterSecret ∧
      (ueContext hkdf ks a b q r).senderId = (nafContext hkdf ks a b q r).recipientId ∧
      (ueContext hkdf ks a b q r).recipientId = (nafContext hkdf ks a b q r).senderId :=
  ⟨rfl, rfl, rfl⟩

/-- The response code and content type of the answer. -/
@[req "REQ-33220-P.3.2-012" "REQ-33220-P.3.2-014" "REQ-33220-P.3.2-015" "REQ-33220-P.3.5-002"]
def oscoreResponseCode : String × String := ("Created", "application/cbor")

@[req "REQ-33220-P.3.5-001" "REQ-33220-P.3.5-003" "REQ-33220-P.3.5-004"]
def cborContentFormat : Nat := 60

/-- "Ub bootstrapping required": both ends terminate the OSCORE session, the UE
bootstraps again. -/
@[req "REQ-33220-P.3.4-001" "REQ-33220-P.3.4-002" "REQ-33220-P.3.4-003"]
def onUbRequired (_session : Option OscoreContext) : Option OscoreContext × Bool := (none, true)

theorem ubRequired_ends_session (s : Option OscoreContext) : (onUbRequired s).1 = none := rfl

/-! ## SBA discovery (clause N) -/

/-- The data interface of the BSF: the HSS over Zh or N65 when available, otherwise
the UDM over N68. -/
inductive BsfDataSource where
  | hss | udm
  deriving DecidableEq, Repr

@[req "REQ-33220-N.1.2-003" "REQ-33220-N.1.2-004" "REQ-33220-N.3.1-001"]
def bsfDataSource (hssHasZhOrN65 : Bool) : BsfDataSource :=
  if hssHasZhOrN65 then .hss else .udm

/-- How an SBI capable NAF reaches the BSF of a B-TID: a BSF of another PLMN is
reached over the legacy Zn through the Zn-Proxy. -/
inductive NafRoute where
  | sbiBsf | legacyViaProxy
  deriving DecidableEq, Repr

@[req "REQ-33220-N.3.3-002" "REQ-33220-N.3.3-005" "REQ-33220-N.3.3-006"]
def nafRoute (homeBsfs : List String) (b : Btid) : NafRoute :=
  if homeBsfs.contains b.server then .sbiBsf else .legacyViaProxy

/-- SBI capable nodes also speak the legacy interfaces where the peer is not SBI
capable. -/
@[req "REQ-33220-N.1.2-007" "REQ-33220-N.1.2-008" "REQ-33220-N.3.2-007" "REQ-33220-N.3.3-004"]
def interfaceChoice (selfSbi peerSbi : Bool) : Bool := selfSbi && peerSbi

theorem legacy_peer (s : Bool) : interfaceChoice s false = false := by
  cases s <;> rfl

/-- A UE identity of the Nhss UE authentication request. -/
structure GbaUserIdentity where
  imsi : Option String := none
  msisdn : Option String := none
  impi : Option String := none
  impu : Option String := none
  deriving DecidableEq, Repr

/-- At least one of IMSI, MSISDN, IMPI and IMPU is present. -/
@[req "REQ-33220-N.2.1.3.1-001" "REQ-33220-N.2.1.3.1-002"]
def GbaUserIdentity.valid (u : GbaUserIdentity) : Bool :=
  u.imsi.isSome || u.msisdn.isSome || u.impi.isSome || u.impu.isSome

/-- The HSS checks the NF consumer before giving data or accepting a
subscription. -/
@[req "REQ-33220-N.2.1.2.2-001" "REQ-33220-N.2.1.2.3-001"]
def hssServes (authorised : List Nat) (consumer : Nat) (data : Option Guss) : Option Guss :=
  if authorised.contains consumer then data else none

theorem hssServes_authorised (a : List Nat) (c : Nat) (d : Option Guss) (g : Guss)
    (h : hssServes a c d = some g) : c ∈ a := by
  unfold hssServes at h
  split at h
  · simpa using ‹a.contains c = true›
  · simp at h

/-- The fragment example of RFC 2818 clause 3.1. -/
theorem dnsMatch_fragment :
    dnsMatch ["f*", "com"] ["foo", "com"] = true ∧ dnsMatch ["f*", "com"] ["bar", "com"] = false ∧
      dnsMatch ["*", "a", "com"] ["bar", "foo", "a", "com"] = false := by
  simp [dnsMatch, labelMatch]
  exact ⟨2, by omega, by omega⟩

end FiveGLean.TS33220
