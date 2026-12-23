/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33220.Zn

/-!
# TS 33.220: 2G GBA (Annex I) and GBA_Digest (Annex M)

Both variants replace the AKA run over Ub by an HTTP Digest exchange inside a TLS
tunnel whose server the UE authenticates by certificate. The SIM functions (Kc,
SRES from RAND) and the Digest response computation are parameters.
`ub_agreement_2g` and `ub_agreement_digest` show that both ends get the same `Ks`.
-/

namespace FiveGLean.TS33220

open FiveGLean.Crypto

/-! ## Which GBA the UE runs (clauses I.4 and M.5.1) -/

inductive UbProtocol where
  | aka | twoG | digest
  deriving DecidableEq, Repr

/-- USIM or ISIM before SIM, and GBA_Digest only if no card is usable or the BSF
does not support AKA-based GBA. -/
@[req "REQ-33220-I.4.0-008" "REQ-33220-I.4.8-001" "REQ-33220-I.4.8-002" "REQ-33220-M.5.1-007"]
def chooseProtocol (hasUsimOrIsim hasSim bsfAka : Bool) : UbProtocol :=
  if bsfAka && hasUsimOrIsim then .aka
  else if bsfAka && hasSim then .twoG
  else .digest

@[req "REQ-33220-M.5.1-009" "REQ-33220-M.5.1-010"]
theorem digest_only_without_card (u s b : Bool) (h : chooseProtocol u s b = .digest) :
    b = false ∨ (u = false ∧ s = false) := by
  revert h; cases u <;> cases s <;> cases b <;> simp [chooseProtocol]

@[req "REQ-33220-I.4.0-009" "REQ-33220-I.4.0-010"]
theorem usim_never_2g (s b : Bool) : chooseProtocol true s b ≠ .twoG := by
  cases s <;> cases b <;> simp [chooseProtocol]

/-- A UE that has a SIM but no UICC runs 2G GBA. -/
@[req "REQ-33220-I.4.8-003" "REQ-33220-M.5.1-008"]
theorem sim_runs_2g : chooseProtocol false true true = .twoG := rfl

/-! ## The TLS tunnel (clauses I.6, M.7) -/

structure UbTls where
  /-- The server certificate chains to a root preconfigured in the terminal. -/
  trustedChain : Bool
  /-- The server name matches the certificate. -/
  nameMatches : Bool
  /-- The cipher suite encrypts. -/
  encrypts : Bool
  /-- The BSF asked the client for a certificate. -/
  asksClientCert : Bool
  deriving DecidableEq, Repr

/-- The UE accepts the BSF only with a trusted certificate and a matching name,
without asking the user. -/
@[req "REQ-33220-I.6.2-001" "REQ-33220-I.6.2-002" "REQ-33220-I.6.2-003" "REQ-33220-I.6.2-004"]
def ueAcceptsBsf (t : UbTls) : Bool := t.trustedChain && t.nameMatches

/-- A tunnel of GBA_Digest or 2G GBA: authenticated server, confidentiality, and no
client certificate. -/
@[req "REQ-33220-I.6-001" "REQ-33220-I.6-002" "REQ-33220-I.6.3-001" "REQ-33220-M.5.3-003"]
def tunnelAcceptable (t : UbTls) : Bool :=
  ueAcceptsBsf t && t.encrypts && !t.asksClientCert

@[req "REQ-33220-M.7.2-001" "REQ-33220-M.7.2-002" "REQ-33220-M.7.2-003" "REQ-33220-M.7.2-004"]
theorem acceptable_authenticates_server (t : UbTls) (h : tunnelAcceptable t = true) :
    t.trustedChain = true ∧ t.nameMatches = true ∧ t.asksClientCert = false := by
  simp only [tunnelAcceptable, ueAcceptsBsf, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.2⟩

/-- A client certificate request makes the tunnel unacceptable. -/
@[req "REQ-33220-M.7.3-001" "REQ-33220-M.7.3-002" "REQ-33220-I.6.3-002"]
theorem client_cert_refused (t : UbTls) (h : t.asksClientCert = true) :
    tunnelAcceptable t = false := by
  simp [tunnelAcceptable, h]

/-! ## 2G GBA (clause I.5.2) -/

/-- What the SIM computes from RAND. -/
structure Sim where
  kc : Octets → Octets
  sres : Octets → Octets

/-- A 2G authentication vector. -/
structure Gsm where
  rand : Octets
  kc : Octets
  sres : Octets
  deriving DecidableEq, Repr

/-- The BSF side: the response it expects and the key, from the vector and its own
random `Ks-input`. The session records that no UICC information applies. -/
@[req "REQ-33220-I.2.1-001" "REQ-33220-I.5.2-010" "REQ-33220-I.5.2-011"]
def bsf2g (H : Digest) (v : Gsm) (ksInput : Octets) (response : Octets) : Option Octets :=
  if response = H (res2g v.kc v.rand v.sres) ksInput then
    some (ks2g v.kc v.rand ksInput v.sres)
  else none

/-- The UE side: RES from the SIM values, and the same `Ks`. -/
@[req "REQ-33220-I.5.2-018"]
def ue2g (H : Digest) (sim : Sim) (rand ksInput : Octets) : Octets × Octets :=
  (H (res2g (sim.kc rand) rand (sim.sres rand)) ksInput,
    ks2g (sim.kc rand) rand ksInput (sim.sres rand))

/-- When the SIM and the home network agree on Kc and SRES, the BSF accepts and
derives the UE's key. -/
theorem ub_agreement_2g (H : Digest) (sim : Sim) (v : Gsm) (ksInput : Octets)
    (hk : sim.kc v.rand = v.kc) (hs : sim.sres v.rand = v.sres) :
    bsf2g H v ksInput (ue2g H sim v.rand ksInput).1 = some (ue2g H sim v.rand ksInput).2 := by
  simp [bsf2g, ue2g, hk, hs]

/-- A vector whose authentication failed is not used again. -/
@[req "REQ-33220-I.5.2-012"]
def dropFailedVector (vectors : List Gsm) (failed : Gsm) : List Gsm :=
  vectors.filter fun v => v != failed

theorem failed_vector_gone (vs : List Gsm) (f : Gsm) : f ∉ dropFailedVector vs f := by
  simp [dropFailedVector]

/-- 2G subscribers are recognised by the type of vector the HSS returns. -/
inductive VectorKind where
  | umts | gsm
  deriving DecidableEq, Repr

@[req "REQ-33220-I.2.1-005" "REQ-33220-I.2.3-012" "REQ-33220-I.4.2-002"]
def methodOfVector : VectorKind → Guss → Method
  | .gsm, _ => .twoG
  | .umts, g => akaMethod g

theorem gsm_vector_is_2g (g : Guss) : methodOfVector .gsm g = .twoG := rfl

/-- A 2G session gives an ME-based key: there is no `Ks_int_NAF`. -/
@[req "REQ-33220-I.2.3-011"]
theorem twoG_no_int_key (s : Session) (naf : NafId) (h : s.method = .twoG) :
    (s.nafKeys naf).ksIntNaf = none := by
  simp [Session.nafKeys, h]

/-- The BSF tells the NAF that the subscriber is a 2G one (the absence of the
indication means 3G). -/
@[req "REQ-33220-I.4.6-018" "REQ-33220-I.4.6-019" "REQ-33220-I.5.3-010"]
def indicates2g (a : ZnAnswer) : Bool := a.method == .twoG

/-- A NAF that the BSF policy bars from 2G subscribers gets no key for one. -/
@[req "REQ-33220-I.2.1-007"]
theorem no_2g_key_if_barred (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (a : ZnAnswer) (h : bsfZn policy b now r = .ok a) (h2 : indicates2g a = true) :
    ∃ p, policy r.naf = some p ∧ p.allow2g = true := by
  obtain ⟨p, s, hp, -, -, ht, -, rfl⟩ := bsfZn_ok policy b now r a h
  have e : s.method = .twoG := by simpa [indicates2g] using h2
  rw [e] at ht
  exact ⟨p, hp, ht⟩

/-! ## GBA_Digest (clause M.6.3) -/

/-- The username of the first GBA_Digest request comes with the GBA_Digest token. -/
@[req "REQ-33220-M.6.3-007"]
structure DigestRequest where
  username : Username
  gbaDigestToken : Bool
  /-- The request arrives inside the TLS tunnel. -/
  tunnelled : Bool
  deriving DecidableEq, Repr

/-- The BSF runs GBA_Digest only for a tunnelled request that asks for it and whose
username it can resolve; it then asks the HSS for a SIP Digest vector with that
IMPI, and accepts the run only if its policy does. -/
@[req "REQ-33220-M.3.1-005" "REQ-33220-M.3.1-006" "REQ-33220-M.6.3-006" "REQ-33220-M.6.3-010"]
def digestImpi (b : Bsf) (policy : Bool) (r : DigestRequest) : Option Octets :=
  if r.tunnelled && r.gbaDigestToken && policy then b.resolve r.username else none

theorem digestImpi_needs_token (b : Bsf) (policy : Bool) (r : DigestRequest)
    (h : r.gbaDigestToken = false) : digestImpi b policy r = none := by
  simp [digestImpi, h]

/-- The challenge parameters: the server's qop. -/
@[req "REQ-33220-M.6.3-016"]
def digestQop : String := "auth-int"

/-- The BSF side of step 6: it computes the expected RESP like the UE, and on a
match `Ks`, the B-TID `nonce@BSF_server_domain_name` and the session with the
indication GBA_Digest. -/
@[req "REQ-33220-M.6.3-020" "REQ-33220-M.6.3-021" "REQ-33220-M.6.3-022" "REQ-33220-M.6.3-023"]
def bsfDigest (H : Digest) (b : Bsf) (hA1 tlsMk nonce resp impi : Octets) (nonceText : String)
    (now lifetime : Nat) (guss : Guss) : Option (Session × Bsf) :=
  if resp = H (digestPasswd hA1 tlsMk) nonce then
    let s : Session :=
      { btid := ⟨nonceText, b.name⟩, impi, ks := digestKs hA1 tlsMk resp, rand := [],
        method := .digest nonce, boot := now, expiry := now + (guss.lifetime.getD lifetime), guss }
    some (s, b.store s)
  else none

/-- The UE side of steps 5 and 7: `passwd`, RESP, and `Ks` once the server is
authenticated (otherwise the UE aborts). -/
@[req "REQ-33220-M.6.3-018" "REQ-33220-M.6.3-019" "REQ-33220-M.6.3-028" "REQ-33220-M.6.3-029"]
def ueDigest (H : Digest) (hA1 tlsMk nonce : Octets) (serverOk : Bool) : Octets × Option Octets :=
  let resp := H (digestPasswd hA1 tlsMk) nonce
  (resp, if serverOk then some (digestKs hA1 tlsMk resp) else none)

/-- Both ends compute the same `Ks` when they share H(A1) and the TLS master key
extract. -/
theorem ub_agreement_digest (H : Digest) (b : Bsf) (hA1 tlsMk nonce impi : Octets)
    (nonceText : String) (now lifetime : Nat) (guss : Guss) :
    ∃ s b', bsfDigest H b hA1 tlsMk nonce (ueDigest H hA1 tlsMk nonce true).1 impi nonceText
        now lifetime guss = some (s, b') ∧ (ueDigest H hA1 tlsMk nonce true).2 = some s.ks ∧
      s.btid = ⟨nonceText, b.name⟩ := by
  simp [bsfDigest, ueDigest]

/-- The NAF key of a GBA_Digest session is bound to the nonce of the run. -/
@[req "REQ-33220-M.6.3-032" "REQ-33220-M.6.3-033" "REQ-33220-M.6.4-002"]
theorem digest_session_nafKey (s : Session) (nonce : Octets) (naf : NafId)
    (h : s.method = .digest nonce) :
    s.nafKeys naf = ⟨digestKsNaf s.ks nonce s.impi naf, none⟩ := by
  simp [Session.nafKeys, h]

/-- A UE that knows the NAF does not accept GBA_Digest gives up. -/
@[req "REQ-33220-M.6.4-001" "REQ-33220-M.3.2-008" "REQ-33220-M.6.2-003"]
def ueContinues (nafAcceptsDigest : Bool) (p : UbProtocol) : Bool :=
  p != .digest || nafAcceptsDigest

end FiveGLean.TS33220
