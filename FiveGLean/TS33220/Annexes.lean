/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33220.Transport

/-!
# TS 33.220: the same guarantees for GBA_U, 2G GBA and GBA_Digest

Clauses 5 and Annexes I and M restate the requirements of clause 4 for their own
flavour of GBA. This module states each of them about sessions of that flavour,
and adds the NAF's view (clause 4.2.2): acquiring a key and checking it.
-/

namespace FiveGLean.TS33220

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.TS33501

/-! ## GUSS exchange with the timestamp option -/

/-- The BSF's copy after one exchange with the HSS. -/
def gussExchange (bsfImpl hssImpl : Bool) (copy stored : Option Guss) : Option Guss :=
  bsfUpdateCopy copy (hssReply hssImpl (bsfTimestamp bsfImpl copy) stored)

/-- The BSF only puts a timestamp in its request if it implements the option and
holds a copy with one (GBA_U and 2G GBA). -/
@[req "REQ-33220-5.3.2-006" "REQ-33220-I.5.2-004" "REQ-33220-4.4.5-003" "REQ-33220-I.4.5-003"]
theorem bsfTimestamp_some (i : Bool) (copy : Option Guss) (t : Nat)
    (h : bsfTimestamp i copy = some t) : i = true ∧ ∃ g, copy = some g ∧ g.timestamp = some t := by
  unfold bsfTimestamp at h
  cases i
  · simp at h
  · cases copy <;> simp at h
    exact ⟨rfl, _, rfl, h⟩

/-- An HSS that says "equal" implements the option and has compared equal
timestamps. -/
@[req "REQ-33220-5.3.2-007" "REQ-33220-5.3.2-008" "REQ-33220-I.5.2-005" "REQ-33220-I.5.2-006"]
theorem hss_equal_only_if (i : Bool) (sent : Option Nat) (stored : Option Guss)
    (h : hssReply i sent stored = .timestampEqual) :
    i = true ∧ ∃ t, sent = some t ∧ stored.bind Guss.timestamp = some t :=
  (hssReply_equal_iff i sent stored).1 h

/-- Without the option at the HSS, the GUSS is always sent, and the BSF replaces its
copy by it. -/
@[req "REQ-33220-5.3.2-009" "REQ-33220-I.5.2-007" "REQ-33220-5.3.2-011" "REQ-33220-I.5.2-009"]
theorem gussExchange_without_option (b : Bool) (copy stored : Option Guss) :
    hssReply false (bsfTimestamp b copy) stored = .full stored ∧
      gussExchange b false copy stored = stored := by
  have e : hssReply false (bsfTimestamp b copy) stored = .full stored := by
    unfold hssReply
    split <;> simp
  exact ⟨e, by rw [gussExchange, e]; rfl⟩

/-- On "equal" the copy of the BSF is kept. -/
@[req "REQ-33220-5.3.2-010" "REQ-33220-I.5.2-008" "REQ-33220-4.4.5-006" "REQ-33220-I.4.5-006"]
theorem gussExchange_equal_keeps (b h : Bool) (copy stored : Option Guss)
    (e : hssReply h (bsfTimestamp b copy) stored = .timestampEqual) :
    gussExchange b h copy stored = copy := by
  rw [gussExchange, e]
  rfl

/-! ## Zh for 2G GBA and GBA_Digest -/

/-- Over Zh the HSS sends one 2G vector and the complete GUSS, and nothing about the
exchange is kept: the answer depends only on the request and the stored data. -/
@[req "REQ-33220-I.4.5-002" "REQ-33220-I.4.5-004" "REQ-33220-I.4.5-005" "REQ-33220-I.4.5-007"]
theorem zh_2g_answer (vector : Octets → Gsm) (hss : Hss) (impi : Octets) :
    (homeAnswer .zh vector hss false impi none).av = vector impi ∧
      (homeAnswer .zh vector hss false impi none).guss = .full (hss.guss impi) :=
  ⟨rfl, rfl⟩

/-- The SIP Digest authentication vector is asked for and returned by IMPI. -/
@[req "REQ-33220-M.6.3-013" "REQ-33220-M.6.3-014" "REQ-33220-M.6.3-015" "REQ-33220-M.5.6-002"]
theorem zh_digest_answer (vector : Octets → Octets) (hss : Hss) (impi : Octets) (i : Bool)
    (sent : Option Nat) :
    (homeAnswer .zh vector hss i impi sent).av = vector impi ∧
      (homeAnswer .zh vector hss i impi sent).guss = hssReply i sent (hss.guss impi) :=
  ⟨rfl, rfl⟩

@[req "REQ-33220-M.5.6-004" "REQ-33220-M.5.6-005" "REQ-33220-M.5.6-007" "REQ-33220-M.5.6-008"]
theorem zh_digest_complete (vector : Octets → Octets) (hss : Hss) (impi : Octets) :
    (homeAnswer .zh vector hss false impi none).av = vector impi ∧
      (homeAnswer .zh vector hss false impi none).guss = .full (hss.guss impi) :=
  ⟨rfl, rfl⟩

@[req "REQ-33220-M.5.6-003" "REQ-33220-M.5.6-006"]
theorem zh_digest_timestamp (vector : Octets → Octets) (hss : Hss) (impi : Octets) (t : Nat)
    (g : Guss) (hg : hss.guss impi = some g) (ht : g.timestamp = some t) :
    (homeAnswer .zh vector hss true impi (some t)).guss = .timestampEqual := by
  simp [homeAnswer, hssReply, hg, ht]

/-- A request over Zh' is made by the BSF for one subscriber. -/
@[req "REQ-33220-4.4.12-002" "REQ-33220-4.4.12-006"]
theorem zhPrime_by_bsf {Av : Type} (vector : Octets → Av) (hss : Hss) (impi : Octets) :
    (homeAnswer (homePoint false false) vector hss false impi none).av = vector impi := rfl

/-! ## Bootstrapping of GBA_U and 2G GBA: what the UE obtains over Ub -/

/-- In GBA_U the B-TID and the lifetime of `Ks` come back to the UE, and both ends
hold `Ks`. -/
@[req "REQ-33220-5.3.2-012" "REQ-33220-5.3.2-014" "REQ-33220-5.3.2-015"]
theorem gbaU_btid_lifetime (H : Digest) (usim : Usim) (b : Bsf) (av : Av) (impi : Octets)
    (now lifetime : Nat) (guss : Guss) (t : Bool)
    (hu : usim av.rand av.autn = .ok av.xres av.ck av.ik) :
    ∃ ue s b', runUb H usim b av impi now lifetime guss .gbaU t = some (ue, s, b') ∧
      s.btid = btidOfRand av.rand b.name ∧ ue.btid = s.btid ∧ ue.expiry = s.expiry := by
  obtain ⟨ue, s, b', h, -, -, hb, he, -⟩ :=
    ub_agreement H usim b av impi now lifetime guss .gbaU t hu
  refine ⟨ue, s, b', h, ?_, hb, he⟩
  cases t <;> simp [runUb, ueAnswer, hu, bsfComplete, ueStore] at h <;>
    obtain ⟨-, rfl, -⟩ := h <;> rfl

/-- The 2G session of the BSF: B-TID from RAND, the subscriber's or the default
lifetime, stored under the B-TID. -/
def bsf2gSession (b : Bsf) (v : Gsm) (ksInput impi : Octets) (now lifetime : Nat) (guss : Guss) :
    Session :=
  { btid := btidOfRand v.rand b.name, impi, ks := ks2g v.kc v.rand ksInput v.sres,
    rand := v.rand, method := .twoG, boot := now, expiry := now + guss.lifetime.getD lifetime, guss }

@[req "REQ-33220-I.5.2-014" "REQ-33220-I.5.2-015" "REQ-33220-I.5.2-016" "REQ-33220-I.5.2-023"]
theorem bsf2g_stored (b : Bsf) (v : Gsm) (ksInput impi : Octets) (now lifetime : Nat)
    (guss : Guss) :
    let s := bsf2gSession b v ksInput impi now lifetime guss
    s.btid = btidOfRand v.rand b.name ∧ s.expiry = now + guss.lifetime.getD lifetime ∧
      s ∈ (b.store s).sessions :=
  ⟨rfl, rfl, List.mem_cons_self ..⟩

/-- Ub of 2G GBA identifies the subscriber and gives a shared key bound to a B-TID. -/
@[req "REQ-33220-I.4.4-001" "REQ-33220-I.4.4-003" "REQ-33220-I.4.4-004" "REQ-33220-I.4.7-001"]
theorem twoG_session_binds (b : Bsf) (v : Gsm) (ksInput impi : Octets) (now lifetime : Nat)
    (guss : Guss) :
    let s := bsf2gSession b v ksInput impi now lifetime guss
    s.impi = impi ∧ s.btid = btidOfRand v.rand b.name ∧ s.ks = ks2g v.kc v.rand ksInput v.sres :=
  ⟨rfl, rfl, rfl⟩

/-- The lifetime indicated is the expiry time of the key. -/
@[req "REQ-33220-I.4.4-005" "REQ-33220-I.4.4-006"]
theorem twoG_expiry (b : Bsf) (v : Gsm) (ksInput impi : Octets) (now lifetime : Nat)
    (guss : Guss) (h : guss.lifetime = none) :
    (bsf2gSession b v ksInput impi now lifetime guss).expiry = now + lifetime := by
  simp [bsf2gSession, h]

/-- The 2G B-TID names the home BSF and is usable as a key identifier. -/
@[req "REQ-33220-I.4.7-003" "REQ-33220-I.4.7-004"]
theorem twoG_btid_home (b : Bsf) (v : Gsm) (ksInput impi : Octets) (now lifetime : Nat)
    (guss : Guss) :
    (bsf2gSession b v ksInput impi now lifetime guss).btid.server = b.name := rfl

/-- The BSF accepts a 2G response only if it was computed from the RES of the home
network's vector: no authentication without the subscription. -/
@[req "REQ-33220-I.4.2-001" "REQ-33220-I.4.4-002" "REQ-33220-I.5.2-019" "REQ-33220-I.5.2-020"]
theorem bsf2g_accepts_only (H : Digest) (v : Gsm) (ksInput response ks : Octets)
    (h : bsf2g H v ksInput response = some ks) :
    response = H (res2g v.kc v.rand v.sres) ksInput ∧ ks = ks2g v.kc v.rand ksInput v.sres := by
  unfold bsf2g at h
  split at h
  · rename_i c
    exact ⟨c, (Option.some.inj h).symm⟩
  · simp at h

/-- A UE whose server authentication fails derives nothing; in 2G GBA and
GBA_Digest the BSF is authenticated by its certificate first. -/
@[req "REQ-33220-I.5.2-003" "REQ-33220-I.5.2-017" "REQ-33220-I.4.2-003" "REQ-33220-M.6.3-005"]
def ueTunnelled {α : Type} (t : UbTls) (run : Unit → α) : Option α :=
  if tunnelAcceptable t then some (run ()) else none

theorem ueTunnelled_bad_name {α : Type} (t : UbTls) (run : Unit → α) (h : t.nameMatches = false) :
    ueTunnelled t run = none := by
  simp [ueTunnelled, tunnelAcceptable, ueAcceptsBsf, h]

/-! ## Ub of GBA_Digest -/

/-- Ub of GBA_Digest identifies the subscriber, sends a B-TID and establishes a
shared key. -/
@[req "REQ-33220-M.5.5-001" "REQ-33220-M.5.5-003" "REQ-33220-M.5.5-004" "REQ-33220-M.6.3-031"]
theorem bsfDigest_binds (H : Digest) (b : Bsf) (hA1 tlsMk nonce resp impi : Octets)
    (nonceText : String) (now lifetime : Nat) (guss : Guss) (s : Session) (b' : Bsf)
    (h : bsfDigest H b hA1 tlsMk nonce resp impi nonceText now lifetime guss = some (s, b')) :
    s.impi = impi ∧ s.btid = ⟨nonceText, b.name⟩ ∧ s.ks = digestKs hA1 tlsMk resp ∧
      s ∈ b'.sessions := by
  unfold bsfDigest at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, List.mem_cons_self ..⟩
  · simp at h

/-- The BSF indicates the lifetime, which is the expiry time of the key. -/
@[req "REQ-33220-M.5.5-005" "REQ-33220-M.5.5-006" "REQ-33220-M.6.3-025" "REQ-33220-M.6.3-026"]
theorem bsfDigest_expiry (H : Digest) (b : Bsf) (hA1 tlsMk nonce resp impi : Octets)
    (nonceText : String) (now lifetime : Nat) (guss : Guss) (s : Session) (b' : Bsf)
    (h : bsfDigest H b hA1 tlsMk nonce resp impi nonceText now lifetime guss = some (s, b')) :
    s.expiry = now + guss.lifetime.getD lifetime := by
  unfold bsfDigest at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  · simp at h

/-- A session exists only for the response computed with `passwd`, so only for a
holder of H(A1): no authentication without the IMS subscription. -/
@[req "REQ-33220-M.5.3-001" "REQ-33220-M.5.3-002" "REQ-33220-M.5.5-002"]
theorem bsfDigest_accepts_only (H : Digest) (b : Bsf) (hA1 tlsMk nonce resp impi : Octets)
    (nonceText : String) (now lifetime : Nat) (guss : Guss) (out : Session × Bsf)
    (h : bsfDigest H b hA1 tlsMk nonce resp impi nonceText now lifetime guss = some out) :
    resp = H (digestPasswd hA1 tlsMk) nonce := by
  unfold bsfDigest at h
  split at h
  · assumption
  · simp at h

/-- In GBA_Digest both ends always use the temporary identity: the BSF computes a
new TMPI and overwrites the previous one. -/
@[req "REQ-33220-M.6.3-003" "REQ-33220-M.6.3-004" "REQ-33220-M.6.3-024"]
def bsfDigestTmpi (b : Bsf) (s : Session) (nonce : Octets) : Bsf :=
  b.setTmpi (tmpi s.ks nonce s.impi b.name.toUTF8.toList) s.impi

/-- A response the UE cannot verify (no Authentication-Info) gives no key. -/
@[req "REQ-33220-M.6.3-027"]
theorem ueDigest_no_key_unverified (H : Digest) (hA1 tlsMk nonce : Octets) :
    (ueDigest H hA1 tlsMk nonce false).2 = none := rfl

/-! ## Separation of NAF keys in 2G GBA and GBA_Digest -/

/-- 2G GBA keys are restricted to their NAF and Ua protocol. -/
@[req "REQ-33220-I.2.1-002" "REQ-33220-I.2.1-003" "REQ-33220-I.4.0-005" "REQ-33220-I.4.0-006"]
theorem twoG_naf_separation (s : Session) (h : s.method = .twoG) (a b : NafId) (hab : a ≠ b)
    (hr : Fits s.rand) (hi : Fits s.impi) (ha : Fits a.octets) (hb : Fits b.octets) :
    (s.nafKeys a).ksNaf = ksNaf s.ks s.rand s.impi a ∧
      inputString [fcGba] (nafParams lblGbaMe s.rand s.impi a.octets) ≠
        inputString [fcGba] (nafParams lblGbaMe s.rand s.impi b.octets) :=
  ⟨by simp [Session.nafKeys, h],
    nafKey_input_separation lblGbaMe s.rand s.impi a b hab (by decide) hr hi ha hb⟩

/-- GBA_Digest keys are restricted to their NAF and Ua protocol. -/
@[req "REQ-33220-M.3.1-002" "REQ-33220-M.3.1-003" "REQ-33220-M.5.1-005" "REQ-33220-M.5.1-006"]
theorem digest_naf_separation (nonce impi : Octets) (a b : NafId) (hab : a ≠ b)
    (hc : Fits nonce) (hi : Fits impi) (ha : Fits a.octets) (hb : Fits b.octets) :
    inputString [fcGba] (nafParams lblGbaDigest nonce impi a.octets) ≠
      inputString [fcGba] (nafParams lblGbaDigest nonce impi b.octets) :=
  nafKey_input_separation lblGbaDigest nonce impi a b hab (by decide) hc hi ha hb

/-- `Ks_NAF` of a GBA_Digest session is keyed with its `Ks`; the lengths of the
parameters are limited by the length field. -/
@[req "REQ-33220-B.6-012" "REQ-33220-B.6-006" "REQ-33220-B.6-008" "REQ-33220-B.6-010"]
theorem digestKsNaf_eq (ks nonce impi : Octets) (naf : NafId) :
    digestKsNaf ks nonce impi naf =
      kdf ks [fcGba] (nafParams lblGbaDigest nonce impi naf.octets) := rfl

/-! ## The NAF Group list of the BSF, supported ME procedures -/

/-- The BSF assigns NAFs to NAF Groups from its list. -/
@[req "REQ-33220-4.2.1-005" "REQ-33220-I.2.1-006" "REQ-33220-M.3.1-007"]
def withGroup (groups : NafGroups) (fqdn : Octets) (p : NafPolicy) : NafPolicy :=
  { p with group := groups.lookup fqdn }

/-- The BSF takes the GUSS, with its BSF policy inputs, from the HSS. -/
@[req "REQ-33220-I.2.1-004" "REQ-33220-M.3.1-004" "REQ-33220-M.3.4-001" "REQ-33220-I.2.3-001"]
theorem guss_from_hss (hss : Hss) (vector : Octets → Octets) (impi : Octets) :
    gussExchange false false none (hss.guss impi) = hss.guss impi ∧
      (homeAnswer .zh vector hss false impi none).guss = .full (hss.guss impi) :=
  ⟨(gussExchange_without_option false none _).2, rfl⟩

/-- A GBA-aware ME supports GBA_U and GBA_ME, so it can run whatever the BSF
chooses from the subscription. -/
@[req "REQ-33220-4.2.4-001" "REQ-33220-I.2.4-001"]
theorem me_supports_aka_methods (g : Guss) : akaMethod g ∈ [Method.gbaMe, Method.gbaU] := by
  unfold akaMethod
  split <;> simp

/-- GBA_Digest is ME-based and needs no information on the UICC or key choice. -/
@[req "REQ-33220-M.3.4-011" "REQ-33220-M.3.4-012"]
theorem digest_no_int_key (s : Session) (nonce : Octets) (naf : NafId)
    (h : s.method = .digest nonce) : (s.nafKeys naf).ksIntNaf = none := by
  simp [Session.nafKeys, h]

/-- The UICC tells a GBA_U authentication request apart from those of other 3G
authentication domains. -/
inductive UiccAuthContext where
  | gbaBootstrapping | other3g
  deriving DecidableEq, Repr

@[req "REQ-33220-5.2.1-002"]
def uiccReturnsKeys : UiccAuthContext → Bool
  | .gbaBootstrapping => false
  | .other3g => true

/-! ## The NAF's view (clause 4.2.2) -/

/-- The security association a NAF holds after a key request. -/
structure NafAssoc where
  btid : Btid
  keys : NafKeys
  expiry : Nat
  usses : List Uss
  /-- Local validity condition: the number of times the key may still be used. -/
  usesLeft : Option Nat := none
  deriving DecidableEq, Repr

/-- The NAF takes the keys and USSs of the BSF's answer, with its own local
validity condition. -/
@[req "REQ-33220-4.2.2-002" "REQ-33220-4.2.2-003" "REQ-33220-I.2.2-002" "REQ-33220-I.2.2-003"]
def nafAcquire (btid : Btid) (a : ZnAnswer) (maxUses : Option Nat) : NafAssoc :=
  ⟨btid, a.keys, a.expiry, a.usses, maxUses⟩

@[req "REQ-33220-4.2.2-004" "REQ-33220-I.2.2-004" "REQ-33220-M.3.2-004"]
def NafAssoc.valid (n : NafAssoc) (now : Nat) : Bool :=
  decide (now < n.expiry) && n.usesLeft != some 0

/-- A valid association is within its lifetime and its local validity condition. -/
@[req "REQ-33220-4.2.2-007" "REQ-33220-I.2.2-005" "REQ-33220-M.3.2-005"]
theorem NafAssoc.valid_iff (n : NafAssoc) (now : Nat) :
    n.valid now = true ↔ now < n.expiry ∧ n.usesLeft ≠ some 0 := by
  simp [NafAssoc.valid]

/-- After an AKA, 2G or GBA_Digest bootstrapping alike, the NAF holds the keys the
BSF derived. -/
@[req "REQ-33220-M.3.2-002" "REQ-33220-M.3.2-003" "REQ-33220-M.6.4-008" "REQ-33220-4.4.9-001"]
theorem nafAcquire_session_keys (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (a : ZnAnswer) (m : Option Nat) (h : bsfZn policy b now r = .ok a) :
    ∃ s, b.find r.btid now = some s ∧ (nafAcquire r.btid a m).keys = s.nafKeys r.nafId ∧
      (nafAcquire r.btid a m).expiry = s.expiry := by
  obtain ⟨p, s, -, -, hs, -, -, rfl⟩ := bsfZn_ok policy b now r a h
  exact ⟨s, hs, rfl, rfl⟩

/-- The NAF talks to its BSF only over a protected Zn. -/
@[req "REQ-33220-4.2.2-001" "REQ-33220-I.2.2-001" "REQ-33220-M.3.2-001"]
theorem naf_bsf_protected (same http : Bool) (m : ZnSecurity) (h : znAllowed same http m = true) :
    m ≠ .none_ := by
  cases m <;> simp [znAllowed] at h ⊢

/-! ## Zn requirements of Annexes I and M -/

@[req "REQ-33220-I.4.6-001" "REQ-33220-M.5.7-001" "REQ-33220-I.4.6-002" "REQ-33220-M.5.7-002"]
theorem zn_intra_operator (m : ZnSecurity) :
    znAllowed true false m = true ↔ m = .ndsIp ∨ m = .tlsMutual := by
  cases m <;> simp [znAllowed]

@[req "REQ-33220-I.4.6-003" "REQ-33220-M.5.7-003" "REQ-33220-I.4.6-004" "REQ-33220-M.5.7-004"]
theorem zn_inter_operator_or_http (same http : Bool) (h : same = false ∨ http = true)
    (m : ZnSecurity) (hm : znAllowed same http m = true) : m = .tlsMutual := by
  cases m <;> cases same <;> cases http <;> simp [znAllowed] at h hm ⊢

/-- The NAF's request names the FQDN and the Ua protocol, and the BSF answers with
the key of exactly that NAF_Id. -/
@[req "REQ-33220-I.4.6-006" "REQ-33220-I.4.6-008" "REQ-33220-I.4.6-021" "REQ-33220-4.4.6-021"]
theorem zn_key_of_nafId (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat) (r : ZnRequest)
    (a : ZnAnswer) (h : bsfZn policy b now r = .ok a) :
    ∃ s, b.find r.btid now = some s ∧ a.keys = s.nafKeys r.nafId := by
  obtain ⟨p, s, -, -, hs, -, -, rfl⟩ := bsfZn_ok policy b now r a h
  exact ⟨s, hs, rfl⟩

/-- A key is only given to a NAF whose configuration lists the FQDN. -/
@[req "REQ-33220-M.5.7-006" "REQ-33220-M.5.7-009" "REQ-33220-M.5.7-024" "REQ-33220-4.4.6-006"]
theorem zn_key_needs_host (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (a : ZnAnswer) (h : bsfZn policy b now r = .ok a) :
    ∃ p, policy r.naf = some p ∧ r.nafId.fqdn ∈ p.hosts := by
  obtain ⟨p, -, hp, hh, -⟩ := bsfZn_ok policy b now r a h
  exact ⟨p, hp, hh⟩

@[req "REQ-33220-5.3.3-011" "REQ-33220-I.5.3-008" "REQ-33220-M.6.4-012" "REQ-33220-4.4.6-008"]
theorem zn_answer_authorised (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (p : NafPolicy) (hp : policy r.naf = some p) (hh : r.nafId.fqdn ∉ p.hosts) :
    bsfZn policy b now r = .error .notAuthorised := by
  simp [bsfZn, hp, hh]

/-- The USSs a NAF receives are those it asked for. -/
@[req "REQ-33220-I.4.6-009" "REQ-33220-I.4.6-010" "REQ-33220-M.5.7-010" "REQ-33220-M.5.7-011"]
theorem zn_usses_requested (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (a : ZnAnswer) (h : bsfZn policy b now r = .ok a) (u : Uss)
    (hu : u ∈ a.usses) : u.app ∈ r.apps := by
  obtain ⟨p, s, -, -, -, -, -, rfl⟩ := bsfZn_ok policy b now r a h
  exact (selectUsses_sound p s.guss r.apps u hu).2.1

/-- Which USSs may go to a NAF is configured per NAF; only those found are sent. -/
@[req "REQ-33220-I.4.6-011" "REQ-33220-I.4.6-013" "REQ-33220-M.5.7-012" "REQ-33220-M.5.7-014"]
theorem zn_usses_allowed (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (a : ZnAnswer) (h : bsfZn policy b now r = .ok a) (u : Uss)
    (hu : u ∈ a.usses) : ∃ p, policy r.naf = some p ∧ u.app ∈ p.apps ∧ u.group = none := by
  obtain ⟨p, s, hp, -, -, -, -, rfl⟩ := bsfZn_ok policy b now r a h
  have := selectUsses_sound p s.guss r.apps u hu
  exact ⟨p, hp, this.2.2.1, this.1⟩

/-- With no USS required and none requested the answer still carries the key, its
bootstrapping time and lifetime. -/
@[req "REQ-33220-I.4.6-015" "REQ-33220-M.5.7-013" "REQ-33220-I.4.6-016" "REQ-33220-M.5.7-017"]
theorem zn_no_uss_needed (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat) (r : ZnRequest)
    (p : NafPolicy) (s : Session) (hp : policy r.naf = some p) (hh : r.nafId.fqdn ∈ p.hosts)
    (hs : b.find r.btid now = some s) (ht : typeAccepted p r.acceptDigest s.method = true)
    (hreq : p.required = []) (happs : r.apps = []) :
    ∃ a, bsfZn policy b now r = .ok a ∧ a.usses = [] ∧ a.boot = s.boot ∧ a.expiry = s.expiry := by
  simp [bsfZn, hp, hh, hs, ht, requiredPresent, hreq, happs, selectUsses]

/-- A missing required USS is reported to the NAF: this is also how the home
network controls which subscribers may use a (visited) NAF. -/
@[req "REQ-33220-4.5.3-012" "REQ-33220-5.3.3-013" "REQ-33220-5.3.3-014" "REQ-33220-4.4.3-003"]
theorem zn_missing_uss (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat) (r : ZnRequest)
    (p : NafPolicy) (s : Session) (app : Nat) (hp : policy r.naf = some p)
    (hh : r.nafId.fqdn ∈ p.hosts) (hs : b.find r.btid now = some s)
    (ht : typeAccepted p r.acceptDigest s.method = true) (ha : app ∈ p.required)
    (hm : s.guss.forGroup p.group app = []) : bsfZn policy b now r = .error .missingUss := by
  have e : requiredPresent p s.guss = false := by
    unfold requiredPresent
    rw [List.all_eq_false]
    exact ⟨app, ha, by simp [hm]⟩
  simp [bsfZn, hp, hh, hs, ht, e]

@[req "REQ-33220-I.5.3-012" "REQ-33220-I.5.3-013" "REQ-33220-M.6.4-018" "REQ-33220-M.6.4-019"]
theorem zn_missing_uss_no_key (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (a : ZnAnswer) (h : bsfZn policy b now r = .ok a) :
    ∃ p s, policy r.naf = some p ∧ b.find r.btid now = some s ∧
      ∀ app ∈ p.required, s.guss.forGroup p.group app ≠ [] := by
  obtain ⟨p, s, hp, -, hs, -, hr, -⟩ := bsfZn_ok policy b now r a h
  refine ⟨p, s, hp, hs, fun app ha e => ?_⟩
  have := List.all_eq_true.1 hr app ha
  simp [e] at this

/-- The group attribute of a USS is removed, and the IMPI is sent only by policy,
whatever the GBA flavour. -/
@[req "REQ-33220-5.3.3-012" "REQ-33220-5.3.3-015" "REQ-33220-I.5.3-006" "REQ-33220-I.5.3-007"]
theorem zn_answer_filtered (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (a : ZnAnswer) (h : bsfZn policy b now r = .ok a) :
    (∀ u ∈ a.usses, u.group = none) ∧
      (a.impi ≠ none → ∃ p, policy r.naf = some p ∧ p.mayImpi = true) := by
  refine ⟨fun u hu => ?_, fun hi => ?_⟩
  · obtain ⟨_, _, _, hg⟩ := zn_usses_allowed policy b now r a h u hu
    exact hg
  · cases e : a.impi with
    | none => exact absurd e hi
    | some i => exact zn_impi_by_policy policy b now r a i h e

/-- A NAF in a GBA_Digest run states its willingness and names the application and
the NAF_Id; the BSF may bar it by policy. -/
@[req "REQ-33220-M.5.7-008" "REQ-33220-M.6.4-009" "REQ-33220-M.6.4-010" "REQ-33220-M.6.4-011"]
def digestZnRequest (naf : Nat) (btid : Btid) (nafId : NafId) (apps : List Nat) (accepts : Bool) :
    ZnRequest :=
  { naf, btid, nafId, apps, acceptDigest := accepts }

@[req "REQ-33220-M.5.7-022" "REQ-33220-I.2.2-006" "REQ-33220-M.3.1-008" "REQ-33220-M.5.4-003"]
theorem digest_barred_by_policy (p : NafPolicy) (w : Bool) (n : Octets)
    (h : p.allowDigest = false) : typeAccepted p w (.digest n) = false := by
  simp [typeAccepted, h]

/-- A NAF that negotiated GBA_Digest over Ua still serves a UE whose `Ks` came from
an AKA run: an answer without the GBA_Digest indication is acceptable, being
stronger. -/
def digestNafAccepts (answered : Method) (nafAllowsDigest : Bool) : Bool :=
  match answered with
  | .digest _ => nafAllowsDigest
  | _ => true

@[req "REQ-33220-M.6.4-022"]
theorem digestNafAccepts_aka (x : Bool) :
    digestNafAccepts .gbaMe x = true ∧ digestNafAccepts .gbaU x = true := ⟨rfl, rfl⟩

/-! ## The FQDN used for key derivation (clause 4.5.2) -/

/-- The three ways the NAF knows the FQDN the UE used. -/
inductive FqdnSource where
  /-- The NAF has one domain name only. -/
  | single (name : Octets)
  /-- Each domain name has its own IP address. -/
  | byAddress (table : List (Nat × Octets)) (address : Nat)
  /-- The Ua protocol transfers the host name, which the NAF validates. -/
  | fromProtocol (host : Octets) (valid : List Octets)
  deriving Repr

@[req "REQ-33220-4.5.2-018" "REQ-33220-4.5.3-004" "REQ-33220-5.3.2-017" "REQ-33220-5.3.3-007"]
def nafFqdn : FqdnSource → Option Octets
  | .single n => some n
  | .byAddress t a => t.lookup a
  | .fromProtocol h v => if v.contains h then some h else none

/-- A host name taken from the protocol is used only if the NAF recognises it. -/
@[req "REQ-33220-I.5.2-022" "REQ-33220-I.5.3-004" "REQ-33220-M.6.4-006"]
theorem nafFqdn_protocol_valid (h n : Octets) (v : List Octets)
    (e : nafFqdn (.fromProtocol h v) = some n) : n = h ∧ h ∈ v := by
  simp only [nafFqdn] at e
  split at e
  · exact ⟨(Option.some.inj e).symm, by simpa using ‹v.contains h = true›⟩
  · simp at e

/-! ## Renegotiation in Annexes I and M -/

@[req "REQ-33220-I.5.3-002" "REQ-33220-I.5.3-003" "REQ-33220-M.6.4-004" "REQ-33220-M.6.4-005"]
theorem nafCheck_expired_or_soon (expiry now margin : Nat) (v : Bool) :
    (expiry ≤ now → nafCheck expiry now margin v = .terminate) ∧
      (now < expiry → expiry ≤ now + margin → nafCheck expiry now margin v = .renegotiate) := by
  constructor
  · intro h; simp [nafCheck, h]
  · intro h1 h2; simp [nafCheck, Nat.not_le.2 h1, h2]

/-! ## SBA discovery (Annex N) -/

/-- Instances configured locally are used; otherwise the NRF is asked. -/
@[req "REQ-33220-N.3.2-001" "REQ-33220-N.3.3-001"]
def discover (configured : List String) (nrf : Unit → List String) : List String :=
  if configured.isEmpty then nrf () else configured

/-- Instances returned by the NRF may be stored for later use. -/
@[req "REQ-33220-N.3.2-006" "REQ-33220-N.3.3-003"]
def cacheInstances (cache returned : List String) : List String :=
  cache ++ returned.filter fun i => !cache.contains i

/-- An HSS instance with the ranges and group of the identities it serves. -/
structure HssInstance where
  name : String
  groupId : Option Nat := none
  imsiLow : Nat := 0
  imsiHigh : Nat := 0
  deriving DecidableEq, Repr

/-- Selection by the HSS Group ID of the user, else by the identity range. -/
@[req "REQ-33220-N.3.2-002" "REQ-33220-N.3.2-003" "REQ-33220-N.3.2-004" "REQ-33220-N.3.2-005"]
def selectHss (instances : List HssInstance) (group : Option Nat) (identity : Nat) :
    Option HssInstance :=
  match group.bind fun g => instances.find? fun i => i.groupId == some g with
  | some i => some i
  | none => instances.find? fun i => i.imsiLow ≤ identity && identity ≤ i.imsiHigh

/-! ## Optional OSCORE inputs (clause P.3.3) -/

/-- The OSCORE parameters with their default values (COSE algorithm identifiers of
RFC 8613). -/
structure OscoreParams where
  version : Nat := 1
  aead : Nat := 10
  deriving DecidableEq, Repr

/-- Default values, superseded by the OSC-INP of the client. -/
@[req "REQ-33220-P.3.3-007" "REQ-33220-P.2.4-001"]
def oscoreParams (oscInp : Option OscoreParams) : OscoreParams := oscInp.getD {}

end FiveGLean.TS33220
