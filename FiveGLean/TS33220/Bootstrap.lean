/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33220.Guss
import FiveGLean.TS33501.UsimMilenage

/-!
# TS 33.220: the bootstrapping procedure over Ub (clauses 4.5.2 and 5.3.2)

An executable model of the BSF and of the UE. The HSS vector is built with
Milenage (`genAv`), the USIM is the one of the 5G AKA model
(`FiveGLean.TS33501.usimRun`: MAC check and sequence number freshness), and the
HTTP Digest AKA response computation of RFC 3310 is a parameter `H` taking the
password (RES) and the challenge (RAND).

* `ub_agreement`: an honest run leaves the UE and the BSF with the same `Ks`,
  B-TID and lifetime.
* `bsfComplete_accepts_only`: the BSF creates a session only for a response
  computed from XRES; if `H` separates passwords, the responder holds XRES.
* `genAv_accepted`: the USIM accepts a genuine vector with a fresh SQN.
* GBA_U (clause 5.3.2): `MAC*`, the flipped `RES`, and what the UICC gives the ME.
-/

namespace FiveGLean.TS33220

open FiveGLean.Crypto FiveGLean.Crypto.Milenage FiveGLean.TS33501

/-- An authentication vector `RAND || AUTN || XRES || CK || IK`. -/
structure Av where
  rand : Octets
  autn : Octets
  xres : Octets
  ck : Octets
  ik : Octets
  deriving DecidableEq, Repr

/-- The HSS/AuC side of 3GPP AKA with Milenage (TS 33.102):
`AUTN = (SQN xor AK) || AMF || MAC-A`. -/
@[req "REQ-33220-4.4.2-002"]
def genAv (k opc rand sqn amf : Octets) : Av :=
  { rand, autn := xorBytes sqn (f5 k opc rand) ++ (amf ++ f1 k opc rand sqn amf),
    xres := f2 k opc rand, ck := f3 k opc rand, ik := f4 k opc rand }

theorem u8_xor_cancel (x y : UInt8) : (x ^^^ y) ^^^ y = x := by
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

theorem xorBytes_cancel (a b : Octets) (h : a.length ≤ b.length) :
    xorBytes (xorBytes a b) b = a := by
  induction a generalizing b with
  | nil => simp [xorBytes]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons] at h
      have := ih b (by omega)
      simp only [xorBytes, List.zipWith_cons_cons, List.cons.injEq] at this ⊢
      exact ⟨u8_xor_cancel x y, this⟩

/-- The USIM accepts a genuine vector whose SQN is fresh, returning XRES, CK and
IK. The length hypotheses are those of the Milenage outputs. -/
theorem genAv_accepted (delta : Nat) (st : MilenageUsim) (rand sqn amf : Octets)
    (hsqn : sqn.length = 6) (hamf : amf.length = 2)
    (h5 : (f5 st.k st.opc rand).length = 6)
    (h1 : (f1 st.k st.opc rand sqn amf).length = 8)
    (hfresh : st.sqnMs < octetsToNat sqn ∧ octetsToNat sqn ≤ st.sqnMs + delta) :
    usimOf delta st rand (genAv st.k st.opc rand sqn amf).autn =
      .ok (genAv st.k st.opc rand sqn amf).xres (genAv st.k st.opc rand sqn amf).ck
        (genAv st.k st.opc rand sqn amf).ik := by
  have hx : (xorBytes sqn (f5 st.k st.opc rand)).length = 6 := by
    simp [xorBytes, hsqn, h5]
  have hs : autnSqn st rand (genAv st.k st.opc rand sqn amf).autn = sqn := by
    unfold autnSqn genAv
    simp only []
    rw [List.take_left' hx]
    exact xorBytes_cancel _ _ (by omega)
  have ha : autnAmf (genAv st.k st.opc rand sqn amf).autn = amf := by
    unfold autnAmf genAv
    simp only []
    rw [List.drop_left' hx, List.take_left' hamf]
  have hm : autnMac (genAv st.k st.opc rand sqn amf).autn = f1 st.k st.opc rand sqn amf := by
    unfold autnMac genAv
    simp only []
    rw [← List.append_assoc]
    exact List.drop_left' (by simp [hx, hamf])
  have hl : (genAv st.k st.opc rand sqn amf).autn.length = 16 := by
    simp [genAv, hx, hamf, h1]
  have hmac : macOk st rand (genAv st.k st.opc rand sqn amf).autn = true := by
    simp [macOk, hs, ha, hm]
  unfold usimOf usimRun
  rw [ite_eq_right (by simp [hl]), ite_eq_right (by simp [hmac])]
  simp only [hs]
  rw [ite_eq_left hfresh]
  rfl

/-! ## B-TID and the BSF state -/

/-- The B-TID, an NAI `base64encode(RAND)@BSF_servers_domain_name`. -/
structure Btid where
  user : String
  server : String
  deriving DecidableEq, Repr

def Btid.nai (b : Btid) : String := b.user ++ "@" ++ b.server

/-- The B-TID of a run: the base64 of RAND and the BSF server name. -/
@[req "REQ-33220-4.5.2-011" "REQ-33220-4.4.7-001" "REQ-33220-4.4.7-003"]
def btidOfRand (rand : Octets) (server : String) : Btid :=
  ⟨String.ofList (base64 rand), server⟩

/-- The NAF finds the home network and the BSF of the UE in the B-TID. -/
@[req "REQ-33220-4.4.7-004"]
theorem btid_home (rand : Octets) (server : String) :
    (btidOfRand rand server).server = server := rfl

/-- How `Ks` was established. -/
inductive Method where
  | gbaMe
  | gbaU
  | twoG
  | digest (nonce : Octets)
  deriving DecidableEq, Repr

/-- What the BSF stores for a bootstrapping. -/
structure Session where
  btid : Btid
  impi : Octets
  ks : Octets
  /-- RAND (the nonce for GBA_Digest is kept in `method`). -/
  rand : Octets
  method : Method
  /-- Bootstrapping time. -/
  boot : Nat
  /-- Expiry time of `Ks`. -/
  expiry : Nat
  guss : Guss
  deriving DecidableEq, Repr

structure Bsf where
  name : String
  sessions : List Session := []
  /-- Stored `(TMPI, IMPI)` pairs. -/
  tmpis : List (String × Octets) := []
  deriving DecidableEq, Repr

/-- The BSF keeps `Ks` with the B-TID until its lifetime ends or `Ks` is updated:
a new bootstrapping replaces the previous session of the same private identity. -/
@[req "REQ-33220-4.5.2-019"]
def Bsf.store (b : Bsf) (s : Session) : Bsf :=
  { b with sessions := s :: b.sessions.filter fun t => t.impi != s.impi }

/-- After storing, a private identity has exactly the new session. -/
theorem Bsf.store_unique (b : Bsf) (s t : Session) (ht : t ∈ (b.store s).sessions)
    (hi : t.impi = s.impi) : t = s := by
  simp only [Bsf.store, List.mem_cons, List.mem_filter, bne_iff_ne] at ht
  rcases ht with rfl | ⟨-, h⟩
  · rfl
  · exact absurd hi h

/-- Sessions of other identities are untouched. -/
theorem Bsf.store_other (b : Bsf) (s t : Session) (hi : t.impi ≠ s.impi) :
    t ∈ (b.store s).sessions ↔ t ∈ b.sessions := by
  have e : t ≠ s := fun h => hi (by rw [h])
  simp [Bsf.store, e, hi]

/-! ## Temporary identity (clause 4.4.13 and Annex B.4) -/

/-- The product token both ends send on Ub. -/
@[req "REQ-33220-4.5.2-003" "REQ-33220-4.5.2-004" "REQ-33220-5.3.2-003" "REQ-33220-5.3.2-004"]
def tmpiToken : String := "3gpp-gba-tmpi"

/-- A new TMPI overwrites any previous TMPI of the same IMPI. -/
@[req "REQ-33220-4.5.2-012" "REQ-33220-5.3.2-013" "REQ-33220-4.4.13-001"]
def Bsf.setTmpi (b : Bsf) (t : String) (impi : Octets) : Bsf :=
  { b with tmpis := (t, impi) :: b.tmpis.filter fun p => p.2 != impi }

/-- The local policy of the BSF may delete a stored pair before it is used. -/
@[req "REQ-33220-4.4.13-002"]
def Bsf.dropTmpi (b : Bsf) (t : String) : Bsf :=
  { b with tmpis := b.tmpis.filter fun p => p.1 != t }

/-- The username of the first request. -/
inductive Username where
  | impi (i : Octets)
  | tmpi (t : String)
  deriving DecidableEq, Repr

/-- The UE uses the TMPI associated with the IMPI if it has one. -/
@[req "REQ-33220-M.6.3-008"]
def ueUsername (stored : List (String × Octets)) (impi : Octets) : Username :=
  match stored.find? fun p => p.2 == impi with
  | some p => .tmpi p.1
  | none => .impi impi

/-- The BSF recognises an IMPI or looks the TMPI up; `none` is the error answer. -/
def Bsf.resolve (b : Bsf) : Username → Option Octets
  | .impi i => some i
  | .tmpi t => b.tmpis.lookup t

/-- After an unknown TMPI the UE deletes it and retries with the IMPI. -/
def ueRetry (stored : List (String × Octets)) (impi : Octets) :
    List (String × Octets) × Username :=
  (stored.filter fun p => p.2 != impi, .impi impi)

/-- The retry always succeeds: the BSF resolves an IMPI. -/
@[req "REQ-33220-M.6.3-011" "REQ-33220-M.6.3-012"]
theorem retry_resolves (b : Bsf) (stored : List (String × Octets)) (impi : Octets) :
    b.resolve (ueRetry stored impi).2 = some impi := rfl

/-- The TMPI the BSF has just set resolves to its IMPI. -/
theorem resolve_setTmpi (b : Bsf) (t : String) (impi : Octets) :
    (b.setTmpi t impi).resolve (.tmpi t) = some impi := by
  simp [Bsf.setTmpi, Bsf.resolve]

/-- A UE supporting the temporary identity and a BSF that does not (or the reverse)
still complete the run with the IMPI. -/
@[req "REQ-33220-4.4.4-007" "REQ-33220-4.4.4-008"]
def storeTmpiIfAdvertised (peerToken : Bool) (stored : List (String × Octets)) (t : String)
    (impi : Octets) : List (String × Octets) :=
  if peerToken then (t, impi) :: stored.filter fun p => p.2 != impi else stored

theorem legacy_peer_uses_impi (b : Bsf) (impi : Octets) :
    b.resolve (ueUsername (storeTmpiIfAdvertised false [] "x" impi) impi) = some impi := rfl

/-! ## The run -/

/-- HTTP Digest AKA response: `H password challenge`. -/
abbrev Digest := Octets → Octets → Octets

/-- What the BSF does with the Digest response: check it against XRES and, on
success, compute `Ks = CK || IK`, the B-TID, the lifetime and a new TMPI. -/
@[req "REQ-33220-4.4.4-002" "REQ-33220-4.5.2-013" "REQ-33220-4.5.2-014"]
def bsfComplete (H : Digest) (b : Bsf) (av : Av) (impi response : Octets)
    (now lifetime : Nat) (guss : Guss) (method : Method) (tmpiSupport : Bool) :
    Option (Session × Bsf) :=
  if response = H av.xres av.rand then
    let s : Session :=
      { btid := btidOfRand av.rand b.name, impi, ks := av.ck ++ av.ik, rand := av.rand,
        method, boot := now, expiry := now + (guss.lifetime.getD lifetime), guss }
    let b' := b.store s
    let b'' := if tmpiSupport then
        b'.setTmpi (tmpi (av.ck ++ av.ik) av.rand impi b.name.toUTF8.toList) impi
      else b'
    some (s, b'')
  else none

/-- What the UE keeps after a run. -/
structure UeKey where
  btid : Btid
  ks : Octets
  rand : Octets
  impi : Octets
  expiry : Nat
  deriving DecidableEq, Repr

/-- The UE answers the 401 challenge (RAND, AUTN): the USIM checks AUTN and gives
RES, CK and IK; the response is computed with RES and `Ks = CK || IK`. A failed
check gives nothing. -/
@[req "REQ-33220-4.2.1-001" "REQ-33220-5.2.2-001"]
def ueAnswer (H : Digest) (usim : Usim) (rand autn : Octets) : Option (Octets × Octets) :=
  match usim rand autn with
  | .ok res ck ik => some (H res rand, ck ++ ik)
  | _ => none

/-- The UE takes the B-TID and the lifetime from the 200 OK. -/
@[req "REQ-33220-4.4.4-005" "REQ-33220-4.4.4-006" "REQ-33220-4.4.4-004"]
def ueStore (ks : Octets) (impi rand : Octets) (s : Session) : UeKey :=
  { btid := s.btid, ks, rand, impi, expiry := s.expiry }

/-- One complete bootstrapping: the challenge of the vector `av`, the answer of the
UE with `usim`, the check of the BSF. -/
def runUb (H : Digest) (usim : Usim) (b : Bsf) (av : Av) (impi : Octets)
    (now lifetime : Nat) (guss : Guss) (method : Method) (tmpiSupport : Bool) :
    Option (UeKey × Session × Bsf) := do
  let (response, ks) ← ueAnswer H usim av.rand av.autn
  let (s, b') ← bsfComplete H b av impi response now lifetime guss method tmpiSupport
  pure (ueStore ks impi av.rand s, s, b')

/-- An honest run: the USIM returns the values of the vector. The BSF creates the
session, and the UE holds the same `Ks`, B-TID and expiry time. -/
@[req "REQ-33220-4.4.4-001" "REQ-33220-4.4.4-003" "REQ-33220-4.5.2-015"]
theorem ub_agreement (H : Digest) (usim : Usim) (b : Bsf) (av : Av) (impi : Octets)
    (now lifetime : Nat) (guss : Guss) (method : Method) (t : Bool)
    (hu : usim av.rand av.autn = .ok av.xres av.ck av.ik) :
    ∃ ue s b', runUb H usim b av impi now lifetime guss method t = some (ue, s, b') ∧
      ue.ks = s.ks ∧ ue.ks = av.ck ++ av.ik ∧ ue.btid = s.btid ∧ ue.expiry = s.expiry ∧
      ue.rand = s.rand ∧ ue.impi = s.impi ∧ s ∈ b'.sessions := by
  cases t <;> simp [runUb, ueAnswer, hu, bsfComplete, ueStore, Bsf.store, Bsf.setTmpi] <;>
    exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, List.mem_cons_self ..⟩

/-- The BSF creates a session only for the response computed from XRES. -/
theorem bsfComplete_accepts_only (H : Digest) (b : Bsf) (av : Av) (impi response : Octets)
    (now lifetime : Nat) (guss : Guss) (method : Method) (t : Bool) (out : Session × Bsf)
    (h : bsfComplete H b av impi response now lifetime guss method t = some out) :
    response = H av.xres av.rand := by
  unfold bsfComplete at h
  split at h
  · assumption
  · simp at h

/-- With a Digest that does not give the same response for `res` and XRES on this
challenge, unless they are equal, an accepted response means RES = XRES. The
hypothesis is about these two passwords only: a Digest of fixed length, such as
the MD5 one of IETF RFC 3310, is not injective on all passwords, and a theorem
assuming it would say nothing about it. -/
@[req "REQ-33220-4.4.2-001"]
theorem no_session_without_aka (H : Digest) (b : Bsf) (av : Av) (impi res : Octets)
    (hH : H res av.rand = H av.xres av.rand → res = av.xres)
    (now lifetime : Nat) (guss : Guss) (method : Method) (t : Bool) (out : Session × Bsf)
    (h : bsfComplete H b av impi (H res av.rand) now lifetime guss method t = some out) :
    res = av.xres :=
  hH (bsfComplete_accepts_only H b av impi _ now lifetime guss method t out h)

/-- A UE whose USIM rejects AUTN sends no response and derives no key. -/
theorem ue_rejects_forged (H : Digest) (usim : Usim) (rand autn : Octets)
    (h : usim rand autn = .macFailure) : ueAnswer H usim rand autn = none := by
  simp [ueAnswer, h]

/-- The session keeps `Ks = CK || IK` and the lifetime: the GUSS value if the
subscriber has one, the default of the BSF otherwise. -/
@[req "REQ-33220-I.2.3-006" "REQ-33220-M.3.4-006"]
theorem bsfComplete_lifetime (H : Digest) (b : Bsf) (av : Av) (impi response : Octets)
    (now lifetime : Nat) (guss : Guss) (method : Method) (t : Bool) (s : Session) (b' : Bsf)
    (h : bsfComplete H b av impi response now lifetime guss method t = some (s, b')) :
    s.expiry = now + guss.lifetime.getD lifetime ∧ s.boot = now ∧ s.ks = av.ck ++ av.ik := by
  unfold bsfComplete at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl, rfl⟩
  · simp at h

/-- When a UE has to bootstrap: the first time it needs the NAF's keys, then only
on a renegotiation request or indication from the NAF, or when the key has
expired. -/
@[req "REQ-33220-4.5.2-001" "REQ-33220-4.5.2-002" "REQ-33220-5.3.2-001" "REQ-33220-5.3.2-002"]
def mustBootstrap (key : Option UeKey) (now : Nat) (nafAsks : Bool) : Bool :=
  match key with
  | none => true
  | some k => nafAsks || decide (k.expiry ≤ now)

@[req "REQ-33220-I.5.2-001" "REQ-33220-I.5.2-002" "REQ-33220-M.6.3-002"]
theorem keeps_valid_key (k : UeKey) (now : Nat) (h : now < k.expiry) :
    mustBootstrap (some k) now false = false := by
  simp [mustBootstrap, Nat.not_le.2 h]

/-! ## GBA_U: what the UICC does (clause 5.3.2) -/

/-- The BSF decides between GBA_U and GBA_ME from the subscription. -/
@[req "REQ-33220-5.2.2-002" "REQ-33220-5.2.2-003" "REQ-33220-4.2.3-008"]
def akaMethod (guss : Guss) : Method := if guss.gbaU then .gbaU else .gbaMe

/-- Flip the least significant bit of the last octet (XRES and RES in GBA_U). -/
def flipLsb : Octets → Octets
  | [] => []
  | [b] => [b ^^^ 0x01]
  | a :: rest => a :: flipLsb rest

theorem flipLsb_flipLsb (x : Octets) : flipLsb (flipLsb x) = x := by
  induction x with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil => simp [flipLsb, u8_xor_cancel]
    | cons b r =>
      have e : ∃ c l, flipLsb (b :: r) = c :: l := by
        cases r <;> simp [flipLsb]
      obtain ⟨c, l, e⟩ := e
      simp only [flipLsb, e]
      rw [← e, ih]

/-- The truncation of the hash of IK to 64 bits used in `MAC*`; the hash (SHA-256,
or SHA-1 for old UICCs) is a parameter. -/
def truncHash (hash : Octets → Octets) (ik : Octets) : Octets := (hash ik).take 8

/-- `AUTN* = SQN xor AK || AMF || MAC*` with `MAC* = MAC xor Trunc(hash(IK))`.
Applying it twice gives AUTN back, so the UICC recovers the MAC this way. -/
def maskAutn (hash : Octets → Octets) (ik autn : Octets) : Octets :=
  autn.take 8 ++ xorBytes (autn.drop 8) (truncHash hash ik)

theorem maskAutn_maskAutn (hash : Octets → Octets) (ik autn : Octets)
    (ha : autn.length = 16) (hh : 8 ≤ (hash ik).length) :
    maskAutn hash ik (maskAutn hash ik autn) = autn := by
  have ht : (autn.take 8).length = 8 := by simp [ha]
  unfold maskAutn
  rw [List.take_left' ht, List.drop_left' ht,
    xorBytes_cancel (autn.drop 8) (truncHash hash ik) (by simp [truncHash, ha]; omega)]
  exact List.take_append_drop 8 autn

/-- The hash the BSF and UICC use: SHA-256 when the HSS says the UICC supports it,
SHA-1 (kept only for backward compatibility) otherwise. -/
@[req "REQ-33220-5.3.2-005"]
def macHash (uiccSha256 : Bool) (sha1 : Octets → Octets) : Octets → Octets :=
  if uiccSha256 then sha256 else sha1

/-- What the BSF sends and stores in GBA_U: AUTN* and XRES with its LSB flipped. -/
def gbaUVector (hash : Octets → Octets) (av : Av) : Av :=
  { av with autn := maskAutn hash av.ik av.autn, xres := flipLsb av.xres }

/-- The UICC: recover AUTN from AUTN*, run AKA, store `Ks` on the card and give
the ME only RES with the LSB flipped. `ik` is the value the card computes from
RAND before it can remove the mask. -/
@[req "REQ-33220-5.2.1-001" "REQ-33220-5.2.1-003"]
def uiccBootstrap (hash : Octets → Octets) (usim : Usim) (ik : Octets) (rand autnStar : Octets) :
    Option (Octets × Octets) :=
  match usim rand (maskAutn hash ik autnStar) with
  | .ok res ck ik' => some (flipLsb res, ck ++ ik')
  | _ => none

/-- A genuine GBA_U challenge: the ME gets exactly the response the BSF expects,
while `Ks` stays in the first component's sibling on the UICC. -/
theorem gbaU_agreement (hash : Octets → Octets) (usim : Usim) (av : Av)
    (ha : av.autn.length = 16) (hh : 8 ≤ (hash av.ik).length)
    (hu : usim av.rand av.autn = .ok av.xres av.ck av.ik) :
    uiccBootstrap hash usim av.ik av.rand (gbaUVector hash av).autn =
      some ((gbaUVector hash av).xres, av.ck ++ av.ik) := by
  simp [uiccBootstrap, gbaUVector, maskAutn_maskAutn hash av.ik av.autn ha hh, hu]

/-- The ME never learns CK or IK: two runs that differ only in CK and IK give it
the same answer. -/
theorem uicc_me_view (hash : Octets → Octets) (ik rand autnStar res ck₁ ik₁ ck₂ ik₂ : Octets) :
    (uiccBootstrap hash (fun _ _ => .ok res ck₁ ik₁) ik rand autnStar).map Prod.fst =
      (uiccBootstrap hash (fun _ _ => .ok res ck₂ ik₂) ik rand autnStar).map Prod.fst := rfl

/-- What the UICC keeps after GBA_U: `Ks`, RAND, B-TID and lifetime. The ME may
read RAND, B-TID and lifetime, not `Ks`. -/
structure UiccGba where
  ks : Octets
  rand : Octets
  btid : Btid
  expiry : Nat
  deriving DecidableEq, Repr

structure UiccView where
  rand : Octets
  btid : Btid
  expiry : Nat
  deriving DecidableEq, Repr

@[req "REQ-33220-G.1-001" "REQ-33220-G.1-002"]
def UiccGba.meView (u : UiccGba) : UiccView := ⟨u.rand, u.btid, u.expiry⟩

theorem meView_independent_of_ks (u : UiccGba) (k : Octets) :
    ({ u with ks := k } : UiccGba).meView = u.meView := rfl

end FiveGLean.TS33220
