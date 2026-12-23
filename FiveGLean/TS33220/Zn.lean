/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33220.Bootstrap

/-!
# TS 33.220: the NAF key request over Zn (clauses 4.4.6, 4.5.3 and 5.3.3)

`bsfZn` is the answer of the BSF to a NAF: the NAF must be authorised for the
FQDN it names, the B-TID must be known and unexpired, the GBA type must be
acceptable and the required USSs present. It then derives the NAF keys from the
stored `Ks`.

`naf_key_agreement` composes a bootstrapping run with a key request: UE, BSF and
NAF end with the same `Ks_NAF`.
-/

namespace FiveGLean.TS33220

open FiveGLean.Crypto FiveGLean.TS33501

/-- The BSF's local configuration for one NAF. -/
structure NafPolicy where
  /-- The public host names the NAF may use. -/
  hosts : List Octets
  /-- The NAF Group of this NAF. -/
  group : Option Nat := none
  /-- The IMPI may be sent to this NAF. -/
  mayImpi : Bool := false
  /-- The USSs (by application) that may be sent to this NAF. -/
  apps : List Nat := []
  /-- The USSs that must be in the GUSS, else the request is rejected. -/
  required : List Nat := []
  /-- 2G subscribers may be served. -/
  allow2g : Bool := false
  /-- Subscribers using SIP Digest credentials may be served. -/
  allowDigest : Bool := false
  deriving DecidableEq, Repr

/-- The key request of a NAF over Zn, with its NAF_Id and the USSs it wants. -/
@[req "REQ-33220-4.5.3-007" "REQ-33220-4.5.3-006" "REQ-33220-5.3.3-010" "REQ-33220-5.3.3-009"]
structure ZnRequest where
  /-- The NAF as authenticated on Zn (or asserted by the Zn-Proxy). -/
  naf : Nat
  btid : Btid
  /-- The NAF_Id: the FQDN the UE used and the Ua protocol identifier. -/
  nafId : NafId
  /-- The applications whose USSs are requested. -/
  apps : List Nat := []
  /-- The NAF is willing to accept a `Ks_NAF` based on GBA_Digest. -/
  acceptDigest : Bool := false
  deriving DecidableEq, Repr

inductive ZnError where
  | notAuthorised
  | unknownBtid
  | typeRefused
  | missingUss
  deriving DecidableEq, Repr

/-- The keys of one NAF: `Ks_NAF` (or `Ks_ext_NAF`), and `Ks_int_NAF` in GBA_U. -/
structure NafKeys where
  ksNaf : Octets
  ksIntNaf : Option Octets := none
  deriving DecidableEq, Repr

/-- The keys derived from a session for a NAF_Id. -/
@[req "REQ-33220-4.5.2-016" "REQ-33220-5.3.2-016" "REQ-33220-4.2.1-003"]
def Session.nafKeys (s : Session) (naf : NafId) : NafKeys :=
  match s.method with
  | .gbaMe => ⟨ksNaf s.ks s.rand s.impi naf, none⟩
  | .gbaU => ⟨ksExtNaf s.ks s.rand s.impi naf, some (ksIntNaf s.ks s.rand s.impi naf)⟩
  | .twoG => ⟨ksNaf s.ks s.rand s.impi naf, none⟩
  | .digest nonce => ⟨digestKsNaf s.ks nonce s.impi naf, none⟩

/-- The answer to a successful request. -/
structure ZnAnswer where
  keys : NafKeys
  /-- Bootstrapping time. -/
  boot : Nat
  /-- Expiry time of the key. -/
  expiry : Nat
  impi : Option Octets
  usses : List Uss
  /-- The GBA type: `twoG` and `digest` are the indications to the NAF. -/
  method : Method
  deriving DecidableEq, Repr

/-- A session is available if the B-TID matches and `Ks` has not expired. -/
def Bsf.find (b : Bsf) (btid : Btid) (now : Nat) : Option Session :=
  b.sessions.find? fun s => s.btid == btid && decide (now < s.expiry)

/-- Whether the GBA type of the session may be served to this NAF: 2G and SIP
Digest subscribers only if the BSF policy allows them, and GBA_Digest keys only if
the NAF said it accepts them. -/
@[req "REQ-33220-M.5.7-021" "REQ-33220-M.5.7-023" "REQ-33220-M.6.4-016" "REQ-33220-I.4.6-020"]
def typeAccepted (p : NafPolicy) (acceptDigest : Bool) : Method → Bool
  | .gbaMe | .gbaU => true
  | .twoG => p.allow2g
  | .digest _ => acceptDigest && p.allowDigest

/-- The required USSs are all present, in the NAF's group or without group. -/
@[req "REQ-33220-4.4.6-016" "REQ-33220-4.5.3-011" "REQ-33220-I.4.6-014" "REQ-33220-M.5.7-015"]
def requiredPresent (p : NafPolicy) (g : Guss) : Bool :=
  p.required.all fun a => !(g.forGroup p.group a).isEmpty

/-- The USSs sent: those requested, found and allowed for the NAF, without the NAF
Group attribute. -/
@[req "REQ-33220-4.4.6-009" "REQ-33220-4.4.6-015" "REQ-33220-4.4.6-020" "REQ-33220-4.5.3-009"]
def selectUsses (p : NafPolicy) (g : Guss) (requested : List Nat) : List Uss :=
  (requested.filter (p.apps.contains ·)).flatMap fun a =>
    (g.forGroup p.group a).map fun u => { u with group := none }

/-- The BSF's answer to a NAF. -/
@[req "REQ-33220-4.4.6-005" "REQ-33220-4.4.6-007" "REQ-33220-4.5.3-008"]
def bsfZn (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat) (r : ZnRequest) :
    Except ZnError ZnAnswer :=
  match policy r.naf with
  | none => .error .notAuthorised
  | some p =>
    if !p.hosts.contains r.nafId.fqdn then .error .notAuthorised
    else match b.find r.btid now with
      | none => .error .unknownBtid
      | some s =>
        if !typeAccepted p r.acceptDigest s.method then .error .typeRefused
        else if !requiredPresent p s.guss then .error .missingUss
        else .ok
          { keys := s.nafKeys r.nafId, boot := s.boot, expiry := s.expiry,
            impi := if p.mayImpi then some s.impi else none,
            usses := selectUsses p s.guss r.apps, method := s.method }

/-- Everything a successful answer guarantees. -/
theorem bsfZn_ok (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat) (r : ZnRequest)
    (a : ZnAnswer) (h : bsfZn policy b now r = .ok a) :
    ∃ p s, policy r.naf = some p ∧ r.nafId.fqdn ∈ p.hosts ∧ b.find r.btid now = some s ∧
      typeAccepted p r.acceptDigest s.method = true ∧ requiredPresent p s.guss = true ∧
      a = { keys := s.nafKeys r.nafId, boot := s.boot, expiry := s.expiry,
            impi := if p.mayImpi then some s.impi else none,
            usses := selectUsses p s.guss r.apps, method := s.method } := by
  unfold bsfZn at h
  split at h
  · simp at h
  · rename_i p hp
    split at h
    · simp at h
    · rename_i hh
      split at h
      · simp at h
      · rename_i s hs
        split at h
        · simp at h
        · rename_i ht
          split at h
          · simp at h
          · rename_i hr
            simp only [Except.ok.injEq] at h
            exact ⟨p, s, hp, by simpa using hh, hs, by simpa using ht, by simpa using hr, h.symm⟩

/-- A NAF that is not authorised for the FQDN gets no key. -/
@[req "REQ-33220-I.4.6-005" "REQ-33220-I.4.6-007" "REQ-33220-M.5.7-005" "REQ-33220-M.5.7-007"]
theorem zn_requires_authorisation (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (h : ∀ p, policy r.naf = some p → r.nafId.fqdn ∉ p.hosts) :
    bsfZn policy b now r = .error .notAuthorised := by
  unfold bsfZn
  split
  · rfl
  · rename_i p hp
    simp [h p hp]

/-- An unknown or expired B-TID is reported to the NAF. -/
@[req "REQ-33220-4.5.3-010" "REQ-33220-I.5.3-011" "REQ-33220-M.6.4-015"]
theorem zn_unknown_btid (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat) (r : ZnRequest)
    (p : NafPolicy) (hp : policy r.naf = some p) (hh : r.nafId.fqdn ∈ p.hosts)
    (hn : ∀ s ∈ b.sessions, s.btid = r.btid → s.expiry ≤ now) :
    bsfZn policy b now r = .error .unknownBtid := by
  have e : b.find r.btid now = none := by
    unfold Bsf.find
    rw [List.find?_eq_none]
    intro s hs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and, Nat.not_lt]
    exact hn s hs
  simp [bsfZn, hp, hh, e]

/-- With no required USS, an absent requested USS is not an error. -/
@[req "REQ-33220-4.4.6-014" "REQ-33220-4.4.6-017" "REQ-33220-I.4.6-012" "REQ-33220-M.5.7-016"]
theorem zn_absent_uss_no_error (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (p : NafPolicy) (s : Session) (hp : policy r.naf = some p)
    (hh : r.nafId.fqdn ∈ p.hosts) (hs : b.find r.btid now = some s)
    (ht : typeAccepted p r.acceptDigest s.method = true) (hreq : p.required = []) :
    ∃ a, bsfZn policy b now r = .ok a := by
  simp [bsfZn, hp, hh, hs, ht, requiredPresent, hreq]

/-- Every USS sent was requested, is allowed for the NAF, comes from the GUSS and
carries no NAF Group. -/
@[req "REQ-33220-4.4.6-011" "REQ-33220-4.4.6-013" "REQ-33220-I.5.3-009" "REQ-33220-M.6.4-013"]
theorem selectUsses_sound (p : NafPolicy) (g : Guss) (req : List Nat) (u : Uss)
    (h : u ∈ selectUsses p g req) :
    u.group = none ∧ u.app ∈ req ∧ u.app ∈ p.apps ∧ ∃ v ∈ g.usses, u = { v with group := none } := by
  simp only [selectUsses, List.mem_flatMap, List.mem_filter, List.mem_map] at h
  obtain ⟨a, ⟨ha, hp⟩, v, hv, rfl⟩ := h
  obtain ⟨hm, hva, -⟩ := Guss.forGroup_sound _ _ _ _ hv
  exact ⟨rfl, hva ▸ ha, by rw [hva]; simpa using hp, v, hm, rfl⟩

/-- The IMPI reaches a NAF only if the BSF policy says so. -/
@[req "REQ-33220-4.4.6-012" "REQ-33220-4.5.3-013" "REQ-33220-I.5.3-014" "REQ-33220-M.6.4-020"]
theorem zn_impi_by_policy (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat) (r : ZnRequest)
    (a : ZnAnswer) (i : Octets) (h : bsfZn policy b now r = .ok a) (hi : a.impi = some i) :
    ∃ p, policy r.naf = some p ∧ p.mayImpi = true := by
  obtain ⟨p, s, hp, -, -, -, -, rfl⟩ := bsfZn_ok policy b now r a h
  refine ⟨p, hp, ?_⟩
  cases hm : p.mayImpi
  · simp [hm] at hi
  · rfl

/-- The lifetime and bootstrapping time sent over Zn are those of the session, so
the lifetime is the one the UE received over Ub. -/
@[req "REQ-33220-4.4.6-018" "REQ-33220-4.4.6-019" "REQ-33220-I.4.6-017" "REQ-33220-M.5.7-018"]
theorem zn_lifetime_of_session (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat)
    (r : ZnRequest) (a : ZnAnswer) (h : bsfZn policy b now r = .ok a) :
    ∃ s, b.find r.btid now = some s ∧ a.expiry = s.expiry ∧ a.boot = s.boot ∧ now < a.expiry := by
  obtain ⟨p, s, -, -, hs, -, -, rfl⟩ := bsfZn_ok policy b now r a h
  refine ⟨s, hs, rfl, rfl, ?_⟩
  have := List.find?_some hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-- Keys of a GBA_Digest session are only sent to a NAF that accepts them and that
the policy allows. -/
@[req "REQ-33220-M.5.7-019" "REQ-33220-M.6.4-014"]
theorem zn_digest_keys (policy : Nat → Option NafPolicy) (b : Bsf) (now : Nat) (r : ZnRequest)
    (a : ZnAnswer) (n : Octets) (h : bsfZn policy b now r = .ok a) (hm : a.method = .digest n) :
    r.acceptDigest = true ∧ ∃ p, policy r.naf = some p ∧ p.allowDigest = true := by
  obtain ⟨p, s, hp, -, -, ht, -, rfl⟩ := bsfZn_ok policy b now r a h
  simp only [] at hm
  rw [hm] at ht
  simp only [typeAccepted, Bool.and_eq_true] at ht
  exact ⟨ht.1, p, hp, ht.2⟩

/-- A session established by an AKA method is served whether or not the NAF said
anything about GBA_Digest. -/
@[req "REQ-33220-M.5.7-020" "REQ-33220-M.6.4-017"]
theorem zn_aka_any_digest_wish (p : NafPolicy) (x y : Bool) (m : Method)
    (h : m = .gbaMe ∨ m = .gbaU) : typeAccepted p x m = typeAccepted p y m := by
  rcases h with rfl | rfl <;> rfl

/-- **Key agreement of UE, BSF and NAF.** After an honest run, a NAF that is
authorised for the FQDN and asks with the UE's B-TID before expiry receives the
`Ks_NAF` that the UE derives itself from its own `Ks`, RAND and IMPI. -/
@[req "REQ-33220-4.5.2-015" "REQ-33220-4.4.6-010" "REQ-33220-4.4.7-001"]
theorem naf_key_agreement (H : Digest) (usim : Usim) (b : Bsf) (av : Av) (impi : Octets)
    (now lifetime later : Nat) (guss : Guss) (t : Bool) (policy : Nat → Option NafPolicy)
    (p : NafPolicy) (naf : Nat) (nafId : NafId)
    (hu : usim av.rand av.autn = .ok av.xres av.ck av.ik)
    (hp : policy naf = some p) (hh : nafId.fqdn ∈ p.hosts) (hreq : p.required = [])
    (hl : later < now + guss.lifetime.getD lifetime) :
    ∃ ue s b' a, runUb H usim b av impi now lifetime guss .gbaMe t = some (ue, s, b') ∧
      bsfZn policy b' later { naf, btid := ue.btid, nafId } = .ok a ∧
      a.keys.ksNaf = ksNaf ue.ks ue.rand ue.impi nafId ∧ a.expiry = ue.expiry := by
  let s : Session :=
    { btid := btidOfRand av.rand b.name, impi, ks := av.ck ++ av.ik, rand := av.rand,
      method := .gbaMe, boot := now, expiry := now + guss.lifetime.getD lifetime, guss }
  have run : ∃ b' : Bsf, runUb H usim b av impi now lifetime guss .gbaMe t =
      some (ueStore (av.ck ++ av.ik) impi av.rand s, s, b') ∧
        b'.sessions = (b.store s).sessions := by
    cases t <;> simp [runUb, ueAnswer, hu, bsfComplete, s, Bsf.setTmpi]
  obtain ⟨b', hrun, hsess⟩ := run
  have found : b'.find s.btid later = some s := by
    have e : decide (later < s.expiry) = true := by simpa [s] using hl
    simp [Bsf.find, hsess, Bsf.store, e]
  refine ⟨ueStore (av.ck ++ av.ik) impi av.rand s, s, b',
    { keys := s.nafKeys nafId, boot := s.boot, expiry := s.expiry,
      impi := if p.mayImpi then some s.impi else none,
      usses := selectUsses p s.guss [], method := s.method }, hrun, ?_, rfl, rfl⟩
  have hfind : b'.find (ueStore (av.ck ++ av.ik) impi av.rand s).btid later = some s := found
  have ht : typeAccepted p false s.method = true := rfl
  have hr : requiredPresent p s.guss = true := by simp [requiredPresent, hreq]
  simp [bsfZn, hp, hh, hfind, ht, hr]

/-! ## The NAF side (clauses 4.4.9 and 5.3.3) -/

/-- A key selection indication in the USS overrides the NAF's local policy. -/
@[req "REQ-33220-4.2.2-005" "REQ-33220-4.2.2-006" "REQ-33220-5.3.3-001" "REQ-33220-5.3.3-002"]
def nafKeyChoice (usses : List Uss) (localPolicy : KeyChoice) : KeyChoice :=
  (usses.findSome? Uss.keyChoice).getD localPolicy

/-- The UE uses a key over Ua; the NAF terminates Ua if it is not the one it uses. -/
@[req "REQ-33220-5.3.3-003" "REQ-33220-5.3.3-016" "REQ-33220-5.3.3-017" "REQ-33220-5.3.3-018"]
def nafAcceptsKey (usses : List Uss) (localPolicy used : KeyChoice) : Bool :=
  used == nafKeyChoice usses localPolicy

theorem indication_overrides (u : Uss) (rest : List Uss) (c localPolicy used : KeyChoice)
    (h : u.keyChoice = some c) :
    nafAcceptsKey (u :: rest) localPolicy used = (used == c) := by
  simp [nafAcceptsKey, nafKeyChoice, h]

/-- A key or adapted key lifetime never exceeds that of the key it comes from: the
minimum of the received and the own lifetime, or the received one if the
application has none of its own. -/
@[req "REQ-33220-4.4.9-010" "REQ-33220-4.4.9-011" "REQ-33220-4.4.9-012"]
def effectiveExpiry (parent : Nat) (own : Option Nat) : Nat :=
  match own with
  | some o => min parent o
  | none => parent

@[req "REQ-33220-4.4.9-015" "REQ-33220-4.4.9-016" "REQ-33220-4.4.9-017"]
theorem adapted_le_ks (ks : Nat) (nafOwn adaptedOwn : Option Nat) :
    effectiveExpiry (effectiveExpiry ks nafOwn) adaptedOwn ≤ effectiveExpiry ks nafOwn ∧
      effectiveExpiry ks nafOwn ≤ ks := by
  cases nafOwn <;> cases adaptedOwn <;> simp [effectiveExpiry] <;> omega

/-- What the NAF does about its current key. -/
inductive UaAction where
  | proceed
  /-- Ask the UE to bootstrap again. -/
  | renegotiate
  /-- Terminate the protocol over Ua. -/
  | terminate
  deriving DecidableEq, Repr

/-- An expired key terminates Ua; a key that expires soon or fails the local
validity condition is renegotiated. -/
@[req "REQ-33220-4.5.3-002" "REQ-33220-4.5.3-003" "REQ-33220-5.3.3-005" "REQ-33220-5.3.3-006"]
def nafCheck (expiry now margin : Nat) (localValid : Bool) : UaAction :=
  if expiry ≤ now then .terminate
  else if expiry ≤ now + margin ∨ localValid = false then .renegotiate
  else .proceed

theorem proceed_only_valid (expiry now margin : Nat) (v : Bool)
    (h : nafCheck expiry now margin v = .proceed) : now < expiry ∧ v = true := by
  unfold nafCheck at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i h1 h2
      exact ⟨by omega, by cases v <;> simp at h2 ⊢⟩

/-- The NAF serves a subscriber only if the GBA type in the Zn answer is the type
negotiated over Ua, and its own policy accepts that type. -/
@[req "REQ-33220-I.5.3-016" "REQ-33220-I.5.3-017" "REQ-33220-M.6.4-023" "REQ-33220-M.6.4-024"]
def nafServes (negotiated answered : Method) (nafAllows2g nafAllowsDigest : Bool) : Bool :=
  negotiated == answered &&
    match answered with
    | .twoG => nafAllows2g
    | .digest _ => nafAllowsDigest
    | _ => true

/-- A NAF that does not serve 2G or SIP Digest subscribers terminates Ua for them. -/
@[req "REQ-33220-I.2.2-006" "REQ-33220-I.5.3-015" "REQ-33220-M.3.2-006" "REQ-33220-M.6.4-021"]
theorem nafServes_policy (m : Method) (x y : Bool) (h : nafServes m m x y = true) :
    (m = .twoG → x = true) ∧ (∀ n, m = .digest n → y = true) := by
  constructor
  · rintro rfl; simpa [nafServes] using h
  · rintro n rfl; simpa [nafServes] using h

end FiveGLean.TS33220
