/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.KdfEps

/-!
# TS 33.401 clauses 6.1 to 6.3 and 7.2.1 to 7.2.3: EPS AKA and the EPS key hierarchy

* EPS AKA between the USIM/ME, the MME and the HSS (clauses 6.1.1 and 6.1.2): the
  separation bit of AUTN, the derivation of K_ASME, and the fact that CK and IK never leave
  the HSS.
* Distribution of authentication data between MMEs and SGSNs (clauses 6.1.4 to 6.1.6).
* The key hierarchy of clause 6.2: every algorithm key depends on the algorithm it is used
  with and is bound to one use.
* The key set identifier eKSI (clause 6.3).
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps

/-- A byte string. -/
abbrev Octets := List UInt8

/-! ## EPS AKA (clauses 6.1.1 and 6.1.2) -/

/-- The separation bit is bit 0 of the AMF field of AUTN, the most significant bit of the
first AMF octet (TS 33.102 Annex F). It is set to 1 for an authentication vector that is
usable only in an EPS context. -/
@[req "REQ-33401-6.1.1-009" "REQ-33401-6.1.2-002"]
def separationBit (amf : Octets) : Bool :=
  match amf with
  | b :: _ => b &&& 0x80 != 0
  | [] => false

/-- The AMF field with the separation bit forced to 1 (HSS side, network type E-UTRAN). -/
def withSeparationBit (amf : Octets) : Octets :=
  match amf with
  | b :: r => (b ||| 0x80) :: r
  | [] => []

theorem separationBit_withSeparationBit (b : UInt8) (r : Octets) :
    separationBit (withSeparationBit (b :: r)) = true := by
  simp only [withSeparationBit, separationBit, bne_iff_ne, ne_eq]
  revert b
  decide

/-- An EPS authentication vector: it holds K_ASME, never CK or IK (clause 6.1.2). -/
structure EpsAv where
  rand : Octets
  autn : Octets
  xres : Octets
  kasme : Octets
  deriving DecidableEq, Repr

/-- What the HE computes with the UMTS algorithms: the quintet before the EPS binding. -/
structure UmtsQuintet where
  rand : Octets
  amf : Octets
  sqnXorAk : Octets
  mac : Octets
  xres : Octets
  ck : Octets
  ik : Octets
  deriving DecidableEq, Repr

/-- AUTN is `SQN xor AK || AMF || MAC` (TS 33.102). -/
def UmtsQuintet.autn (q : UmtsQuintet) (amf : Octets) : Octets :=
  q.sqnXorAk ++ amf ++ q.mac

/-- The HE derives an EPS vector from a UMTS quintet: the separation bit is set to 1 and
K_ASME is bound to the serving network identity by A.2. CK and IK are not in the result. -/
@[req "REQ-33401-6.1.2-001" "REQ-33401-6.1.2-002" "REQ-33401-6.1.2-003"]
def epsAv (q : UmtsQuintet) (snid : Octets) : EpsAv :=
  let amf := withSeparationBit q.amf
  { rand := q.rand, autn := q.autn amf, xres := q.xres,
    kasme := kasmeAka q.ck q.ik snid q.sqnXorAk }

/-- The vector carries K_ASME for exactly the requested serving network. -/
theorem epsAv_kasme (q : UmtsQuintet) (snid : Octets) :
    (epsAv q snid).kasme = kasmeAka q.ck q.ik snid q.sqnXorAk := rfl

/-- Two serving networks give different inputs to the K_ASME derivation (the PLMN binding
of the key, note 3 of clause 6.1.2). -/
theorem kasme_input_binds_snid (snid snid' sqnAk : Octets) (h : snid ≠ snid')
    (h1 : snid.length < 65536) (h2 : snid'.length < 65536) (h3 : sqnAk.length < 65536) :
    inputString [fcKasme] [snid, sqnAk] ≠ inputString [fcKasme] [snid', sqnAk] := by
  intro e
  have := inputString_injective _ _ _
    (by intro p hp; simp at hp; rcases hp with rfl | rfl
        · exact h1
        · exact h3)
    (by intro p hp; simp at hp; rcases hp with rfl | rfl
        · exact h2
        · exact h3) e
  simp at this
  exact h this

/-- The authentication data request: IMSI, serving network identity, network type, and RAND
and AUTS after a synchronisation failure. -/
structure AuthDataRequest where
  imsi : Octets
  snid : Octets
  networkTypeEutran : Bool
  resync : Option (Octets × Octets)
  deriving DecidableEq, Repr

/-- The request of the MME (clause 6.1.2): RAND and AUTS accompany a synchronisation
failure. -/
@[req "REQ-33401-6.1.2-004" "REQ-33401-6.1.2-005"]
def mkAuthDataRequest (imsi snid : Octets) (failedSync : Option (Octets × Octets)) :
    AuthDataRequest :=
  { imsi, snid, networkTypeEutran := true, resync := failedSync }

/-- The MME uses the EPS authentication vectors in the order received (which is the order of
their sequence numbers). -/
@[req "REQ-33401-6.1.2-006" "REQ-33401-6.1.2-007"]
def nextVector (avs : List EpsAv) : Option (EpsAv × List EpsAv) :=
  match avs with
  | [] => none
  | a :: r => some (a, r)

/-- The answer of the USIM to a challenge (TS 33.102): the freshness and MAC checks. -/
inductive UsimVerdict
  | accepted (res ck ik : Octets)
  | macFailure
  | syncFailure (auts : Octets)
  deriving DecidableEq, Repr

/-- The reply of the UE. -/
inductive UeReply
  | response (res : Octets)
  | failure (cause : Nat) (auts : Option Octets)
  deriving DecidableEq, Repr

/-- Causes of the authentication failure message (TS 24.301 9.9.3.6: EMM cause 20 MAC
failure, 21 synchronisation failure, 26 non-EPS authentication unacceptable). -/
def causeMacFailure : Nat := 20
def causeSynchFailure : Nat := 21
def causeNonEpsAuth : Nat := 26

/-- What the ME does with a challenge: it checks the separation bit, then the USIM verdict;
on success it answers with RES and computes K_ASME from CK, IK and the SN id (A.2). -/
@[req "REQ-33401-6.1.1-009" "REQ-33401-6.1.1-010" "REQ-33401-6.1.1-011" "REQ-33401-6.1.1-012"]
def ueAuthenticate (amf snid sqnXorAk : Octets) (v : UsimVerdict) : UeReply × Option Octets :=
  if separationBit amf then
    match v with
    | .accepted res ck ik => (.response res, some (kasmeAka ck ik snid sqnXorAk))
    | .macFailure => (.failure causeMacFailure none, none)
    | .syncFailure auts => (.failure causeSynchFailure (some auts), none)
  else (.failure causeNonEpsAuth none, none)

/-- A challenge whose separation bit is 0 never yields a key. -/
theorem ueAuthenticate_no_key (amf snid sq : Octets) (v : UsimVerdict)
    (h : separationBit amf = false) : (ueAuthenticate amf snid sq v).2 = none := by
  simp [ueAuthenticate, h]

/-- UE and network agree on K_ASME after a successful run with an unmodified vector. -/
@[req "REQ-33401-6.1.1-016" "REQ-33401-6.1.1-005"]
theorem ue_network_agree_kasme (q : UmtsQuintet) (snid : Octets) (hbit : q.amf ≠ []) :
    (ueAuthenticate (withSeparationBit q.amf) snid q.sqnXorAk
      (.accepted q.xres q.ck q.ik)).2 = some (epsAv q snid).kasme := by
  obtain ⟨b, r, e⟩ : ∃ b r, q.amf = b :: r := by
    cases h : q.amf with
    | nil => exact absurd h hbit
    | cons b r => exact ⟨b, r, rfl⟩
  have hb := separationBit_withSeparationBit b r
  rw [e]
  simp [ueAuthenticate, hb, epsAv]

/-- The MME accepts the UE when RES equals XRES (clause 6.1.1). -/
def mmeChecksRes (xres res : Octets) : Bool := xres == res

/-! ## Distribution of authentication data (clauses 6.1.4 to 6.1.6) -/

/-- An EPS security context held by an MME. -/
structure StoredCtx where
  kasme : Octets
  current : Bool
  deriving DecidableEq, Repr

/-- IMSI, unused EPS vectors and EPS security contexts held for one user. -/
structure AuthData where
  imsi : Octets
  unusedAvs : List EpsAv
  contexts : List StoredCtx
  deriving DecidableEq, Repr

/-- Response of the old MME to a context request carried in a TAU or attach (clause 6.1.4):
the IMSI is returned if the user is found and the integrity check of the TAU passes. Unused
vectors and contexts may be added in the same response. -/
inductive ContextResponse
  | ok (data : AuthData)
  | notIdentified
  deriving DecidableEq, Repr

/-- Between MMEs of the same domain everything may move; between domains (PLMNs) only the
current context may (clause 6.1.5). -/
@[req "REQ-33401-6.1.4-001" "REQ-33401-6.1.4-002" "REQ-33401-6.1.4-003" "REQ-33401-6.1.4-006"]
def oldMmeResponse (found integrityOk samePlmn : Bool) (d : AuthData) : ContextResponse :=
  if found && integrityOk then
    if samePlmn then .ok d
    else .ok { d with unusedAvs := [], contexts := d.contexts.filter (·.current) }
  else .notIdentified

/-- Across domains, unused vectors are never distributed. -/
@[req "REQ-33401-6.1.5-003" "REQ-33401-6.1.5-001" "REQ-33401-6.1.5-002"]
theorem no_unused_avs_across_plmn (found ok : Bool) (d d' : AuthData)
    (h : oldMmeResponse found ok false d = .ok d') : d'.unusedAvs = [] := by
  unfold oldMmeResponse at h
  split at h
  · simp at h
    subst h
    rfl
  · simp at h

/-- Across domains, non-current contexts are never distributed. -/
@[req "REQ-33401-6.1.5-003"]
theorem only_current_ctx_across_plmn (found ok : Bool) (d d' : AuthData)
    (h : oldMmeResponse found ok false d = .ok d') : ∀ c ∈ d'.contexts, c.current = true := by
  unfold oldMmeResponse at h
  split at h
  · simp at h
    subst h
    intro c hc
    simp at hc
    exact hc.2
  · simp at h

/-- The new MME stores what it received, or starts the identification procedure (initial
attach) or rejects the TAU (clause 6.1.4 c). -/
inductive NewMmeAction
  | store (d : AuthData)
  | identifyUser
  | rejectTau
  deriving DecidableEq, Repr

@[req "REQ-33401-6.1.4-007" "REQ-33401-6.1.4-008"]
def newMmeAction (isAttach : Bool) : ContextResponse → NewMmeAction
  | .ok d => .store d
  | .notIdentified => if isAttach then .identifyUser else .rejectTau

/-- The old MME deletes the vectors and contexts that it has sent. -/
@[req "REQ-33401-6.1.4-004" "REQ-33401-6.1.4-005"]
def oldMmeAfterTransfer (d : AuthData) : AuthData :=
  { d with unusedAvs := [], contexts := [] }

/-- EPS authentication data is never forwarded to an SGSN, inside or across domains: it
holds no CK and IK (clauses 6.1.4 and 6.1.5). -/
@[req "REQ-33401-6.1.4-009" "REQ-33401-6.1.5-004"]
def epsDataToSgsn (_d : AuthData) : Option AuthData := none

/-- A node of the packet core. -/
inductive Node
  | mme (id : Nat)
  | sgsn (id : Nat)
  deriving DecidableEq, Repr

/-- May a UMTS authentication vector move from `src` to `dst`? `origin` is the SGSN the
vector was received from, if any (clause 6.1.6). -/
@[req "REQ-33401-6.1.6-001" "REQ-33401-6.1.6-002" "REQ-33401-6.1.6-003" "REQ-33401-6.1.6-004"]
def mayForwardUmtsAv (src dst : Node) (origin : Option Nat) (sameDomain : Bool) : Bool :=
  match src, dst with
  | .mme _, .mme _ => origin.isNone
  | .sgsn _, .mme _ => sameDomain
  | .mme _, .sgsn j => origin == some j
  | .sgsn _, .sgsn _ => false

/-- A vector received from an SGSN is never forwarded between MMEs. -/
theorem umts_av_not_between_mmes (a b j : Nat) (d : Bool) :
    mayForwardUmtsAv (.mme a) (.mme b) (some j) d = false := rfl

/-- A stored vector goes back only to the same SGSN. -/
theorem umts_av_only_back_to_origin (a i j : Nat) (d : Bool) (h : i ≠ j) :
    mayForwardUmtsAv (.mme a) (.sgsn i) (some j) d = false := by
  simp [mayForwardUmtsAv]
  exact fun e => h e.symm

/-- The user identification by IMSI should be invoked whenever the serving network cannot
resolve the temporary identity (clause 6.1.3). -/
@[req "REQ-33401-6.1.3-001" "REQ-33401-6.1.3-002"]
def shouldRequestImsi (hasGuti : Bool) (canResolveGuti : Bool) : Bool :=
  !(hasGuti && canResolveGuti)

/-! ## The key hierarchy (clause 6.2) -/

/-- The traffic a key protects: a kind of traffic and a direction of protection. -/
abbrev KeyRole := AlgType

/-- A key together with its binding: the role, the algorithm identity, and the key. -/
structure BoundKey where
  role : KeyRole
  alg : UInt8
  key : Octets
  deriving DecidableEq, Repr

/-- NAS keys from K_ASME, RRC and UP keys from K_eNB: 128 bits (the 128 least significant
bits of the 256-bit output, clause 6.2 and A.7). -/
@[req "REQ-33401-6.2-003" "REQ-33401-6.2-004" "REQ-33401-6.2-005" "REQ-33401-6.2-006"]
def bind (root : Octets) (role : KeyRole) (alg : UInt8) : BoundKey :=
  { role, alg := alg &&& 0x0F, key := epsAlgKey root role alg 128 }

/-- The remaining two keys of clause 6.2. -/
@[req "REQ-33401-6.2-007" "REQ-33401-6.2-008"]
def rrcKeys (keNB : Octets) (cipher integrity : UInt8) : BoundKey × BoundKey :=
  (bind keNB .rrcEnc cipher, bind keNB .rrcInt integrity)

/-- A bound key protects only traffic of its own role and algorithm. -/
@[req "REQ-33401-6.2-003" "REQ-33401-6.2-004" "REQ-33401-6.2-007" "REQ-33401-6.2-008"]
def BoundKey.mayProtect (k : BoundKey) (role : KeyRole) (alg : UInt8) : Bool :=
  k.role == role && k.alg == (alg &&& 0x0F)

theorem bind_mayProtect (root : Octets) (r : KeyRole) (a : UInt8) :
    (bind root r a).mayProtect r a = true := by
  simp [bind, BoundKey.mayProtect]

theorem bind_not_other_role (root : Octets) (r r' : KeyRole) (a b : UInt8) (h : r ≠ r') :
    (bind root r a).mayProtect r' b = false := by
  simp [bind, BoundKey.mayProtect, h]

/-- The keys depend on the algorithm: two algorithms with different identities give different
inputs to the KDF (clause 6.2, item b). -/
@[req "REQ-33401-6.2-002"]
theorem key_depends_on_algorithm (t : AlgType) (a b : UInt8) (h : a &&& 0x0F ≠ b &&& 0x0F) :
    inputString [KdfEps.fcAlgKey] [[t.code], [a &&& 0x0F]] ≠ inputString [KdfEps.fcAlgKey] [[t.code], [b &&& 0x0F]] := by
  intro e
  have := inputString_injective _ _ _
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp)
    (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> simp) e
  simp at this
  exact h this

/-- The 128-bit key is the tail of the 256-bit KDF output (the truncation of Figures 6.2-2
and 6.2-3). -/
@[req "REQ-33401-6.2-001"]
theorem epsAlgKey_128_suffix (root : Octets) (t : AlgType) (a : UInt8) :
    epsAlgKey root t a 128 <:+ kdf root [KdfEps.fcAlgKey] [[t.code], [a &&& 0x0F]] := by
  unfold epsAlgKey lsb
  exact List.drop_suffix _ _

/-! ## Key set identifier (clause 6.3) -/

/-- The type of an eKSI: native (from AKA) or mapped (from UMTS keys). -/
inductive EksiType
  | asme
  | sgsn
  deriving DecidableEq, Repr

/-- The eKSI: a type and a 3-bit value. -/
@[req "REQ-33401-6.3-001" "REQ-33401-6.3-003" "REQ-33401-6.3-004"]
structure Eksi where
  kind : EksiType
  value : Fin 8
  deriving DecidableEq, Repr

/-- The value `111` is used by the UE to say that no valid K_ASME is available; in the other
direction it is reserved, so the seven other values identify a key set. -/
@[req "REQ-33401-6.3-001" "REQ-33401-7.2.3-002"]
def Eksi.noKey : Fin 8 := 7

def Eksi.isNoKey (e : Eksi) : Bool := e.value == Eksi.noKey

/-- Network to UE: an allocated eKSI never has the value `111`. -/
def Eksi.validFromNetwork (e : Eksi) : Bool := !e.isNoKey

/-- Next free native key set identifier among the seven values. -/
def nextKsi (used : List (Fin 8)) : Option (Fin 8) :=
  (List.finRange 7).find? (fun i => !used.contains (Fin.castLE (by omega) i))
    |>.map (Fin.castLE (by omega))

/-- Allocation never returns `111`. -/
theorem nextKsi_ne_noKey (used : List (Fin 8)) (k : Fin 8) (h : nextKsi used = some k) :
    k ≠ Eksi.noKey := by
  unfold nextKsi at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨i, _, rfl⟩ := h
  intro e
  have := congrArg Fin.val e
  simp [Eksi.noKey] at this
  omega

/-- An eKSI is stored together with K_ASME and the GUTI if available (clause 6.3). -/
structure KeyBundle where
  eksi : Eksi
  kasme : Octets
  guti : Option Octets
  deriving DecidableEq, Repr

/-- K_ASME exists only after a successful AKA run or an inter-RAT procedure towards E-UTRAN
(clause 7.2.3); the UE without a valid K_ASME says so with `111`. -/
@[req "REQ-33401-7.2.3-001" "REQ-33401-7.2.3-002" "REQ-33401-6.3-002"]
inductive KasmeOrigin
  | aka
  | interRatHandover
  | interRatIdle
  deriving DecidableEq, Repr

def ueEksiToSend (b : Option KeyBundle) : Eksi :=
  match b with
  | some k => k.eksi
  | none => { kind := .asme, value := Eksi.noKey }

theorem ueEksiToSend_none : (ueEksiToSend none).isNoKey = true := by
  simp [ueEksiToSend, Eksi.isNoKey]

end FiveGLean.TS33401
