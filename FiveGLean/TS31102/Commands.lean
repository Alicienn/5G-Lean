/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS31102.Security
import FiveGLean.TS33501.SuciCompute
import FiveGLean.TS33501.UsimMilenage

/-!
# TS 31.102: AUTHENTICATE and GET IDENTITY (clauses 6 and 7)

The authentication contexts of the USIM: 3G/EPS/5G with the sequence number window of 32,
GBA, local key establishment, VGCS/VBS and MBMS, their status words and data objects; then the
SUCI calculation of GET IDENTITY. The cryptographic functions are those of TS 33.501 and
Milenage; functions the clause leaves to other specifications are parameters.
-/

namespace FiveGLean.TS31102

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS33501 FiveGLean.Crypto
open FiveGLean.Crypto.Milenage FiveGLean.TS23003 FiveGLean.TS23003.Subscriber

/-! ## Status words and preconditions (clauses 6.4, 7.1.1, 7.3.1, 7.5.1) -/

inductive Sw where
  | ok
  | incorrectMac
  | contextNotSupported
  | keyFreshnessFailure
  | noMemory
  | noMemoryMuk
  | referencedDataNotFound
  | conditionsNotSatisfied
  | insNotSupported
  deriving DecidableEq, Repr

def Sw.code : Sw → UInt8 × UInt8
  | .ok => (0x90, 0x00)
  | .incorrectMac => (0x98, 0x62)
  | .contextNotSupported => (0x98, 0x64)
  | .keyFreshnessFailure => (0x98, 0x65)
  | .noMemory => (0x98, 0x66)
  | .noMemoryMuk => (0x98, 0x67)
  | .referencedDataNotFound => (0x6A, 0x88)
  | .conditionsNotSatisfied => (0x69, 0x85)
  | .insNotSupported => (0x6D, 0x00)

theorem Sw.code_injective (a b : Sw) (h : a.code = b.code) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The state of the application when a command is received. -/
structure Session where
  usimSelected : Bool
  usimActive : Bool
  currentDfUnderAdf : Bool
  pinVerified : Bool

/-- The commands are only executable with the USIM selected and active, a current directory under
its ADF and a successful PIN verification. -/
@[req "REQ-31102-7.1.1-001" "REQ-31102-7.5.1-001"]
def commandAllowed (s : Session) : Bool :=
  s.usimSelected && s.usimActive && s.currentDfUnderAdf && s.pinVerified

theorem no_command_without_pin (s : Session) (h : s.pinVerified = false) :
    commandAllowed s = false := by
  simp [commandAllowed, h]

/-- The PIN is a global key reference, PIN2 a local one (bit 8 set); DF_TELECOM needs the PIN. -/
@[req "REQ-31102-6.4-001"]
def pinKeyReference (second : Bool) : UInt8 := if second then 0x81 else 0x01

theorem pin2_local : pinKeyReference true ≥ 0x80 ∧ pinKeyReference false < 0x80 := by decide

/-! ## Command data of the authentication (clause 7.1.2.1) -/

/-- Command data: length and RAND, then length and AUTN. -/
def encodeAuthData (rand autn : Bytes) : Bytes :=
  UInt8.ofNat rand.length :: (rand ++ UInt8.ofNat autn.length :: autn)

def readLv : Bytes → Option (Bytes × Bytes)
  | [] => none
  | n :: r => if n.toNat ≤ r.length then some (r.take n.toNat, r.drop n.toNat) else none

theorem readLv_append (v rest : Bytes) (h : v.length < 256) :
    readLv (UInt8.ofNat v.length :: (v ++ rest)) = some (v, rest) := by
  have e : (UInt8.ofNat v.length).toNat = v.length :=
    UInt8.toNat_ofNat_of_lt' (by change _ < 256; exact h)
  simp [readLv, e]

def decodeAuthData (b : Bytes) : Option (Bytes × Bytes) :=
  (readLv b).bind fun (rand, r) =>
    (readLv r).bind fun (autn, r') => if r' = [] then some (rand, autn) else none

theorem decodeAuthData_encode (rand autn : Bytes) (h1 : rand.length < 256)
    (h2 : autn.length < 256) : decodeAuthData (encodeAuthData rand autn) = some (rand, autn) := by
  have e1 := readLv_append rand (UInt8.ofNat autn.length :: autn) h1
  have e2 := readLv_append autn [] h2
  simp only [List.append_nil] at e2
  simp [decodeAuthData, encodeAuthData, e1, e2]

/-! ## Response data (clauses 7.1.1.1, 7.1.2) -/

/-- The successful 3G authentication ('DB') with RES, CK, IK and, with service n°27, Kc; or the
synchronisation failure ('DC') with AUTS. -/
inductive AuthResponse where
  | success (res ck ik : Bytes) (kc : Option Bytes)
  | syncFailure (auts : Bytes)

def lv (b : Bytes) : Bytes := UInt8.ofNat b.length :: b

def AuthResponse.encode : AuthResponse → Bytes
  | .success res ck ik kc => 0xDB :: (lv res ++ lv ck ++ lv ik ++ kc.toList.flatMap lv)
  | .syncFailure auts => 0xDC :: lv auts

def AuthResponse.decode : Bytes → Option AuthResponse
  | 0xDC :: r => (readLv r).bind fun (a, r') => if r' = [] then some (.syncFailure a) else none
  | 0xDB :: r =>
    (readLv r).bind fun (res, r1) => (readLv r1).bind fun (ck, r2) =>
      (readLv r2).bind fun (ik, r3) =>
        match r3 with
        | [] => some (.success res ck ik none)
        | _ => (readLv r3).bind fun (kc, r4) =>
          if r4 = [] then some (.success res ck ik (some kc)) else none
  | _ => none

def AuthResponse.Wf : AuthResponse → Prop
  | .success res ck ik kc =>
    res.length < 256 ∧ ck.length < 256 ∧ ik.length < 256 ∧ ∀ k ∈ kc, k.length < 256
  | .syncFailure a => a.length < 256

theorem AuthResponse.decode_encode (r : AuthResponse) (h : r.Wf) :
    AuthResponse.decode r.encode = some r := by
  have key : ∀ v rest : Bytes, v.length < 256 → readLv (lv v ++ rest) = some (v, rest) := by
    intro v rest hv
    simpa [lv] using readLv_append v rest hv
  cases r with
  | syncFailure a =>
    have := key a [] h
    rw [List.append_nil] at this
    simp [AuthResponse.encode, AuthResponse.decode, this]
  | success res ck ik kc =>
    obtain ⟨h1, h2, h3, h4⟩ := h
    have e : (AuthResponse.success res ck ik kc).encode =
        0xDB :: (lv res ++ (lv ck ++ (lv ik ++ kc.toList.flatMap lv))) := by
      simp [AuthResponse.encode]
    rw [e]
    simp only [AuthResponse.decode, key res _ h1, Option.bind_some, key ck _ h2, key ik _ h3]
    cases kc with
    | none => rfl
    | some k =>
      have k1 := key k [] (h4 k rfl)
      rw [List.append_nil] at k1
      have e2 : (some k).toList.flatMap lv = lv k := by simp
      rw [e2]
      have nil : lv k = UInt8.ofNat k.length :: k := rfl
      rw [nil] at k1 ⊢
      simp [k1]

/-! ## Sequence number window (clause 7.1.1.1) -/

/-- The highest accepted sequence number and the accepted ones still inside the window of the
last 32 generated. -/
structure SqnState where
  sqnMs : Nat
  used : List Nat

/-- A sequence number is accepted if unused and above SQN_MS, or among the last 32 below it. -/
@[req "REQ-31102-7.1.1.1-001"]
def SqnState.fresh (s : SqnState) (sqn : Nat) : Bool :=
  !s.used.contains sqn && decide (s.sqnMs < sqn + 32)

def SqnState.accept (s : SqnState) (sqn : Nat) : SqnState :=
  { sqnMs := max s.sqnMs sqn,
    used := (sqn :: s.used).filter fun u => decide (max s.sqnMs sqn < u + 32) }

/-- A number already accepted is either still in the list or has left the window. -/
def SqnState.Seen (s : SqnState) (sqn : Nat) : Prop := sqn ∈ s.used ∨ sqn + 32 ≤ s.sqnMs

theorem SqnState.accept_seen (s : SqnState) (sqn : Nat) : (s.accept sqn).Seen sqn := by
  by_cases h : max s.sqnMs sqn < sqn + 32
  · left; simp [SqnState.accept, h]
  · right; simp only [SqnState.accept]; omega

theorem SqnState.seen_preserved (s : SqnState) (x sqn : Nat) (h : s.Seen sqn) :
    (s.accept x).Seen sqn := by
  rcases h with h | h
  · by_cases w : max s.sqnMs x < sqn + 32
    · left; simp [SqnState.accept, h, w]
    · right; simp only [SqnState.accept]; omega
  · right; simp only [SqnState.accept]; omega

theorem SqnState.seen_not_fresh (s : SqnState) (sqn : Nat) (h : s.Seen sqn) :
    s.fresh sqn = false := by
  rcases h with h | h
  · simp [SqnState.fresh, h]
  · simp [SqnState.fresh, show ¬ s.sqnMs < sqn + 32 by omega]

/-- A sequence number is never accepted twice, whatever is accepted in between. -/
theorem SqnState.never_twice (s : SqnState) (sqn : Nat) (later : List Nat) :
    (later.foldl SqnState.accept (s.accept sqn)).fresh sqn = false := by
  apply SqnState.seen_not_fresh
  have : ∀ t : SqnState, t.Seen sqn → (later.foldl SqnState.accept t).Seen sqn := by
    intro t ht
    induction later generalizing t with
    | nil => exact ht
    | cons x r ih => exact ih _ (t.seen_preserved x sqn ht)
  exact this _ (s.accept_seen sqn)

/-! ## The 3G/EPS/5G context (clause 7.1.1.1) -/

/-- The USIM of one subscriber: key, OPc, service table and the sequence numbers. -/
structure UsimAuth where
  k : Octets
  opc : Octets
  ust : ServiceTable
  sqn : SqnState
  /-- The function f5** of TS 33.102 Annex J, from RAND and MAC-S, when EF_eAKA configures the
  enhanced SQN calculation. -/
  enhanced : Option (Octets → Octets → Octets) := none

def UsimAuth.milenage (u : UsimAuth) : MilenageUsim := ⟨u.k, u.opc, u.sqn.sqnMs⟩

/-- The GSM cipher key derived from CK and IK (function c3 of TS 33.102, from knowledge, see
`docs/FROM_MEMORY.md`): the xor of their two halves. -/
def c3 (ck ik : Bytes) : Bytes :=
  xorBytes (xorBytes (ck.take 8) (ck.drop 8)) (xorBytes (ik.take 8) (ik.drop 8))

/-- Bit 1 of EF_eAKA: the enhanced SQN calculation is supported. -/
def enhancedSqnSupported (efEaka : UInt8) : Bool := efEaka.toNat % 2 == 1

/-- The resynchronisation token: with the enhanced calculation SQN_MS is concealed by
f5**(RAND, MAC-S) instead of f5*(RAND). -/
def UsimAuth.auts (u : UsimAuth) (rand : Octets) : Octets :=
  match u.enhanced with
  | none => autsOf u.milenage rand
  | some f5ss =>
    let sqnMs := Kdf.natBE 6 u.sqn.sqnMs
    let macS := f1star u.k u.opc rand sqnMs [0, 0]
    xorBytes sqnMs (f5ss rand macS) ++ macS

/-- MAC is checked, then the sequence number; a success returns RES, CK, IK (and Kc with service
n°27), a stale number returns AUTS with SQN_MS and MAC-S, and neither failure changes the
USIM. -/
def authenticate3g (u : UsimAuth) (rand autn : Octets) : (Option AuthResponse × Sw) × UsimAuth :=
  if !macOk u.milenage rand autn then ((none, .incorrectMac), u)
  else
    let n := octetsToNat (autnSqn u.milenage rand autn)
    if u.sqn.fresh n then
      let ck := f3 u.k u.opc rand
      let ik := f4 u.k u.opc rand
      ((some (.success (f2 u.k u.opc rand) ck ik
          (if avail u.ust 27 then some (c3 ck ik) else none)), .ok),
        { u with sqn := u.sqn.accept n })
    else ((some (.syncFailure (u.auts rand)), .ok), u)

theorem authenticate_bad_mac (u : UsimAuth) (rand autn : Octets)
    (h : macOk u.milenage rand autn = false) :
    authenticate3g u rand autn = ((none, .incorrectMac), u) := by
  simp [authenticate3g, h]

/-- A success means a verified MAC and a fresh sequence number, which is then consumed. -/
theorem authenticate_success (u : UsimAuth) (rand autn res ck ik : Octets) (kc : Option Bytes)
    (h : (authenticate3g u rand autn).1.1 = some (.success res ck ik kc)) :
    macOk u.milenage rand autn = true ∧
      u.sqn.fresh (octetsToNat (autnSqn u.milenage rand autn)) = true ∧
      (authenticate3g u rand autn).2.sqn =
        u.sqn.accept (octetsToNat (autnSqn u.milenage rand autn)) := by
  cases m : macOk u.milenage rand autn with
  | false => simp [authenticate3g, m] at h
  | true =>
    cases f : u.sqn.fresh (octetsToNat (autnSqn u.milenage rand autn)) with
    | false => simp [authenticate3g, m, f] at h
    | true => simp [authenticate3g, m, f]

/-- The response holds Kc exactly when service n°27 is available. -/
theorem authenticate_kc (u : UsimAuth) (rand autn res ck ik : Octets) (kc : Option Bytes)
    (h : (authenticate3g u rand autn).1.1 = some (.success res ck ik kc)) :
    kc.isSome = avail u.ust 27 := by
  cases m : macOk u.milenage rand autn with
  | false => simp [authenticate3g, m] at h
  | true =>
    cases f : u.sqn.fresh (octetsToNat (autnSqn u.milenage rand autn)) with
    | false => simp [authenticate3g, m, f] at h
    | true =>
      cases a : avail u.ust 27
      all_goals
        simp [authenticate3g, m, f, a] at h
        simp [← h.2.2.2]

/-- A replay after a success is answered with a synchronisation failure, not with keys. -/
theorem authenticate_replay (u : UsimAuth) (rand autn res ck ik : Octets) (kc : Option Bytes)
    (h : (authenticate3g u rand autn).1.1 = some (.success res ck ik kc)) :
    ∀ r c i k, (authenticate3g (authenticate3g u rand autn).2 rand autn).1.1
      ≠ some (.success r c i k) := by
  intro r c i k h'
  obtain ⟨_, _, hs⟩ := authenticate_success u rand autn res ck ik kc h
  obtain ⟨_, hf, _⟩ := authenticate_success _ rand autn r c i k h'
  have same : (authenticate3g u rand autn).2.k = u.k ∧
      (authenticate3g u rand autn).2.opc = u.opc := by
    unfold authenticate3g
    split
    · exact ⟨rfl, rfl⟩
    · dsimp only
      split <;> exact ⟨rfl, rfl⟩
  have e : autnSqn (authenticate3g u rand autn).2.milenage rand autn =
      autnSqn u.milenage rand autn := by
    simp [autnSqn, UsimAuth.milenage, same.1, same.2]
  rw [e, hs] at hf
  have := SqnState.never_twice u.sqn (octetsToNat (autnSqn u.milenage rand autn)) []
  simp only [List.foldl_nil] at this
  rw [this] at hf
  exact Bool.noConfusion hf

/-- A verified MAC with a number that is not fresh gives AUTS and leaves the USIM unchanged. -/
theorem authenticate_stale (u : UsimAuth) (rand autn : Octets)
    (m : macOk u.milenage rand autn = true)
    (f : u.sqn.fresh (octetsToNat (autnSqn u.milenage rand autn)) = false) :
    authenticate3g u rand autn = ((some (.syncFailure (u.auts rand)), .ok), u) := by
  simp [authenticate3g, m, f]

/-! ## Resynchronisation with the home network (clause 7.1.1.1, TS 33.102 clause 6.3.5) -/

theorem octetsToNat_natBE6 (n : Nat) (h : n < 2 ^ 48) : octetsToNat (Kdf.natBE 6 n) = n := by
  have e : Kdf.natBE 6 n =
      [UInt8.ofNat (n / 1099511627776 % 256), UInt8.ofNat (n / 4294967296 % 256),
        UInt8.ofNat (n / 16777216 % 256), UInt8.ofNat (n / 65536 % 256),
        UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)] := by
    simp [Kdf.natBE, List.range_succ]
  have t : ∀ m : Nat, (UInt8.ofNat (m % 256)).toNat = m % 256 := fun m =>
    UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  rw [e]
  simp only [octetsToNat, List.foldl_cons, List.foldl_nil, t]
  omega

/-- The challenge the home network builds for sequence number `sqn`. -/
def autnFor (k opc rand : Octets) (sqn : Nat) (amf : Octets) : Octets :=
  xorBytes (Kdf.natBE 6 sqn) (f5 k opc rand) ++ amf ++ f1 k opc rand (Kdf.natBE 6 sqn) amf

/-- A genuine challenge with an unused sequence number above SQN_MS succeeds. The length
hypothesis is the output size of f5 (the whole exchange is run on a test set in `Tests`). -/
theorem authenticate_genuine (u : UsimAuth) (rand amf : Octets) (sqn : Nat) (a : amf.length = 2)
    (l5 : (f5 u.k u.opc rand).length = 6) (above : u.sqn.sqnMs < sqn) (unused : sqn ∉ u.sqn.used)
    (small : sqn < 2 ^ 48) :
    ∃ res ck ik kc, (authenticate3g u rand (autnFor u.k u.opc rand sqn amf)).1.1
      = some (.success res ck ik kc) := by
  have hs : (Kdf.natBE 6 sqn).length = 6 := by simp [Kdf.natBE]
  have hx : (xorBytes (Kdf.natBE 6 sqn) (f5 u.k u.opc rand)).length = 6 := by
    have := Snow3G.xorBytes_length (Kdf.natBE 6 sqn) (f5 u.k u.opc rand)
    omega
  have t6 : (autnFor u.k u.opc rand sqn amf).take 6 =
      xorBytes (Kdf.natBE 6 sqn) (f5 u.k u.opc rand) := by
    rw [autnFor, List.append_assoc]
    exact List.take_left' hx
  have q : autnSqn u.milenage rand (autnFor u.k u.opc rand sqn amf) = Kdf.natBE 6 sqn := by
    unfold autnSqn
    rw [t6]
    exact Snow3G.xorBytes_xorBytes (Kdf.natBE 6 sqn) (f5 u.k u.opc rand) (by omega)
  have m : macOk u.milenage rand (autnFor u.k u.opc rand sqn amf) = true := by
    have d6 : (autnFor u.k u.opc rand sqn amf).drop 6 =
        amf ++ f1 u.k u.opc rand (Kdf.natBE 6 sqn) amf := by
      rw [autnFor, List.append_assoc]
      exact List.drop_left' hx
    have am : autnAmf (autnFor u.k u.opc rand sqn amf) = amf := by
      rw [autnAmf, d6]
      exact List.take_left' a
    have mc : autnMac (autnFor u.k u.opc rand sqn amf)
        = f1 u.k u.opc rand (Kdf.natBE 6 sqn) amf := by
      have d8 : (autnFor u.k u.opc rand sqn amf).drop 8 =
          ((autnFor u.k u.opc rand sqn amf).drop 6).drop 2 := by rw [List.drop_drop]
      rw [autnMac, d8, d6]
      exact List.drop_left' a
    unfold macOk
    rw [q, am, mc]
    simp [UsimAuth.milenage]
  have f : u.sqn.fresh (octetsToNat (autnSqn u.milenage rand
      (autnFor u.k u.opc rand sqn amf))) = true := by
    rw [q, octetsToNat_natBE6 sqn small]
    simp [SqnState.fresh, unused, show u.sqn.sqnMs < sqn + 32 by omega]
  exact ⟨f2 u.k u.opc rand, f3 u.k u.opc rand, f4 u.k u.opc rand,
    if avail u.ust 27 then some (c3 (f3 u.k u.opc rand) (f4 u.k u.opc rand)) else none,
    by simp [authenticate3g, m, f]⟩

/-- Resynchronisation recovers: from the AUTS of a refused challenge the home network learns
SQN_MS, and its next challenge, with the number that follows, is accepted by the same USIM. -/
theorem resynchronisation_recovers (u : UsimAuth) (rand rand' amf : Octets)
    (plain : u.enhanced = none) (a : amf.length = 2)
    (l5s : (f5star u.k u.opc rand).length = 6)
    (l1s : (f1star u.k u.opc rand (Kdf.natBE 6 u.sqn.sqnMs) [0, 0]).length = 8)
    (l5 : (f5 u.k u.opc rand').length = 6) (small : u.sqn.sqnMs + 1 < 2 ^ 48)
    (unused : u.sqn.sqnMs + 1 ∉ u.sqn.used) :
    ∃ s, udmResync u.k u.opc rand (u.auts rand) = some s ∧
      ∃ res ck ik kc,
        (authenticate3g u rand' (autnFor u.k u.opc rand' (octetsToNat s + 1) amf)).1.1
          = some (.success res ck ik kc) := by
  refine ⟨Kdf.natBE 6 u.sqn.sqnMs, ?_, ?_⟩
  · simp only [UsimAuth.auts, plain]
    exact udmResync_autsOf u.milenage rand l5s l1s
  · rw [octetsToNat_natBE6 _ (by omega)]
    exact authenticate_genuine u rand' amf _ a l5 (Nat.lt_succ_self _) unused small

/-- The home network side of the enhanced calculation: MAC-S travels in clear, so it gives the
concealment key. -/
def resyncEnhanced (f5ss : Octets → Octets → Octets) (k opc rand auts : Octets) :
    Option Octets :=
  let macS := auts.drop 6
  let sqnMs := xorBytes (auts.take 6) (f5ss rand macS)
  if auts.length = 14 ∧ f1star k opc rand sqnMs [0, 0] = macS then some sqnMs else none

/-- With the enhanced calculation the home network recovers SQN_MS as well. -/
theorem resyncEnhanced_auts (u : UsimAuth) (f5ss : Octets → Octets → Octets) (rand : Octets)
    (e : u.enhanced = some f5ss)
    (l5 : (f5ss rand (f1star u.k u.opc rand (Kdf.natBE 6 u.sqn.sqnMs) [0, 0])).length = 6)
    (l1 : (f1star u.k u.opc rand (Kdf.natBE 6 u.sqn.sqnMs) [0, 0]).length = 8) :
    resyncEnhanced f5ss u.k u.opc rand (u.auts rand) = some (Kdf.natBE 6 u.sqn.sqnMs) := by
  have hs : (Kdf.natBE 6 u.sqn.sqnMs).length = 6 := by simp [Kdf.natBE]
  have au : u.auts rand =
      xorBytes (Kdf.natBE 6 u.sqn.sqnMs)
          (f5ss rand (f1star u.k u.opc rand (Kdf.natBE 6 u.sqn.sqnMs) [0, 0])) ++
        f1star u.k u.opc rand (Kdf.natBE 6 u.sqn.sqnMs) [0, 0] := by
    simp [UsimAuth.auts, e]
  have hx : (xorBytes (Kdf.natBE 6 u.sqn.sqnMs)
      (f5ss rand (f1star u.k u.opc rand (Kdf.natBE 6 u.sqn.sqnMs) [0, 0]))).length = 6 := by
    have := Snow3G.xorBytes_length (Kdf.natBE 6 u.sqn.sqnMs)
      (f5ss rand (f1star u.k u.opc rand (Kdf.natBE 6 u.sqn.sqnMs) [0, 0]))
    omega
  have back := Snow3G.xorBytes_xorBytes (Kdf.natBE 6 u.sqn.sqnMs)
    (f5ss rand (f1star u.k u.opc rand (Kdf.natBE 6 u.sqn.sqnMs) [0, 0])) (by omega)
  unfold resyncEnhanced
  rw [au]
  simp only [List.take_left' hx, List.drop_left' hx, back, List.length_append, hx, l1,
    and_self, ite_true]

/-! ## The command (clauses 7.1.1, 6.4) -/

/-- AUTHENTICATE as received by the card: nothing happens unless the USIM is selected, active,
and the PIN verified. -/
def authenticateCommand (s : Session) (u : UsimAuth) (rand autn : Octets) :
    Option (Option AuthResponse × Sw) × UsimAuth :=
  if commandAllowed s then
    (some (authenticate3g u rand autn).1, (authenticate3g u rand autn).2)
  else (none, u)

/-- Without the PIN no challenge moves the sequence number or yields keys. -/
theorem authenticateCommand_without_pin (s : Session) (u : UsimAuth) (rand autn : Octets)
    (h : s.pinVerified = false) : authenticateCommand s u rand autn = (none, u) := by
  simp [authenticateCommand, no_command_without_pin s h]

/-! ## GBA security context (clauses 7.1.1.4, 7.1.1.5) -/

/-- RES is returned with its least significant bit flipped. -/
def flipLsb (b : Bytes) : Bytes :=
  match b.reverse with
  | [] => []
  | x :: r => (r.reverse) ++ [x ^^^ 1]

theorem flipLsb_involutive (b : Bytes) : flipLsb (flipLsb b) = b := by
  unfold flipLsb
  cases h : b.reverse with
  | nil => simp_all
  | cons x r =>
    have e : b = r.reverse ++ [x] := by simpa using congrArg List.reverse h
    have i : x ^^^ 1 ^^^ 1 = x := by
      rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]
    simp [List.reverse_append, i, e]

/-- The bootstrapped key material: one bootstrapping only, with the RAND of EF_GBABP and the B-TID
that the ME writes. -/
structure GbaBootstrap where
  rand : Bytes
  ksUsim : Bytes
  btid : Option Bytes
  lifetime : Option Bytes := none

/-- A new bootstrapping replaces the previous key material and stores RAND. -/
@[req "REQ-31102-7.1.1.4-001" "REQ-31102-7.1.1.4-002" "REQ-31102-7.1.1.4-003"]
def bootstrap (_previous : Option GbaBootstrap) (rand ks : Bytes) : Option GbaBootstrap :=
  some { rand := rand, ksUsim := ks, btid := none }

theorem bootstrap_replaces (a b : Option GbaBootstrap) (rand ks : Bytes) :
    bootstrap a rand ks = bootstrap b rand ks := rfl

/-- A store of records in order of use, the most recently used or derived first. -/
abbrev Recent (α : Type) := List (Bytes × α)

/-- Store the value of a key in an existing record of it or an empty one, overwriting the least
recently used when the capacity is reached. -/
@[req "REQ-31102-7.1.1.5-002" "REQ-31102-7.1.1.5-003" "REQ-31102-7.1.1.11-002"
  "REQ-31102-7.1.1.11-003"]
def upsert {α : Type} (capacity : Nat) (s : Recent α) (key : Bytes) (v : α) : Recent α :=
  ((key, v) :: s.filter fun p => !(p.1 == key)).take capacity

theorem upsert_bounded {α : Type} (capacity : Nat) (s : Recent α) (key : Bytes) (v : α) :
    (upsert capacity s key v).length ≤ capacity := by
  simp [upsert, Nat.min_le_left]

theorem upsert_lookup {α : Type} (capacity : Nat) (s : Recent α) (key : Bytes) (v : α)
    (h : 0 < capacity) : (upsert capacity s key v).lookup key = some v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  simp [upsert]

theorem lookup_filter_ne {α : Type} (s : Recent α) (key other : Bytes) (h : other ≠ key) :
    (s.filter fun p => !(p.1 == key)).lookup other = s.lookup other := by
  induction s with
  | nil => rfl
  | cons p r ih =>
    obtain ⟨k, v⟩ := p
    by_cases e : k = key
    · have o : (other == k) = false := by simp [e, h]
      simp [List.filter, e, List.lookup, show (other == key) = false by simp [h], ih]
    · have f : (!(k == key)) = true := by simp [e]
      simp only [List.filter_cons, f, ite_true, List.lookup_cons, ih]

/-- While there is room, the keys of the other NAF identifiers are not affected. -/
@[req "REQ-31102-7.1.1.5-001"]
theorem upsert_other {α : Type} (capacity : Nat) (s : Recent α) (key other : Bytes) (v : α)
    (room : s.length < capacity) (h : other ≠ key) :
    (upsert capacity s key v).lookup other = s.lookup other := by
  have l : (s.filter fun p => !(p.1 == key)).length ≤ s.length := List.length_filter_le _ _
  unfold upsert
  rw [List.take_of_length_le (by simp; omega)]
  have o : (other == key) = false := by simp [h]
  rw [List.lookup_cons, o]
  exact lookup_filter_ne s key other h

/-- Using a key (an Authentication command) moves its record to the front. -/
def touch {α : Type} (capacity : Nat) (s : Recent α) (key : Bytes) : Recent α :=
  match s.lookup key with
  | some v => upsert capacity s key v
  | none => s

/-- The key used last is not the one overwritten by the next derivation. -/
theorem used_not_evicted {α : Type} (capacity : Nat) (s : Recent α) (key other : Bytes) (v w : α)
    (two : 2 ≤ capacity) (h : s.lookup key = some v) (ne : other ≠ key) :
    (upsert capacity (touch capacity s key) other w).lookup key = some v := by
  obtain ⟨n, rfl⟩ : ∃ n, capacity = n + 2 := ⟨capacity - 2, by omega⟩
  have k1 : (key == other) = false := by simp [Ne.symm ne]
  simp [touch, h, upsert, List.lookup_cons, k1, List.take_succ_cons]

/-- NAF derivation: without key material the status is '6985', otherwise the record of this NAF is
written and Ks_ext_NAF returned. -/
def nafDerivation (material : Option GbaBootstrap) (capacity : Nat) (s : Recent Bytes)
    (nafId : Bytes) : Sw × Recent Bytes :=
  match material with
  | none => (.conditionsNotSatisfied, s)
  | some m => (.ok, upsert capacity s nafId (m.btid.getD []))

theorem nafDerivation_needs_material (c : Nat) (s : Recent Bytes) (n : Bytes) :
    nafDerivation none c s n = (.conditionsNotSatisfied, s) := rfl

/-! ## Local key establishment (clauses 7.1.1.11, 7.1.2.6) -/

/-- The control TLV (tag '73') values: '01' derive, '02' availability check, 'DB' success. -/
inductive LocalKeyValue where
  | derive
  | checkAvailability
  | success
  deriving DecidableEq

@[req "REQ-31102-7.1.2.6.1-001" "REQ-31102-7.1.2.6.1-002" "REQ-31102-7.1.2.6.2-001"
  "REQ-31102-7.1.2.6.2-002"]
def LocalKeyValue.byte : LocalKeyValue → UInt8
  | .derive => 0x01
  | .checkAvailability => 0x02
  | .success => 0xDB

theorem LocalKeyValue.byte_injective (a b : LocalKeyValue) (h : a.byte = b.byte) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- Key derivation: the Ks_int_NAF of the NAF must exist, the UICC policy must allow the
association, and the MAC must verify. -/
def localKeyDerivation (ksKnown authorised macValid : Bool) : Sw :=
  if !ksKnown then .referencedDataNotFound
  else if !authorised then .conditionsNotSatisfied
  else if !macValid then .incorrectMac
  else .ok

theorem localKeyDerivation_ok_iff (a b c : Bool) :
    localKeyDerivation a b c = .ok ↔ a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> simp [localKeyDerivation]

/-! ## VGCS and VBS context (clauses 7.1.1.3, 7.1.2.2) -/

/-- The key stored for a group and a master key identifier. -/
structure GroupKey where
  group : Bytes
  vkId : UInt8
  key : Bytes

/-- The group identifier is first searched among the VGCS and then the VBS identifiers; V_Ki is
the key of that group and VK_Id; the short term key is derived from it and VSTK_RAND by A8_V
(a parameter). -/
@[req "REQ-31102-7.1.1.3-001" "REQ-31102-7.1.1.3-002"]
def vstk (a8 : Bytes → Bytes → Bytes) (vgcs vbs : List Bytes) (keys : List GroupKey)
    (group : Bytes) (vkId : UInt8) (rand : Bytes) : Option Bytes :=
  if vgcs.contains group || vbs.contains group then
    (keys.find? fun k => k.group == group && k.vkId == vkId).map fun k => a8 k.key rand
  else none

theorem vstk_unknown_group (a8 : Bytes → Bytes → Bytes) (g b : List Bytes) (k : List GroupKey)
    (x : Bytes) (i : UInt8) (r : Bytes) (h : x ∉ g) (h' : x ∉ b) : vstk a8 g b k x i r = none := by
  simp [vstk, h, h']

/-- VSTK_RAND is left aligned in the L1 bytes, the unused bits to the right being zero. -/
@[req "REQ-31102-7.1.2.2-001"]
def padRand (len : Nat) (rand : Bytes) : Bytes := rand ++ List.replicate (len - rand.length) 0x00

theorem padRand_length (len : Nat) (rand : Bytes) (h : rand.length ≤ len) :
    (padRand len rand).length = len := by
  simp [padRand]; omega

/-! ## MBMS security context (clauses 7.1.1.6 to 7.1.1.10) -/

/-- The mode of the MBMS security context. -/
inductive MbmsMode where
  | mskUpdate
  | mtkGeneration
  | mskDeletion
  | mukDeletion
  deriving DecidableEq

def MbmsMode.byte : MbmsMode → UInt8
  | .mskUpdate => 0x01
  | .mtkGeneration => 0x02
  | .mskDeletion => 0x03
  | .mukDeletion => 0x04

/-- What each mode carries: the MIKEY message ('01', '02'), the Key Domain ID (3 bytes) and Key
Group part (2 bytes) ('03'), or the MUK ID data object ('04'). -/
inductive MbmsCommand where
  | mskUpdate (mikey : Bytes)
  | mtkGeneration (mikey : Bytes)
  | mskDeletion (keyDomain keyGroup : Bytes)
  | mukDeletion (mukIdTlv : Bytes)
  deriving DecidableEq

def MbmsCommand.mode : MbmsCommand → MbmsMode
  | .mskUpdate _ => .mskUpdate
  | .mtkGeneration _ => .mtkGeneration
  | .mskDeletion _ _ => .mskDeletion
  | .mukDeletion _ => .mukDeletion

def MbmsCommand.payload : MbmsCommand → Bytes
  | .mskUpdate m => m
  | .mtkGeneration m => m
  | .mskDeletion d g => d ++ g
  | .mukDeletion t => t

/-- The command object: tag '53', length, mode and then only what the mode carries. -/
@[req "REQ-31102-7.1.2.5-001" "REQ-31102-7.1.2.5-002" "REQ-31102-7.1.2.5-003"
  "REQ-31102-7.1.2.5-004"]
def MbmsCommand.tlv (c : MbmsCommand) : Tlv := ⟨0x53, c.mode.byte :: c.payload⟩

def MbmsCommand.ofTlv (t : Tlv) : Option MbmsCommand :=
  if t.tag = 0x53 then
    match t.value with
    | m :: r =>
      if m = 0x01 then some (.mskUpdate r)
      else if m = 0x02 then some (.mtkGeneration r)
      else if m = 0x03 then
        if r.length = 5 then some (.mskDeletion (r.take 3) (r.drop 3)) else none
      else if m = 0x04 then some (.mukDeletion r)
      else none
    | [] => none
  else none

/-- A deletion command has a Key Domain ID of 3 bytes and a Key Group part of 2. -/
def MbmsCommand.Wf : MbmsCommand → Prop
  | .mskDeletion d g => d.length = 3 ∧ g.length = 2
  | _ => True

theorem MbmsCommand.ofTlv_tlv (c : MbmsCommand) (h : c.Wf) :
    MbmsCommand.ofTlv c.tlv = some c := by
  cases c with
  | mskUpdate m => rfl
  | mtkGeneration m => rfl
  | mukDeletion t => rfl
  | mskDeletion d g =>
    obtain ⟨hd, hg⟩ := h
    have l : (d ++ g).length = 5 := by simp [hd, hg]
    have e : MbmsCommand.ofTlv (MbmsCommand.tlv (.mskDeletion d g))
        = some (.mskDeletion ((d ++ g).take 3) ((d ++ g).drop 3)) := by
      show (if (d ++ g).length = 5 then
        some (MbmsCommand.mskDeletion ((d ++ g).take 3) ((d ++ g).drop 3)) else none) = _
      rw [ite_eq_left l]
    rw [e, List.take_left' hd, List.drop_left' hd]

/-- The success response: tag '53', 'DB' and the returned data if any, "53 01 DB" otherwise. -/
def mbmsSuccess (data : Bytes) : Tlv := ⟨0x53, 0xDB :: data⟩

theorem mbmsSuccess_no_data : (mbmsSuccess []).encode = [0x53, 0x01, 0xDB] := by decide

/-- The MUK of an MSK update message, against the last generated and the last used. -/
@[req "REQ-31102-7.1.1.6-003" "REQ-31102-7.1.1.6-004" "REQ-31102-7.1.1.6-005"
  "REQ-31102-7.1.1.6-009"]
def mskUpdateStatus (received lastGenerated : Bytes) (lastUsed : Option Bytes)
    (macValid : Bool) : Sw :=
  if received = lastGenerated then if macValid then .ok else .incorrectMac
  else if lastUsed = some received then
    if macValid then .keyFreshnessFailure else .incorrectMac
  else .referencedDataNotFound

theorem mskUpdate_ok_iff (r g : Bytes) (u : Option Bytes) (m : Bool) :
    mskUpdateStatus r g u m = .ok ↔ r = g ∧ m = true := by
  unfold mskUpdateStatus
  split
  · cases m <;> simp_all
  · split
    · cases m <;> simp_all
    · simp_all

/-- A MIKEY message protected with the last used MUK is never accepted, only reported as a
key freshness failure. -/
theorem mskUpdate_old_muk (r g : Bytes) (h : r ≠ g) :
    mskUpdateStatus r g (some r) true = .keyFreshnessFailure := by
  simp [mskUpdateStatus, h]

/-- A record of EF_MUK: Idi, MUK ID and time stamp counter. -/
structure MukRecord where
  idi : Bytes
  mukId : Bytes
  ts : Nat

/-- A new NAF derivation or a new Idi makes the last Ks_int_NAF the last generated MUK: the
record of the Idi is updated, else an empty record is used, else the status is '9867'. -/
@[req "REQ-31102-7.1.1.6-001" "REQ-31102-7.1.1.6-002"]
def storeMuk (capacity : Nat) (file : List MukRecord) (idi mukId : Bytes) :
    Sw × List MukRecord :=
  if file.any (·.idi == idi) then
    (.ok, file.map fun r => if r.idi == idi then ⟨idi, mukId, 0⟩ else r)
  else if file.length < capacity then (.ok, file ++ [⟨idi, mukId, 0⟩])
  else (.noMemoryMuk, file)

theorem storeMuk_bounded (c : Nat) (f : List MukRecord) (i m : Bytes) (h : f.length ≤ c) :
    (storeMuk c f i m).2.length ≤ c := by
  unfold storeMuk
  split
  · simpa using h
  · split <;> simp <;> omega

/-- The MSK identifiers of one key domain and key group: key number and time stamp. -/
abbrev MskIds := List (Nat × Nat)

/-- The received MSK ID becomes the first; a different older one is kept as the second; the same
MSK ID keeps its time stamp, a new one is reset; the key number 0 (pull procedure) changes
nothing. -/
def updateMsk (old : MskIds) (keyNumber : Nat) : MskIds :=
  if keyNumber = 0 then old
  else (keyNumber, (old.lookup keyNumber).getD 0) ::
    (old.filter fun p => !(p.1 == keyNumber)).take 1

/-- The number of stored MSK IDs is '01' or '02' and they never share a key number. -/
@[req "REQ-31102-7.1.1.6-006" "REQ-31102-7.1.1.6-007" "REQ-31102-7.1.1.6-008"]
theorem updateMsk_wf (old : MskIds) (k : Nat) (hk : k ≠ 0) :
    1 ≤ (updateMsk old k).length ∧ (updateMsk old k).length ≤ 2 ∧
      ((updateMsk old k).map (·.1)).Nodup := by
  unfold updateMsk
  rw [ite_eq_right hk]
  refine ⟨by simp, by simp; omega, ?_⟩
  simp only [List.map_cons, List.nodup_cons]
  constructor
  · simp only [List.mem_map, not_exists, not_and]
    intro p hp e
    have := (List.mem_filter.1 (List.mem_of_mem_take hp)).2
    simp [e] at this
  · have : ∀ l : MskIds, ((l.take 1).map (·.1)).Nodup := fun l => by
      cases l <;> simp
    exact this _

theorem updateMsk_pull (old : MskIds) : updateMsk old 0 = old := rfl

/-- The records of EF_MSK, keyed by Key Domain ID and Key Group; without room for a new one the
status is '9866'. -/
def storeMskRecord (capacity : Nat) (file : List (Bytes × MskIds)) (key : Bytes) (k : Nat) :
    Sw × List (Bytes × MskIds) :=
  if file.any (·.1 == key) then
    (.ok, file.map fun r => if r.1 == key then (key, updateMsk r.2 k) else r)
  else if file.length < capacity then (.ok, file ++ [(key, updateMsk [] k)])
  else (.noMemory, file)

/-- Without a matching record a deletion fails with '6A88'; otherwise the records are removed
('FF'). -/
@[req "REQ-31102-7.1.1.9-001" "REQ-31102-7.1.1.9-002"]
def deleteMsk (file : List (Bytes × MskIds)) (key : Bytes) : Sw × List (Bytes × MskIds) :=
  if file.any (·.1 == key) then (.ok, file.filter fun r => !(r.1 == key))
  else (.referencedDataNotFound, file)

theorem deleteMsk_removes (f : List (Bytes × MskIds)) (k : Bytes) :
    (deleteMsk f k).2.any (·.1 == k) = false := by
  unfold deleteMsk
  split
  · simp [List.any_eq_false]
  · rename_i h
    exact Bool.eq_false_iff.2 h

/-- What a MUK deletion erases: the MUK record, the NAF key of the same NAF_ID with its EF_GBANL
record, and the Ks of the same B-TID with EF_GBABP. -/
structure MukStore where
  muks : List (Bytes × Bytes)
  nafKeys : List (Bytes × Bytes)
  bootstrap : Option Bytes

@[req "REQ-31102-7.1.1.10-001" "REQ-31102-7.1.1.10-002" "REQ-31102-7.1.1.10-003"
  "REQ-31102-7.1.1.10-004"]
def deleteMuk (s : MukStore) (nafId btid : Bytes) : Sw × MukStore :=
  if s.muks.any (·.1 == nafId) then
    (.ok, { muks := s.muks.filter fun r => !(r.1 == nafId),
            nafKeys := s.nafKeys.filter fun r => !(r.1 == nafId),
            bootstrap := s.bootstrap.filter fun b => !(b == btid) })
  else (.referencedDataNotFound, s)

theorem deleteMuk_erases (s : MukStore) (n b : Bytes) (h : (deleteMuk s n b).1 = .ok) :
    (deleteMuk s n b).2.muks.any (·.1 == n) = false ∧
      (deleteMuk s n b).2.nafKeys.any (·.1 == n) = false ∧
      (deleteMuk s n b).2.bootstrap ≠ some b := by
  unfold deleteMuk at h ⊢
  split at h
  · rename_i c
    rw [ite_eq_left c]
    refine ⟨by simp [List.any_eq_false], by simp [List.any_eq_false], ?_⟩
    simp [Option.filter_eq_some_iff]
  · cases h

/-! ## GET IDENTITY: the SUCI computed by the USIM (clauses 7.5.1, 7.5.2) -/

/-- What the USIM answers before computing anything: '6D00' if it does not support the command,
'6985' if the SUCI is computed by the ME, or unavailable, or (for 5G NSWO) without support of
5G NSWO. -/
@[req "REQ-31102-7.5.1-002" "REQ-31102-7.5.1.1-001" "REQ-31102-7.5.1.1-012"
  "REQ-31102-7.5.1.2-012"]
def getIdentityStatus (supported nswo : Bool) (ust : ServiceTable) : Sw :=
  if !supported then .insNotSupported
  else if !(avail ust 124 && avail ust 125) then .conditionsNotSatisfied
  else if nswo && !avail ust 142 then .conditionsNotSatisfied
  else .ok

theorem getIdentity_ok_iff (s n : Bool) (ust : ServiceTable) :
    getIdentityStatus s n ust = .ok ↔
      s = true ∧ avail ust 124 = true ∧ avail ust 125 = true ∧
        (n = true → avail ust 142 = true) := by
  unfold getIdentityStatus
  cases s <;> cases n <;> cases h1 : avail ust 124 <;> cases h2 : avail ust 125 <;>
    cases h3 : avail ust 142 <;> simp

/-- The NSWO context additionally needs service n°142. -/
@[req "REQ-31102-7.5.1.2-001"]
theorem nswo_needs_142 (s : Bool) (ust : ServiceTable) (h : avail ust 142 = false) :
    getIdentityStatus s true ust ≠ .ok := by
  intro e
  have := (getIdentity_ok_iff s true ust).1 e
  rw [this.2.2.2 rfl] at h
  exact Bool.noConfusion h

/-- What the USIM holds for the SUCI calculation. -/
structure SuciSource where
  homeNetwork : HomeNetworkId
  routingIndicator : RoutingIndicator
  scheme : SchemeId
  /-- Home network public key identifier and key, if provisioned. -/
  key : Option (Fin 256 × Octets)
  supiType : SupiType
  supiInput : Octets

/-- The SUCI: with no home network public key the null scheme is used, whatever scheme is
stored. -/
@[req "REQ-31102-7.5.1.1-009" "REQ-31102-7.5.1.1-010" "REQ-31102-7.5.1.2-010"
  "REQ-31102-7.5.1.1-002"]
def usimSuci (s : SuciSource) (ephPriv : Octets) : Option SuciFields :=
  match s.key with
  | none => computeSuci s.supiType s.homeNetwork s.routingIndicator 0 0 [] ephPriv s.supiInput
  | some (i, k) =>
    computeSuci s.supiType s.homeNetwork s.routingIndicator s.scheme i k ephPriv s.supiInput

theorem usimSuci_no_key (s : SuciSource) (e : Octets) (h : s.key = none) :
    usimSuci s e = some
      { supiType := s.supiType, homeNetwork := s.homeNetwork,
        routingIndicator := s.routingIndicator, scheme := 0, keyId := 0,
        schemeOutput := s.supiInput } := by
  simp [usimSuci, h, computeSuci, schemeOutput, nullScheme]

theorem computeSuci_fields (st : SupiType) (hn : HomeNetworkId) (ri : RoutingIndicator)
    (s : SchemeId) (keyId : Fin 256) (hnPub eph input : Octets) (f : SuciFields)
    (h : computeSuci st hn ri s keyId hnPub eph input = some f) :
    f.scheme = s ∧ schemeOutput s hnPub eph input = some f.schemeOutput := by
  unfold computeSuci at h
  split at h
  · cases o : schemeOutput s hnPub eph input with
    | none => simp [o] at h
    | some v =>
      simp only [o, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩
  · cases h

/-- The home network recovers the SUPI from a SUCI computed by the USIM, whether or not a key
is provisioned, when the two sides of the ECIES exchange agree on the shared secret. -/
theorem usimSuci_deconceals (s : SuciSource) (ephPriv hnPriv : Octets) (f : SuciFields)
    (agree : ∀ i k, s.key = some (i, k) → ∀ p, schemeProfile s.scheme = some p → ∀ eph,
      Ecies.ephPublic p ephPriv = some eph →
      Ecies.sharedSecret p ephPriv k = Ecies.sharedSecret p hnPriv eph)
    (h : usimSuci s ephPriv = some f) :
    sidfDeconceal f.scheme hnPriv f.schemeOutput = some s.supiInput := by
  unfold usimSuci at h
  cases hk : s.key with
  | none =>
    rw [hk] at h
    obtain ⟨e, o⟩ := computeSuci_fields _ _ _ _ _ _ _ _ _ h
    rw [e]
    exact sidf_inverts 0 [] hnPriv ephPriv _ _ (fun p hp => by
      exact absurd hp (by simp [schemeProfile])) o
  | some ik =>
    obtain ⟨i, k⟩ := ik
    rw [hk] at h
    obtain ⟨e, o⟩ := computeSuci_fields _ _ _ _ _ _ _ _ _ h
    rw [e]
    exact sidf_inverts s.scheme k hnPriv ephPriv _ _ (agree i k hk) o

/-! ## SUCI value of GET IDENTITY (clause 7.5.2) -/

/-- The first byte: '01' IMSI, '11' network specific identifier, '31' GLI, '21' GCI. -/
def suciTypeByte : SupiType → Option UInt8
  | .imsi => some 0x01
  | .nsi => some 0x11
  | .gli => some 0x31
  | .gci => some 0x21
  | .spare _ _ => none

/-- The SUCI value of an IMSI, as in the 5GS mobile identity: type byte, home network, routing
indicator, protection scheme, key identifier and scheme output. -/
structure ImsiSuci where
  plmn : Plmn
  routing : RoutingIndicator
  scheme : SchemeId
  keyId : Fin 256
  output : Bytes

def encodeImsiSuci (s : ImsiSuci) : Bytes :=
  0x01 :: (s.plmn.encode ++ encodeDigits 2 s.routing.val ++
    [UInt8.ofNat s.scheme.val, UInt8.ofNat s.keyId.val] ++ s.output)

def decodeImsiSuci : Bytes → Option ImsiSuci
  | 0x01 :: a :: b :: c :: d :: e :: s :: i :: out =>
    match FiveGLean.TS24501.IE.Mm2.PlmnId.decode [a, b, c],
        decodeRoutingIndicator [d, e] with
    | some p, some r =>
      if h : s.toNat < 16 then
        some ⟨p, r, ⟨s.toNat, h⟩, ⟨i.toNat, i.toNat_lt⟩, out⟩
      else none
    | _, _ => none
  | _ => none

/-- The network reads the SUCI value of an IMSI back field by field. -/
theorem decodeImsiSuci_encode (s : ImsiSuci) : decodeImsiSuci (encodeImsiSuci s) = some s := by
  obtain ⟨p, ⟨ds, hd⟩, sch, kid, out⟩ := s
  obtain ⟨a, b, c, pe, pd⟩ := FiveGLean.TS24501.IE.Mm2.PlmnId.encode_eq p
  have l : (encodeDigits 2 ds).length = 2 := encodeDigits_length_le4 ds hd.2
  obtain ⟨d, e, de⟩ : ∃ d e, encodeDigits 2 ds = [d, e] := by
    match h : encodeDigits 2 ds, l with
    | [d, e], _ => exact ⟨d, e, rfl⟩
  have r : decodeRoutingIndicator [d, e] = some ⟨ds, hd⟩ := by
    have q := decodeRoutingIndicator_encode ⟨ds, hd⟩
    unfold encodeRoutingIndicator at q
    unfold decodeRoutingIndicator at q ⊢
    simpa [de] using q
  have s1 : (UInt8.ofNat sch.val).toNat = sch.val :=
    UInt8.toNat_ofNat_of_lt' (by have := sch.isLt; change _ < 256; omega)
  have s2 : (UInt8.ofNat kid.val).toNat = kid.val :=
    UInt8.toNat_ofNat_of_lt' (by have := kid.isLt; change _ < 256; omega)
  have w : encodeImsiSuci ⟨p, ⟨ds, hd⟩, sch, kid, out⟩ =
      0x01 :: a :: b :: c :: d :: e :: UInt8.ofNat sch.val :: UInt8.ofNat kid.val :: out := by
    simp [encodeImsiSuci, pe, de]
  rw [w]
  simp only [decodeImsiSuci, pd, r]
  rw [dite_eq_left (show (UInt8.ofNat sch.val).toNat < 16 by rw [s1]; exact sch.isLt)]
  simp [s1]

/-- The object 'A1' of the response holds the SUCI value. -/
def suciObject (value : Bytes) : Tlv := ⟨0xA1, value⟩

theorem suciObject_roundtrip (v : Bytes) (h : v.length < 65536) :
    decodeTlvs (encodeTlvs [suciObject v]) = some [suciObject v] := by
  have w : ∀ t ∈ [suciObject v], t.Wf := by
    intro t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact ⟨show (0xA1 : UInt8) ≠ 0xFF by decide, h⟩
  simpa using decodeTlvs_encode [suciObject v] w 0

/-! ## Network identifier of an SNPN (clause 4.4.12.3) -/

/-- The four most significant bits of the assignment mode byte are ignored, and set to 0 in the
SUCI NAI. -/
@[req "REQ-31102-4.4.12.3-003" "REQ-31102-7.5.2.1-001" "REQ-31102-7.5.2.2-001"]
def assignmentMode (b : UInt8) : UInt8 := UInt8.ofNat (b.toNat % 16)

theorem assignmentMode_high_bits (b : UInt8) : (assignmentMode b).toNat < 16 := by
  have : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have e : (UInt8.ofNat (b.toNat % 16)).toNat = b.toNat % 16 :=
    UInt8.toNat_ofNat_of_lt' (by change _ < 256; omega)
  simpa [assignmentMode, e] using this

/-- The NID of the SUCI NAI comes from EF_NID with service n°146, and from the realm of
EF_SUPI_NAI otherwise. -/
@[req "REQ-31102-7.5.2.1-002" "REQ-31102-7.5.1.1-011"]
def suciNid (ust : ServiceTable) (efNid realmNid : Option Bytes) : Option Bytes :=
  if avail ust 146 then efNid else realmNid

theorem suciNid_unavailable (ust : ServiceTable) (a b : Option Bytes)
    (h : avail ust 146 = false) : suciNid ust a b = b := by
  simp [suciNid, h]

end FiveGLean.TS31102
