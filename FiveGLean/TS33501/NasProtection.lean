/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.SecurityModeAlg
import FiveGLean.TS24501.Security.Smc

/-!
# TS 33.501 clause 6.4: NAS security mechanisms

The parameters of the NAS algorithms, the two NAS connections (3GPP and non-3GPP)
sharing one security context, when NAS COUNTs restart, activation of the
protections, and the protection of the initial NAS message. Message protection
and replay checking themselves are the model of `FiveGLean.TS24501.Security`.
-/

namespace FiveGLean.TS33501

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.Security.Smc

/-- The NAS connection identifier: `0x01` for 3GPP access, `0x02` for non-3GPP. -/
@[req "REQ-33501-6.4.2.2-002"]
def nasConnectionId : Access → Fin 32
  | .threeGpp => 1
  | .nonThreeGpp => 2

/-- The two connections have different identifiers, hence separate algorithm
inputs. -/
theorem nasConnectionId_injective (a b : Access) (h : nasConnectionId a = nasConnectionId b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | simp [nasConnectionId] at h

/-- A pair of NAS COUNTs (uplink, downlink) per connection of one security context. -/
structure NasCountPairs where
  threeGpp : Nat × Nat := (0, 0)
  nonThreeGpp : Nat × Nat := (0, 0)
  deriving DecidableEq, Repr

/-- The parameters of the common security context that are specific to one connection. -/
structure NasConnectionParams where
  id : Fin 32
  uplinkCount : Nat
  downlinkCount : Nat
  deriving DecidableEq, Repr

/-- Each NAS connection has its own identifier and its own pair of NAS COUNTs, one for
uplink and one for downlink. -/
@[req "REQ-33501-6.4.2.2-001" "REQ-33501-6.4.5-001"]
def connectionParams (c : NasCountPairs) (a : Access) : NasConnectionParams :=
  let pair := match a with
    | .threeGpp => c.threeGpp
    | .nonThreeGpp => c.nonThreeGpp
  { id := nasConnectionId a, uplinkCount := pair.1, downlinkCount := pair.2 }

/-- The NAS connection identifier is what tells the connection-specific parameters apart. -/
@[req "REQ-33501-6.4.5-002"]
theorem connectionParams_differentiated (c : NasCountPairs) (a b : Access)
    (h : (connectionParams c a).id = (connectionParams c b).id) :
    connectionParams c a = connectionParams c b := by
  cases nasConnectionId_injective a b h
  rfl

/-- NAS COUNT is the 16-bit overflow counter followed by the 8-bit sequence number. -/
@[req "REQ-33501-6.4.3.1-006"]
theorem nasCount_value (c : NasCount) : c.toNat = c.overflow.val * 256 + c.sqn.val := rfl

/-- Inputs of a 128-bit NAS integrity or ciphering algorithm. -/
structure NasAlgInput where
  key : Octets
  bearer : Fin 32
  /-- 0 uplink, 1 downlink. -/
  direction : Bool
  count : BitVec 32
  deriving DecidableEq, Repr

/-- The input of a NAS algorithm for a given key, connection, direction bit and NAS COUNT. -/
def nasIntegrityInput (kNasInt : Octets) (a : Access) (downlink : Bool) (c : NasCount) :
    NasAlgInput :=
  { key := kNasInt, bearer := nasConnectionId a, direction := downlink, count := c.toCount32 }

/-- The inputs of the NAS integrity algorithm: KEY is K_NASint derived from K_AMF for that
algorithm, BEARER the NAS connection identifier, DIRECTION 0 for uplink and 1 for downlink,
COUNT the NAS COUNT. -/
@[req "REQ-33501-6.4.3.1-001" "REQ-33501-6.4.3.1-002" "REQ-33501-6.4.3.1-003"
  "REQ-33501-6.4.3.1-004"]
def nasMacInput (A : Algorithms) (algs : Algs) (kamf : Octets) (a : Access) (dir : Direction)
    (c : NasCount) : NasAlgInput :=
  { key := A.kNasInt kamf algs.integrity, bearer := nasConnectionId a,
    direction := decide (dir = .downlink), count := c.toCount32 }

/-- The MAC of a NAS message is the integrity algorithm applied with that key, COUNT and
BEARER. -/
theorem computeMac_uses_nasMacInput (A : Algorithms) (algs : Algs) (kamf : Octets) (a : Access)
    (dir : Direction) (c : NasCount) (sqn : Fin 256) (body : Bytes) (h : algs.integrity ≠ 0) :
    computeMac A algs kamf c (nasConnectionId a) dir sqn body =
      A.mac algs.integrity (nasMacInput A algs kamf a dir c).key
        (nasMacInput A algs kamf a dir c).count (nasMacInput A algs kamf a dir c).bearer dir
        (macInput sqn body) := by
  simp [computeMac, nasMacInput, h]

/-- COUNT is `0x00 || NAS COUNT`: the value of the 24-bit NAS COUNT in 32 bits. -/
@[req "REQ-33501-6.4.3.1-005"]
theorem nasIntegrityInput_count (k : Octets) (a : Access) (d : Bool) (c : NasCount) :
    (nasIntegrityInput k a d c).count.toNat = c.toNat ∧ c.toNat < 2 ^ 24 :=
  ⟨c.toCount32_toNat, c.toNat_lt⟩

/-- Ciphering takes the inputs of NAS integrity protection with K_NASenc, derived from K_AMF
for the ciphering algorithm, as KEY, and also the length of the key stream: that of the message
to cipher, in octets. -/
@[req "REQ-33501-6.4.4.1-001"]
def nasCipherInput (A : Algorithms) (algs : Algs) (kamf : Octets) (a : Access) (dir : Direction)
    (c : NasCount) (message : Octets) : NasAlgInput × Nat :=
  ({ nasMacInput A algs kamf a dir c with key := A.kNasEnc kamf algs.ciphering }, message.length)

/-- NAS ciphering applies the algorithm with that key, COUNT and BEARER. -/
theorem applyCipher_uses_nasCipherInput (A : Algorithms) (algs : Algs) (kamf : Octets)
    (a : Access) (dir : Direction) (c : NasCount) (message : Octets) (h : algs.ciphering ≠ 0) :
    applyCipher A algs kamf c (nasConnectionId a) dir message =
      A.cipher algs.ciphering (nasCipherInput A algs kamf a dir c message).1.key
        (nasCipherInput A algs kamf a dir c message).1.count
        (nasCipherInput A algs kamf a dir c message).1.bearer dir message := by
  simp [applyCipher, nasCipherInput, nasMacInput, h]

/-- Two inputs with the same key, connection and direction but different counts
are different, so no keystream is reused. -/
theorem nasIntegrityInput_count_inj (k : Octets) (a : Access) (d : Bool) (c c' : NasCount)
    (h : nasIntegrityInput k a d c = nasIntegrityInput k a d c') : c = c' := by
  simp only [nasIntegrityInput, NasAlgInput.mk.injEq] at h
  refine NasCount.toNat_inj ?_
  rw [← NasCount.toCount32_toNat c, ← NasCount.toCount32_toNat c', h.2.2.2]

/-- Events after which all NAS COUNT pairs of a context may restart at 0. -/
inductive CountReset where
  | newPartialNativeContext
  | mappedContextFromEps
  | newKamfAtTargetAmf
  deriving DecidableEq, Repr

/-- The only other events: the counts are kept. -/
inductive ContextEvent where
  | reset (r : CountReset)
  | moveBetweenAmfs
  | reactivate
  deriving DecidableEq, Repr

/-- The NAS COUNTs restart at the start value, 0, only when a new K_AMF is
taken into use. -/
@[req "REQ-33501-6.4.5-003"]
def countsAfter (e : ContextEvent) (c : NasCountPairs) : NasCountPairs :=
  match e with
  | .reset _ => {}
  | .moveBetweenAmfs | .reactivate => c

/-- After any of these resets every NAS COUNT, uplink and downlink on both connections, has
the start value zero. -/
@[req "REQ-33501-6.4.5-004"]
theorem nas_count_start_value (r : CountReset) (c : NasCountPairs) :
    (countsAfter (.reset r) c).threeGpp = (0, 0) ∧
      (countsAfter (.reset r) c).nonThreeGpp = (0, 0) := ⟨rfl, rfl⟩

theorem counts_kept_without_new_kamf (e : ContextEvent) (c : NasCountPairs)
    (h : ∀ r, e ≠ .reset r) : countsAfter e c = c := by
  cases e <;> first | rfl | exact absurd rfl (h _)

/-! ## Activation -/

/-- State of the NAS protections of a security context. -/
structure NasProtections where
  integrity : Option AlgId := none
  ciphering : Option AlgId := none
  deriving DecidableEq, Repr

/-- What can happen to the NAS protections of a context. `other` stands for every other NAS
event (primary authentication, mobility, connection release). -/
inductive NasSecurityEvent where
  | securityModeControl (a : ChosenAlgs)
  | handoverFromEpc (a : ChosenAlgs)
  | contextDeleted
  | other
  deriving DecidableEq, Repr

/-- Take the algorithms `a` into use, unless this would replace a real integrity algorithm
with the null one. -/
def takeAlgs (p : NasProtections) (a : ChosenAlgs) : NasProtections :=
  match p.integrity with
  | some i =>
    if i != 0 && a.integrity == 0 then p
    else { integrity := some a.integrity, ciphering := some a.ciphering }
  | none => { integrity := some a.integrity, ciphering := some a.ciphering }

def protectionsAfter (p : NasProtections) : NasSecurityEvent → NasProtections
  | .securityModeControl a | .handoverFromEpc a => takeAlgs p a
  | .contextDeleted => {}
  | .other => p

/-- NAS integrity is activated by the NAS SMC procedure or an inter-system handover from
EPC, and by nothing else. -/
@[req "REQ-33501-6.4.3.2-001"]
theorem integrity_activated_by_smc_or_handover (p : NasProtections) (e : NasSecurityEvent)
    (h : p.integrity = none) :
    (protectionsAfter p e).integrity ≠ none ↔
      (∃ a, e = .securityModeControl a) ∨ (∃ a, e = .handoverFromEpc a) := by
  cases e <;> simp [protectionsAfter, takeAlgs, h]

/-- The same holds for NAS confidentiality. -/
@[req "REQ-33501-6.4.4.2-001"]
theorem ciphering_activated_by_smc_or_handover (p : NasProtections) (e : NasSecurityEvent)
    (h : p.integrity = none) (hc : p.ciphering = none) :
    (protectionsAfter p e).ciphering ≠ none ↔
      (∃ a, e = .securityModeControl a) ∨ (∃ a, e = .handoverFromEpc a) := by
  cases e <;> simp [protectionsAfter, takeAlgs, h, hc]

/-- No event changes a non-null integrity algorithm to the null one. -/
@[req "REQ-33501-6.4.3.2-007"]
theorem integrity_never_downgraded (p : NasProtections) (e : NasSecurityEvent) (i : AlgId)
    (h : p.integrity = some i) (hi : i ≠ 0) : (protectionsAfter p e).integrity ≠ some 0 := by
  cases e with
  | securityModeControl a =>
    by_cases ha : a.integrity = 0 <;> simp [protectionsAfter, takeAlgs, h, hi, ha]
  | handoverFromEpc a =>
    by_cases ha : a.integrity = 0 <;> simp [protectionsAfter, takeAlgs, h, hi, ha]
  | contextDeleted => simp [protectionsAfter]
  | other => simpa [protectionsAfter, h] using hi

/-- NAS integrity stays activated until the security context is deleted. -/
@[req "REQ-33501-6.4.3.2-006"]
theorem integrity_stays_activated (p : NasProtections) (e : NasSecurityEvent)
    (h : p.integrity.isSome) (he : e ≠ .contextDeleted) :
    (protectionsAfter p e).integrity.isSome := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  cases e with
  | securityModeControl a =>
    simp only [protectionsAfter, takeAlgs, hi]
    split <;> simp [hi]
  | handoverFromEpc a =>
    simp only [protectionsAfter, takeAlgs, hi]
    split <;> simp [hi]
  | contextDeleted => exact absurd rfl he
  | other => exact h

/-- NAS confidentiality stays activated until the security context is deleted. -/
@[req "REQ-33501-6.4.4.2-004"]
theorem ciphering_stays_activated (p : NasProtections) (e : NasSecurityEvent)
    (h : p.ciphering.isSome) (he : e ≠ .contextDeleted) :
    (protectionsAfter p e).ciphering.isSome := by
  cases e with
  | securityModeControl a =>
    simp only [protectionsAfter, takeAlgs]
    split
    · split <;> simp [h]
    · rfl
  | handoverFromEpc a =>
    simp only [protectionsAfter, takeAlgs]
    split
    · split <;> simp [h]
    · rfl
  | contextDeleted => exact absurd rfl he
  | other => exact h

/-! ## Protection and reception of NAS messages

The NAS protocol model of TS 24.501 (`FiveGLean.TS24501.Security`) does the protection; the
theorems below state the rules of clauses 6.4.3 and 6.4.4 about it. -/

/-- A protected NAS message carries the NAS message authentication code of its content. -/
@[req "REQ-33501-6.4.3.0-001"]
theorem nas_protocol_integrity (A : Algorithms) (ctx ctx' : SecCtx) (b : Fin 32)
    (d : Direction) (sht : Sht) (m : Bytes) (s : Sealed)
    (h : protect A ctx b d sht m = .ok s ctx') :
    ∃ algs count, ctx.algs = some algs ∧ s.sqn = count.sqn ∧
      s.mac = computeMac A algs ctx.kamf count b d count.sqn s.body := by
  unfold protect at h
  split at h
  · cases h
  · rename_i algs ha
    split at h
    · cases h
    · rename_i count tx' _
      cases h
      exact ⟨algs, count, ha, rfl, rfl⟩

/-- A message sent ciphered carries the enciphered content. -/
@[req "REQ-33501-6.4.4.0-001" "REQ-33501-5.5.1-001"]
theorem nas_protocol_confidentiality (A : Algorithms) (ctx ctx' : SecCtx) (b : Fin 32)
    (d : Direction) (sht : Sht) (m : Bytes) (s : Sealed)
    (h : protect A ctx b d sht m = .ok s ctx') (hc : sht.ciphered = true) :
    ∃ algs count, ctx.algs = some algs ∧ s.body = applyCipher A algs ctx.kamf count b d m := by
  unfold protect at h
  split at h
  · cases h
  · rename_i algs ha
    split at h
    · cases h
    · rename_i count tx' _
      cases h
      exact ⟨algs, count, ha, by simp [hc]⟩

/-- Once the secure exchange is established, neither the UE nor the AMF accepts a NAS message
without integrity protection. -/
@[req "REQ-33501-6.4.3.2-004"]
theorem unprotected_refused_once_established (A : Algorithms) (classify : Bytes → MsgView)
    (p : CheckParams) (r : RxSide) (m : Bytes) (h : r.established = true) :
    (ueReceive A classify p r (.plain m)).1 = .discard ∧
      (amfReceive A classify p r (.plain m)).1 = .discard := by
  simp [ueReceive, amfReceive, h]

/-- Before that, a message without integrity protection is accepted exactly in the cases
TS 24.501 lists, where it cannot be protected. -/
@[req "REQ-33501-6.4.3.2-005"]
theorem unprotected_only_in_listed_cases (A : Algorithms) (classify : Bytes → MsgView)
    (p : CheckParams) (r : RxSide) (m : Bytes) (h : r.established = false) :
    ((ueReceive A classify p r (.plain m)).1 = .process m false ↔
        ueMayProcessUnprotected (classify m) = true) ∧
      ((amfReceive A classify p r (.plain m)).1 = .process m false ↔
        amfMayProcessUnprotected (classify m) = true) := by
  constructor
  · simp only [ueReceive, h]
    cases ueMayProcessUnprotected (classify m) <;> simp
  · simp only [amfReceive, h]
    cases amfMayProcessUnprotected (classify m) <;> simp

/-- At any time, a NAS message without integrity protection is processed only in the cases
TS 24.501 lists as exceptions, and only before the secure exchange is established. -/
theorem unprotected_processed_only_as_exception (A : Algorithms) (classify : Bytes → MsgView)
    (p : CheckParams) (r : RxSide) (m : Bytes) :
    ((ueReceive A classify p r (.plain m)).1 = .process m false →
        r.established = false ∧ ueMayProcessUnprotected (classify m) = true) ∧
      ((amfReceive A classify p r (.plain m)).1 = .process m false →
        r.established = false ∧ amfMayProcessUnprotected (classify m) = true) := by
  cases h : r.established
  · have k := unprotected_only_in_listed_cases A classify p r m h
    exact ⟨fun x => ⟨rfl, k.1.mp x⟩, fun x => ⟨rfl, k.2.mp x⟩⟩
  · have k := unprotected_refused_once_established A classify p r m h
    exact ⟨fun x => by simp [k.1] at x, fun x => by simp [k.2] at x⟩

/-- The AMF sends the Security Mode Command, which names the selected algorithms, integrity
protected with the new context and not ciphered. -/
def amfSendSmc (A : Algorithms) (ctx : SecCtx) (b : Fin 32) (encode : NasSmcCommand → Bytes)
    (c : NasSmcCommand) : ProtectResult :=
  protect A ctx b .downlink .integrityNew (encode c)

/-- Each selected algorithm reaches the UE under a message authentication code: the NAS
algorithms in the NAS Security Mode Command, the RRC and UP algorithms in the AS one. -/
theorem selected_algorithms_protected (A : Algorithms) (ctx ctx' : SecCtx) (b : Fin 32)
    (encode : NasSmcCommand → Bytes) (c : NasSmcCommand) (s : Sealed)
    (h : amfSendSmc A ctx b encode c = .ok s ctx')
    (rrc up : ChosenAlgs) (kgnbKey : Octets) (nia : Octets → Octets → BitVec 32)
    (encodeAs : ChosenAlgs → ChosenAlgs → Octets) :
    (∃ algs count, ctx.algs = some algs ∧ s.body = encode c ∧
      s.mac = computeMac A algs ctx.kamf count b .downlink s.sqn s.body) ∧
    (asSmcCommand rrc up kgnbKey nia encodeAs).mac =
      nia (FiveGLean.Crypto.Kdf.algKey kgnbKey .rrcInt (UInt8.ofNat rrc.integrity.val) 128)
        (encodeAs rrc up) := by
  refine ⟨?_, rfl⟩
  unfold amfSendSmc protect at h
  split at h
  · cases h
  · rename_i algs ha
    split at h
    · cases h
    · rename_i count tx' _
      cases h
      exact ⟨algs, count, ha, rfl, rfl⟩

/-- Both the ME and the AMF check the integrity of messages and, once protection has started,
discard those with a faulty NAS-MAC and those without one. -/
@[req "REQ-33501-6.4.3.3-001" "REQ-33501-6.4.3.3-002"]
theorem failed_integrity_discarded (A : Algorithms) (classify : Bytes → MsgView)
    (p : CheckParams) (r : RxSide) (s : Sealed) (m : Bytes) (h : r.established = true)
    (hn : s.sht.newContext = false) :
    (checkCurrent A r.store p .downlink s = none →
        (ueReceive A classify p r (.sealed s)).1 = .discard) ∧
      (checkCurrent A r.store p .uplink s = none →
        (amfReceive A classify p r (.sealed s)).1 = .discard) ∧
      (ueReceive A classify p r (.plain m)).1 = .discard ∧
      (amfReceive A classify p r (.plain m)).1 = .discard := by
  refine ⟨?_, ?_, (unprotected_refused_once_established A classify p r m h).1,
    (unprotected_refused_once_established A classify p r m h).2⟩ <;>
  intro hc <;> simp [ueReceive, amfReceive, h, hn, hc]

/-- Once ciphering has started, neither side accepts a message without confidentiality
protection, whether it is only integrity protected or not protected at all. -/
@[req "REQ-33501-6.4.4.2-002"]
theorem unciphered_refused_once_established (A : Algorithms) (classify : Bytes → MsgView)
    (p : CheckParams) (r : RxSide) (s : Sealed) (m : Bytes) (h : r.established = true)
    (hn : s.sht.newContext = false) (hc : s.sht.ciphered = false) :
    (ueReceive A classify p r (.sealed s)).1 = .discard ∧
      (amfReceive A classify p r (.sealed s)).1 = .discard ∧
      (ueReceive A classify p r (.plain m)).1 = .discard ∧
      (amfReceive A classify p r (.plain m)).1 = .discard := by
  refine ⟨?_, ?_, (unprotected_refused_once_established A classify p r m h).1,
    (unprotected_refused_once_established A classify p r m h).2⟩
  · simp only [ueReceive, hn, h, hc]
    cases checkCurrent A r.store p .downlink s <;> simp
  · simp only [amfReceive, hn, h, hc]
    cases checkCurrent A r.store p .uplink s <;> simp

/-- With a non-null integrity algorithm the receiver records each accepted NAS COUNT; with
the null algorithm it records nothing: replay protection comes with integrity protection,
except with NIA0. -/
@[req "REQ-33501-6.4.3.2-002" "REQ-33501-D.1-005"]
theorem replay_protection_with_integrity (A : Algorithms) (ctx ctx' : SecCtx) (b : Fin 32)
    (d : Direction) (g : Bool) (ch : Estimate) (s : Sealed) (m : Bytes) (c : NasCount)
    (algs : Algs) (ha : ctx.algs = some algs)
    (h : check A ctx b d g ch s = .ok m c ctx') :
    ctx'.rx.accepted =
      if algs.integrity = 0 then ctx.rx.accepted else c :: ctx.rx.accepted := by
  unfold check at h
  simp only [ha] at h
  split at h
  · cases h
  · rename_i e _
    split at h
    · cases h
    · rename_i rx hv
      cases h
      unfold check.verifyRx at hv
      split at hv
      · rename_i hz
        cases hv
        simp [hz]
      · rename_i hz
        split at hv
        · cases hv
        · simp [hz, (Rx.accept_fresh hv).2]

/-- With NIA0 the receiver does not check the received NAS-MAC. -/
@[req "REQ-33501-D.1-006"]
theorem nia0_mac_not_checked (A : Algorithms) (ctx : SecCtx) (b : Fin 32) (d : Direction)
    (g : Bool) (ch : Estimate) (s : Sealed) (mac : BitVec 32) (algs : Algs)
    (ha : ctx.algs = some algs) (h : algs.integrity = 0) :
    check A ctx b d g ch { s with mac := mac } = check A ctx b d g ch s := by
  simp [check, ha, check.verifyRx, h]

/-- A message that leads to the NAS COUNT just accepted is refused. -/
theorem nas_count_accepted_once (A : Algorithms) (ctx ctx' : SecCtx) (b : Fin 32)
    (d : Direction) (g g' : Bool) (ch ch' : Estimate) (s : Sealed) (m : Bytes) (c : NasCount)
    (algs : Algs) (ha : ctx.algs = some algs) (hnull : algs.integrity ≠ 0)
    (h : check A ctx b d g ch s = .ok m c ctx') (again : Sealed)
    (h' : ctx'.rx.estimate g' ch' again.sqn = some c) :
    check A ctx' b d g' ch' again = .fail := by
  have accepted := replay_protection_with_integrity A ctx ctx' b d g ch s m c algs ha h
  rw [ite_eq_right hnull] at accepted
  have same : ctx'.algs = some algs := by
    unfold check at h
    simp only [ha] at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl
  have refused : check.verifyRx A algs ctx' c b d again = none := by
    unfold check.verifyRx
    rw [ite_eq_right hnull]
    split
    · rfl
    · simp [Rx.accept, accepted]
  unfold check
  simp only [same, h', Option.orElse, refused]

/-- The AMF protects NAS signalling with a non-null algorithm: what it sends downlink carries the
MAC that K_AMF gives over it, it accepts an uplink message only with that MAC, and it accepts the
NAS COUNT of an accepted message once. -/
@[req "REQ-33501-5.5.2-001"]
theorem amf_protects_nas_integrity (A : Algorithms) (ctx : SecCtx) (b : Fin 32) (algs : Algs)
    (ha : ctx.algs = some algs) (hnull : algs.integrity ≠ 0) :
    (∀ (sht : Sht) (m : Bytes) (s : Sealed) (ctx' : SecCtx),
      protect A ctx b .downlink sht m = .ok s ctx' →
        ∃ count : NasCount, s.sqn = count.sqn ∧
          s.mac = computeMac A algs ctx.kamf count b .downlink s.sqn s.body) ∧
    (∀ (g : Bool) (ch : Estimate) (s : Sealed) (m : Bytes) (c : NasCount) (ctx' : SecCtx),
      check A ctx b .uplink g ch s = .ok m c ctx' →
        computeMac A algs ctx.kamf c b .uplink s.sqn s.body = s.mac ∧
          ∀ (g' : Bool) (ch' : Estimate) (again : Sealed),
            ctx'.rx.estimate g' ch' again.sqn = some c →
              check A ctx' b .uplink g' ch' again = .fail) := by
  refine ⟨fun sht m s ctx' h => ?_, fun g ch s m c ctx' h => ?_⟩
  · unfold protect at h
    simp only [ha] at h
    split at h
    · cases h
    · rename_i count tx' _
      cases h
      exact ⟨count, rfl, rfl⟩
  · refine ⟨?_, fun g' ch' again h' =>
      nas_count_accepted_once A ctx ctx' b .uplink g g' ch ch' s m c algs ha hnull h again h'⟩
    unfold check at h
    simp only [ha] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hv
        cases h
        unfold check.verifyRx at hv
        rw [ite_eq_right hnull] at hv
        split at hv
        · cases hv
        · rename_i hm
          exact Classical.not_not.mp hm

/-- The receiving context after the given messages (connection, direction, how the NAS COUNT
is estimated, message) have been checked one after the other. -/
def receiveInTurn (A : Algorithms) (ctx : SecCtx) :
    List (Fin 32 × Direction × Bool × Estimate × Sealed) → SecCtx
  | [] => ctx
  | (b, d, g, ch, s) :: later =>
    match check A ctx b d g ch s with
    | .ok _ _ ctx' => receiveInTurn A ctx' later
    | .fail => receiveInTurn A ctx later

/-- Accepting a message keeps the algorithms and every NAS COUNT accepted before. -/
theorem check_keeps_accepted (A : Algorithms) {ctx ctx' : SecCtx} {b : Fin 32} {d : Direction}
    {g : Bool} {ch : Estimate} {s : Sealed} {m : Bytes} {c : NasCount}
    (h : check A ctx b d g ch s = .ok m c ctx') :
    ctx'.algs = ctx.algs ∧ ∀ x ∈ ctx.rx.accepted, x ∈ ctx'.rx.accepted := by
  unfold check at h
  split at h
  · cases h
  · rename_i algs ha
    split at h
    · cases h
    · rename_i e _
      split at h
      · cases h
      · rename_i rx hv
        cases h
        refine ⟨rfl, fun x hx => ?_⟩
        unfold check.verifyRx at hv
        split at hv
        · cases hv
          exact hx
        · split at hv
          · cases hv
          · change x ∈ rx.accepted
            rw [(Rx.accept_fresh hv).2]
            exact List.mem_cons_of_mem _ hx

theorem receiveInTurn_keeps_accepted (A : Algorithms) (c : NasCount)
    (later : List (Fin 32 × Direction × Bool × Estimate × Sealed)) :
    ∀ ctx : SecCtx, c ∈ ctx.rx.accepted →
      (receiveInTurn A ctx later).algs = ctx.algs ∧
        c ∈ (receiveInTurn A ctx later).rx.accepted := by
  induction later with
  | nil => exact fun _ hc => ⟨rfl, hc⟩
  | cons x rest ih =>
    intro ctx hc
    obtain ⟨b, d, g, ch, s⟩ := x
    unfold receiveInTurn
    split
    · rename_i ctx' h
      have kept := check_keeps_accepted A h
      have next := ih ctx' (kept.2 c hc)
      exact ⟨next.1.trans kept.1, next.2⟩
    · exact ih ctx hc

/-- The receiver accepts each NAS COUNT value only once with the same security context: after
one accepted message, and whatever it has received since, a message that leads to the same NAS
COUNT is refused. -/
@[req "REQ-33501-6.4.3.2-003"]
theorem nas_count_stays_refused (A : Algorithms) (ctx ctx' : SecCtx) (b b' : Fin 32)
    (d d' : Direction) (g g' : Bool) (ch ch' : Estimate) (s again : Sealed) (m : Bytes)
    (c : NasCount) (later : List (Fin 32 × Direction × Bool × Estimate × Sealed))
    (algs : Algs) (ha : ctx.algs = some algs) (hnull : algs.integrity ≠ 0)
    (h : check A ctx b d g ch s = .ok m c ctx')
    (h' : (receiveInTurn A ctx' later).rx.estimate g' ch' again.sqn = some c) :
    check A (receiveInTurn A ctx' later) b' d' g' ch' again = .fail := by
  have recorded := replay_protection_with_integrity A ctx ctx' b d g ch s m c algs ha h
  rw [ite_eq_right hnull] at recorded
  have still := receiveInTurn_keeps_accepted A c later ctx' (by simp [recorded])
  have same : (receiveInTurn A ctx' later).algs = some algs := by
    rw [still.1, (check_keeps_accepted A h).1, ha]
  have refused : check.verifyRx A algs (receiveInTurn A ctx' later) c b' d' again = none := by
    unfold check.verifyRx
    rw [ite_eq_right hnull]
    split
    · rfl
    · simp [Rx.accept, still.2]
  unfold check
  simp only [same, h', Option.orElse, refused]

/-- The UE is ensured that the selection of algorithms was not manipulated: it accepts a NAS
Security Mode Command only with the MAC over the message that carries the selection, and an AS
one whose indicated algorithms were changed only if the MAC of both selections coincide. -/
@[req "REQ-33501-5.11.2-004"]
theorem ue_detects_manipulated_selection (A : Algorithms) (ctx ctx' : SecCtx) (b : Fin 32)
    (g : Bool) (ch : Estimate) (s : Sealed) (m : Bytes) (c : NasCount)
    (algs : Algs) (ha : ctx.algs = some algs) (hnull : algs.integrity ≠ 0)
    (h : check A ctx b .downlink g ch s = .ok m c ctx')
    (rrc up rrc' up' : ChosenAlgs) (kgnbKey : Octets) (nia : Octets → Octets → BitVec 32)
    (encode : ChosenAlgs → ChosenAlgs → Octets)
    (accepted : ueVerifiesAsSmc { asSmcCommand rrc up kgnbKey nia encode with
      rrc := rrc', up := up' } kgnbKey nia encode = true) :
    computeMac A algs ctx.kamf c b .downlink s.sqn s.body = s.mac ∧
      nia (FiveGLean.Crypto.Kdf.algKey kgnbKey .rrcInt (UInt8.ofNat rrc'.integrity.val) 128)
          (encode rrc' up') =
        nia (FiveGLean.Crypto.Kdf.algKey kgnbKey .rrcInt (UInt8.ofNat rrc.integrity.val) 128)
          (encode rrc up) := by
  constructor
  · unfold check at h
    simp only [ha] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hv
        cases h
        unfold check.verifyRx at hv
        rw [ite_eq_right hnull] at hv
        split at hv
        · cases hv
        · rename_i hm
          exact Classical.not_not.mp hm
  · simp only [ueVerifiesAsSmc, asSmcCommand, beq_iff_eq] at accepted
    exact accepted.symm

/-- The Security Mode Complete message of the UE is integrity protected and ciphered. -/
@[req "REQ-33501-6.4.6-015"]
theorem smc_complete_protected (cfg : Config) (u : UeState) (s : Sealed) (c : Command)
    (k : Ksi) (h : Sum.inr (UeOut.accepted k) ∈ (ueOnCommand cfg u s c).2) :
    ∃ s', Sum.inl (Pdu.sealed s') ∈ (ueOnCommand cfg u s c).2 ∧
      s'.sht = .integrityCipheredNew := by
  revert h
  unfold ueOnCommand
  simp only
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · simp
  split
  · rename_i s' ctx2 hp
    intro _
    exact ⟨s', by simp, protect_sht hp⟩
  · simp

/-! ## Protection of the initial NAS message (clause 6.4.6) -/

/-- The information elements of an initial NAS message. -/
inductive InitialIe where
  | subscriptionIdentifier
  | ueSecurityCapabilities
  | ngKsi
  | movingFromEpcIndication
  | additionalGuti
  | tauRequestContainer
  | other (tag : Nat)
  deriving DecidableEq, Repr

/-- The cleartext IEs: those needed to establish security. -/
def InitialIe.isCleartext : InitialIe → Bool
  | .other _ => false
  | _ => true

structure InitialMessage where
  ies : List (InitialIe × Octets)
  deriving DecidableEq, Repr

/-- What is sent: cleartext IEs, possibly a ciphered NAS container with the whole message,
and possibly a MAC over everything. -/
structure InitialPdu where
  cleartext : List (InitialIe × Octets)
  container : Option Octets
  integrityProtected : Bool
  deriving DecidableEq, Repr

/-- With no NAS security context only the cleartext IEs are sent; with one, the whole
message goes ciphered in a container next to them, and everything is integrity protected.
`cipher` is the NAS ciphering with the current context, `encode` the NAS encoding. -/
@[req "REQ-33501-6.4.6-001" "REQ-33501-6.4.6-004" "REQ-33501-6.4.6-006"]
def initialNasPdu (ctx : Option (Octets → Octets)) (encode : InitialMessage → Octets)
    (m : InitialMessage) : InitialPdu :=
  let clear := m.ies.filter (·.1.isCleartext)
  match ctx with
  | none => { cleartext := clear, container := none, integrityProtected := false }
  | some cipher =>
    { cleartext := clear, container := some (cipher (encode m)), integrityProtected := true }

/-- With a NAS security context the UE sends the whole message, cleartext IEs and ciphered
container, under the NAS-MAC of that context. `encodePdu` is the NAS encoding of what is
sent. -/
def sendInitialNasWithContext (A : Algorithms) (context : SecCtx) (bearer : Fin 32)
    (cipher : Octets → Octets) (encode : InitialMessage → Octets) (encodePdu : InitialPdu → Octets)
    (m : InitialMessage) : ProtectResult :=
  protect A context bearer .uplink .integrity (encodePdu (initialNasPdu (some cipher) encode m))

/-- With a NAS security context the UE sends the cleartext IEs next to a NAS container holding
the whole initial message ciphered, and integrity protects all of it. -/
@[req "REQ-33501-6.4.6-002"]
theorem initial_message_with_context_has_container (A : Algorithms) (context : SecCtx)
    (bearer : Fin 32) (cipher : Octets → Octets) (encode : InitialMessage → Octets)
    (encodePdu : InitialPdu → Octets) (m : InitialMessage) :
    sendInitialNasWithContext A context bearer cipher encode encodePdu m =
      protect A context bearer .uplink .integrity
        (encodePdu
          { cleartext := m.ies.filter (·.1.isCleartext), container := some (cipher (encode m)),
            integrityProtected := true }) := rfl

/-- The message sent carries the message authentication code of all of it. -/
@[req "REQ-33501-6.4.6-007"]
theorem initial_message_carries_mac (A : Algorithms) (context context' : SecCtx) (bearer : Fin 32)
    (cipher : Octets → Octets) (encode : InitialMessage → Octets) (encodePdu : InitialPdu → Octets)
    (m : InitialMessage) (s : Sealed)
    (h : sendInitialNasWithContext A context bearer cipher encode encodePdu m = .ok s context') :
    ∃ algs count, context.algs = some algs ∧
      s.body = encodePdu (initialNasPdu (some cipher) encode m) ∧
      s.mac = computeMac A algs context.kamf count bearer .uplink count.sqn s.body := by
  unfold sendInitialNasWithContext protect at h
  split at h
  · cases h
  · rename_i algs ha
    split at h
    · cases h
    · rename_i count tx' _
      cases h
      exact ⟨algs, count, ha, rfl, rfl⟩

/-- Without a context nothing but the cleartext IEs leaves the UE. -/
@[req "REQ-33501-6.4.6-005"]
theorem no_context_only_cleartext (encode : InitialMessage → Octets) (m : InitialMessage) :
    (initialNasPdu none encode m).container = none ∧
      ∀ ie ∈ (initialNasPdu none encode m).cleartext,
        ie.1 ∈ [InitialIe.subscriptionIdentifier, .ueSecurityCapabilities, .ngKsi,
          .movingFromEpcIndication, .additionalGuti, .tauRequestContainer] := by
  refine ⟨rfl, fun ie h => ?_⟩
  simp only [initialNasPdu, List.mem_filter] at h
  have hc := h.2
  cases hi : ie.1 <;> simp [hi, InitialIe.isCleartext] at hc ⊢

/-- The context the UE holds after selecting PLMN `selected`: a context that uses NEA0 is
discarded when the UE, in 5GMM-IDLE, selects a PLMN outside the registered and equivalent
ones. -/
def contextAfterPlmnSelection (idle : Bool) (registered : List Octets) (selected : Octets)
    (context : Option SecCtx) : Option SecCtx :=
  context.filter fun c =>
    !(idle && !registered.contains selected && c.algs.any (·.ciphering == 0))

/-- After the selection the UE builds its initial NAS message as this clause says, with the
context that the selection left it, if any. -/
def initialNasAfterPlmnSelection (cipher : SecCtx → Octets → Octets) (idle : Bool)
    (registered : List Octets) (selected : Octets) (context : Option SecCtx)
    (encode : InitialMessage → Octets) (m : InitialMessage) : Option SecCtx × InitialPdu :=
  let kept := contextAfterPlmnSelection idle registered selected context
  (kept, initialNasPdu (kept.map cipher) encode m)

/-- A UE in 5GMM-IDLE that selects a PLMN outside the registered and equivalent ones discards a
context that uses NEA0, and builds its initial NAS message as one without a context. -/
@[req "REQ-33501-6.4.6-003"]
theorem nea0_context_discarded_after_plmn_selection (cipher : SecCtx → Octets → Octets)
    (registered : List Octets) (selected : Octets) (context : SecCtx) (algs : Algs)
    (encode : InitialMessage → Octets) (m : InitialMessage)
    (other : selected ∉ registered) (ha : context.algs = some algs)
    (nea0 : algs.ciphering = 0) :
    initialNasAfterPlmnSelection cipher (idle := true) registered selected (some context)
        encode m = (none, initialNasPdu none encode m) := by
  have discarded :
      contextAfterPlmnSelection true registered selected (some context) = none := by
    simp [contextAfterPlmnSelection, Option.filter, other, ha, nea0]
  simp [initialNasAfterPlmnSelection, discarded]

/-- Whether the AMF requests the full initial message again in the Security Mode
Command. -/
def amfRequestsInitialMessage (wasProtected macOk deciphered : Bool) : Bool :=
  wasProtected && (!macOk || !deciphered)

/-- The AMF has to authenticate the UE when it finds no context or the check fails. -/
def amfNeedsAuthentication (contextFound macOk : Bool) : Bool := !contextFound || !macOk

/-- The Security Mode Complete carries the full initial message if requested or
if the UE sent it unprotected. -/
def smcCompleteContainer (requested sentUnprotected : Bool) (full : Octets) : Option Octets :=
  if requested || sentUnprotected then some full else none

/-- The NAS Security Mode Complete message of the UE: the PEI when it was requested and the NAS
container. -/
structure SmcComplete where
  pei : Option Octets
  nasContainer : Option Octets
  deriving DecidableEq, Repr

/-- Step 4: the UE answers a verified Security Mode Command with the Complete message, and puts
the complete initial NAS message in its NAS container when the command asks for it or when the
initial message went unprotected. A command that fails the verification gets no Complete
message. -/
@[req "REQ-33501-6.4.6-016"]
def ueSecurityModeComplete (verified : Bool) (command : NasSmcCommand) (pei : Octets)
    (sentUnprotected : Bool) (initialMessage : Octets) : Option SmcComplete :=
  match ueSmcAnswer verified command pei with
  | .complete sentPei =>
    some ⟨sentPei,
      smcCompleteContainer command.requestInitialMessage sentUnprotected initialMessage⟩
  | .reject => none

/-- The AMF answers the message in the container, when there is one. -/
@[req "REQ-33501-6.4.6-017"]
def amfRespondsTo (container : Option Octets) (received : Octets) : Octets :=
  container.getD received

/-- A protected initial message for which the AMF has the context needs neither
authentication nor a new request, and the AMF answers the message of its container. -/
@[req "REQ-33501-6.4.6-008"]
theorem same_context_answers_container (cipher decipher : Octets → Octets)
    (encode : InitialMessage → Octets) (m : InitialMessage) (received : Octets)
    (h : ∀ x, decipher (cipher x) = x) :
    amfNeedsAuthentication true true = false ∧
      amfRequestsInitialMessage true true true = false ∧
      amfRespondsTo ((initialNasPdu (some cipher) encode m).container.map decipher) received =
        encode m := by
  simp [amfNeedsAuthentication, amfRequestsInitialMessage, amfRespondsTo, initialNasPdu, h]

/-- SMS over NAS: once NAS security is activated, the NAS Transport message is sent
integrity protected and ciphered with the security context. -/
@[req "REQ-33501-6.4.7-001"]
theorem sms_transport_protected (A : Algorithms) (st st' : Store) (bearer : Fin 32)
    (dir : Direction) (req : Sht) (m : Bytes) (s : Sealed)
    (h : send A st bearer dir true req m = .sent s st') :
    s.sht = .integrityCiphered ∧ s.sht.ciphered = true :=
  send_established rfl h

/-- The UE takes the common context into use as it is to protect its Registration Request over
an access, with the NAS COUNTs stored for that access and its NAS connection identifier. -/
@[req "REQ-33501-6.3.2.2-004" "REQ-33501-6.3.2.2-005"]
def protectRegistrationOver (A : Algorithms) (c : CommonNasContext) (a : Access)
    (request : Bytes) : ProtectResult :=
  protect A
    { ksi := c.ksi, kamf := c.kamf, algs := some c.algs, tx := (c.counts a).1,
      rx := (c.counts a).2 }
    (nasConnectionId a) .uplink .integrity request

/-! ## Two NAS connections with the same AMF (clause 6.4.2.2) -/

/-- Which security context (by a generation number) each access uses, and which
accesses are in CM-CONNECTED. -/
structure TwoAccess where
  ctx3gpp : Nat
  ctxNon3gpp : Nat
  connected3gpp : Bool
  connectedNon3gpp : Bool
  deriving DecidableEq, Repr

def TwoAccess.other (a : Access) : Access :=
  match a with
  | .threeGpp => .nonThreeGpp
  | .nonThreeGpp => .threeGpp

def TwoAccess.ctx (s : TwoAccess) : Access → Nat
  | .threeGpp => s.ctx3gpp
  | .nonThreeGpp => s.ctxNon3gpp

def TwoAccess.connected (s : TwoAccess) : Access → Bool
  | .threeGpp => s.connected3gpp
  | .nonThreeGpp => s.connectedNon3gpp

def TwoAccess.set (s : TwoAccess) (a : Access) (g : Nat) : TwoAccess :=
  match a with
  | .threeGpp => { s with ctx3gpp := g }
  | .nonThreeGpp => { s with ctxNon3gpp := g }

/-- A NAS SMC over access `a` installs the new context there. If the other access
is not connected it is switched too, otherwise it is left unchanged. -/
@[req "REQ-33501-6.4.2.2-003" "REQ-33501-6.4.2.2-004" "REQ-33501-6.4.2.2-008"]
def smcOver (s : TwoAccess) (a : Access) (g : Nat) : TwoAccess :=
  let s' := s.set a g
  if s.connected (TwoAccess.other a) then s' else s'.set (TwoAccess.other a) g

theorem connected_other_unchanged (s : TwoAccess) (a : Access) (g : Nat)
    (h : s.connected (TwoAccess.other a) = true) :
    (smcOver s a g).ctx (TwoAccess.other a) = s.ctx (TwoAccess.other a) := by
  cases a <;> simp_all [smcOver, TwoAccess.set, TwoAccess.ctx, TwoAccess.other, TwoAccess.connected]

theorem idle_other_follows (s : TwoAccess) (a : Access) (g : Nat)
    (h : s.connected (TwoAccess.other a) = false) :
    (smcOver s a g).ctx (TwoAccess.other a) = g ∧ (smcOver s a g).ctx a = g := by
  cases a <;> simp_all [smcOver, TwoAccess.set, TwoAccess.ctx, TwoAccess.other, TwoAccess.connected]

/-- The second NAS SMC run, over the other access, for the context activated over `a`. -/
def secondNasSmc (s : TwoAccess) (a : Access) : TwoAccess :=
  smcOver s (TwoAccess.other a) (s.ctx a)

/-- The second run takes the new context into use over the other access. -/
theorem second_smc_activates_other (s : TwoAccess) (a : Access) (g : Nat) :
    (secondNasSmc (smcOver s a g) a).ctx3gpp = g ∧
      (secondNasSmc (smcOver s a g) a).ctxNon3gpp = g := by
  obtain ⟨x, y, c, d⟩ := s
  cases a <;> cases c <;> cases d <;>
    simp [secondNasSmc, smcOver, TwoAccess.set, TwoAccess.ctx, TwoAccess.other,
      TwoAccess.connected]

/-- The command of the second run: same ngKSI and same algorithms as the first. -/
@[req "REQ-33501-6.4.2.2-006"]
def secondAccessCommand (first : NasSmcCommand) (caps : UeSecurityCapabilities) :
    NasSmcCommand :=
  { replayedCaps := caps, algs := first.algs, ngKsi := first.ngKsi }

/-- When the other access still uses another context than the one activated over `a`, the AMF
starts a NAS SMC run over it, sending the command of that run. When it does so, in the running
procedure or in a later one, is its choice. -/
@[req "REQ-33501-6.4.2.2-005"]
def amfTriggerSecondSmc (s : TwoAccess) (a : Access) (first : NasSmcCommand)
    (caps : UeSecurityCapabilities) : Option (Access × NasSmcCommand) :=
  if s.ctx (TwoAccess.other a) = s.ctx a then none
  else some (TwoAccess.other a, secondAccessCommand first caps)

/-- After a successful second run over the other access, the UE and the AMF each keep, of the
contexts they held, only those that an access still uses. -/
def heldAfterSecondSmc (held : List Nat) (s : TwoAccess) (a : Access) : List Nat :=
  held.filter fun g => g == (secondNasSmc s a).ctx3gpp || g == (secondNasSmc s a).ctxNon3gpp

/-- So the old context is deleted and the new one is kept. -/
@[req "REQ-33501-6.4.2.2-007"]
theorem old_context_deleted (held : List Nat) (s : TwoAccess) (a : Access) (g old : Nat)
    (h : old ≠ g) (hg : g ∈ held) :
    old ∉ heldAfterSecondSmc held (smcOver s a g) a ∧
      g ∈ heldAfterSecondSmc held (smcOver s a g) a := by
  obtain ⟨h3, hn⟩ := second_smc_activates_other s a g
  simp [heldAfterSecondSmc, h3, hn, h, hg]

/-- The access over which the AMF runs the NAS SMC that aligns the two accesses after 3GPP
access mobility or interworking: 3GPP access when a mapped context is there and a native one
is on non-3GPP access, otherwise non-3GPP access. -/
def alignmentAccess (mappedOn3gpp nativeOnNon3gpp : Bool) : Access :=
  if mappedOn3gpp && nativeOnNon3gpp then .threeGpp else .nonThreeGpp

/-- The NAS SMC over that access takes into use the context of the other access. -/
def alignAccesses (s : TwoAccess) (mappedOn3gpp nativeOnNon3gpp : Bool) : TwoAccess :=
  let a := alignmentAccess mappedOn3gpp nativeOnNon3gpp
  s.set a (s.ctx (TwoAccess.other a))

/-- With the UE CM-CONNECTED on non-3GPP access, when the AMF does not hold the context the UE
uses there (`held` lists those it holds), it runs a NAS SMC over non-3GPP access that takes the
context of 3GPP access into use. -/
@[req "REQ-33501-6.4.2.2-009"]
def amfSmcOnNon3gpp (held : List Nat) (s : TwoAccess) : Option TwoAccess :=
  if s.connectedNon3gpp && !held.contains s.ctxNon3gpp then
    some (smcOver s .nonThreeGpp s.ctx3gpp)
  else none

/-- Whatever the case, the access over which the NAS SMC runs takes into use the context of
the other access, which keeps it. -/
@[req "REQ-33501-6.4.2.2-010"]
theorem accesses_aligned (s : TwoAccess) (mapped native : Bool) :
    let a := alignmentAccess mapped native
    (alignAccesses s mapped native).ctx a = s.ctx (TwoAccess.other a) ∧
      (alignAccesses s mapped native).ctx (TwoAccess.other a) = s.ctx (TwoAccess.other a) := by
  cases mapped <;> cases native <;> exact ⟨rfl, rfl⟩

/-- With a native context on non-3GPP access, the SMC runs over 3GPP access and takes the
native context into use. -/
@[req "REQ-33501-6.4.2.2-011"]
theorem native_context_taken_over_3gpp (s : TwoAccess) :
    alignmentAccess true true = .threeGpp ∧
      (alignAccesses s true true).ctx3gpp = s.ctxNon3gpp :=
  ⟨rfl, rfl⟩

/-- Sending a Registration Accept over 3GPP access activates the context of 3GPP access on
an idle non-3GPP access. -/
def onRegistrationAccept3gpp (s : TwoAccess) : TwoAccess :=
  if s.connectedNon3gpp then s else s.set .nonThreeGpp s.ctx3gpp

@[req "REQ-33501-6.4.2.2-012"]
theorem registration_accept_aligns_idle (s : TwoAccess) (h : s.connectedNon3gpp = false) :
    (onRegistrationAccept3gpp s).ctxNon3gpp = s.ctx3gpp := by
  simp [onRegistrationAccept3gpp, h, TwoAccess.set]

/-- The contexts an end, AMF or UE, holds after a Registration Accept over 3GPP access
(`native` tells native contexts from mapped ones): those an access uses and, when 3GPP access
uses a mapped context, also the native one that non-3GPP access used. -/
@[req "REQ-33501-6.4.2.2-013" "REQ-33501-6.4.2.2-015"]
def heldAfterRegistrationAccept (native : Nat → Bool) (held : List Nat) (s : TwoAccess) :
    List Nat :=
  held.filter fun g =>
    g == (onRegistrationAccept3gpp s).ctx3gpp || g == (onRegistrationAccept3gpp s).ctxNon3gpp ||
      (!native s.ctx3gpp && native g && g == s.ctxNon3gpp)

/-- The native context that non-3GPP access used is still held next to a mapped one. -/
theorem native_context_kept (native : Nat → Bool) (held : List Nat) (s : TwoAccess)
    (mapped : native s.ctx3gpp = false) (old : native s.ctxNon3gpp = true)
    (h : s.ctxNon3gpp ∈ held) : s.ctxNon3gpp ∈ heldAfterRegistrationAccept native held s := by
  simp [heldAfterRegistrationAccept, h, mapped, old]

/-- To take into use the native context that it kept from non-3GPP access (`kept`), in place
of a mapped one, the AMF runs a NAS SMC with that context over 3GPP access. -/
@[req "REQ-33501-6.4.2.2-014"]
def amfSmcForKeptContext (native : Nat → Bool) (held : List Nat) (kept : Nat) (s : TwoAccess) :
    Option TwoAccess :=
  if !native s.ctx3gpp && native kept && held.contains kept then
    some (smcOver s .threeGpp kept)
  else none

/-- Implicit key authentication of the serving network identifier: the UE takes `snId` as
authenticated when a NAS message from the network carries the integrity code that the keys
derived with that identifier give. A null integrity algorithm authenticates nothing. -/
@[req "REQ-33501-5.1.2-003"]
def ueAuthenticatesServingNetwork (A : Algorithms) (algs : Algs) (kAusf : List UInt8)
    (snId : String) (supi abba : List UInt8) (bearer : Fin 32) (count : NasCount)
    (command : Sealed) : Bool :=
  algs.integrity != 0 && command.mac ==
    computeMac A algs (ueKamf (kseafForSnId kAusf snId) supi abba) count bearer .downlink
      command.sqn command.body

/-- Every NAS message is integrity protected once a security context exists: it then leaves
only under a message authentication code, and a message without one is processed only in the
listed exceptions, before the secure exchange is established. -/
@[req "REQ-33501-5.2.3-008"]
theorem nas_messages_integrity_protected (A : Algorithms) (st : Store) (ctx : SecCtx)
    (bearer : Fin 32) (dir : Direction) (established exempt : Bool) (requested : Sht)
    (msg : Bytes) (current : st.current = some ctx) (classify : Bytes → MsgView)
    (p : CheckParams) (r : RxSide) (received : Bytes) :
    (∀ sentPlain, send A st bearer dir established requested msg exempt ≠ .plain sentPlain) ∧
      ((ueReceive A classify p r (.plain received)).1 = .process received false →
        r.established = false ∧ ueMayProcessUnprotected (classify received) = true) ∧
      ((amfReceive A classify p r (.plain received)).1 = .process received false →
        r.established = false ∧ amfMayProcessUnprotected (classify received) = true) := by
  refine ⟨fun x => ?_, unprotected_processed_only_as_exception A classify p r received⟩
  unfold send
  rw [current]
  dsimp only
  split <;> simp


end FiveGLean.TS33501
