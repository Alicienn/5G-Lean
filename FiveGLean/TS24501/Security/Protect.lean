/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Security.Context

/-!
# TS 24.501 clauses 4.4.3.3, 4.4.3.4, 4.4.4.1, 4.4.5: protecting NAS messages

How a 5GMM message is integrity protected and ciphered with a 5G NAS security
context, and how the receiver checks it.

The wire layout of a SECURITY PROTECTED 5GS NAS MESSAGE (figure 9.1.1.2) is
`EPD | spare, security header type | MAC (octets 3 to 6) | sequence number
(octet 7) | plain 5GS NAS message (octets 8 to n)`. Its codec belongs to the
message layer (clause 9); here a protected message is the record `Sealed` of
the fields the security procedures use.

* Integrity covers octets 7 to n: the sequence number and the (possibly
  ciphered) plain message (clause 4.4.3.3 a).
* Ciphering covers octets 8 to n: the plain message (clause 4.4.5).
* A message to be ciphered and integrity protected is first ciphered, then the
  MAC is computed over the sequence number and the ciphered message (clause
  4.4.4.1).

The algorithms 5G-IA1..7 and 5G-EA1..7 and the key derivations are defined in
TS 33.501 and TS 35.2xx; they are parameters (`Algorithms`). The null
algorithms 5G-IA0 and 5G-EA0 are fixed here.

Theorems: `check_protect` (a receiver with the same security context recovers the
plain message sent), and `check_replay` (the same sealed message is never
accepted twice with a non-null integrity algorithm).
-/

namespace FiveGLean.TS24501.Security

open FiveGLean.Core

/-- Security header type of a 5GMM message (table 9.3.1), as a semantic value. -/
inductive Sht where
  | plain
  | integrity
  | integrityCiphered
  | integrityNew
  | integrityCipheredNew
  deriving DecidableEq, Repr

namespace Sht

/-- Does the header type say that the message is ciphered? -/
def ciphered : Sht → Bool
  | .integrityCiphered | .integrityCipheredNew => true
  | _ => false

/-- Does the header type say that the message is integrity protected? -/
def isProtected : Sht → Bool
  | .plain => false
  | _ => true

/-- Does the header type indicate a new 5G NAS security context? -/
def newContext : Sht → Bool
  | .integrityNew | .integrityCipheredNew => true
  | _ => false

end Sht

/-- Direction bit of the algorithms' input. -/
inductive Direction where
  | uplink
  | downlink
  deriving DecidableEq, Repr

/-- The cryptographic functions used by NAS security, from TS 33.501. The
integrity function receives the algorithm identity, the key K_NASint, the 32-bit
NAS COUNT, the BEARER, the DIRECTION and the protected octets, and returns the
32-bit MAC. The ciphering function is a key stream combination: applying it
twice with the same inputs gives back the message (`cipher_cipher`), and it
preserves the length. `kNasInt`/`kNasEnc` derive the NAS keys from K_AMF and the
algorithm identity. -/
structure Algorithms where
  mac : Fin 8 → Bytes → BitVec 32 → Fin 32 → Direction → Bytes → BitVec 32
  cipher : Fin 8 → Bytes → BitVec 32 → Fin 32 → Direction → Bytes → Bytes
  kNasInt : Bytes → Fin 8 → Bytes
  kNasEnc : Bytes → Fin 8 → Bytes
  cipher_cipher : ∀ a k c b d m, cipher a k c b d (cipher a k c b d m) = m

/-- A security protected 5GS NAS message: header type (not `plain`), MAC,
sequence number and the (possibly ciphered) plain 5GS NAS message. -/
structure Sealed where
  sht : Sht
  mac : BitVec 32
  sqn : Fin 256
  body : Bytes
  deriving DecidableEq, Repr

/-- A received NAS PDU: a plain 5GS NAS message, or a security protected one. -/
inductive Pdu where
  | plain (msg : Bytes)
  | sealed (s : Sealed)
  deriving DecidableEq, Repr

/-- The octets covered by the MAC (octets 7 to n): sequence number and body. -/
@[req "REQ-24501-4.4.3.3-003"]
def macInput (sqn : Fin 256) (body : Bytes) : Bytes := UInt8.ofNat sqn.val :: body

variable (A : Algorithms)

/-- The MAC of a message. With 5G-IA0 the MAC is not computed (all zeros). -/
@[req "REQ-24501-4.4.3.3-001"]
def computeMac (algs : Algs) (kamf : Bytes) (count : NasCount) (bearer : Fin 32) (dir : Direction)
    (sqn : Fin 256) (body : Bytes) : BitVec 32 :=
  if algs.integrity = 0 then 0
  else A.mac algs.integrity (A.kNasInt kamf algs.integrity) count.toCount32 bearer dir (macInput sqn body)

/-- Cipher or decipher octets 8 to n with the ciphering algorithm of the
context. 5G-EA0 leaves them unchanged; a message ciphered with 5G-EA0 is still
regarded as ciphered (the header type says so). -/
@[req "REQ-24501-4.4.5-008" "REQ-24501-4.4.3.4-001"]
def applyCipher (algs : Algs) (kamf : Bytes) (count : NasCount) (bearer : Fin 32) (dir : Direction)
    (m : Bytes) : Bytes :=
  if algs.ciphering = 0 then m
  else A.cipher algs.ciphering (A.kNasEnc kamf algs.ciphering) count.toCount32 bearer dir m

theorem applyCipher_twice (algs : Algs) (k : Bytes) (c : NasCount) (b : Fin 32) (d : Direction)
    (m : Bytes) : applyCipher A algs k c b d (applyCipher A algs k c b d m) = m := by
  unfold applyCipher; split <;> simp [A.cipher_cipher]

/-- Result of protecting a message. -/
inductive ProtectResult where
  /-- The protected message and the context with its sending NAS COUNT
  increased. -/
  | ok (s : Sealed) (ctx : SecCtx)
  /-- No full context, or the NAS COUNT would wrap around with a non-null
  integrity algorithm: the NAS signalling connection is released instead of
  sending (clause 4.4.3.5). -/
  | release
  deriving Repr

/-- Protect a plain 5GS NAS message with a full security context. The sender
uses its stored NAS COUNT, first ciphers octets 8 to n if `sht` says so, then
computes the MAC over the sequence number and the (ciphered) message, and
increases its NAS COUNT. The same rules apply to the header type whatever the
algorithms are, including the null ones. -/
@[req "REQ-24501-4.4.4.1-001" "REQ-24501-4.4.5-002" "REQ-24501-4.4.3.1-006"
  "REQ-24501-4.4.3.1-007"]
def protect (ctx : SecCtx) (bearer : Fin 32) (dir : Direction) (sht : Sht) (plainMsg : Bytes) :
    ProtectResult :=
  match ctx.algs with
  | none => .release
  | some algs =>
    match ctx.tx.send algs.nullIntegrity with
    | .release => .release
    | .send c tx' =>
      let body := if sht.ciphered then applyCipher A algs ctx.kamf c bearer dir plainMsg else plainMsg
      let mac := computeMac A algs ctx.kamf c bearer dir c.sqn body
      .ok ⟨sht, mac, c.sqn, body⟩ { ctx with tx := tx' }

/-- Result of checking a received protected message. -/
inductive CheckResult where
  /-- Integrity verified (or 5G-IA0): the deciphered plain message, the
  estimated NAS COUNT, and the context with its receiving NAS COUNT updated. -/
  | ok (plainMsg : Bytes) (count : NasCount) (ctx : SecCtx)
  /-- The integrity check failed, the NAS COUNT could not be estimated, or the
  NAS COUNT value was already accepted (replay). -/
  | fail
  deriving Repr

/-- Check a received protected message with a full security context. The
receiver estimates the NAS COUNT from the received sequence number
(`guaranteed`, `choice`: see `Rx.estimate`), verifies the MAC with it, accepts
a NAS COUNT value at most once, then updates its stored NAS COUNT and
deciphers octets 8 to n if the header type says the message is ciphered. With
5G-IA0, a message whose header indicates integrity protection is regarded as
integrity protected: no verification and no replay check; when the overflow
counter cannot be increased any more, the NAS COUNT wraps around to an overflow
of zero. -/
@[req "REQ-24501-4.4.3.5-005" "REQ-24501-4.4.3.5-006" "REQ-24501-4.4.3.3-002" "REQ-24501-4.4.3.3-005" "REQ-24501-4.4.3.4-002"
  "REQ-24501-4.4.4.1-002" "REQ-24501-4.4.3.2-002"]
def check (ctx : SecCtx) (bearer : Fin 32) (dir : Direction) (guaranteed : Bool)
    (choice : Estimate) (s : Sealed) : CheckResult :=
  match ctx.algs with
  | none => .fail
  | some algs =>
    match (ctx.rx.estimate guaranteed choice s.sqn).orElse
        (fun _ => if algs.integrity = 0 then some ⟨0, s.sqn⟩ else none) with
    | none => .fail
    | some e =>
      match verifyRx A algs ctx e bearer dir s with
      | none => .fail
      | some rx =>
        .ok (if s.sht.ciphered then applyCipher A algs ctx.kamf e bearer dir s.body else s.body) e
          { ctx with rx := rx }
where
  /-- The integrity verification and replay check, and the updated receiving
  counter. With 5G-IA0 neither applies, and the stored value becomes the
  estimated one, so that the NAS COUNT can wrap around. -/
  verifyRx (A : Algorithms) (algs : Algs) (ctx : SecCtx) (e : NasCount) (bearer : Fin 32)
      (dir : Direction) (s : Sealed) : Option Rx :=
    if algs.integrity = 0 then
      some ⟨some e, ctx.rx.accepted⟩
    else if computeMac A algs ctx.kamf e bearer dir s.sqn s.body ≠ s.mac then none
    else ctx.rx.accept e

/-- Two contexts agree on what protection depends on: same key, same
algorithms. -/
def SameKeys (a b : SecCtx) : Prop := a.kamf = b.kamf ∧ a.algs = b.algs

/-- Correctness: if the sender and the receiver have the same key and algorithms
and the receiver estimates the sender's NAS COUNT, the receiver gets back the
plain message. -/
theorem check_protect {tx rx tx' : SecCtx} {bearer : Fin 32} {dir : Direction} {sht : Sht}
    {m : Bytes} {s : Sealed} (hk : SameKeys tx rx)
    (hs : protect A tx bearer dir sht m = .ok s tx')
    {g : Bool} {ch : Estimate} {c : NasCount}
    (hest : rx.rx.estimate g ch s.sqn = some c) (hc : c = tx.tx.next)
    (hfresh : c ∉ rx.rx.accepted) :
    ∃ rx', check A rx bearer dir g ch s = .ok m c rx' := by
  obtain ⟨hkamf, halgs⟩ := hk
  unfold protect at hs
  cases ha : tx.algs with
  | none => rw [ha] at hs; cases hs
  | some algs =>
    rw [ha] at hs
    simp only at hs
    cases hsend : tx.tx.send algs.nullIntegrity with
    | release => rw [hsend] at hs; cases hs
    | send u tx'' =>
      rw [hsend] at hs
      simp only [ProtectResult.ok.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hu : u = tx.tx.next := by
        unfold Tx.send at hsend; split at hsend
        · cases hsend; rfl
        · split at hsend <;> cases hsend; rfl
      subst hc
      unfold check
      rw [← halgs, ha]
      simp only [hest, Option.orElse, check.verifyRx]
      rw [← hkamf]
      subst hu
      by_cases hz : algs.integrity = 0
      · cases sht.ciphered <;> simp [hz, applyCipher_twice]
      · cases sht.ciphered <;> simp [hz, Rx.accept, hfresh, applyCipher_twice]

/-- Replay protection: a protected message accepted once with a non-null
integrity algorithm is not accepted again by the updated receiver, whatever
estimate is made, as long as it leads to the same NAS COUNT value. -/
theorem check_replay {ctx ctx' : SecCtx} {b : Fin 32} {d : Direction} {g : Bool} {ch : Estimate}
    {s : Sealed} {m : Bytes} {c : NasCount} {algs : Algs}
    (ha : ctx.algs = some algs) (hnull : algs.integrity ≠ 0)
    (h : check A ctx b d g ch s = .ok m c ctx') {g' : Bool} {ch' : Estimate}
    (h' : ctx'.rx.estimate g' ch' s.sqn = some c) :
    check A ctx' b d g' ch' s = .fail := by
  unfold check at h
  rw [ha] at h
  simp only at h
  cases hest : ctx.rx.estimate g ch s.sqn with
  | none => rw [hest] at h; simp [Option.orElse, hnull] at h
  | some e =>
    rw [hest] at h
    simp only [Option.orElse] at h
    cases hv : check.verifyRx A algs ctx e b d s with
    | none => rw [hv] at h; cases h
    | some rx =>
      rw [hv] at h
      simp only [CheckResult.ok.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp only [check.verifyRx, hnull, ↓reduceIte] at hv
      split at hv
      · cases hv
      · obtain ⟨-, hrx⟩ := Rx.accept_fresh hv
        have hacc : rx.accept e = none := by simp [Rx.accept, hrx]
        unfold check
        simp only [h', Option.orElse, check.verifyRx, hnull, ↓reduceIte, hacc, ite_self]

end FiveGLean.TS24501.Security
