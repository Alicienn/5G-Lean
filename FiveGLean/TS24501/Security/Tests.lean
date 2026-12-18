/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Security.Smc

/-!
# Executable tests of NAS security (N4)

Runs of the NAS COUNT, the protection functions, the receive rules and the
security mode control procedure. The cryptographic functions are stand-ins
(`toyAlgorithms`: a checksum MAC and an XOR stream); the real 5G-IA/5G-EA
algorithms of TS 33.501 plug into the same `Algorithms` interface.
-/

namespace FiveGLean.TS24501.Security.Tests

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.Security.Smc

/-! ## NAS COUNT -/

#guard (NasCount.ofNat 0x0001FF (by decide)).sqn = 0xFF
#guard (NasCount.ofNat 0x0001FF (by decide)).overflow = 1
-- Sequence number wrap-around increases the overflow counter.
#guard (NasCount.ofNat 0x0001FF (by decide)).succ? = some ⟨2, 0⟩
#guard (NasCount.ofNat 0xFFFFFF (by decide)).succ? = none
#guard (NasCount.ofNat 0x123456 (by decide)).toCount32 = 0x00123456#32
-- The sender releases instead of wrapping around, except with 5G-IA0.
#guard Tx.send false ⟨NasCount.ofNat 0xFFFFFF (by decide)⟩ = .release
#guard Tx.send true ⟨NasCount.ofNat 0xFFFFFF (by decide)⟩ =
  .send (NasCount.ofNat 0xFFFFFF (by decide)) ⟨NasCount.zero⟩
#guard (Tx.sendAll false 3 Tx.fresh).1.map NasCount.toNat = [0, 1, 2]
-- Estimates: higher than the stored value, with the received sequence number.
#guard Rx.estimateHigher none 5 = some ⟨0, 5⟩
#guard Rx.estimateHigher (some ⟨0, 5⟩) 6 = some ⟨0, 6⟩
#guard Rx.estimateHigher (some ⟨0, 5⟩) 5 = some ⟨1, 5⟩
#guard Rx.estimateHigher (some ⟨0, 0xFE⟩) 0x01 = some ⟨1, 0x01⟩
-- A lower estimate only when the receiver can guarantee freshness.
#guard Rx.estimate ⟨some ⟨3, 0⟩, []⟩ true (.lower 2) 7 = some ⟨2, 7⟩
#guard Rx.estimate ⟨some ⟨3, 0⟩, []⟩ false (.lower 2) 7 = some ⟨3, 7⟩
-- Replay protection.
#guard (Rx.fresh.accept ⟨0, 1⟩).isSome
#guard ((Rx.fresh.accept ⟨0, 1⟩).getD Rx.fresh |>.accept ⟨0, 1⟩) = none

/-! ## Stand-in algorithms and codec -/

private def sumBytes (b : Bytes) : Nat := b.foldl (fun a x => a * 31 + x.toNat) 7

/-- A checksum MAC and an XOR key stream: NOT secure, test stand-ins only. -/
def toyAlgorithms : Algorithms where
  mac a k c b d m := BitVec.ofNat 32 (sumBytes (k ++ m) + a.val * 1000 + c.toNat * 17 + b.val * 3 +
    (if d = .uplink then 0 else 1))
  cipher a k c b d m :=
    let ks := UInt8.ofNat (sumBytes k + a.val + c.toNat + b.val + (if d = .uplink then 0 else 1))
    m.map (· ^^^ ks)
  kNasInt k a := k ++ [0x02, UInt8.ofNat a.val]
  kNasEnc k a := k ++ [0x01, UInt8.ofNat a.val]
  cipher_cipher a k c b d m := by
    simp only [List.map_map, Function.comp_def, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero,
      List.map_id']

private def encBytes (b : Bytes) : Bytes := UInt8.ofNat b.length :: b
private def decBytes : Bytes → Option (Bytes × Bytes)
  | n :: rest => if rest.length ≥ n.toNat then some (rest.take n.toNat, rest.drop n.toNat) else none
  | [] => none

/-- A test encoding of the security mode control messages. -/
def toyCodec : Codec where
  enc
    | .command c => [1, if c.ksi.tsc = .native then 0 else 1, UInt8.ofNat c.ksi.value.val,
        UInt8.ofNat c.algs.integrity.val, UInt8.ofNat c.algs.ciphering.val,
        if c.rinmr then 1 else 0, if c.imeisvRequested then 1 else 0] ++ encBytes c.replayedCaps
    | .complete cont imeisv =>
      [2] ++ (match cont with | some m => [1] ++ encBytes m | none => [0]) ++
        (match imeisv with | some m => [1] ++ encBytes m | none => [0])
    | .reject cause => [3, UInt8.ofNat cause]
  dec
    | 1 :: tsc :: v :: i :: e :: r :: im :: rest =>
      match decBytes rest with
      | some (caps, []) =>
        if h : v.toNat < 7 ∧ i.toNat < 8 ∧ e.toNat < 8 then
          some (.command ⟨⟨if tsc = 0 then .native else .mapped, ⟨v.toNat, h.1⟩⟩,
            ⟨⟨i.toNat, h.2.1⟩, ⟨e.toNat, h.2.2⟩⟩, caps, r = 1, im = 1, none⟩)
        else none
      | _ => none
    | 2 :: rest =>
      let opt := fun (bs : Bytes) => match bs with
        | 0 :: r => some (none, r)
        | 1 :: r => (decBytes r).map fun (m, r') => (some m, r')
        | _ => none
      match opt rest with
      | some (cont, r) =>
        match opt r with
        | some (imeisv, []) => some (.complete cont imeisv)
        | _ => none
      | none => none
    | [3, c] => some (.reject c.toNat)
    | _ => none

/-! ## Protection round trip -/

def kAmf : Bytes := [0xA1, 0xB2, 0xC3]
def ksi1 : Ksi := ⟨.native, 1⟩
def algs22 : Algs := ⟨2, 2⟩

/-- A full context with 128-NIA2/128-NEA2-like identities. -/
def ctxFull : SecCtx := ⟨ksi1, kAmf, some algs22, Tx.fresh, Rx.fresh, none⟩

def msg : Bytes := [0x7E, 0x00, 0x41, 0x01, 0x02]

def sealed₀ : Option (Sealed × SecCtx) :=
  match protect toyAlgorithms ctxFull 1 .uplink .integrityCiphered msg with
  | .ok s c => some (s, c)
  | .release => none

-- The body is ciphered, the sequence number is 0, the sender's NAS COUNT moved on.
#guard sealed₀.map (·.1.sqn) = some 0
#guard sealed₀.map (·.1.body != msg) = some true
#guard sealed₀.map (·.2.tx.next.toNat) = some 1
-- The receiver gets the plain message back; a replay fails.
#guard (match sealed₀ with
  | some (s, _) =>
    match check toyAlgorithms ctxFull 1 .uplink false .higher s with
    | .ok m _ c' =>
      m == msg && (match check toyAlgorithms c' 1 .uplink false .higher s with
        | .fail => true | _ => false)
    | .fail => false
  | none => false)
-- A modified body fails the integrity check.
#guard (match sealed₀ with
  | some (s, _) =>
    match check toyAlgorithms ctxFull 1 .uplink false .higher { s with body := 0 :: s.body } with
    | .fail => true | _ => false
  | none => false)

/-! ## Receive rules -/

def classifyKind (k : MsgKind) : Bytes → MsgView := fun _ => { kind := k }

def rxNew : RxSide := ⟨⟨some ctxFull, none⟩, false⟩
def rxEst : RxSide := ⟨⟨some ctxFull, none⟩, true⟩
def params : CheckParams := { bearer := 1 }

-- Before the secure exchange: an unprotected AUTHENTICATION REQUEST is processed,
-- an unprotected REGISTRATION ACCEPT (kind other) is not.
#guard (ueReceive toyAlgorithms (classifyKind .authenticationRequest) params rxNew (.plain msg)).1
  = .process msg false
#guard (ueReceive toyAlgorithms (classifyKind .other) params rxNew (.plain msg)).1 = .discard
-- REGISTRATION REJECT with cause #78 must be protected; with #3 it need not.
#guard (ueReceive toyAlgorithms (fun _ => { kind := .registrationReject, cause := some 78 }) params
  rxNew (.plain msg)).1 = .discard
#guard (ueReceive toyAlgorithms (fun _ => { kind := .registrationReject, cause := some 3 }) params
  rxNew (.plain msg)).1 = .process msg false
-- After establishment, every unprotected message is discarded.
#guard (ueReceive toyAlgorithms (classifyKind .authenticationRequest) params rxEst (.plain msg)).1
  = .discard
-- The AMF processes an unprotected REGISTRATION REQUEST, and a SERVICE REQUEST
-- whose MAC fails (to answer with SERVICE REJECT #9), but not an unprotected
-- SERVICE REQUEST.
#guard (amfReceive toyAlgorithms (classifyKind .registrationRequest) params rxNew (.plain msg)).1
  = .process msg false
#guard (amfReceive toyAlgorithms (classifyKind .serviceRequest) params rxNew (.plain msg)).1
  = .discard
#guard (amfReceive toyAlgorithms (classifyKind .serviceRequest) params rxNew
  (.sealed ⟨.integrity, 0, 0, msg⟩)).1 = .process msg false

/-! ## Security mode control -/

def cfg : Smc.Config where
  A := toyAlgorithms
  codec := toyCodec
  bearer := 1
  t3560 := 6
  localKamf := [0xEE]
  amfCheck := { bearer := 1 }
  ueCheck := { bearer := 1 }

def caps : Bytes := [0xF0, 0xF0]

/-- Both sides after a primary authentication: a partial native context with
ngKSI 1. -/
def store₀ : Store := Store.empty.afterAuthentication 1 kAmf

def ue₀ : UeState := ⟨store₀, false, caps, false, some ([0x7E, 0x00, 0x41], true), [0x35], none⟩

def cmd : Command := { ksi := ksi1, algs := algs22, replayedCaps := caps }

abbrev In := NetInput (TInput AmfIn) Empty
def start : In := .envA (.input (.start cmd))
def tick : In := .envA .tick

def run (kind : LinkKind) (is : List In) :=
  let sys := system cfg .canonical kind store₀ ue₀
  sys.run sys.init is

def agreed (n : Net (TState AmfState Timer) UeState Pdu Pdu) : Bool :=
  (n.a.st.store.current.map triple) == (n.b.store.current.map triple) && n.a.st.store.current.isSome

-- Nominal run: command, complete. Both use the new context; the initial
-- REGISTRATION REQUEST travels in the container.
#guard (run .reliable [start, .deliverAB, .deliverBA]).2 ==
  [.inr (.accepted ksi1), .inl (.completed (some [0x7E, 0x00, 0x41]))]
#guard agreed (run .reliable [start, .deliverAB, .deliverBA]).1
#guard (run .reliable [start, .deliverAB, .deliverBA]).1.a.st.established
-- The command is lost; T3560 retransmits it after 6 ticks.
#guard (run .lossy ([start, .loseAB] ++ List.replicate 6 tick ++ [.deliverAB, .deliverBA])).2 ==
  [.inr (.accepted ksi1), .inl (.completed (some [0x7E, 0x00, 0x41]))]
-- The complete is lost; the UE accepts the retransmitted command too.
#guard agreed (run .lossy ([start, .deliverAB, .loseBA] ++ List.replicate 6 tick ++
  [.deliverAB, .deliverBA])).1
-- Every command is lost: abort on the fifth expiry, after four retransmissions.
#guard (run .lossy ([start] ++ (List.replicate 5 ([.loseAB] ++ List.replicate 6 tick)).flatten)).2
  == [.inl .aborted]
#guard (run .lossy ([start] ++ (List.replicate 5 ([.loseAB] ++ List.replicate 6 tick)).flatten)).1.sentAB.length
  == 5
-- Altered replayed capabilities: reject with cause #23, the AMF aborts.
#guard (let sys := system cfg .canonical .reliable store₀ { ue₀ with caps := [0x00] }
  (sys.run sys.init [start, .deliverAB, .deliverBA]).2) == [.inr (.rejected 23), .inl (.rejected 23)]
-- 5G-IA0 is refused outside the allowed cases.
#guard (let sys := system cfg .canonical .reliable store₀ ue₀
  (sys.run sys.init [.envA (.input (.start { cmd with algs := ⟨0, 2⟩ })), .deliverAB]).2)
  == [.inr (.rejected 24)]

end FiveGLean.TS24501.Security.Tests
