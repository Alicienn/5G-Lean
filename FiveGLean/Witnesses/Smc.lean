/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Witness
import FiveGLean.TS24501.Security.SmcProofs
import FiveGLean.TS24501.Security.Tests

/-!
# Witness of the agreement theorem of security mode control

`smc_agreement` assumes a codec with `dec (enc m) = some m` for every message.
The test codec of `FiveGLean.TS24501.Security.Tests` is not one (it truncates
long values and drops the EPS algorithms), and neither is a codec with fixed
size length fields. A codec with unary lengths is, and with it the nominal run
of the tests satisfies every hypothesis at once.
-/

namespace FiveGLean.Witnesses.Smc

open FiveGLean.Core FiveGLean.TS24501.Security FiveGLean.TS24501.Security.Smc

/-! ## A lossless codec -/

private def putNat (n : Nat) : Bytes := List.replicate n 1 ++ [0]

private def getNat : Bytes → Option (Nat × Bytes)
  | 0 :: r => some (0, r)
  | 1 :: r => (getNat r).map fun p => (p.1 + 1, p.2)
  | _ => none

private theorem getNat_putNat (n : Nat) (r : Bytes) : getNat (putNat n ++ r) = some (n, r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : putNat (n + 1) ++ r = 1 :: (putNat n ++ r) := rfl
    rw [h, getNat, ih]; rfl

private def putBytes (b : Bytes) : Bytes := putNat b.length ++ b

private def getBytes (bs : Bytes) : Option (Bytes × Bytes) :=
  (getNat bs).map fun p => (p.2.take p.1, p.2.drop p.1)

private theorem getBytes_putBytes (b r : Bytes) : getBytes (putBytes b ++ r) = some (b, r) := by
  simp [getBytes, putBytes, List.append_assoc, getNat_putNat]

private def putFin {n : Nat} (x : Fin n) : Bytes := putNat x.val

private def getFin (n : Nat) (bs : Bytes) : Option (Fin n × Bytes) :=
  (getNat bs).bind fun p => if h : p.1 < n then some (⟨p.1, h⟩, p.2) else none

private theorem getFin_putFin {n : Nat} (x : Fin n) (r : Bytes) :
    getFin n (putFin x ++ r) = some (x, r) := by
  simp [getFin, putFin, getNat_putNat, x.isLt]

private def putBool (b : Bool) : Bytes := [if b then 1 else 0]

private def getBool : Bytes → Option (Bool × Bytes)
  | x :: r => some (x == 1, r)
  | [] => none

private theorem getBool_putBool (b : Bool) (r : Bytes) :
    getBool (putBool b ++ r) = some (b, r) := by
  cases b <;> rfl

private def putOpt {α : Type} (f : α → Bytes) : Option α → Bytes
  | none => [0]
  | some x => 1 :: f x

private def getOpt {α : Type} (g : Bytes → Option (α × Bytes)) : Bytes → Option (Option α × Bytes)
  | 0 :: r => some (none, r)
  | 1 :: r => (g r).map fun p => (some p.1, p.2)
  | _ => none

private theorem getOpt_putOpt {α : Type} (f : α → Bytes) (g : Bytes → Option (α × Bytes))
    (h : ∀ x r, g (f x ++ r) = some (x, r)) (o : Option α) (r : Bytes) :
    getOpt g (putOpt f o ++ r) = some (o, r) := by
  cases o with
  | none => rfl
  | some x => simp [putOpt, getOpt, h]

private def putAlgs (a : Algs) : Bytes := putFin a.integrity ++ putFin a.ciphering

private def getAlgs (bs : Bytes) : Option (Algs × Bytes) :=
  (getFin 8 bs).bind fun i => (getFin 8 i.2).map fun e => (⟨i.1, e.1⟩, e.2)

private theorem getAlgs_putAlgs (a : Algs) (r : Bytes) : getAlgs (putAlgs a ++ r) = some (a, r) := by
  simp [getAlgs, putAlgs, List.append_assoc, getFin_putFin]

private def enc : SmcMsg → Bytes
  | .command c => 0 :: (putBool (c.ksi.tsc == .native) ++ (putFin c.ksi.value ++ (putAlgs c.algs ++
      (putBytes c.replayedCaps ++ (putBool c.rinmr ++ (putBool c.imeisvRequested ++
      putOpt putAlgs c.epsAlgs))))))
  | .complete cont imeisv => 1 :: (putOpt putBytes cont ++ putOpt putBytes imeisv)
  | .reject cause => 2 :: putNat cause

private def decCommand (bs : Bytes) : Option SmcMsg :=
  (getBool bs).bind fun tsc => (getFin 7 tsc.2).bind fun v => (getAlgs v.2).bind fun a =>
  (getBytes a.2).bind fun caps => (getBool caps.2).bind fun rinmr =>
  (getBool rinmr.2).bind fun im => (getOpt getAlgs im.2).map fun eps =>
    .command ⟨⟨if tsc.1 then .native else .mapped, v.1⟩, a.1, caps.1, rinmr.1, im.1, eps.1⟩

private def decComplete (bs : Bytes) : Option SmcMsg :=
  (getOpt getBytes bs).bind fun cont => (getOpt getBytes cont.2).map fun imeisv =>
    .complete cont.1 imeisv.1

private def dec : Bytes → Option SmcMsg
  | 0 :: r => decCommand r
  | 1 :: r => decComplete r
  | 2 :: r => (getNat r).map fun p => .reject p.1
  | _ => none

/-- A codec of the security mode control messages that loses nothing. -/
def codec : Codec := { enc, dec }

theorem dec_enc (m : SmcMsg) : codec.dec (codec.enc m) = some m := by
  show dec (enc m) = some m
  cases m with
  | command c =>
    have h : getOpt getAlgs (putOpt putAlgs c.epsAlgs) = some (c.epsAlgs, []) := by
      simpa using getOpt_putOpt putAlgs getAlgs getAlgs_putAlgs c.epsAlgs []
    obtain ⟨⟨tsc, v⟩, algs, caps, rinmr, im, eps⟩ := c
    simp only [enc, dec, decCommand, getBool_putBool, getFin_putFin, getAlgs_putAlgs,
      getBytes_putBytes, Option.bind_some, Option.map_some, h]
    cases tsc <;> rfl
  | complete cont imeisv =>
    have h1 := getOpt_putOpt putBytes getBytes getBytes_putBytes cont (putOpt putBytes imeisv)
    have h2 : getOpt getBytes (putOpt putBytes imeisv) = some (imeisv, []) := by
      simpa using getOpt_putOpt putBytes getBytes getBytes_putBytes imeisv []
    simp [enc, dec, decComplete, h1, h2]
  | reject cause =>
    have h : getNat (putNat cause) = some (cause, []) := by simpa using getNat_putNat cause []
    simp [enc, dec, h]

/-! ## The nominal run -/

/-- The test configuration with the lossless codec. -/
def cfg : Config := { FiveGLean.TS24501.Security.Tests.cfg with codec }

open FiveGLean.TS24501.Security.Tests (store₀ ue₀ start)

witness smc_agreement :=
  ⟨cfg, dec_enc, .canonical, .reliable, store₀, ue₀, rfl, rfl, [start, .deliverAB, .deliverBA],
    by decide +kernel⟩

end FiveGLean.Witnesses.Smc
