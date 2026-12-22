/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Contexts
import FiveGLean.TS33501.EapAka
import FiveGLean.Crypto.Milenage

/-!
# Executable checks of the TS 33.501 clause 6.1 to 6.3 models

A complete 5G AKA run with Milenage (TS 35.206) as the USIM algorithm, using the
subscriber data of TS 35.208 test set 1, computed end to end by the models.
-/

namespace FiveGLean.TS33501.Tests

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.Milenage
open FiveGLean.TS33501

def key := hex "465b5ce8b199b49faa5f0a2ee238a6bc"
def rnd := hex "23553cbe9637a89d218ae64dae47bf35"
def sqn := hex "ff9bb4d0b607"
def amfField := hex "b9b9"
def opcv := opc key (hex "cdc202d5123e20f62b6d676ac72cb318")

def autn : Octets :=
  xorBytes sqn (f5 key opcv rnd) ++ amfField ++ f1 key opcv rnd sqn amfField

/-- A USIM that accepts exactly the AUTN above. -/
def usim : Usim := fun r a =>
  if r == rnd && a == autn then .ok (f2 key opcv r) (f3 key opcv r) (f4 key opcv r)
  else .macFailure

def snn : Octets := utf8 (seafServingNetworkName "mnc001.mcc001.3gppnetwork.org")
def supi : Octets := utf8 "001010000000001"

#guard separationBit autn

def he : HeAv :=
  udmHeAv rnd autn (f2 key opcv rnd) (f3 key opcv rnd) (f4 key opcv rnd) snn

/-- The run succeeds and both sides end with the same K_AMF. -/
def run (fromSuci : Bool) : Bool :=
  let (se, pending) := ausfChallenge he snn supi fromSuci
  match ueAuthenticate usim se.rand se.autn snn with
  | .response r _ kS =>
    seafCheck se r &&
      seafHandOver 0 seafAbba (if fromSuci then none else some supi) (ausfConfirm true pending r) ==
        some { ngKsi := 0, kamf := ueKamf kS supi seafAbba, supi }
  | .failure _ => false

#guard run true
#guard run false

-- a wrong RES* is rejected by the SEAF and by the AUSF
#guard !seafCheck (ausfChallenge he snn supi true).1 (hex "00000000000000000000000000000000")
#guard ausfConfirm true (ausfChallenge he snn supi true).2 [] == .failure
-- an expired vector is refused when the AUSF policy says so
#guard ausfConfirm true { (ausfChallenge he snn supi true).2 with expired := true } he.xresStar ==
  .failure
-- a tampered AUTN gives a MAC failure
#guard ueAuthenticate usim rnd (autn.drop 1) snn == .failure .macFailure

end FiveGLean.TS33501.Tests
