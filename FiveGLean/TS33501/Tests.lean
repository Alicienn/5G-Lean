/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.Contexts
import FiveGLean.TS33501.EapAka
import FiveGLean.Crypto.Milenage
import FiveGLean.TS33501.SuciCompute
import FiveGLean.TS33501.UsimMilenage
import FiveGLean.Crypto.EciesTests

/-!
# Executable checks of the TS 33.501 clause 6.1 to 6.3 and 6.12 models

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

/-! ## SUCI computation (clause 6.12.2) on the Annex C.4 test data

IMSI MCC|MNC 274012, MSIN 001002086: the scheme input is `00012080f6` (BCD, Annex C.3.1). -/

section suci

open FiveGLean.Crypto.EciesTests FiveGLean.TS23003.Subscriber

def msinDigits : List (Fin 10) := [0, 0, 1, 0, 0, 2, 0, 8, 6]

#guard FiveGLean.TS33501.msinOctets msinDigits == hex "00012080f6"

#guard schemeOutput 1 aHnPub aEphPriv (msinOctets msinDigits) == some aOutput
#guard schemeOutput 2 bHnPubCompressed bEphPriv (msinOctets msinDigits) == some bOutput
#guard sidfDeconceal 1 aHnPriv aOutput == some (msinOctets msinDigits)
#guard sidfDeconceal 2 bHnPriv bOutput == some (msinOctets msinDigits)
-- the null scheme gives the MSIN in clear
#guard schemeOutput 0 aHnPub aEphPriv (msinOctets msinDigits) == some (msinOctets msinDigits)
-- a proprietary scheme identifier is not modelled
#guard schemeOutput 3 aHnPub aEphPriv (msinOctets msinDigits) == none
def info : SuciInfo :=
  { homeNetworkPublicKey := some (1, aHnPub), priority := [2, 1], routingIndicator := defaultRi }

-- highest priority of the operator among the ME schemes, null scheme in the listed cases
#guard (UePolicy.scheme ⟨false, false, info, [0, 1, 2]⟩) == some 2
#guard (UePolicy.scheme ⟨false, false, info, [0, 1]⟩) == some 1
#guard (UePolicy.scheme ⟨false, false, info, [0]⟩) == none
#guard (UePolicy.scheme ⟨true, false, info, [0, 1, 2]⟩) == some 0
#guard (UePolicy.scheme ⟨false, true, info, [0, 1, 2]⟩) == some 0
#guard (UePolicy.scheme ⟨false, false, { info with homeNetworkPublicKey := none }, [0, 1, 2]⟩) ==
  some 0

end suci

/-! ## USIM with sequence number check and AUTS (TS 33.102, Milenage test set 1) -/

section usimTests

def usimSt : MilenageUsim := { k := key, opc := opcv, sqnMs := 0 }

def isSync : UsimAnswer → Bool
  | .syncFailure _ => true
  | _ => false

-- a fresh AUTN is accepted and moves SQN_MS to the SQN of the AUTN
#guard (usimRun (2 ^ 48) usimSt rnd autn).1 ==
  .ok (f2 key opcv rnd) (f3 key opcv rnd) (f4 key opcv rnd)
#guard (usimRun (2 ^ 48) usimSt rnd autn).2.sqnMs == 0xff9bb4d0b607
-- the same AUTN again is a synch failure, and so is an SQN beyond the window
#guard isSync (usimRun (2 ^ 48) (usimRun (2 ^ 48) usimSt rnd autn).2 rnd autn).1
#guard isSync (usimRun 1000 usimSt rnd autn).1
-- a modified MAC, a short AUTN
#guard (usimRun (2 ^ 48) usimSt rnd (autn.set 15 0)).1 == .macFailure
#guard (usimRun (2 ^ 48) usimSt rnd (autn.drop 1)).1 == .macFailure
-- the home network recovers SQN_MS from the AUTS and rejects a forged one
#guard udmResync key opcv rnd (autsOf (usimRun (2 ^ 48) usimSt rnd autn).2 rnd) ==
  some (hex "ff9bb4d0b607")
#guard udmResync key opcv rnd ((autsOf (usimRun (2 ^ 48) usimSt rnd autn).2 rnd).set 13 0) == none
-- the ME run of 5G AKA on top of this USIM
#guard match ueAuthenticate (usimOf (2 ^ 48) usimSt) rnd autn snn with
  | .response _ _ _ => true
  | .failure _ => false

end usimTests

end FiveGLean.TS33501.Tests
