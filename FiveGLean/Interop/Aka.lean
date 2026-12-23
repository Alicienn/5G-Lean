/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Crypto.Milenage
import FiveGLean.Crypto.Kdf

/-!
# The 5G AKA values of one challenge

From the subscriber data (K, OP) and the RAND and AUTN of an AUTHENTICATION REQUEST,
every value that the two sides of a real exchange must agree on: the MILENAGE outputs
(TS 35.206) and the key hierarchy of TS 33.501 Annex A.
-/

namespace FiveGLean.Interop

open FiveGLean.Crypto

/-- The subscriber of a capture. -/
structure Subscriber where
  /-- The IMSI digits (the SUPI without the `imsi-` prefix). -/
  imsi : String
  k : List UInt8
  op : List UInt8
  /-- Serving network name (TS 24.501 9.12.1). -/
  servingNetwork : String
  /-- In a USIM, the highest sequence number accepted so far, SQN_MS (TS 33.102 6.3.3); `none`
  when the capture does not fix it. -/
  sqnMs : Option (List UInt8) := none

/-- The values of one 5G AKA challenge. -/
structure Aka where
  opc : List UInt8
  rand : List UInt8
  autn : List UInt8
  /-- The sequence number concealed in AUTN. -/
  sqn : List UInt8
  /-- Whether the MAC-A of AUTN verifies (TS 33.102 6.3.3). -/
  macOk : Bool
  /-- The separation bit of the AMF field of AUTN (TS 33.501 6.1.3.2). -/
  separationBit : Bool
  resStar : List UInt8
  hresStar : List UInt8
  kausf : List UInt8
  kseaf : List UInt8
  kamf : List UInt8

/-- The values of the challenge `(rand, autn)` with the ABBA parameter `abba`. -/
def Aka.compute (s : Subscriber) (rand autn abba : List UInt8) : Aka :=
  let opc := Milenage.opc s.k s.op
  let ak := Milenage.f5 s.k opc rand
  let sqnXorAk := autn.take 6
  let sqn := xorBytes sqnXorAk ak
  let amf := (autn.drop 6).take 2
  let res := Milenage.f2 s.k opc rand
  let ck := Milenage.f3 s.k opc rand
  let ik := Milenage.f4 s.k opc rand
  let snn := Kdf.utf8 s.servingNetwork
  let resStar := Kdf.resStar ck ik snn rand res
  let kausf := Kdf.kausf ck ik snn sqnXorAk
  let kseaf := Kdf.kseaf kausf snn
  { opc, rand, autn, sqn
    macOk := Milenage.f1 s.k opc rand sqn amf == autn.drop 8
    separationBit := decide (amf.headD 0 ≥ 0x80)
    resStar
    hresStar := Kdf.hresStar rand resStar
    kausf, kseaf
    kamf := Kdf.kamf kseaf (Kdf.utf8 s.imsi) abba }

/-- Whether the MAC-S of an AUTS verifies with the key of `s` (TS 33.102 6.3.3): the network's
check of a synchronisation failure, with `AMF* = 0`. -/
def autsValid (s : Subscriber) (rand auts : List UInt8) : Bool :=
  let opc := Milenage.opc s.k s.op
  let sqnMs := xorBytes (auts.take 6) (Milenage.f5star s.k opc rand)
  Milenage.f1star s.k opc rand sqnMs [0, 0] == auts.drop 6

/-- The AUTS that a USIM with the sequence number `sqnMs` returns to the challenge `rand`
(TS 33.102 6.3.3): `SQN_MS xor AK*` followed by MAC-S, with `AMF* = 0`. -/
def autsOf (s : Subscriber) (rand sqnMs : List UInt8) : List UInt8 :=
  let opc := Milenage.opc s.k s.op
  xorBytes sqnMs (Milenage.f5star s.k opc rand) ++ Milenage.f1star s.k opc rand sqnMs [0, 0]

end FiveGLean.Interop
