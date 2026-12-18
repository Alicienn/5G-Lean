/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38323.TxProofs
import FiveGLean.Crypto.Bytes

/-!
# TS 38.323 tests

Codec vectors built from the figures of clause 6.2, COUNT estimation cases,
and end-to-end runs of a transmitting entity feeding a receiving entity with
128-NEA2 / 128-NIA2 (keys from the TS 33.501 test sets used in
`FiveGLean.Crypto.Nea2Tests`): in-order delivery, loss and t-Reordering
expiry, reordering, duplicates, integrity failure, SN gap report and status
report.
-/

namespace FiveGLean.TS38323.Tests

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.TS38323 FiveGLean.Crypto

/-! ## Codecs -/

-- 12-bit DRB Data PDU: D/C = 1, SN = 0x123.
#guard encodeData .drb12 { sn := 0x123, data := [0xAA] } == [0x81, 0x23, 0xAA]
#guard decodeData .drb12 false [0x81, 0x23, 0xAA] == .ok { sn := 0x123, data := [0xAA] }
-- 18-bit DRB Data PDU, SN = 0x2ABCD, with a MAC-I.
#guard encodeData .drb18 { sn := 0x2ABCD, data := [1], macI := some [9, 8, 7, 6] } ==
  [0x82, 0xAB, 0xCD, 1, 9, 8, 7, 6]
#guard decodeData .drb18 true [0x82, 0xAB, 0xCD, 1, 9, 8, 7, 6] ==
  .ok { sn := 0x2ABCD, data := [1], macI := some [9, 8, 7, 6] }
-- SRB: reserved bits are ignored on receipt (6.3.6).
#guard decodeData .srb true [0xF0, 0x05, 1, 0, 0, 0, 0] ==
  .ok { sn := 5, data := [1], macI := some [0, 0, 0, 0] }
-- Sidelink unicast DRB, 12-bit SN: D/C, SDU type 010 (Ethernet), KNRP-sess ID.
#guard encodeData .slDrb12 { sn := 0x0FF, sduType := 2, knrpSessId := 0x1234, data := [] } ==
  [0xA0, 0xFF, 0x12, 0x34]
-- A reserved SDU type is invalid (5.10).
#guard (decodeData .slBcast false [0xE0, 0x01]).toOption.isNone
-- Control PDUs.
#guard encodeControl (.statusReport 0x01020304 [0xF0]) == [0x00, 1, 2, 3, 4, 0xF0]
#guard decodeControl [0x00, 1, 2, 3, 4, 0xF0] == .ok (.statusReport 0x01020304 [0xF0])
#guard encodeControl (.udcFeedback true) == [0x38]
#guard decodeControl [0x38] == .ok (.udcFeedback true)
#guard decodeControl [0x10, 7, 7] == .ok (.rohcFeedback [7, 7])
#guard decodeControl [0x40, 0, 0, 0, 9, 0x80] == .ok (.snGapReport 9 [0x80])
-- Reserved PDU type 101 (5.10).
#guard (decodeControl [0x50]).toOption.isNone
#guard decodePdu .drb12 false [0x20, 0xAB] == .ok (.control (.ehcFeedback [0xAB]))
#guard bitmapCounts 100 [0xA0] == [101, 103]
#guard bitsToBytes [true, false, true] == [0xA0]

/-! ## COUNT estimation (5.2.2.1) -/

-- RX_DELIV = 4095 (HFN 0, SN 4095); SN 2 is the next HFN: COUNT 4098.
#guard rcvdCount .len12 4095 2 == some 4098
-- RX_DELIV = 4101 (HFN 1, SN 5); SN 4090 belongs to the previous HFN.
#guard rcvdCount .len12 4101 4090 == some 4090
-- RX_DELIV = 5 (HFN 0); SN 4090 would need HFN -1: discarded.
#guard rcvdCount .len12 5 4090 == none
example : rcvdCount .len18 1000000 (snOf .len18 1100000) = some 1100000 :=
  rcvdCount_eq .len18 1000000 1100000 (by decide) (by decide) (by decide)

/-! ## End-to-end runs -/

/-- An AM DRB with integrity, 12-bit SN, t-Reordering of 3 ticks, SN gap reports. -/
def cfg : PdcpConfig :=
  { kind := .drb true, snLength := .len12, tReordering := some 3, integrityProtection := true,
    statusReportRequired := true, snGapReport := true }

def sec : SecurityConfig :=
  { cipher := some .nea2, cipherKey := hex "2447e3404300026b6e545594a065685d",
    integrity := some .nia2, integrityKey := hex "a15ef6f15a1d830bb7ce09d6bbc004e7", bearer := 4 }

def txp : TxParams := { cfg := cfg }

/-- The PDUs sent for three SDUs. -/
def sent : List Bytes :=
  let outs := ((txMachine txp sec).run (txMachine txp sec).init
    [.sdu { data := [1, 2, 3] }, .sdu { data := [4, 5] }, .sdu { data := [6] }, .pull 0]).2
  outs.filterMap fun o => match o with
    | .submit _ b => some b
    | _ => none

#guard sent.length == 3
-- The SDUs are ciphered: the plain octets do not appear after the header.
#guard (sent.headD []).drop 2 != [1, 2, 3]
-- COUNTs 0, 1, 2 were used once each with the same key.
#guard (secUses ((txMachine txp sec).run (txMachine txp sec).init
    [.sdu { data := [1, 2, 3] }, .sdu { data := [4, 5] }, .sdu { data := [6] }]).2).map (·.2.1)
  == [0, 1, 2]

def rx := (rxMachine cfg {} .uplink {} sec).toMachine .canonical

def rxRun (is : List (TInput RxInput)) : List RxOutput :=
  (rx.run rx.init is).2

def delivered (is : List (TInput RxInput)) : List (Nat × Bytes) :=
  (rxRun is).filterMap fun o => match o with
    | .deliver c b => some (c, b)
    | _ => none

def pdu (i : Nat) : TInput RxInput := .input (.pdu (sent.getD i []))

-- In order: deciphered, verified, delivered in order.
#guard delivered [pdu 0, pdu 1, pdu 2] == [(0, [1, 2, 3]), (1, [4, 5]), (2, [6])]
-- Reordering: PDU 1 before PDU 0.
#guard delivered [pdu 1, pdu 0, pdu 2] == [(0, [1, 2, 3]), (1, [4, 5]), (2, [6])]
-- Duplicate discarded.
#guard delivered [pdu 0, pdu 0, pdu 1] == [(0, [1, 2, 3]), (1, [4, 5])]
#guard (rxRun [pdu 0, pdu 0]).contains .discardPdu
-- Loss of PDU 1: PDU 2 waits for t-Reordering (3 ticks), then is delivered.
#guard delivered [pdu 0, pdu 2, .tick, .tick] == [(0, [1, 2, 3])]
#guard delivered [pdu 0, pdu 2, .tick, .tick, .tick] == [(0, [1, 2, 3]), (2, [6])]
-- A late PDU 1 after the expiry is outside the window start: discarded.
#guard delivered [pdu 0, pdu 2, .tick, .tick, .tick, pdu 1] == [(0, [1, 2, 3]), (2, [6])]
-- A corrupted PDU fails integrity verification.
#guard (rxRun [.input (.pdu ((sent.getD 0 []).set 2 0))]).contains (.integrityFailure 0)
-- An SN gap report for COUNT 1 lets PDU 2 through without waiting.
#guard delivered [pdu 0, pdu 2, .input (.pdu (encodeControl (.snGapReport 1 [])))] ==
  [(0, [1, 2, 3]), (2, [6])]
-- Status report after losing PDU 1: FMC = 1, bitmap marks COUNT 2 as received.
#guard (rxRun [pdu 0, pdu 2, .input (.reestablish sec)]).contains
  (.statusReport (.statusReport 1 [0x80]))

/-! ## Transmitter procedures -/

-- A status report acknowledging COUNTs 0 and 1 discards them.
#guard ((txMachine txp sec).run (txMachine txp sec).init
    [.sdu { data := [1] }, .sdu { data := [2] }, .sdu { data := [3] }, .statusReport 2 []]).1.buf.map
    (·.count) == [2]
-- Discard timer expiry of a submitted PDU is indicated to lower layers.
def txpDiscard : TxParams := { cfg := { cfg with discard := { discardTimer := some 2 } } }
#guard ((txMachine txpDiscard sec).run (txMachine txpDiscard sec).init
    [.sdu { data := [1] }, .pull 0, .tick, .tick]).2.contains (.discardIndication 0)
-- Discarding a non-submitted SDU with a later one stored triggers an SN gap report.
#guard ((txMachine txpDiscard sec).run (txMachine txpDiscard sec).init
    [.sdu { data := [1] }, .tick, .sdu { data := [2] }, .tick]).1.ctrl == [(.snGapReport 0 [], false)]
-- Re-establishment of an AM DRB re-protects unconfirmed SDUs with their COUNT under the new key.
def sec2 : SecurityConfig := { sec with cipherKey := hex "82b70eee7f1a5039bef07ec2347f066e" }
#guard (secUses ((txMachine txp sec).run (txMachine txp sec).init
    [.sdu { data := [1] }, .sdu { data := [2] }, .deliveryConfirmed 0 (.rlc 0), .reestablish sec2]).2).map
    (fun u => (u.1 == sec2.cipherKey, u.2.1)) == [(false, 0), (false, 1), (true, 1)]
-- COUNT exhaustion.
#guard ((txMachine txp sec).run { txNext := countBound, sec := sec } [.sdu { data := [1] }]).2 ==
  [.countExhausted]
-- Split bearer routing above the threshold.
#guard route { rlcCount := 2, splitSecondary := some 1, ulDataSplitThreshold := some 100 } {}
  true false true 200 == [.rlc 1]
#guard route { rlcCount := 2, splitSecondary := some 1, ulDataSplitThreshold := some 100 } {}
  true false true 50 == [.rlc 0]
-- Duplication: Data PDUs on every activated RLC entity, Control PDUs on the primary one.
#guard route { rlcCount := 2, duplicationConfigured := true } { dupActive := true, dupRlc := [0, 1] }
  true false false 0 == [.rlc 0, .rlc 1]
#guard route { rlcCount := 2, duplicationConfigured := true } { dupActive := true, dupRlc := [0, 1] }
  false false false 0 == [.rlc 0]

/-! ## Review fixes (V3) -/

-- SRB with pdcp-Duplication: Data PDUs duplicated on both RLC entities from the start.
def txpSrbDup : TxParams :=
  { cfg := { kind := .srb, routing := { rlcCount := 2, duplicationConfigured := true } } }
#guard (((txMachine txpSrbDup sec).run (txMachine txpSrbDup sec).init
    [.sdu { data := [1] }, .pull 0]).2.filterMap fun o => match o with
      | .submit q _ => some q
      | _ => none) == [.rlc 0, .rlc 1]
-- Sidelink unicast DRB with two RLC entities: duplication considered activated (5.2.3).
def txpSl : TxParams :=
  { cfg := { kind := .slDrbUnicast true, routing := { rlcCount := 2 } } }
#guard (((txMachine txpSl {}).run (txMachine txpSl {}).init
    [.sdu { data := [1] }, .pull 0]).2.filterMap fun o => match o with
      | .submit q _ => some q
      | _ => none) == [.rlc 0, .rlc 1]
-- DRB duplication activated for the DRB alone: all associated RLC entities.
def txpDrbDup : TxParams := { cfg := { cfg with routing := { rlcCount := 2, duplicationConfigured := true } } }
#guard ((txMachine txpDrbDup sec).run (txMachine txpDrbDup sec).init
    [.duplication (some true) []]).1.path.dupRlc == [0, 1]
-- A confirmation on the SRAP path does not trigger discard indications (5.11.2).
#guard ((txMachine txpSrbDup sec).run (txMachine txpSrbDup sec).init
    [.sdu { data := [1] }, .pull 0, .deliveryConfirmed 0 .srapOrN3c]).2.all
    (fun o => !(o matches .discardDuplicate ..))
#guard ((txMachine txpSrbDup sec).run (txMachine txpSrbDup sec).init
    [.sdu { data := [1] }, .pull 0, .deliveryConfirmed 0 (.rlc 0)]).2.contains
    (.discardDuplicate (.rlc 1) (some 0))
-- Data recovery: only PDUs submitted to the re-established RLC entity are resent (5.5).
def txpSplit : TxParams :=
  { cfg := { cfg with routing := { rlcCount := 2, splitSecondary := some 1, ulDataSplitThreshold := some 0 } },
    preferSecondary := fun c => c == 1 }
#guard (((txMachine txpSplit sec).run (txMachine txpSplit sec).init
    [.sdu { data := [1] }, .sdu { data := [2] }, .pull 10, .dataRecovery [.rlc 1], .pull 10]).2.filterMap
    fun o => match o with
      | .submit q _ => some q
      | _ => none) == [.rlc 0, .rlc 1, .rlc 1]
-- Remaining-time indications (5.17): discardTimer 10, thresholds 5 and 3.
def dRt : DiscardConfig :=
  { discardTimer := some 10, remainingTimeThresholdReTx := some 5,
    remainingTimeThresholdPolling := some 3 }
def txpRt : TxParams := { cfg := { cfg with discard := dRt } }
#guard ((txMachine txpRt sec).run (txMachine txpRt sec).init
    ([.sdu { data := [1] }, .pull 0] ++ List.replicate 8 .tick)).2.filter
    (fun o => o matches .remainingTimeReTx _ || o matches .remainingTimePolling _) ==
  [.remainingTimeReTx 0, .remainingTimePolling 0]
-- DAPS after uplink data switching: ROHC feedback for the source cell is indicated there (5.6).
#guard volumeIndication { rlcCount := 2, daps := true } { ulSwitched := true } 100 10 4 0 0 ==
  [(.targetCell, 96), (.sourceCell, 4)]
-- Multi-path with a split secondary RLC entity and the primary path indirect, above the threshold:
-- the SRAP MAC and the split secondary (direct path) RLC entity get the volume (5.6).
def rcMp : RoutingConfig :=
  { rlcCount := 2, srapOrN3c := true, mpPrimaryIndirect := true, splitSecondary := some 1,
    ulDataSplitThreshold := some 50 }
#guard volumeIndication rcMp {} 100 0 0 0 60 ==
  [(.srapOrN3c, 100), (.rlc 0, 0), (.rlc 1, 100)]
-- KNRP-sess ID is 0 for an SLRB without protection (6.3.13).
#guard knrpFor { txpSl with knrp := 7 } {} == 0
#guard knrpFor { txpSl with knrp := 7 } { cipher := some .nea2 } == 7
-- A sidelink SRB PDU carrying the Direct Security Mode Command is not ciphered (5.8).
def slSrbCfg : PdcpConfig := { kind := .slSrbUnicast }
#guard (protect slSrbCfg sec .uplink 0 0 0 [1, 2, 3] true).pdu.data == [1, 2, 3]
#guard (protect slSrbCfg sec .uplink 0 0 0 [1, 2, 3]).pdu.data != [1, 2, 3]
-- Initial values from the first received PDU (7.1): SN parts (x + 1) and (x - Window_Size/2).
#guard snOf .len12 (firstPduInitialValues .len12 1 100).rxNext == 101
#guard snOf .len12 (firstPduInitialValues .len12 1 100).rxDeliv == (100 + 4096 - 1024) % 4096
#guard snOf .len12 (firstPduInitialValues .len12 1 4095).rxNext == 0
-- A sidelink non-IP SDU is not decompressed on reception (5.2.4).
def slCfg : PdcpConfig := { kind := .slDrbGroupcast }
def hcMark : HeaderCompression := { decompress := fun b => 0 :: b }
def slRx := (rxMachine slCfg {} .uplink hcMark {}).toMachine .canonical
#guard ((slRx.run slRx.init [.input (.pdu (encodeData .slBcast { sn := 0, sduType := 1, data := [5] }))]).2)
  == [.deliver 0 [5]]
#guard ((slRx.run slRx.init [.input (.pdu (encodeData .slBcast { sn := 0, sduType := 0, data := [5] }))]).2)
  == [.deliver 0 [0, 5]]

<<<<<<< HEAD
=======
/-! ## Review fixes (V4) -/

-- F1: a received sidelink SRB PDU carrying the Direct Security Mode Command is not deciphered.
def slSrbTxp : TxParams := { cfg := slSrbCfg }
def slSrbSec : SecurityConfig := { sec with integrity := none }
def dsmcPdu : Bytes :=
  (((txMachine slSrbTxp slSrbSec).run (txMachine slSrbTxp slSrbSec).init
    [.sdu { data := [7, 8], directSecurityModeCommand := true }, .pull 0]).2.filterMap fun o =>
      match o with
      | .submit _ b => some b
      | _ => none).headD []
def slSrbRx := (rxMachine slSrbCfg {} .uplink {} slSrbSec).toMachine .canonical
#guard (slSrbRx.run slSrbRx.init [.input (.directSecurityModeCommand true), .input (.pdu dsmcPdu)]).2
  == [.deliver 0 [7, 8]]
#guard (slSrbRx.run slSrbRx.init [.input (.pdu dsmcPdu)]).2 != [.deliver 0 [7, 8]]
-- F2: a DAPS bearer with a split secondary RLC entity below the threshold goes to the source cell.
#guard route { rlcCount := 2, splitSecondary := some 1, ulDataSplitThreshold := some 100, daps := true }
  {} true false false 50 == [.sourceCell]
#guard route { rlcCount := 2, splitSecondary := some 1, ulDataSplitThreshold := some 100, daps := true }
  {} true false true 200 == [.rlc 1]
-- F3: an SDU received while suspended gets COUNT = TX_NEXT (the initial value) at once.
#guard (secUses ((txMachine txp sec).run (txMachine txp sec).init
    [.sdu { data := [1] }, .suspend, .sdu { data := [2] }]).2).map (·.2.1) == [0, 0]
-- F4: suspend keeps whether a PDU was submitted; a UM re-establishment then only takes the
-- SDUs that were never submitted.
def txpUm : TxParams := { cfg := { cfg with kind := .drb false } }
#guard (secUses ((txMachine txpUm sec).run (txMachine txpUm sec).init
    [.sdu { data := [1] }, .pull 0, .suspend, .reestablish sec2]).2).length == 1
-- F6: security not active: no ciphering, MAC-I padded with zeros.
#guard (protect cfg { sec with active := false } .uplink 0 0 0 [1, 2, 3]).pdu ==
  { sn := 0, data := [1, 2, 3], macI := some [0, 0, 0, 0] }
#guard unprotect cfg { sec with active := false } .uplink 0 [0x80, 0x00]
  { sn := 0, data := [1, 2, 3], macI := some [0, 0, 0, 0] } == some [1, 2, 3]
-- F8: no header compression on an SRB.
#guard compressSdu { cfg := { kind := .srb }, hc := { compress := fun b => 0 :: b } } { data := [1] } == [1]
-- F10: a status report does not discard SDUs of an AM MRB.
#guard (onStatusReport { kind := .mrb true } { txNext := 1, buf := [{ count := 0, sdu := { data := [] }, pdu := none }] }
  1 []).1.buf.length == 1

>>>>>>> origin/main
end FiveGLean.TS38323.Tests
