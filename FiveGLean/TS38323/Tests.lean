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
    [.sdu { data := [1] }, .tick, .sdu { data := [2] }, .tick]).1.ctrl == [.snGapReport 0 []]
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

end FiveGLean.TS38323.Tests
