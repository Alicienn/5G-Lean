/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38322.Am
import FiveGLean.TS38322.Tm

/-!
# TS 38.322: executable checks

`#guard` tests of the PDU codecs (vectors computed by hand from the bit layouts of clause 6.2.2),
of segmentation and reassembly, of the TM, UM and AM entities, and small end-to-end runs of two
AM entities: nominal transfer, loss and retransmission after a STATUS NACK, reordering,
duplicates, `t-PollRetransmit`, `maxRetxThreshold`, re-establishment.
-/

namespace FiveGLean.TS38322.Tests

open FiveGLean.Core

/-! ## Codecs -/

def b (n : Nat) : UInt8 := UInt8.ofNat n

-- UMD: complete SDU, 6 bit SN first segment, 12 bit SN middle segment with SO
#guard (Umd.encode .six ⟨.full, 0, 0, [b 0xAA, b 0xBB]⟩) == [b 0x00, b 0xAA, b 0xBB]
#guard (Umd.encode .six ⟨.first, 5, 0, [b 1]⟩) == [b 0x45, b 1]
#guard (Umd.encode .twelve ⟨.middle, 0x123, 0x0100, [b 7]⟩) == [b 0xC1, b 0x23, b 1, b 0, b 7]
#guard (Umd.encode .twelve ⟨.last, 0x0FF, 3, [b 7]⟩) == [b 0x80, b 0xFF, b 0, b 3, b 7]
#guard decodeUmd .six [b 0x45, b 1] == .ok ⟨.first, 5, 0, [b 1]⟩
#guard decodeUmd .twelve [b 0xC1, b 0x23, b 1, b 0, b 7] == .ok ⟨.middle, 0x123, 0x0100, [b 7]⟩
-- R bits are ignored
#guard decodeUmd .six [b 0x3F, b 9] == .ok ⟨.full, 0, 0, [b 9]⟩
-- invalid: empty data, truncated SO
#guard (decodeUmd .six [b 0x00]) matches .error _
#guard (decodeUmd .six [b 0x80, b 0]) matches .error _
#guard (decodeUmd .six []) matches .error _

-- AMD
#guard (Amd.encode .twelve ⟨true, .full, 0xABC, 0, [b 1]⟩) == [b 0xCA, b 0xBC, b 1]
#guard (Amd.encode .eighteen ⟨false, .last, 0x2ABCD, 0x10, [b 1, b 2]⟩) ==
  [b 0xA2, b 0xAB, b 0xCD, b 0, b 0x10, b 1, b 2]
#guard decodeAmd .eighteen [b 0xA2, b 0xAB, b 0xCD, b 0, b 0x10, b 1, b 2] ==
  .ok ⟨false, .last, 0x2ABCD, 0x10, [b 1, b 2]⟩
#guard (decodeAmd .twelve [b 0x0A, b 0xBC, b 1]) matches .error _
#guard decodeAmPdu .twelve [b 0xCA, b 0xBC, b 1] == .ok (.data ⟨true, .full, 0xABC, 0, [b 1]⟩)

-- STATUS
#guard (Status.encode .twelve ⟨0x123, []⟩) == [b 0x01, b 0x23, b 0x00]
def st1 : Status :=
  ⟨0x30, [⟨5, some (10, 0xFFFF), none⟩, ⟨0x20, none, some 3⟩]⟩
#guard (Status.encode .twelve st1) ==
  [b 0, b 0x30, b 0x80, b 0, b 0x5C, b 0, b 0x0A, b 0xFF, b 0xFF, b 2, b 0x02, b 3]
#guard decodeAmPdu .twelve (Status.encode .twelve st1) == .ok (.status st1)
def st2 : Status :=
  ⟨0x2ABCD, [⟨0x3FFFF, some (1, 2), some 255⟩, ⟨7, none, none⟩]⟩
#guard decodeAmPdu .eighteen (Status.encode .eighteen st2) == .ok (.status st2)
-- reserved CPT and a data PDU decoded as STATUS are rejected
#guard (decodeStatus .twelve [b 0x10, b 0, b 0]) matches .error _
#guard (decodeStatus .twelve [b 0x80, b 0, b 0]) matches .error _
-- NACK range of zero is invalid
#guard (decodeStatus .twelve [b 0, b 5, b 0x80, b 0, b 0x02, b 0]) matches .error _

/-! ## Segmentation and reassembly -/

def sdu30 : Bytes := (List.range 30).map (fun i => b i)

-- 3 grants of 14 bytes with a 2-octet header (AM 12 bit): 12 + 10 + 8 bytes would need SO octets
#guard (segLoop 2 2 4 sdu30 0 [14, 14, 14, 14]).map (fun p => (p.1, p.2.1, p.2.2.length)) ==
  [(.first, 0, 12), (.middle, 12, 10), (.last, 22, 8)]
#guard (feed {} (segLoop 2 2 4 sdu30 0 [14, 14, 14, 14])).reassemble == sdu30
#guard (segLoop 2 2 4 sdu30 0 [40]).map (fun p => (p.1, p.2.1)) == [(.full, 0)]
#guard cutRange 1 1 3 10 0 10 1 == none
-- gaps
#guard ((({} : SduBuf).insert 0 [b 1, b 2] false).insert 5 [b 9] true).gaps == [(2, 4)]
#guard ((({} : SduBuf).insert 0 [b 1, b 2] false).insert 5 [b 9] false).gaps == [(2, 4), (6, 0xFFFF)]
#guard ((({} : SduBuf).insert 2 [b 1, b 2] true)).gaps == [(0, 1)]
-- out-of-order, duplicated segments still reassemble
#guard ((((({} : SduBuf).insert 2 [b 3, b 4] true).insert 0 [b 1, b 2] false).insert 0 [b 1, b 2] false)).reassemble ==
  [b 1, b 2, b 3, b 4]

/-! ## TM -/

#guard (Machine.run tmTx tmTx.init [.sdu [b 1, b 2], .sdu [b 3], .txOpp 1, .txOpp 5, .txOpp 5]).2 ==
  [[b 1, b 2], [b 3]]
#guard (Machine.run tmRx tmRx.init [.pdu [b 1, b 2]]).2 == [[b 1, b 2]]

/-! ## UM -/

def umCfg : UmConfig := ⟨.six, 20⟩
def umRxM := (umRx umCfg).toMachine ExpiryOrder.canonical
def umTxM := umTx .six

def sdu20 : Bytes := (List.range 20).map (fun i => b i)
def umPdus : List Bytes :=
  (umTxM.run umTxM.init [.sdu 1 sdu20, .sdu 2 [b 100, b 101], .txOpp 10, .txOpp 10, .txOpp 10,
    .txOpp 10]).2

#guard umPdus.map List.length == [10, 10, 7, 3]
-- all PDUs received in order: both SDUs delivered
#guard (umRxM.run umRxM.init (umPdus.map (fun p => .input (.pdu p)))).2 == [sdu20, [b 100, b 101]]
-- the last PDU of SDU 1 is reordered after the complete SDU 2: still both delivered
#guard (umRxM.run umRxM.init
  ([umPdus[0]!, umPdus[1]!, umPdus[3]!, umPdus[2]!].map (fun p => .input (.pdu p)))).2 ==
    [[b 100, b 101], sdu20]
-- the middle PDU is lost: SDU 1 is never delivered, t-Reassembly starts, expires, and SDU 2
-- (a complete SDU without SN) is delivered at once
def umLoss :=
  umRxM.run umRxM.init ([umPdus[0]!, umPdus[2]!, umPdus[3]!].map (fun p => .input (.pdu p)))
#guard umLoss.2 == [[b 100, b 101]]
#guard umLoss.1.timers.isRunning .reassembly
#guard (umRxM.run umLoss.1 (TimedMachine.ticks 25)).1.st.vars.rxNextReassembly == 1
#guard (umRxM.run umLoss.1 (TimedMachine.ticks 25)).1.st.buf == []
-- a segment of an SDU that was already passed is discarded
#guard (umRxM.run (umRxM.run umLoss.1 (TimedMachine.ticks 25)).1
  [.input (.pdu umPdus[1]!)]).2 == []
-- clause 5.2.2.2.3: the outside-window update is the else of "all byte segments received"
-- (AMB-9301): an incomplete SDU outside the window moves RX_Next_Highest to SN + 1
def umFar : List Bytes :=
  (umTxM.run { umTxM.init with vars := { txNext := 10 } }
    [.sdu 1 sdu20, .txOpp 10, .txOpp 10, .txOpp 10]).2
#guard (umRxM.run umRxM.init [.input (.pdu umFar[0]!)]).1.st.vars.rxNextHighest == 11
-- ... while the completing PDU delivers the SDU and leaves the window as it was
#guard (umRxM.run umRxM.init (umFar.map (fun p => .input (.pdu p)))).2 == [sdu20]
#guard (umRxM.run umRxM.init (umFar.map (fun p => .input (.pdu p)))).1.st.vars.rxNextHighest == 11
-- sidelink groupcast: the receiving entity is created at the first UMD PDU with an SN, with
-- RX_Next_Highest and RX_Next_Reassembly initialised to that SN (clauses 5.1.1, 7.1)
def umSlM := (umRxSidelink umCfg).toMachine ExpiryOrder.canonical
#guard umSlM.init.st.awaitFirst
def umSl1 := umSlM.run umSlM.init [.input (.pdu umFar[1]!)]
#guard !umSl1.1.st.awaitFirst
#guard umSl1.1.st.vars.rxNextReassembly == 10
#guard umSl1.1.st.vars.rxNextHighest == 11
#guard (umSlM.run umSlM.init (umFar.map (fun p => .input (.pdu p)))).2 == [sdu20]
-- an invalid PDU (empty data) is discarded
#guard (umRxM.run umRxM.init [.input (.pdu [b 0])]).2 == []
-- SDU discard before submission (clause 5.4): the SDU is removed, no SN is consumed
#guard (umTxM.run umTxM.init [.sdu 1 sdu20, .sdu 2 [b 1], .discard 1, .txOpp 10]).2 ==
  [[b 0, b 1]]
-- not after a segment was submitted
#guard (umTxM.run umTxM.init [.sdu 1 sdu20, .txOpp 10, .discard 1, .txOpp 30]).2.length == 2
-- re-establishment discards everything
#guard (umTxM.run umTxM.init [.sdu 1 sdu20, .reestablish, .txOpp 30]).2 == []

/-! ## AM: two entities -/

def amCfg : AmConfig :=
  { snLen := .twelve, tReassembly := 20, tPollRetransmit := 50, tStatusProhibit := 10,
    maxRetxThreshold := 4, pollPDU := some 4 }

abbrev AmM := Machine (TState AmState AmTimer) (TInput AmIn) AmOut

def amM (cfg : AmConfig := amCfg) : AmM := (amEntity cfg).toMachine ExpiryOrder.canonical

def feedAm (m : AmM) (s : TState AmState AmTimer) (is : List AmIn) :=
  m.run s (is.map TInput.input)

def tickAm (m : AmM) (s : TState AmState AmTimer) (n : Nat) := m.run s (TimedMachine.ticks n)

def pdusOf (os : List AmOut) : List Bytes := os.filterMap fun | .pdu p => some p | _ => none

def delivered (os : List AmOut) : List (Nat × Bytes) :=
  os.filterMap fun | .deliver n d => some (n, d) | _ => none

def ackedIds (os : List AmOut) : List Nat := os.filterMap fun | .acked i => some i | _ => none

def pdus (l : List Bytes) : List AmIn := l.map .pdu

def bytesOf (n k : Nat) : Bytes := (List.range n).map fun i => b (i + k)

def sA : List AmIn :=
  [.sdu 1 (bytesOf 30 0), .sdu 2 (bytesOf 10 50), .sdu 3 (bytesOf 8 100)]

-- A sends three SDUs with small grants: segmentation, SN assignment, polls
def rA1 := feedAm (amM) (amM).init (sA ++ [.txOpp 20, .txOpp 20, .txOpp 40, .txOpp 40])
def psA := pdusOf rA1.2

#guard psA.length == 5
#guard psA[0]! == [b 0x90, b 0] ++ bytesOf 18 0          -- first segment, SN 0, no poll
#guard psA[1]! == [b 0xA0, b 0, b 0, b 18] ++ bytesOf 12 18  -- last segment with SO = 18
#guard rA1.1.st.tx.vars.txNext == 3
#guard rA1.1.timers.isRunning .pollRetransmit               -- a poll was sent

-- nominal transfer: B delivers everything in order and acknowledges
def rB1 := feedAm (amM) (amM).init (pdus psA)
#guard delivered rB1.2 == [(0, bytesOf 30 0), (1, bytesOf 10 50), (2, bytesOf 8 100)]
#guard rB1.1.st.rx.vars.rxNext == 3
#guard rB1.1.st.rx.statusPending
def rB2 := feedAm (amM) rB1.1 [.txOpp 10]
#guard pdusOf rB2.2 == [[b 0, b 3, b 0]]                     -- ACK_SN = 3, no NACK
#guard rB2.1.timers.isRunning .statusProhibit
def rA2 := feedAm (amM) rA1.1 (pdus (pdusOf rB2.2))
#guard ackedIds rA2.2 == [1, 2, 3]
#guard rA2.1.st.tx.vars.txNextAck == 3
#guard !(rA2.1.timers.isRunning .pollRetransmit)              -- poll acknowledged

-- loss of the second PDU: t-Reassembly, STATUS with a NACK, retransmission
def rB3 := feedAm (amM) (amM).init (pdus [psA[0]!, psA[2]!, psA[3]!, psA[4]!])
#guard delivered rB3.2 == [(1, bytesOf 10 50), (2, bytesOf 8 100)]
#guard rB3.1.timers.isRunning .reassembly
def rB4 := tickAm (amM) rB3.1 21                                -- t-Reassembly (20 ms) expires
#guard rB4.1.st.rx.statusPending
#guard rB4.1.st.rx.vars.rxHighestStatus == 3
def rB5 := feedAm (amM) rB4.1 [.txOpp 20]
#guard pdusOf rB5.2 == [[b 0, b 3, b 0x80, b 0, b 0x4, b 0, b 18, b 0xFF, b 0xFF]]
def rA3 := feedAm (amM) rA1.1 (pdus (pdusOf rB5.2))
#guard ackedIds rA3.2 == [2, 3]
#guard rA3.1.st.tx.retxQ == [(0, 18, 30)]
def rA4 := feedAm (amM) rA3.1 [.txOpp 40]
#guard pdusOf rA4.2 == [[b 0xE0, b 0, b 0, b 18] ++ bytesOf 12 18]  -- retransmitted with poll
def rB6 := feedAm (amM) rB5.1 (pdus (pdusOf rA4.2))
#guard delivered rB6.2 == [(0, bytesOf 30 0)]
#guard rB6.1.st.rx.vars.rxNext == 3

-- reordering and duplicates: same result
def rB7 := feedAm (amM) (amM).init
  (pdus [psA[4]!, psA[2]!, psA[0]!, psA[0]!, psA[3]!, psA[1]!, psA[1]!])
#guard (delivered rB7.2).map (·.1) == [2, 0 + 1, 0]
#guard rB7.1.st.rx.vars.rxNext == 3

-- t-PollRetransmit: the poll is lost, the timer expires, a retransmission carries a new poll
def rA5 := tickAm (amM) rA1.1 51
#guard rA5.1.st.tx.pollNext
def rA6 := feedAm (amM) rA5.1 [.txOpp 40]
#guard (pdusOf rA6.2).length == 1
#guard rA6.1.timers.isRunning .pollRetransmit

-- maxRetxThreshold: repeated NACKs of the same SDU report the maximum once reached
def amCfg1 : AmConfig := { amCfg with maxRetxThreshold := 1, pollPDU := none }
def nackSt : Bytes := Status.encode .twelve ⟨1, [⟨0, none, none⟩]⟩
def rA7 := feedAm (amM amCfg1) (amM amCfg1).init [.sdu 7 (bytesOf 5 0), .txOpp 20]
def rA8 := feedAm (amM amCfg1) rA7.1 [.pdu nackSt, .txOpp 20, .pdu nackSt]
#guard rA8.2.filter (· == AmOut.maxRetx 7) == [AmOut.maxRetx 7]

-- window stalling: no PDU is submitted for an SN outside the transmitting window
def amCfgBig : AmConfig := { amCfg with pollPDU := none }
def manySdus : List AmIn := (List.range 2049).map fun i => .sdu i [b i]
def rA9 := feedAm (amM amCfgBig) (amM amCfgBig).init (manySdus ++ [.txOpp 100000])
#guard (pdusOf rA9.2).length == 2048
#guard rA9.1.st.tx.pending.length == 1

-- STATUS prohibit: a second report waits for the expiry of t-StatusProhibit
def full (sn : Nat) (p : Bool) : AmIn := .pdu (Amd.encode .twelve ⟨p, .full, sn, 0, [b 1]⟩)
-- a polled PDU that is not behind RX_Highest_Status delays the report (clause 5.3.4)
#guard !(feedAm (amM) (amM).init [full 5 true]).1.st.rx.statusPending
#guard (feedAm (amM) (amM).init [full 5 true]).1.st.rx.pollWait == some 5
-- a polled PDU below RX_Highest_Status triggers it at once
def rB9 := feedAm (amM) (amM).init [full 0 false, full 1 true]
#guard rB9.1.st.rx.statusPending
def rB10 := feedAm (amM) rB9.1 [.txOpp 20, full 2 true, .txOpp 20]
#guard (pdusOf rB10.2).length == 1
#guard rB10.1.st.rx.statusPending
#guard (pdusOf (feedAm (amM) (tickAm (amM) rB10.1 11).1 [.txOpp 20]).2).length == 1

-- re-establishment discards SDUs and resets the variables (clause 5.1.2)
def rA10 := feedAm (amM) rA1.1 [.reestablish]
#guard rA10.1.st == {}
#guard !(rA10.1.timers.isRunning .pollRetransmit)
-- release
#guard (feedAm (amM) rA1.1 [.release, .sdu 1 [b 1], .txOpp 100]).2 == []

-- data volume (clause 5.5)
#guard AmState.dataVolume amCfg (amM).init.timers (feedAm (amM) (amM).init sA).1.st == 30 + 10 + 8 + 3 * 2

-- invalid PDUs are discarded (clause 5.6.1)
#guard (feedAm (amM) (amM).init [.pdu [b 0x10, b 0, b 0]]).2 == []
#guard (feedAm (amM) (amM).init [.pdu [b 0x80]]).2 == []

/-! ## stopReTxDiscardedSDU (clause 5.2.3.1.1) -/

def amCfgStop : AmConfig := { amCfg with stopReTxDiscardedSDU := true }
-- an SDU partly submitted, then discarded: the remaining bytes are not sent and the buffers
-- count as empty
def rStop := feedAm (amM amCfgStop) (amM amCfgStop).init
  [.sdu 1 (bytesOf 30 0), .txOpp 20, .discard 1]
#guard rStop.1.st.tx.buffersEmpty
#guard AmState.dataVolume amCfgStop rStop.1.timers rStop.1.st == 0
#guard (pdusOf (feedAm (amM amCfgStop) rStop.1 [.txOpp 40]).2) == []

-- delay-critical and multiple entry delay-reporting data volume (clause 5.5)
def rDv := feedAm (amM) (amM).init sA
#guard AmState.delayCriticalVolume amCfg (amM).init.timers rDv.1.st (· == 2) == 10 + 2
#guard AmState.delayCriticalVolume amCfg (amM).init.timers rDv.1.st (fun _ => false) == 0
def dsrOf : Nat → Option Nat := fun id => if id == 1 then some 2 else some 1
#guard AmState.delayReportingVolume amCfg (amM).init.timers rDv.1.st dsrOf 1 == 10 + 8 + 4
#guard AmState.delayReportingVolume amCfg (amM).init.timers rDv.1.st dsrOf 2 == 30 + 2
#guard AmState.delayReportingVolume amCfg (amM).init.timers rDv.1.st dsrOf 1 +
  AmState.delayReportingVolume amCfg (amM).init.timers rDv.1.st dsrOf 2 ==
    AmState.dataVolume amCfg (amM).init.timers rDv.1.st
#guard UmTxState.delayCriticalVolume .six
  { queue := [(1, [b 1, b 2]), (2, [b 3])], off := 1 } (· == 2) == 2
#guard UmTxState.delayCriticalVolume .six
  { queue := [(1, [b 1, b 2]), (2, [b 3])], off := 1 } (· == 1) == 2

/-! ## Tightened requirement checks -/

#guard AmTxVars.init.inTxWindow .twelve 2047 == true
#guard AmTxVars.init.inTxWindow .twelve 2048 == false
#guard AmRxVars.init.inRxWindow .twelve 2047 == true
#guard AmRxVars.init.inRxWindow .twelve 2048 == false
#guard UmRxVars.init.inReassemblyWindow .six 63 == true
#guard UmRxVars.init.inReassemblyWindow .six 31 == false
#guard (tmTx.step { queue := [[b 1, b 2, b 3]] } (.txOpp 2)) == ({ queue := [[b 1, b 2, b 3]] }, [])
#guard (segLoop 1 1 3 sdu30 0 [10, 10, 10, 10]).length == 4
#guard AmRxState.buildStatus .twelve {} 2 == none
#guard AmRxState.buildStatus .twelve {} 3 == some ⟨0, []⟩
#guard AmRxState.discardTimer amCfg true {} == ({}, [])

end FiveGLean.TS38322.Tests
