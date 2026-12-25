/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlCommon
import FiveGLean.TS38321.SlLcp
import FiveGLean.TS38321.SlGrant
import FiveGLean.TS38321.SlHarq
import FiveGLean.TS38321.SlReports
import FiveGLean.TS38321.SlDrx
import FiveGLean.TS38321.SlLbt
import FiveGLean.TS38321.SlBwp
import FiveGLean.TS38321.SlResel

/-!
# TS 38.321 sidelink: executable examples

`#guard` runs of the sidelink modules: identifier splitting and reception matching, destination selection and
logical channel prioritization, the reselection counter, the TX resource (re-)selection check, grants received on the
PDCCH, pool and carrier selection, the transmitting and receiving HARQ entities, the SL-BSR, SL-CSI, SL DRX and SL LBT
machines, the sidelink BWP and the configured sidelink grants.
-/

namespace FiveGLean.TS38321.SlTests

open FiveGLean.Core FiveGLean.TS38321

/-! ## Identifiers and reception matching -/

-- Source 0xAABBCC: L1 source ID is the 8 LSB (0xCC), SRC field the 16 MSB (0xAABB).
#guard slL1Src 0xAABBCC == 0xCC
#guard slSrcMsb 0xAABBCC == 0xAABB
#guard slL1Dst 0x112233 == 0x2233
#guard slDstMsb 0x112233 == 0x11
#guard slL2Lsb12 0x123456 == 0x456

def own : SlOwnIds := { src := [0xAABBCC], dst := [0x112233] }
-- A unicast PDU sent by the peer (source 0x112233, destination 0xAABBCC) to us.
def shU : SlschSubheader := { v := 3, src := slSrcMsb 0x112233, dst := slDstMsb 0xAABBCC }
def sciU : SlSciRx := { srcId := slL1Src 0x112233, dstId := slL1Dst 0xAABBCC, cast := .unicast }
#guard slDeliver own sciU shU false false == true
#guard slDeliver own { sciU with srcId := 1 } shU false false == false
-- First TB with LCID 0 or 1 (PC5-S): delivered although the SRC does not match.
#guard slDeliver own { sciU with srcId := 1 } shU true false == true
#guard slDeliver own { sciU with dstId := 7 } shU true false == false
-- Groupcast to a destination of ours.
def shG : SlschSubheader := { v := 3, src := 5, dst := slDstMsb 0x112233 }
def sciG : SlSciRx := { srcId := 9, dstId := slL1Dst 0x112233, cast := .groupcast }
#guard slDeliver own sciG shG false false == true
#guard slDeliver own { sciG with dstId := 1 } shG false false == false
-- LCID 58 with a DST matching one of our source IDs.
def shG58 : SlschSubheader := { v := 3, src := 5, dst := slDstMsb 0xAABBCC }
#guard slDeliver own { sciG with dstId := slL1Dst 0xAABBCC } shG58 false true == true
#guard slDeliver own { sciG with dstId := slL1Dst 0xAABBCC } shG58 false false == false
-- Delivery only at the first successful decoding of the TB.
#guard slRxDelivers { occupied := true } true own sciU shU false false == true
#guard slRxDelivers { occupied := true, decoded := true } true own sciU shU false false == false
#guard slRxDelivers { occupied := true } false own sciU shU false false == false
-- SL-PRS on the dedicated pool.
#guard slPrsDedicatedRx .unicast .bits12 7 0x456 7 0x123456 == true
#guard slPrsDedicatedRx .unicast .bits24 7 0x456 7 0x123456 == false
#guard slPrsDedicatedRx .unicast .bits24 7 0x123456 7 0x123456 == true
#guard slPrsDedicatedRx .groupcast .bits12 9 0 7 9 == true

/-! ## Sidelink LCP -/

def lA : SlLch := { id := 1, priority := 2, spbr := .finite 10, sbsd := 10 }
def lB : SlLch := { id := 2, priority := 5, spbr := .finite 10, sbsd := 10 }
def lC : SlLch := { id := 3, priority := 1, spbr := .finite 10, sbsd := 10, harqFeedback := true }
def dest1 : SlDest := { id := 1, chans := [⟨lA, 100, 50⟩, ⟨lB, 100, 50⟩] }
def dest2 : SlDest := { id := 2, chans := [⟨{ lA with id := 4, priority := 3 }, 100, 50⟩] }
def g : SlGrantCtx := {}

#guard (slSelectDest 0 g [dest1, dest2]).map (·.id) == some 1
-- Destination 2 is not in SL Active time: destination 1 wins even if 2 had a better priority.
#guard (slSelectDest 0 g [{ dest2 with inActive := false }, dest1]).map (·.id) == some 1
-- A pending MAC CE of higher priority makes destination 2 the best.
#guard (slSelectDest 0 g [dest1, { dest2 with cePriority := some 0 }]).map (·.id) == some 2
-- Equal priorities: the oracle decides among the two.
#guard (slSelectDest 0 g [dest1, { dest2 with prsPriority := some 2 }]).map (·.id) == some 1
#guard (slSelectDest 1 g [dest1, { dest2 with prsPriority := some 2 }]).map (·.id) == some 2
#guard (slSelectDest 0 g []).isNone
-- With one channel at SBj > 0, channels with SBj <= 0 are not eligible.
def dest3 : SlDest := { id := 3, chans := [⟨lA, 100, 0⟩] }
#guard (slSelectDest 0 g [dest1, { dest3 with chans := [⟨{ lA with priority := 0 }, 100, 0⟩] }]).map (·.id) == some 1

-- Channels of the destination: without PSFCH on the grant, no HARQ feedback channel.
def destH : SlDest := { id := 9, chans := [⟨lC, 100, 50⟩, ⟨lA, 100, 50⟩] }
#guard (slSelectChannels g destH).map (·.cfg.id) == [1]
#guard (slSelectChannels { g with psfchConfigured := true } destH).map (·.cfg.id) == [3]
#guard (slSelectChannels { g with psfchConfigured := true, psfchCapable := false } destH).map (·.cfg.id) == [1]
-- Configured grant Type 1 not allowed for channel A.
#guard (slSelectChannels { g with isCgType1 := true } { destH with chans := [⟨{ lA with cg1Allowed := some false }, 5, 0⟩] }).isEmpty
#guard (slSelectChannels { g with cgIndex := some 3 } { destH with chans := [⟨{ lA with allowedCg := some [1, 2] }, 5, 0⟩] }).isEmpty

-- Allocation: 200-byte grant, 2-byte subheaders: A has SBj = 50, B 50; A first.
#guard ((slAllocate 2 200 g dest1.chans).2.map (·.served)) == [100, 96]
#guard ((slAllocate 2 60 g dest1.chans).2.map (·.served)) == [50, 6]
#guard slRefill lA 0 1000 == 100
#guard slRefill lA 0 3 == 30

#guard slSkipPdu false false false false 0 false == true
#guard slSkipPdu true false false false 0 false == false
#guard slSkipPdu false false false false 0 true == false
#guard slMustCarryData 12 true == true
#guard slMustCarryData 11 true == false
#guard SlItem.scchData.rank < SlItem.csiReportCe.rank
#guard slPrsDecision 2 100 80 true (some 3) [⟨lA, 50, 0⟩] == some (true, 100)
#guard slPrsDecision 2 100 80 false (some 3) [⟨lA, 50, 0⟩] == none
#guard slPrsDecision 2 100 80 true none [⟨lA, 50, 0⟩] == none
#guard slPrsDecision 2 40 80 true (some 3) [⟨lA, 50, 0⟩] == some (false, 80)

/-! ## Counter, keep probability and reselection check -/

#guard slCounterRange 100 == (5, 15)
#guard slCounterRange 200 == (5, 15)
#guard slCounterRange 50 == (10, 30)
#guard slCounterRange 20 == (25, 75)
#guard slCounterRange 10 == (25, 75)
#guard slDrawCounter 100 0 == 5
#guard slDrawCounter 100 10 == 5 + 10 % 11
#guard (List.range 200).all fun r => 5 ≤ slDrawCounter 100 r && slDrawCounter 100 r ≤ 15
#guard (List.range 200).all fun r => 25 ≤ slDrawCounter 20 r && slDrawCounter 20 r ≤ 75
#guard slKeepGrant 50 80 == true
#guard slKeepGrant 81 80 == false
#guard slCgPrsOccasionActions true true 3 ==
  [.setPrsProcessIdOfThisAndSubsequentOccasionsInPeriod 3, .initialTransmission,
   .processGrantWithSlPrsTransmissionInformation]
#guard slCgPrsOccasionActions true false 3 == [.processGrantWithSlPrsTransmissionInformation]
#guard slEstablishSbj (fun _ => 7) 2 2 == 0
#guard slEstablishSbj (fun _ => 7) 2 3 == 7
#guard slDecrement (some 3) == some 2
#guard slDecrement (some 0) == some 0
#guard slDecrement none == none
#guard slReselectionTriggered {} == false
#guard slReselectionTriggered { noSelectedGrant := true } == true
#guard slReselectionActions false { counterZeroNoKeep := true } == [.clearSelectedGrant, .triggerResourceReselection]
#guard slReselectionActions true { poolReconfigured := true } ==
  [.triggerCarrierReselection, .clearSelectedGrant, .triggerResourceReselection]
#guard slReselectionActions true {} == []
#guard slReselectAfterReached (some 3) 3 == true
#guard slReselectAfterReached none 3 == false
#guard slUnusedCount 2 false == 3
#guard slUnusedCount 2 true == 0

-- Grants and selection validity.
def oppA : SlOpp := { slot := 10, subCh := 0, nSub := 2 }
def oppB : SlOpp := { slot := 20, subCh := 1, nSub := 2 }
#guard (slMkGrant 100 [oppB, oppA]).initial == [oppA]
#guard (slMkGrant 100 [oppB, oppA]).retx == [oppB]
#guard slSelectionValid 5 50 1 4 1 3 (fun _ => true) [oppA, oppB] == true
#guard slSelectionValid 5 50 1 11 1 3 (fun _ => true) [oppA, oppB] == false   -- gap 10 < 11
#guard slSelectionValid 5 12 1 4 1 3 (fun _ => true) [oppA, oppB] == false    -- beyond the PDB
#guard slSelectionValid 5 50 1 4 1 3 (fun s => s != 20) [oppA, oppB] == false -- outside Active time
#guard slSelectionValid 5 50 2 4 1 3 (fun _ => true) [oppA, oppB] == false    -- wrong count
-- Fewer opportunities are valid only when no resource is left for more.
#guard slSelectionValid 5 50 2 4 1 3 (fun _ => true) [oppA, oppB] true == true
#guard slSelectionValid 5 50 2 4 1 3 (fun _ => true) [] true == false
-- Excluded resources (RB set with consistent LBT failure, guard band) and the allowed set.
#guard slSelectionValid 5 50 1 4 1 3 (fun _ => true) [oppA, oppB] false (fun o => o.slot == 20) == false
#guard slSelectionValid 5 50 1 4 1 3 (fun _ => true) [oppA, oppB] false (fun o => o.slot == 99) == true
#guard slSelectionValid 5 50 1 4 1 3 (fun _ => true) [oppA, oppB] false (fun _ => false) (fun o => o.slot != 20) == false
#guard slSelectionValid 5 50 1 4 1 3 (fun _ => true) [oppA, oppB] false (fun _ => false) (fun _ => true) == true
#guard slReplace [oppA, oppB] oppB { oppB with slot := 25 } [{ oppB with slot := 25 }] ==
  [oppA, { oppB with slot := 25 }]
#guard slReplace [oppA, oppB] oppB { oppB with slot := 25 } [] == [oppA]
#guard slPickRange 1 5 7 == 1 + 7 % 5
#guard slPickList [0, 1, 2] 4 == some 1
#guard slPickList [] 4 == none
#guard slReservationInterval .mode1 true 100 == .setResourceReservationInterval 0
#guard slReservationInterval .mode2 false 100 == .setResourceReservationInterval 0
#guard slReservationInterval .mode2 true 100 == .setResourceReservationInterval 100
#guard slCgHarqId 2000 100 8 3 == 20 % 8 + 3
#guard slCgPrsProcId 2000 100 8 == 4

-- Grants received on the PDCCH.
#guard slGrantOnPdcchShared true 2 .slRnti .notToggled == [.determinePscchPsschSlPrsForRetransmissionsOfSingleMacPdu 2]
#guard slGrantOnPdcchShared true 2 .slRnti .newTx == [.determinePscchPsschSlPrsForInitialAndRetxOfSingleMacPdu 2]
#guard slGrantOnPdcchShared true 2 .slCsRnti .cgActivation == [.triggerConfirmation, .storeConfigured, .initialiseConfigured]
#guard slGrantOnPdcchShared true 2 .slCsRnti .cgDeactivation == [.triggerConfirmation]
#guard slGrantOnPdcchShared true 2 .slCsRnti .cgRetransmission == [.determinePscchPsschSlPrsForRetransmissionsOfSingleMacPdu 2]
#guard slEffectiveRnti .slCsRnti true == .slRnti
#guard slGrantOnPdcchDedicated true .slPrsCsRnti .cgActivation == [.storeConfigured, .triggerConfirmation, .initialiseConfiguredToDeterminePscchAndSlPrsOccasions]
#guard slGrantOnPdcchDedicated true .slPrsRnti .newTx == [.determinePscchAndSlPrsOccasionsForInitialAndRetx]

-- Pool and carrier selection.
def pDisc : SlPool := { id := 1, kind := .disc }
def pNorm : SlPool := { id := 2, kind := .normal }
def pFb : SlPool := { id := 3, kind := .normal, psfch := true }
def pDed : SlPool := { id := 4, kind := .dedicatedPrs }
def pA2x : SlPool := { id := 5, kind := .a2x [.a2xBrid] }
def pPrs : SlPool := { id := 6, kind := .normal, prsAllowed := true }
def pools : List SlPool := [pDisc, pNorm, pFb, pDed, pA2x, pPrs]
#guard (slPoolCandidates {} pools).map (·.id) == [2, 3, 6]
#guard (slPoolCandidates { harqFeedback := true } pools).map (·.id) == [3]
#guard (slPoolCandidates { prsPending := true } pools).map (·.id) == [6]
#guard (slPoolCandidates { service := .discovery, discConfigured := true } pools).map (·.id) == [1]
#guard (slPoolCandidates { service := .discovery } pools).map (·.id) == [1, 2, 3, 5, 6]
#guard (slPoolCandidates { service := .a2xBrid, a2xConfigured := true } pools).map (·.id) == [5]
#guard (slPoolCandidates { service := .a2xDaa, a2xConfigured := true } pools).map (·.id) == [2, 3, 6]
#guard (slPoolCandidates {} [{ pNorm with allRbSetsLbtFailed := true }, pFb]).map (·.id) == [3]
#guard (slSelectPool 1 {} pools).map (·.id) == some 3
#guard (slCePoolCandidates pools).map (·.id) == [2, 3, 6]
def cars : List SlCarrier := [⟨1, 60⟩, ⟨2, 20⟩, ⟨3, 80⟩, ⟨4, 40⟩]
#guard (slCandidateCarriers 70 cars).map (·.id) == [1, 2, 4]
#guard (slSelectCarriers 2 70 cars).map (·.id) == [2, 4]
#guard (slKeptCarriers 30 cars).map (·.id) == [2]
#guard slEffectiveCbr none 33 == 33
#guard slEffectiveCbr (some 12) 33 == 12
#guard slCeCarrier { csiRequestReceived := 4, iucRequestReceived := 5 } .csiReport == 4
#guard slCeCarrier { csiRequestReceived := 4, iucRequestReceived := 5 } .iucInfoOnRequest == 5

/-! ## Transmitting HARQ entity -/

def tEnt : SlTxEntity := { procs := List.replicate 4 {} }
def tPdu : SlMuxPdu := { src := 0xAABBCC, dst := 0x112233, upperCast := .groupcast, harqFeedback := true, priority := 3 }
def tCh : SlTxChoices := { pdu := some tPdu, procId := 2, initialNdi := true, groupSize := some 4, memberId := some 1,
                           candidatePsfch := 8, fbChoice := .posNeg }
def tG : SlTxGrant := { proc := 1, initialTx := true }
def tRes := slTxGrant tEnt tG tCh
#guard match tRes.2 with
  | .newTx 1 i => i.srcL1 == 0xCC && i.dstL1 == 0x2233 && i.procId == 2 && i.ndi == true
      && i.cast == .groupcast && i.feedbackType == some .posNeg && i.priority == 3
  | _ => false
-- A second new transmission with the same identification toggles the NDI.
#guard match (slTxGrant tRes.1 tG tCh).2 with
  | .newTx 1 i => i.ndi == false
  | _ => false
-- Negative-only without group size.
#guard match (slTxGrant tEnt tG { tCh with groupSize := none }).2 with
  | .newTx 1 i => i.feedbackType == some .negOnly
  | _ => false
-- A retransmission grant on a process with a stored PDU, then one on an empty process.
#guard (slTxGrant tRes.1 { proc := 1 } {}).2 == .retx 1
#guard ((slTxGrant tRes.1 { proc := 1 } {}).1.procs.getD 1 {}).txCount == 2
#guard (slTxGrant tRes.1 { proc := 0 } {}).2 == .ignored
-- Retransmission outside the SL DRX Active time is ignored.
#guard (slTxGrant tRes.1 { proc := 1, retxNotActive := true } {}).2 == .ignored
-- Initial transmission outside the Active time is ignored; no PDU: flush.
#guard (slTxGrant tEnt { tG with initialNotActive := true } tCh).2 == .ignored
#guard (slTxGrant tRes.1 tG { tCh with pdu := none }).2 == .flush 1
#guard slCastIndicator { tPdu with discovery := true } .unicast == .broadcast
#guard slCastIndicator { tPdu with onlyMacCes := true } .broadcast == .unicast
#guard slCastIndicator { tPdu with onlyMacCes := true, onlyNonPreferredIuc := true } .broadcast == .broadcast
#guard slLastTx 2 3 false false == true
#guard slLastTx 2 2 false false == false
#guard slLastTx 2 1 true false == true
#guard slFlushBuffer (some 4) 4 false false false == true
#guard slFlushBuffer none 4 true false false == true
#guard slFlushBuffer none 4 true true false == false

#guard slGenerateTx true false false false false false false true true
  == [.transmitSci, .generateTransmission, .monitorPsfch, .determinePucchAck]
#guard slGenerateTx false true false false false false false false false
  == [.transmitSci, .generateTransmission]
#guard slGenerateTx false false true false false false false false false
  == [.transmitSci, .generateTransmission]
-- Sidelink prioritized over a UL MAC PDU that is neither a Msg3/MSGA PDU nor prioritized.
#guard slGenerateTx false false false true false false true false false
  == [.transmitSci, .generateTransmission]
#guard slGenerateTx false false false true true false true false false == []
#guard slGenerateTx false false false true false true true false false == []
#guard slGenerateTx false false false true false false false false false == []
#guard slGenerateTx false false false false false false true false false == []
#guard slGenerateTx false false false false false false false true true == []
#guard slMayTransmit { noUlConflict := false } == false
#guard slMayTransmit { noUlConflict := false, cannotSimultaneous := true, ulThres := some 3, ulHighestPriority := 5,
                       slThres := some 4, slPriority := 2 } == true
#guard slMayTransmit { noUlConflict := false, cannotSimultaneous := true, ulThres := some 3, ulHighestPriority := 5,
                       slThres := some 4, slPriority := 2, ulMsg3OrPrioritized := true } == false

#guard slPucchAck { cellTagStopped := true } == .none
#guard slPucchAck { twoTags := true, cellTagStopped := true } == .fromPsfch
#guard slPucchAck { twoTags := true, tciTagStopped := true } == .none
#guard slPucchAck { initialTxNotActive := true, grantIgnored := true } == .positive
#guard slPucchAck { initialTxNotActive := true } == .fromPsfch
#guard slPucchAck { pduObtained := false } == .positive
#guard slPucchAck { lastNotPrioritized := true } == .negative
#guard slPucchAck { feedbackDisabled := true, nextRetxRequired := false } == .positive
#guard slPucchAck { feedbackDisabled := true, noGrantForRetx := true } == .negative
#guard slPucchAck { retxNotActive := true } == .negative
#guard slPucchAck {} == .fromPsfch
#guard slPucchAck { pucchConfigured := false } == .none
#guard slPucchAck { pucchConfigured := false, initialTxNotActive := true, grantIgnored := true } == .none

-- DTX counting with two carriers.
def dtx0 := slDtxInit [1, 2]
#guard (slDtxOccasion 2 dtx0 1 true).2 == []
def dtx1 := (slDtxOccasion 2 dtx0 1 true).1
#guard (slDtxOccasion 2 dtx1 1 true).2 == [.triggerCarrierReselection, .carrierFailure 1]
#guard (slDtxOccasion 2 dtx1 1 false).1 == [(1, 0), (2, 0)]
#guard (slDtxOccasion 2 [(1, 1), (2, 2)] 1 true).2 == [.rlf]
#guard (slDtxOccasion 2 [(1, 1), (2, 3)] 1 true).2 == [.rlf]
#guard (slDtxOccasion 2 [(1, 1)] 1 true).2 == [.rlf]
#guard (slDtxOccasion 2 [(1, 0)] 1 true).2 == []

#guard slPrsTxInfo true .bits12 0x123456 0xABCDEF .unicast 3 9 == some { dstId := 0xABCDEF, srcId := 0x456, cast := .unicast, priority := 3, resourceId := 9 }
#guard slPrsTxInfo false .bits12 0x123456 0xABCDEF .unicast 3 9 == none
#guard (slPrsTx true false true (some 2)).2 == some 1
#guard (slPrsTx true false false (some 2)).2 == some 2        -- not the last transmission
#guard (slPrsTx true false true (some 2)).1 == [.transmitSci, .generateTransmission]
#guard (slPrsTx false false true (some 2)).1 == []             -- UL transmission, not prioritized
#guard (slPrsTx false true false (some 2)).1 == [.transmitSci, .generateTransmission]
#guard slPrsPrioritizedOverUl true (some 3) 5 (some 4) 2 == true
#guard slPrsPrioritizedOverUl true (some 3) 2 (some 4) 2 == false
#guard slPrsPrioritizedOverUl true (some 3) 5 (some 2) 2 == false
#guard slPrsPrioritizedOverUl false (some 3) 5 (some 4) 2 == false
#guard slPrsPrioritizedOverUl true none 5 (some 4) 2 == false

/-! ## Receiving HARQ entity -/

def rEnt : SlRxEntity := { procs := List.replicate 2 {} }
def k1 : SlNdiKey := (0xCC, 0x2233, 1)
def rr1 := slRxSci rEnt k1 true
#guard rr1.2 == .newTx 0
#guard (slRxSci rr1.1 k1 true).2 == .retx 0       -- same NDI: retransmission
def rr2 := slRxSci rr1.1 k1 false                  -- toggled: new TB, the old process is freed and reused
#guard rr2.2 == .newTx 0
#guard (slRxSci rr1.1 (1, 2, 3) true).2 == .newTx 1
#guard (slRxSci (slRxSci rr1.1 (1, 2, 3) true).1 (4, 5, 6) true).2 == .unmanaged
#guard (slRxSci rEnt k1 false).2 == .newTx 0      -- first reception, whatever the NDI
-- A retransmission of an already decoded TB reaches the process (unoccupied, still associated)
-- and is acknowledged as decoded before, without a second delivery.
def rDec := slRxTb { ident := some k1, occupied := true } true true true true false true
#guard rDec.proc.occupied == false && rDec.proc.decoded == true
def rrDec : SlRxEntity := { procs := [rDec.proc, {}], lastNdi := [(k1, true)] }
#guard (slRxSci rrDec k1 true).2 == .retx 0
#guard (slRxTb rDec.proc false false true true false true).feedback == .ack
#guard (slRxTb rDec.proc false false true true false true).deliver == false
#guard !(slRxTb rDec.proc false false true true false true).combine
#guard (slRxTb { occupied := true } false true true true false true).combine
#guard (slRxSci rrDec k1 false).2 == .newTx 0     -- toggled NDI: the old TB is flushed, new TB
#guard (slRxTb { occupied := true } true true true true false true).deliver == true
#guard (slRxTb { occupied := true } true true true true false true).feedback == .ack
#guard (slRxTb { occupied := true } true false true true false true).feedback == .nack
#guard (slRxTb { occupied := true } true false true true true true).feedback == .nack
#guard (slRxTb { occupied := true } true false true true true false).feedback == .none
#guard (slRxTb { occupied := true, decoded := true } false true true true false true).deliver == false
#guard (slRxTb { occupied := true } true true true false false true).feedback == .none
#guard (slRxTb { occupied := true } true true true true false true).proc.occupied == false

/-! ## SL-BSR, SL-CSI and one-shot reports -/

def bsrM := (SlBsrMachine { periodicTicks := some 50, retxTicks := 100, srDelayTicks := 4 }).toMachine .canonical
#guard slBsrRegularTrigger false (some 1) 2 [3, 5] == false
#guard slBsrRegularTrigger true (some 1) 2 [3, 5] == true
#guard slBsrRegularTrigger true none 2 [3, 5] == false
#guard slBsrRegularTrigger true (some 1) 4 [3, 5] == false
#guard slBsrRegularTrigger true (some 1) 4 [] == true
-- Regular SL-BSR without UL resources triggers an SR; with resources it is generated and the timers start.
#guard (bsrM.run bsrM.init [.input (.dataAvailable true false), .input (.evaluate false false {} 0 0 false)]).2 == [.triggerSr]
#guard (bsrM.run bsrM.init [.input (.dataAvailable true false), .input (.evaluate true true {} 0 0 false)]).2
  == [.generate .regular]
#guard (bsrM.run bsrM.init [.input (.dataAvailable true false), .input (.evaluate true true {} 0 0 false),
    .input (.pduWithBsr true {})]).2 == [.generate .regular, .cancelSr]
-- The SR is cancelled (mandatory) when the grant fits all data; the SL-BSRs only if the UE chooses.
#guard (bsrM.run bsrM.init [.input (.dataAvailable true false), .input (.grantFitsAllData false)]).2 == [.cancelSr]
#guard (bsrM.run bsrM.init [.input (.dataAvailable true false), .input (.grantFitsAllData true)]).2 == [.cancelSr]
#guard (bsrM.run bsrM.init [.input (.dataAvailable true false), .input (.grantFitsAllData false)]).1.st.regular == true
#guard (bsrM.run bsrM.init [.input (.dataAvailable true false), .input (.grantFitsAllData true)]).1.st.regular == false
#guard slPrsRequestCancelled false true false == false
#guard slPrsRequestCancelled false true true == true
#guard slPrsRequestCancelled true false false == true
#guard slMuxOrder.length == 6 && slMuxOrder.contains .iucInformationCe
#guard slMonitorSci (Timers.empty : Timers SlDrxTimer) {} true == true
#guard slMonitorSci (Timers.empty : Timers SlDrxTimer) {} false == false
-- With the delay timer applied and running no SR is sent.
#guard (bsrM.run bsrM.init [.input (.dataAvailable true true), .input (.evaluate false false {} 0 0 false)]).2 == []
#guard (bsrM.run bsrM.init [.input (.dataAvailable true true), .tick, .tick, .tick, .tick,
    .input (.evaluate false false {} 0 0 false)]).2 == [.triggerSr]
-- Mode 2 cancels all.
#guard (bsrM.run bsrM.init [.input (.dataAvailable true false), .input .rrcMode2, .input (.evaluate true true {} 0 0 false)]).2
  == [.cancelSr]
#guard slBsrFormat false false true false 100 80 50 == .allLcgs
#guard slBsrFormat false false true false 60 80 50 == .truncated
#guard slBsrFormat false true true true 40 80 50 == .truncatedPrioritized
#guard slBsrFormat false true false true 40 80 50 == .truncated
#guard slPrioritizeLcgs .regular (some 3) (some 4) 2 (some 5) == true
#guard slPrioritizeLcgs .padding (some 3) (some 4) 2 (some 5) == false
#guard slPrioritizeLcgs .periodic (some 3) (some 4) 2 none == false
#guard slTruncatedLcgs [1, 2, 3] 7 == [1, 2]
#guard slTruncatedLcgs [1, 2, 3] 3 == []
#guard slBsrFormat true false false false 90 80 50 == .allLcgs
-- SL SR cancellation: a BSR SR needs a CE covering the last trigger and an SR raised before the
-- assembly; each cancelled SR stops its own prohibit timer.
def srPend : List SlSr :=
  [{ trigger := .slBsr, prohibitTimer := 1 }, { trigger := .lbtFailure, prohibitTimer := 2 },
   { trigger := .slBsr, beforeAssembly := false, prohibitTimer := 3 }]
#guard (slSrOnPdu srPend [(.slBsr, true)] false).stoppedTimers == [1]
#guard (slSrOnPdu srPend [(.slBsr, false)] false).stoppedTimers == []
#guard (slSrOnPdu srPend [(.lbtFailure, false)] false).stoppedTimers == [2]
#guard (slSrOnPdu srPend [] true).stoppedTimers == [2]
def srCsi : List SlSr := [{ trigger := .csiReport, dest := 7, prohibitTimer := 4 }]
#guard (slSrOnGrant srCsi { csiTriggered := [7], csiCeFits := [7] }).stoppedTimers == [4]
#guard (slSrOnGrant srCsi { csiCeFits := [7] }).stoppedTimers == []
#guard (slSrOnGrant srCsi { csiTriggered := [7], csiCeFits := [8] }).pending == srCsi
#guard (slSrOnGrant srCsi { csiLate := [7] }).pending == []
#guard (slSrOnGrant srPend { allDataFits := true }).stoppedTimers == [1, 3]
-- SL-BSR cancellation and SR trigger conditions.
#guard (bsrM.run bsrM.init [.input (.dataAvailable true false),
  .input (.pduWithBsr false {})]).1.st.regular == true
#guard (bsrM.run bsrM.init [.input (.dataAvailable true false),
  .input (.pduWithBsr true { regular := true })]).1.st.regular == true
#guard slBsrSrNeeded true false true true {} 1 4 == false
#guard slBsrSrNeeded true false true true { allowedScs := some [0] } 1 4 == true
#guard slBsrSrNeeded true false true true { maxPuschDuration := some 2 } 1 4 == true
#guard slBsrReportedLcgs .truncatedPrioritized (fun n : Nat => n == 2) [1, 2, 3] 8 == [2]
#guard slBsrReportedLcgs .truncated (fun n : Nat => n == 2) [1, 2, 3] 8 == [1, 2, 3]
#guard slLbtSrNeedsRa false == true

def csiM := (SlCsiMachine 20 true).toMachine .canonical
#guard (csiM.run csiM.init [.input .trigger, .input (.check true)]).2 == [.generateCe]
#guard (csiM.run csiM.init [.input .trigger, .input (.check false)]).2 == [.triggerSr]
#guard (csiM.run csiM.init (.input .trigger :: .input (.check false) :: List.replicate 20 .tick)).2 == [.triggerSr, .cancelled]
-- After the cancellation nothing is generated.
#guard (csiM.run csiM.init (.input .trigger :: .input (.check false) :: List.replicate 20 .tick ++ [.input (.check true)])).2
  == [.triggerSr, .cancelled]
def iucM := (SlIucInfoMachine 10).toMachine .canonical
#guard (iucM.run iucM.init [.input .trigger, .input (.check false)]).2 == []
#guard slCeStep true true true true == [.generateCe, .cancelTrigger]
#guard slCeStep true false true true == [.triggerSr]
#guard slCeStep true false true false == []
#guard slCeStep true false false true == []
#guard slCeStep false true true true == []
#guard slIucInfoReceived true true true == [.indicateNonPreferred]
#guard slIucInfoReceived true false true == []
#guard slPrsRequestStep true true true == [.generateCe]
#guard slPrsRequestStep true false true == [.triggerSr]
#guard slPrsRequestTrigger true true == true

/-! ## SL DRX -/

#guard slSelectCycle [160, 320] (some 640) false == some 160
#guard slSelectCycle [160, 320] (some 80) true == some 80
#guard slSelectCycle [] (some 640) true == some 640
#guard slSelectCycle [] none true == none
#guard slSelectTimer [10, 30] (some 20) true == some 30
#guard slSelectTimer [10] (some 20) false == some 10
#guard slStartOffset 0x112233 320 == 0x112233 % 320
#guard slSlotOffset 0x112233 2 == 1
#guard slCycleStart 160 20 2 0 == true       -- (2 x 10 + 0) mod 160 = 20
#guard slCycleStart 160 20 2 1 == false
#guard slCycleStart 160 20 18 0 == true      -- 180 mod 160 = 20

def drxM := (SlDrxMachine { onDurationTicks := 4, inactivityTicks := 6, retxTicks := 5, cycleMs := 160,
                            startOffset := 20, slotOffsetTicks := 0 }).toMachine .canonical
#guard (drxM.run drxM.init [.input (.subframe 2 0)]).2 == [.onDurationStarted]
#guard (drxM.run drxM.init [.input (.subframe 2 1)]).2 == []
def slActive (s : TState SlDrxState SlDrxTimer) : Bool := slActiveTime s.timers {}
#guard slActive (drxM.run drxM.init [.input (.subframe 2 0)]).1 == true
#guard slActive (drxM.run drxM.init ([.input (.subframe 2 0)] ++ List.replicate 4 .tick)).1 == false
#guard slActive (drxM.run drxM.init ([.input (.subframe 2 0)] ++ List.replicate 3 .tick)).1 == true
-- An SCI for a new transmission extends the Active time with the inactivity timer.
-- The machine is the unicast pair of this UE (0x0A1234) and the peer (0x0B5678).
def drxSci (srcId dstId : Nat) : TInput SlDrxInput :=
  .input (.sciNewTx 0x0A1234 0x0B5678 { srcId, dstId, cast := .unicast } {})
#guard slActive (drxM.run drxM.init ([.input (.subframe 2 0), drxSci 0x78 0x1234] ++ List.replicate 6 .tick)).1 == true
#guard slActive (drxM.run drxM.init ([.input (.subframe 2 0), drxSci 0x78 0x1234] ++ List.replicate 7 .tick)).1 == false
-- Another source or destination, or outside Active time: the inactivity timer does not start.
#guard slActive (drxM.run drxM.init ([.input (.subframe 2 0), drxSci 0x79 0x1234] ++ List.replicate 4 .tick)).1 == false
#guard slActive (drxM.run drxM.init ([.input (.subframe 2 0), drxSci 0x78 0x1235] ++ List.replicate 4 .tick)).1 == false
#guard slActive (drxM.run drxM.init ([drxSci 0x78 0x1234] ++ List.replicate 2 .tick)).1 == false
#guard slSciStartsInactivity 0x0A1234 0x0B5678 { srcId := 0, dstId := 0x5678, cast := .groupcast }
#guard slGroupcastTxInactivity true .groupcast == [.start .inactivityDelay 1]
#guard slGroupcastTxInactivity true .unicast == []
-- An SL DRX Command MAC CE stops the on-duration and inactivity timers.
#guard slActive (drxM.run drxM.init [.input (.subframe 2 0), .input .drxCommand]).1 == false
-- Outside Active time an SCI starts no HARQ RTT timer.
#guard slActive (drxM.run drxM.init ([.input (.sciTx 3 1 2 {}), .input (.decoded 3 false)]
  ++ List.replicate 3 .tick)).1 == false
-- HARQ RTT then retransmission timer: RTT (2 slots + delay 1), data not decoded, retransmission timer 5 slots.
def drxAwake : SlActiveFlags := { csiPending := true }
def drxR : List (TInput SlDrxInput) :=
  [.input (.sciTx 3 1 2 drxAwake), .input (.decoded 3 false)] ++ List.replicate 2 .tick
#guard slActive (drxM.run drxM.init drxR).1 == false
#guard slActive (drxM.run drxM.init (drxR ++ [.tick])).1 == true
#guard slActive (drxM.run drxM.init (drxR ++ List.replicate 5 .tick)).1 == true
#guard slActive (drxM.run drxM.init (drxR ++ List.replicate 6 .tick)).1 == false
-- Decoded data: no retransmission timer.
#guard slActive (drxM.run drxM.init ([.input (.sciTx 3 1 2 drxAwake), .input (.decoded 3 true)] ++ List.replicate 4 .tick)).1 == false
-- A NACK not transmitted due to UL/SL prioritization also starts it.
#guard slActive (drxM.run drxM.init ([.input (.sciTx 3 0 2 drxAwake), .input (.nackNotTransmitted 3)] ++ List.replicate 3 .tick)).1 == true
-- Slot offset delays the on-duration timer.
def drxO := (SlDrxMachine { onDurationTicks := 4, inactivityTicks := 6, retxTicks := 5, cycleMs := 160,
                            startOffset := 20, slotOffsetTicks := 2 }).toMachine .canonical
#guard slActive (drxO.run drxO.init [.input (.subframe 2 0)]).1 == false
#guard (drxO.run drxO.init [.input (.subframe 2 0), .tick, .tick]).2 == [.onDurationStarted]
#guard slActive (drxO.run drxO.init [.input (.subframe 2 0), .tick, .tick]).1 == true
-- Other conditions of the Active time.
#guard slActiveTime Timers.empty { csiPending := true } == true
#guard slActiveTime Timers.empty { announcedPeriodic := true } == true
#guard slActiveTime Timers.empty {} == false
-- HARQ feedback enabled, unicast, occasions configured, not sent: after the last occasion.
#guard slRttStart true true .unicast false true false false false == some .afterLastOccasion
-- Groupcast negative-only, positive acknowledgement: after the PSFCH resource.
#guard slRttStart true true .groupcast true false true false false == some .afterPsfchResource
-- Feedback disabled with retransmissions scheduled, or no PSFCH: after the PSSCH.
#guard slRttStart true false .unicast false false false false true == some .afterPssch
#guard slRttStart false true .unicast false false false true false == some .afterPssch
#guard slRttStart true true .broadcast false false false true false == none
def rttT : SlRttTimers := { unicast1 := 1, groupcast1 := 2, unicast2 := 3, groupcast2 := 4 }
#guard slRttDuration rttT .unicast (some 15) 10 true true == some 5
#guard slRttDuration rttT .unicast none 10 true true == some 1
#guard slRttDuration rttT .groupcast none 10 true true == some 2
#guard slRttDuration rttT .unicast none 10 true false == some 3
#guard slRttDuration rttT .groupcast none 10 true false == some 4
#guard slRttDuration rttT .groupcast none 10 false true == some 0
#guard slSelectInactivityTimer .groupcast [10, 30] none false == some 30
#guard slSelectInactivityTimer .broadcast [10, 30] none false == none
#guard uuSlRttStart true false == .afterPucchResource
#guard uuSlRttStart false false == .afterPdcchOccasion
#guard uuSlOnRttExpiry false false true == true

/-! ## SL LBT -/

def lbtC : SlLbtConfig := { instanceMaxCount := 3, detectionTicks := 50, recoveryTicks := 100, nRb := 2, mode1 := true }
def lbtM := (SlLbtMachine lbtC).toMachine .canonical
def f0 : TInput SlLbtInput := .input (.lbtFailure 0)
def f1 : TInput SlLbtInput := .input (.lbtFailure 1)
#guard (lbtM.run lbtM.init [f0, f0]).2 == []
#guard (lbtM.run lbtM.init [f0, f0, f0]).2 == [.triggered 0]
-- The detection timer resets the counter: two failures, 50 ms, one more: no trigger.
#guard (lbtM.run lbtM.init ([f0, f0] ++ List.replicate 50 .tick ++ [f0])).2 == []
-- Both RB sets in failure: the unicast RLF is indicated.
#guard (lbtM.run lbtM.init [f0, f0, f0, f1, f1, f1]).2 == [.triggered 0, .triggered 1, .rlfUnicast]
-- An RB set outside the configured pools is ignored.
#guard (lbtM.run lbtM.init [.input (.lbtFailure 5), .input (.lbtFailure 5), .input (.lbtFailure 5)]).2 == []
-- Recovery: MAC CE generated or SR, then cancelled by the PDU in mode 1.
#guard (lbtM.run lbtM.init [f0, f0, f0, .input (.evaluate true)]).2 == [.triggered 0, .generateCe]
#guard (lbtM.run lbtM.init [f0, f0, f0, .input (.evaluate false)]).2 == [.triggered 0, .triggerSr]
#guard slAnyTriggered (lbtM.run lbtM.init [f0, f0, f0, .input (.evaluate true), .input (.pduWithCe [0])]).1.st == false
#guard slAnyTriggered (lbtM.run lbtM.init [f0, f0, f0, .input (.evaluate true)]).1.st == true
-- Recovery timer expiry cancels (mode 2 style).
#guard slAnyTriggered (lbtM.run lbtM.init ([f0, f0, f0, .input (.evaluate true)] ++ List.replicate 100 .tick)).1.st == false
#guard slAnyTriggered (lbtM.run lbtM.init ([f0, f0, f0, .input (.evaluate true)] ++ List.replicate 99 .tick)).1.st == true
#guard slAllFailed lbtC (lbtM.run lbtM.init [f0, f0, f0, f1, f1, f1]).1.st == true
#guard slAllFailed lbtC (lbtM.run lbtM.init [f0, f0, f0]).1.st == false
#guard (lbtM.run lbtM.init [f0, f0, f0, .input .reconfigRecovery]).1.st.triggered 0 == false
#guard slLbtIgnoresFailure false true == some true
#guard slLbtIgnoresFailure false false == some true
#guard slLbtIgnoresFailure true true == none
-- Cancelling the triggered failures resets SL_LBT_COUNTER (all cancellation paths): after the
-- cancellation one new indication counts 1, it does not re-trigger.
#guard (lbtM.run lbtM.init [f0, f0, f0, .input (.evaluate true), .input (.pduWithCe [0])]).1.st.counter 0 == 0
#guard (lbtM.run lbtM.init [f0, f0, f0, .input (.evaluate true), .input (.pduWithCe [0]), f0]).2
  == [.triggered 0, .generateCe]
#guard (lbtM.run lbtM.init ([f0, f0, f0, .input (.evaluate true)] ++ List.replicate 100 .tick)).1.st.counter 0 == 0
#guard (lbtM.run lbtM.init ([f0, f0, f0, .input (.evaluate true)] ++ List.replicate 100 .tick ++ [f0])).2
  == [.triggered 0, .generateCe]
#guard (lbtM.run lbtM.init [f0, f0, f0, .input .reconfigRecovery]).1.st.counter 0 == 0
#guard (lbtM.run lbtM.init [f0, f0, f0, .input .reconfigRecovery, f0]).2 == [.triggered 0]
#guard (lbtM.run lbtM.init [f0, f0, f0, .input (.cancelRbSet 0)]).1.st.counter 0 == 0
-- An RB set without a triggered failure keeps its counter when others are cancelled.
#guard (lbtM.run lbtM.init [f0, f0, f1, .input .reconfigRecovery]).1.st.counter 0 == 2

/-! ## SL BWP, configured sidelink grants, SL-BCH -/

#guard slBwpActions {} true == [.transmit .pscch, .transmit .slPrs, .transmit .slSch,
  .receive .pscch, .receive .slPrs, .receive .slSch, .reinitSuspendedCg1]
#guard (slBwpActions { slBch := true, psfch := true, lbtRecovery := true } true).length == 7 + 4 + 2
#guard (slBwpActions {} false).length == 6 + 9
#guard slBwpActions {} false == [.notTransmit .pscch, .notTransmit .slPrs, .notTransmit .slSch,
  .notReceive .pscch, .notReceive .slPrs, .notReceive .slSch, .suspendCg1, .clearCg2, .cancelSr, .cancelBsr,
  .cancelCsi, .cancelDrxCommand, .cancelIucRequest, .cancelIucInfo, .cancelLbtFailure]

def cgM := SlCgMachine
#guard (cgM.run cgM.init [.configureType1 false]).2 == [.initialise false]
#guard (cgM.run cgM.init [.configureType1 true]).2 == [.initialise true]
#guard (cgM.run cgM.init [.activateType2 false, .ulResources, .ulResources]).2 == [.initialise false, .generateConfirmation]
#guard (cgM.run cgM.init [.activateType2 false, .deactivateType2, .ulResources, .confirmationTransmitted]).2
  == [.initialise false, .generateConfirmation, .grantCleared]
#guard (cgM.run cgM.init [.activateType2 false, .confirmationTransmitted]).2 == [.initialise false]
#guard (cgM.run cgM.init [.configureType1 false, .release]).2 == [.initialise false, .grantCleared]
-- BWP deactivation suspends Type 1 and reactivation re-initialises it; Type 2 is cleared.
#guard (cgM.run cgM.init [.configureType1 false, .bwpDeactivated, .bwpActivated]).2 == [.initialise false, .initialise false]
#guard (cgM.run cgM.init [.configureType1 false, .bwpActivated]).2 == [.initialise false]
#guard (cgM.run cgM.init [.activateType2 false, .bwpDeactivated]).2 == [.initialise false, .grantCleared]
#guard slBchSend == [.obtainPduFromSbcch, .deliverToPhy]
#guard slBchReceive true == [.attemptDecode, .deliverToUpper]
#guard slBchReceive false == [.attemptDecode]

/-! ## SCI reception and disassembly -/

#guard slSciReception true true false == [.determinePsschDurations, .storeValidSci]
#guard slSciReception true false false == [.determinePsschDurations]
#guard slSciReception false false true == [.determinePrsOccasion, .storeValidPrsSci]
#guard slSciReception false false false == []
#guard slSciDeliver true == true
#guard (slDisassemble (encodeSlsch ⟨⟨0, 0xABCD, 0x12⟩, [⟨.lcid 4, [1]⟩, ⟨.lcid 63, [0]⟩]⟩)).toOption
  == some ⟨⟨0, 0xABCD, 0x12⟩, [⟨.lcid 4, [1]⟩, ⟨.lcid 63, [0]⟩]⟩

/-! ## Resource (re-)selection and scheduling policy (5.22.1.2, 5.22.1.4.1.3) -/

def rc : SlRselCfg := { now := 0, pdb := 20 }
def opps : List SlOpp := (List.range 25).map fun i => { slot := i }
-- The selected number of transmissions bounds the grant: two kept resources and maxTx = 3 leave one.
#guard (slCandidates { rc with maxTx := 3 } .reevaluation false [{ slot := 2 }, { slot := 5 }] { slot := 9 } opps).length > 0
#guard (slCandidates { rc with maxTx := 2 } .reevaluation false [{ slot := 2 }, { slot := 5 }] { slot := 9 } opps) == []
#guard (slCandidates { rc with prsMaxTx := 1 } .reevaluation true [{ slot := 2 }] { slot := 9 } opps) == []
-- Pre-emption on the dedicated SL-PRS pool uses the SCI window of clause 8.3.1.1 (data), not 8.3.1.2.
#guard (slCandidates { rc with sciWindowData := 3, sciWindowPrs := 31 } .preemption true [{ slot := 2 }] { slot := 9 } opps).length == 6
#guard (slCandidates { rc with sciWindowData := 3, sciWindowPrs := 31 } .reevaluation true [{ slot := 2 }] { slot := 9 } opps).length == 25
-- IUC Scheme 1 co-existence is applied by the selection: the initial resource is in an even slot.
def iucC : SlRselCfg := { rc with iuc := { scheme1 := true, coex := true } }
#guard (slCandidates iucC .reevaluation false [] { slot := 9 } opps).all (·.slot % 2 == 0)
#guard (slCandidates iucC .reevaluation false [{ slot := 4 }] { slot := 9 } opps).any (·.slot % 2 == 1)
#guard (slCandidates { iucC with iuc := { scheme1 := true, coex := true, dedicatedPrs := true } } .reevaluation false [] { slot := 9 } opps).any (·.slot % 2 == 1)
-- Re-selection by a conflict indication needs scheme 2, sensing and a conflict on the removed resource.
def cc : SlRselCfg := { rc with iucScheme2 := true, conflict := fun o => o.slot == 9 }
#guard slReselect true cc (.conflict 0 false) false [{ slot := 9 }] { slot := 9 } opps 3 != [{ slot := 9 }]
#guard slReselect true { cc with iucScheme2 := false } (.conflict 0 false) false [{ slot := 9 }] { slot := 9 } opps 3 == [{ slot := 9 }]
#guard slReselect true { cc with sensing := false } (.conflict 0 false) false [{ slot := 9 }] { slot := 9 } opps 3 == [{ slot := 9 }]
#guard slReselect true cc (.conflict 0 false) false [{ slot := 8 }] { slot := 8 } opps 3 == [{ slot := 8 }]
-- Sidelink LBT failure: mode 2, non multi-consecutive transmission.
#guard (slLbtReselect true false false false rc [{ slot := 4 }] { slot := 4 } opps 7).isSome
#guard (slLbtReselect false false false false rc [{ slot := 4 }] { slot := 4 } opps 7).isNone

-- Equal priority channels are served equally; the policy `equalPriority := false` serves in list order.
def eq1 : SlLch := { id := 1, priority := 3, spbr := .infinity }
def eq2 : SlLch := { id := 2, priority := 3, spbr := .infinity }
def eqCh : List SlLchState := [⟨eq1, 100, 0⟩, ⟨eq2, 100, 0⟩]
#guard ((slAllocate 2 100 g eqCh).2.map (·.served)) == [48, 48]
#guard ((slAllocate 2 100 g eqCh { equalPriority := false }).2.map (·.served)) == [98, 0]
-- Different priorities stay strict (the result is in priority order).
#guard ((slAllocate 2 100 g [⟨eq1, 100, 0⟩, ⟨{ eq2 with priority := 1 }, 100, 0⟩]).2.map (·.served)) == [98, 0]
-- An SDU that fits the remaining room is not segmented; with the policy that segments anyway it is.
def sduCh : List SlLchState := [⟨eq1, 100, 0⟩]
#guard ((slAllocate 2 100 g sduCh).2.map (·.served)) == [98]
#guard ((slAllocate 2 100 g [⟨{ eq1 with spbr := .finite 10, sbsd := 1 }, 100, 10⟩] { nextSdu := [30] }).2.map (·.served)) == [98]
-- A segment fills the grant: an SDU larger than the room takes all of it.
#guard ((slAllocate 2 50 g [⟨{ eq1 with spbr := .finite 10, sbsd := 1 }, 100, 10⟩] { nextSdu := [80] }).2.map (·.served)) == [48]
#guard ((slAllocate 2 100 g [⟨{ eq1 with spbr := .finite 10, sbsd := 1 }, 30, 10⟩] { nextSdu := [30] }).2.map (·.served)) == [30]
#guard ((slAllocate 2 100 g [⟨{ eq1 with spbr := .finite 10, sbsd := 1 }, 30, 10⟩] { nextSdu := [30], segmentAnyway := some 5 }).2.map (·.served)) == [10]

end FiveGLean.TS38321.SlTests
