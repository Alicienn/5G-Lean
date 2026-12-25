/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.RaSelectMeasured

/-!
# TS 38.321 clauses 5.1.4 to 5.1.5: response and contention resolution, facts computed

Statements of the response reception and contention resolution that compute what the handlers
take as an input, or name what a handler leaves implicit.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core

/-- Not a contention-free beam failure recovery, terrestrial network, preamble repeated: the
window of `RACH-ConfigCommon` starts at the first PDCCH occasion from the end of all
repetitions (clause 5.1.4). -/
@[req "REQ-38321-5.1.4-007"]
theorem raResponseWindowPlan_tn_repetitions (sib1 : Bool) :
    (raResponseWindowPlan false false true sib1).config = .rachConfigCommon ∧
      (raResponseWindowPlan false false true sib1).anchor = .firstPdcchAfterAllRepetitions :=
  ⟨rfl, rfl⟩

/-- A Random Access Response reception is successful when the response contains a MAC subPDU
whose Random Access Preamble identifier is the transmitted `PREAMBLE_INDEX`; `rapids` are the
identifiers of its subPDUs (clause 5.1.4). -/
@[req "REQ-38321-5.1.4-015"]
def rarSuccessful (rapids : List Nat) (preambleIndex : Nat) : Bool :=
  rapids.contains preambleIndex

/-- After the successful reception of a Random Access Response with the transmitted
`PREAMBLE_INDEX`, the MAC entity may stop `ra-ResponseWindow`: `stops` is its choice. Without
such a reception the sentence says nothing (clause 5.1.4). -/
@[req "REQ-38321-5.1.4-033"]
def mayStopRaResponseWindow (rapids : List Nat) (preambleIndex : Nat) (stops : Bool) :
    Option (List (TimerCmd RaTimer)) :=
  if rarSuccessful rapids preambleIndex then
    some (if stops then [.stop .raResponseWindow] else [])
  else none

/-- A MSGB with a fallbackRAR MAC subPDU whose Random Access Preamble identifier is the
transmitted `PREAMBLE_INDEX` is received successfully; `fallbackRapids` are the identifiers of
its fallbackRAR subPDUs (clause 5.1.4a). -/
@[req "REQ-38321-5.1.4-050"]
def msgBFallbackSuccessful (fallbackRapids : List Nat) (preambleIndex : Nat) : Bool :=
  fallbackRapids.contains preambleIndex

/-- Whether the criteria of clause 5.1.2 to select contention-free 4-step resources are met,
from the measurements: a beam failure recovery candidate with resources and its timer running or
not configured, a non-zero `ra-PreambleIndex` of a PDCCH order, resources of an LTM Cell Switch
Command MAC CE (`ce = (preamble, SSB)`) whose SSB is above the threshold, or, without such a CE
and outside LTM recovery, a dedicated SSB or CSI-RS above its threshold. -/
def cfraCriteria4 (trig : RaTrigger) (b : BfrRecovery) (m : RaMeas) (ce : Option (Nat × Nat))
    (ltmRecovery : Bool) (ssbs csiRss : List Nat) (thrSsb thrCsiRs : Int) : Bool :=
  (trig == .spCellBfr && (b.timerRunning || !b.timerConfigured) && b.cfraProvided &&
      !(bfrCandidates b m).isEmpty) ||
    (match trig with
      | .pdcchOrder i => i != 0
      | .ltmCandidatePdcchOrder _ i => i != 0
      | _ => false) ||
    (ce.any fun r => decide (r.2 ∈ rsAbove m.ssb thrSsb)) ||
    (ce.isNone && !ltmRecovery &&
      ((ssbs.any fun x => decide (x ∈ rsAbove m.ssb thrSsb)) ||
        (csiRss.any fun x => decide (x ∈ rsAbove m.csiRs thrCsiRs))))

/-- The criteria of clause 5.1.2a for contention-free 2-step resources: outside LTM recovery, a
dedicated SSB above `msgA-RSRP-ThresholdSSB`. -/
def cfraCriteria2 (ltmRecovery : Bool) (ssbs : List Nat) (m : RaMeas) (thr : Int) : Bool :=
  !ltmRecovery && ssbs.any fun x => decide (x ∈ rsAbove m.ssb thr)

/-- 4-step RA: when, during the backoff time, the criteria to select contention-free resources
are met, the resource selection procedure is performed (clauses 5.1.4 and 5.1.5). -/
@[req "REQ-38321-5.1.4-079" "REQ-38321-5.1.5-045"]
theorem onFacts_cfra4_met (cfg : RaConfig) (s : RaState) (f : RaSelFacts) (b : BfrRecovery)
    (m : RaMeas) (ce : Option (Nat × Nat)) (ltmRecovery : Bool) (ssbs csiRss : List Nat)
    (thrSsb thrCsiRs : Int) (hp : s.phase = .backoff) (ht : s.v.raType = .fourStep)
    (hm : cfraCriteria4 s.trig b m ce ltmRecovery ssbs csiRss thrSsb thrCsiRs = true) :
    let f' := { f with
      cfraCriteriaMet := cfraCriteria4 s.trig b m ce ltmRecovery ssbs csiRss thrSsb thrCsiRs }
    (onFacts cfg s f').1 =
      (startSelection4Step (cfg.forSet s.v.setId) { s with facts := f' }).1 := by
  intro f'
  have hf : f'.cfraCriteriaMet = true := hm
  simp [onFacts, hp, hf, startSelection, ht]

/-- 2-step RA: when, during the backoff time, the criteria to select contention-free resources
are met, the resource selection procedure for 2-step RA type is performed (clauses 5.1.4a and
5.1.5). -/
@[req "REQ-38321-5.1.4-101" "REQ-38321-5.1.5-053"]
theorem onFacts_cfra2_met (cfg : RaConfig) (s : RaState) (f : RaSelFacts) (m : RaMeas)
    (ltmRecovery : Bool) (ssbs : List Nat) (thr : Int) (hp : s.phase = .backoff)
    (ht : s.v.raType = .twoStep) (hm : cfraCriteria2 ltmRecovery ssbs m thr = true) :
    let f' := { f with cfraCriteriaMet := cfraCriteria2 ltmRecovery ssbs m thr }
    (onFacts cfg s f').1 =
      (startSelection2Step (cfg.forSet s.v.setId) { s with facts := f' }).1 := by
  intro f'
  have hf : f'.cfraCriteriaMet = true := hm
  simp [onFacts, hp, hf, startSelection, ht]

/-- With the CCCH SDU in Msg3, a PDCCH addressed to the Temporary C-RNTI, a decoded MAC PDU and a
matching UE Contention Resolution Identity: the Contention Resolution is considered successful
and the disassembly and demultiplexing of the MAC PDU are finished (clause 5.1.5). -/
@[req "REQ-38321-5.1.5-012"]
theorem onCrPdcch_ccch_identity_successful (cfg : RaConfig) (s : RaState) (p : CrPdcchInfo)
    (hc : s.cRntiCeIncluded = false) (hi : s.facts.ccchInitiated = true)
    (ht : p.addressedToTempCRnti = true) (hd : p.macPduDecoded = true)
    (hce : p.hasContResIdCe = true) (hm : p.contResIdMatches = true) :
    RaOutput.contentionResolutionSuccess ∈ (onCrPdcch cfg s p).2.2 ∧
      RaOutput.finishDisassembly ∈ (onCrPdcch cfg s p).2.2 := by
  refine ⟨?_, ?_⟩ <;>
    simp [onCrPdcch, crDecide, crDecideCcch, onCrSuccessCcch, onCrSuccessCcchFinish, *]

end FiveGLean.TS38321
