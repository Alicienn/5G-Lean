/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.2.2.4: what triggers each system information block

The conditions under which the UE acquires, discards or waits for a block for
ETWS, CMAS, MBMS, EAB, sidelink, V2X, NB-IoT and NTN, and the access
restrictions while a block is missing. Stored validity is in
`SystemInfo.lean`.
-/

namespace FiveGLean.TS36331.SiTriggers

/-- What the UE knows about one block. -/
structure Sched where
  /-- `schedulingInfoList` indicates the block. -/
  scheduled : Bool
  /-- A valid stored version exists. -/
  stored : Bool
  deriving Repr, DecidableEq

/-- A block is acquired when scheduled and not stored. -/
def needed (s : Sched) : Bool := s.scheduled && !s.stored

/-! ## Entering cells and public warnings -/

/-- The events that restart public warning reception. -/
inductive Entry
  | idleCell
  | handover
  | reestablishment
  deriving Repr, DecidableEq

structure Warning where
  segmentBuffered : Bool
  identifiers : Option (Nat × Nat)
  deriving Repr, DecidableEq

/-- Entering a cell drops the buffered segments and the stored identifiers. -/
@[req "REQ-36331-5.2.2.4-013" "REQ-36331-5.2.2.4-014" "REQ-36331-5.2.2.4-018"
  "REQ-36331-5.2.2.4-019"]
def reset (_e : Entry) (_w : Warning) : Warning := ⟨false, none⟩

theorem reset_empty (e : Entry) (w : Warning) : (reset e w).identifiers = none := rfl

/-- ETWS and CMAS acquisitions after `SystemInformationBlockType1`. -/
@[req "REQ-36331-5.2.2.4-015" "REQ-36331-5.2.2.4-016" "REQ-36331-5.2.2.4-017"
  "REQ-36331-5.2.2.4-020"]
def warningBlocks (etws cmas sib10 sib11 sib12 : Bool) : List Nat :=
  (if etws && sib10 then [10] else []) ++ (if etws && sib11 then [11] else []) ++
  (if cmas && sib12 then [12] else [])

/-! ## MBMS, EAB and sidelink -/

/-- SIB13 comes from the schedule, or from SIB1-MBMS, when not stored. -/
@[req "REQ-36331-5.2.2.4-021" "REQ-36331-5.2.2.4-022" "REQ-36331-5.2.2.4-023"
  "REQ-36331-5.2.2.4-024"]
def mbmsBlocks (interested mbms scPtm continuity : Bool) (sib13 sib13Mbms sib20 sib15 : Sched) :
    List Nat :=
  if !interested then []
  else
    (if mbms && needed sib13 then [13]
     else if mbms && needed sib13Mbms then [13] else []) ++
    (if scPtm && needed sib20 then [20] else []) ++
    (if continuity && needed sib15 then [15] else [])

theorem mbms_only_if_interested (a b c : Bool) (s t u v : Sched) :
    mbmsBlocks false a b c s t u v = [] := rfl

/-- SIB14 is acquired at once when scheduled, else the old one is dropped. -/
inductive Eab
  | start
  | discard
  deriving Repr, DecidableEq

@[req "REQ-36331-5.2.2.4-025" "REQ-36331-5.2.2.4-026"]
def eab (scheduled : Bool) : Eab := if scheduled then .start else .discard

/-- Sidelink communication and discovery on the primary frequency. -/
@[req "REQ-36331-5.2.2.4-027" "REQ-36331-5.2.2.4-028"]
def sidelinkBlocks (commCapable commConfigured discCapable discConfigured sCriteria : Bool)
    (sib18 sib19 : Sched) : List Nat :=
  (if commCapable && commConfigured && sCriteria && needed sib18 then [18] else []) ++
  (if discCapable && discConfigured && needed sib19 then [19] else [])

/-- SIB19 of an inter-frequency cell, for reception or transmission. -/
@[req "REQ-36331-5.2.2.4-029" "REQ-36331-5.2.2.4-030"]
def interFreqSib19 (receive servingHasRx transmitFromCarrier : Bool) (sib19 : Sched) : Bool :=
  needed sib19 && (if receive then !servingHasRx else transmitFromCarrier)

/-- V2X blocks of the serving cell, and of another frequency when the serving
cell gives no pool. -/
@[req "REQ-36331-5.2.2.4-032" "REQ-36331-5.2.2.4-033" "REQ-36331-5.2.2.4-034"
  "REQ-36331-5.2.2.4-035"]
def v2xBlocks (serving21 serving26 : Sched) (servingPool sCriteria : Bool)
    (other21 other26 : Sched) : List (Nat × Bool) :=
  (if needed serving21 then [(21, false)] else []) ++
  (if needed serving26 then [(26, false)] else []) ++
  (if !servingPool && sCriteria then
    (if needed other21 then [(21, true)] else []) ++
    (if needed other26 then [(26, true)] else [])
   else [])

/-- Transmission on a frequency not listed by the serving cell uses its own
blocks. -/
@[req "REQ-36331-5.2.2.4-036" "REQ-36331-5.2.2.4-037"]
def v2xTxBlocks (listedByServing sCriteria : Bool) (other21 other26 : Sched) : List Nat :=
  if listedByServing || !sCriteria then []
  else (if needed other21 then [21] else []) ++ (if needed other26 then [26] else [])

theorem no_tx_blocks_outside_scriteria (l : Bool) (a b : Sched) :
    v2xTxBlocks l false a b = [] := by
  simp [v2xTxBlocks]

/-- NPRACH format 2, positioning and NR sidelink. -/
@[req "REQ-36331-5.2.2.4-038" "REQ-36331-5.2.2.4-039" "REQ-36331-5.2.2.4-040"]
def otherBlocks (nprach2 positioningRequested nrSidelink : Bool) (sib23 sib28 : Sched) :
    List (Option Nat) :=
  (if nprach2 && needed sib23 then [some 23] else []) ++
  (if positioningRequested then [none] else []) ++
  (if nrSidelink && needed sib28 then [some 28] else [])

/-- SIB25 for BL or CE UEs in 5GC: started before connection attempts, else
discarded. -/
@[req "REQ-36331-5.2.2.4-041" "REQ-36331-5.2.2.4-042"]
def sib25 (scheduled : Bool) : Eab := eab scheduled

/-- NTN: SIB31 before access and while T317 is not running, SIB32 with
discontinuous coverage. -/
inductive NtnMoment
  | beforeAccess
  | beforeEdtOrPur
  | connected (t317Running : Bool)
  deriving Repr, DecidableEq

@[req "REQ-36331-5.2.2.4-044" "REQ-36331-5.2.2.4-045" "REQ-36331-5.2.2.4-046"]
def sib31 (scheduled : Bool) (m : NtnMoment) : Bool :=
  scheduled && match m with
    | .connected running => !running
    | _ => true

@[req "REQ-36331-5.2.2.4-047"]
def sib32 (discontinuousCoverage : Bool) (s : Sched) : Bool := discontinuousCoverage && needed s

/-! ## Access while a block is missing -/

inductive Procedure
  | establish
  | resume
  | reestablish
  | terminatingCall
  deriving Repr, DecidableEq

structure Missing where
  mib : Bool
  sib14Eab : Bool
  nbAbEnabledEpc : Bool
  nbAbEnabled5gc : Bool
  deriving Repr, DecidableEq

/-- What stays blocked. -/
@[req "REQ-36331-5.2.2.4-011" "REQ-36331-5.2.2.4-012" "REQ-36331-5.2.2.4-031"
  "REQ-36331-5.2.2.4-043"]
def blocked (m : Missing) : Procedure → Bool
  | .establish => m.mib || m.sib14Eab || m.nbAbEnabledEpc || m.nbAbEnabled5gc
  | .resume => m.mib || m.sib14Eab || m.nbAbEnabledEpc || m.nbAbEnabled5gc
  | .reestablish => m.mib || m.nbAbEnabled5gc
  | .terminatingCall => m.mib || m.nbAbEnabled5gc

/-- Mobile terminating calls are not held by the EPC barring bit. -/
theorem mt_passes_epc_ab : blocked ⟨false, false, true, false⟩ .terminatingCall = false := rfl

/-! ## Acquisition moments -/

/-- The broadcast channel configuration applied first. -/
inductive BcchConfig
  | bcch
  | brBcch
  deriving Repr, DecidableEq

@[req "REQ-36331-5.2.2.4-002"]
def bcchConfig (bandwidthReduced : Bool) : BcchConfig :=
  if bandwidthReduced then .brBcch else .bcch

/-- The entries that need the stored information. -/
@[req "REQ-36331-5.2.2.4-007" "REQ-36331-5.2.2.4-008" "REQ-36331-5.2.2.4-010"]
def acquireOn (idleStale connectedStale cdma : Bool) : List Nat :=
  (if idleStale then [1] else []) ++ (if connectedStale then [2] else []) ++
  (if cdma then [8] else [])

/-- The dedicated common configuration is dropped once the block is read. -/
@[req "REQ-36331-5.2.2.4-009"]
def dropDedicated (common : Option Nat) (blockRead : Bool) : Option Nat :=
  if blockRead then none else common

end FiveGLean.TS36331.SiTriggers
