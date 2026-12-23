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
def reset (_e : Entry) (_w : Warning) : Warning := ⟨false, none⟩

theorem reset_empty (e : Entry) (w : Warning) : (reset e w).identifiers = none := rfl

/-- Where a block is taken from. -/
inductive Source
  | serving
  /-- The cell of the concerned non-primary sidelink frequency. -/
  | concernedFrequency
  /-- `SystemInformationBlockType1-MBMS`. -/
  | sib1Mbms
  deriving Repr, DecidableEq

/-- A block to acquire. -/
structure Acquisition where
  sib : Nat
  source : Source := .serving
  /-- Acquisition is started immediately. -/
  immediately : Bool := false
  deriving Repr, DecidableEq

/-- ETWS and CMAS acquisitions after `SystemInformationBlockType1` is acquired
following an indication, on entering a cell in idle, after handover or on
re-establishment. SIB10 is not started immediately by a UE in coverage
enhancement. -/
@[req "REQ-36331-5.2.2.4-015" "REQ-36331-5.2.2.4-016" "REQ-36331-5.2.2.4-017"
  "REQ-36331-5.2.2.4-020"]
def warningBlocks (etws cmas inCe sib10 sib11 sib12 : Bool) : List Acquisition :=
  (if etws && sib10 then [{ sib := 10, immediately := !inCe }] else []) ++
  (if etws && sib11 then [{ sib := 11, immediately := true }] else []) ++
  (if cmas && sib12 then [{ sib := 12 }] else [])

/-! ## MBMS, EAB and sidelink -/

/-- The MBMS blocks. SIB13 may be taken from
`SystemInformationBlockType1-MBMS`. -/
@[req "REQ-36331-5.2.2.4-021" "REQ-36331-5.2.2.4-022" "REQ-36331-5.2.2.4-023"
  "REQ-36331-5.2.2.4-024"]
def mbmsBlocks (interested mbms scPtm continuity : Bool) (sib13 sib13Mbms sib20 sib15 : Sched) :
    List Acquisition :=
  if !interested then []
  else
    (if mbms && needed sib13 then [{ sib := 13 }]
     else if mbms && needed sib13Mbms then [{ sib := 13, source := .sib1Mbms }] else []) ++
    (if scPtm && needed sib20 then [{ sib := 20 }] else []) ++
    (if continuity && needed sib15 then [{ sib := 15 }] else [])

theorem mbms_only_if_interested (a b c : Bool) (s t u v : Sched) :
    mbmsBlocks false a b c s t u v = [] := rfl

/-- SIB14 is acquired at once when scheduled, else the old one is dropped. The
moments are: no valid copy on entering idle, after an EAB change notification,
on entering a cell in idle, or before establishing with a long eDRX cycle. -/
inductive Eab
  | start
  | discard
  deriving Repr, DecidableEq

/-- When the stored access barring information is looked at again. -/
inductive AcquireMoment
  | enteredIdle (storedValid : Bool)
  /-- `SystemInformationBlockType1` acquired after a parameters change
  notification. -/
  | changeNotification
  /-- A cell is entered during `RRC_IDLE`. -/
  | enteredCell
  /-- Before an establishment, resumption or re-establishment; `longEdrx` is an
  eDRX cycle longer than the modification period. -/
  | beforeConnection (longEdrx : Bool)
  | other
  deriving Repr, DecidableEq

def AcquireMoment.due : AcquireMoment → Bool
  | .enteredIdle storedValid => !storedValid
  | .changeNotification => true
  | .enteredCell => true
  | .beforeConnection longEdrx => longEdrx
  | .other => false

@[req "REQ-36331-5.2.2.4-025" "REQ-36331-5.2.2.4-026"]
def eab (capable scheduled : Bool) (m : AcquireMoment) : Option Eab :=
  if capable && m.due then some (if scheduled then .start else .discard) else none

/-- Sidelink communication and discovery on the primary frequency. -/
@[req "REQ-36331-5.2.2.4-027" "REQ-36331-5.2.2.4-028"]
def sidelinkBlocks (commCapable commConfigured discCapable discConfigured sCriteria : Bool)
    (sib18 sib19 : Sched) : List Nat :=
  (if commCapable && commConfigured && sCriteria && needed sib18 then [18] else []) ++
  (if discCapable && discConfigured && needed sib19 then [19] else [])

/-- SIB19 of an inter-frequency cell listed in `discInterFreqList`, to receive
announcements there or to transmit them. -/
@[req "REQ-36331-5.2.2.4-029" "REQ-36331-5.2.2.4-030"]
def interFreqSib19 (discCapable listed rxConfigured servingHasRx txConfigured
    servingSaysAcquire : Bool) (sib19 : Sched) : Bool :=
  discCapable && listed && needed sib19 &&
    ((rxConfigured && !servingHasRx) || (txConfigured && servingSaysAcquire))

/-- V2X blocks of the serving cell, and of a non-primary frequency to receive on
when the serving cell gives no pool for it. -/
@[req "REQ-36331-5.2.2.4-032" "REQ-36331-5.2.2.4-033" "REQ-36331-5.2.2.4-034"
  "REQ-36331-5.2.2.4-035"]
def v2xBlocks (capable configured rxNonPrimary servingPool sCriteria : Bool)
    (serving21 serving26 other21 other26 : Sched) : List Acquisition :=
  if !capable then []
  else
    (if configured && needed serving21 then [{ sib := 21 }] else []) ++
    (if configured && needed serving26 then [{ sib := 26 }] else []) ++
    (if rxNonPrimary && !servingPool && sCriteria then
      (if needed other21 then [{ sib := 21, source := .concernedFrequency }] else []) ++
      (if needed other26 then [{ sib := 26, source := .concernedFrequency }] else [])
     else [])

/-- Transmission on a non-primary frequency that the serving cell does not list
uses the blocks of that frequency. -/
@[req "REQ-36331-5.2.2.4-036" "REQ-36331-5.2.2.4-037"]
def v2xTxBlocks (capable txNonPrimary listedByServing sCriteria : Bool)
    (other21 other26 : Sched) : List Nat :=
  if !capable || !txNonPrimary || listedByServing || !sCriteria then []
  else (if needed other21 then [21] else []) ++ (if needed other26 then [26] else [])

theorem no_tx_blocks_outside_scriteria (c t l : Bool) (a b : Sched) :
    v2xTxBlocks c t l false a b = [] := by
  simp [v2xTxBlocks]

/-- The positioning block, asked for by positioning upper layers. -/
inductive PositioningBlock
  | systemInformationBlockPos
  deriving Repr, DecidableEq

@[req "REQ-36331-5.2.2.4-039"]
def positioningBlocks (positioningRequested : Bool) : List PositioningBlock :=
  if positioningRequested then [.systemInformationBlockPos] else []

/-- NPRACH format 2 and NR sidelink. -/
@[req "REQ-36331-5.2.2.4-038" "REQ-36331-5.2.2.4-040"]
def otherBlocks (nprach2 nrCapable nrConfigured : Bool) (sib23 sib28 : Sched) : List Nat :=
  (if nprach2 && needed sib23 then [23] else []) ++
  (if nrCapable && nrConfigured && needed sib28 then [28] else [])

/-- SIB25 for BL or CE UEs in 5GC: started before connection attempts, else
discarded. -/
@[req "REQ-36331-5.2.2.4-042"]
def sib25 (reducedOrCe5gc scheduled : Bool) (m : AcquireMoment) : Option Eab :=
  eab reducedOrCe5gc scheduled m

/-- NTN: SIB31 before access and while T317 is not running, SIB32 with
discontinuous coverage. -/
inductive NtnMoment
  | beforeAccess
  | beforeEdtOrPur
  | connected (t317Running : Bool)
  deriving Repr, DecidableEq

@[req "REQ-36331-5.2.2.4-044" "REQ-36331-5.2.2.4-045" "REQ-36331-5.2.2.4-046"]
def sib31 (ntn scheduled : Bool) (m : NtnMoment) : Bool :=
  ntn && scheduled && match m with
    | .connected running => !running
    | _ => true

@[req "REQ-36331-5.2.2.4-047"]
def sib32 (ntnCapable discontinuousCoverage : Bool) (s : Sched) : Bool :=
  ntnCapable && discontinuousCoverage && needed s

/-! ## Access while a block is missing -/

inductive Procedure
  | establish
  | resume
  | reestablish
  deriving Repr, DecidableEq

/-- What the UE has no valid version of, and the barring bits of the MIB of an
NB-IoT cell. -/
structure Missing where
  mib : Bool := false
  sib1 : Bool := false
  sib2 : Bool := false
  /-- NB-IoT only. -/
  sib22Nb : Bool := false
  /-- `SystemInformationBlockType14` is broadcast and no valid version is stored. -/
  sib14Eab : Bool := false
  /-- `ab-Enabled` for a UE connected to EPC. -/
  abEnabledEpc : Bool := false
  /-- `ab-Enabled-5GC` for a UE connected to 5GC. -/
  abEnabled5gc : Bool := false
  sib14NbAcquired : Bool := false
  deriving Repr, DecidableEq

/-- What stays blocked. EAB holds only the procedures subject to it, and the EPC
barring bit lets mobile terminating calls through. -/
@[req "REQ-36331-5.2.2.4-011" "REQ-36331-5.2.2.4-012" "REQ-36331-5.2.2.4-031"
  "REQ-36331-5.2.2.4-043"]
def blocked (m : Missing) (p : Procedure) (subjectToEab mobileTerminating : Bool) : Bool :=
  m.mib || m.sib1 || m.sib2 || m.sib22Nb ||
  (p != .reestablish && subjectToEab && m.sib14Eab) ||
  (p != .reestablish && !mobileTerminating && m.abEnabledEpc && !m.sib14NbAcquired) ||
  (m.abEnabled5gc && !m.sib14NbAcquired)

/-- Mobile terminating calls are not held by the EPC barring bit. -/
theorem mt_passes_epc_ab :
    blocked { abEnabledEpc := true } .establish false true = false := rfl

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
@[req "REQ-36331-5.2.2.4-010"]
def acquireOn (cdmaRequest : Bool) : List Nat := if cdmaRequest then [8] else []

/-- The dedicated common configuration is dropped once the block is read. -/
@[req "REQ-36331-5.2.2.4-009"]
def dropDedicated (common : Option Nat) (handoverCompleted blockRead : Bool) : Option Nat :=
  if handoverCompleted && blockRead then none else common

end FiveGLean.TS36331.SiTriggers
