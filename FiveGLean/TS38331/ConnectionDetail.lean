/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS33501.StateTransitions

/-!
# TS 38.331 clauses 5.3.3 and 5.3.13: detail of establishment and resume

`UE.lean` models the state changes. This module covers what goes in the
messages, what a fallback releases, and cell changes while a request is pending.
What a resume releases, restores and configures is in `Resume`; the record of a
failed request is in `ConnEstFailReport`.
-/

namespace FiveGLean.TS38331.ConnDetail

open FiveGLean.Spec

/-! ## `RRCSetupRequest` (5.3.3.3) -/

inductive UeIdentity where
  | ng5gSTmsiPart1 (v : Nat)
  | randomValue (v : Nat)
  deriving Repr, DecidableEq

/-- The 39-bit part of the 5G-S-TMSI if upper layers give one, else a random
39-bit value. -/
@[req "REQ-38331-5.3.3.3-001" "REQ-38331-5.3.3.3-002" "REQ-38331-5.3.3.3-003"]
def ueIdentity (sTmsi : Option Nat) (random : Nat) : UeIdentity :=
  match sTmsi with
  | some t => .ng5gSTmsiPart1 (t % 2 ^ 39)
  | none => .randomValue (random % 2 ^ 39)

theorem identity_fits_39_bits (t : Option Nat) (r : Nat) :
    match ueIdentity t r with
    | .ng5gSTmsiPart1 v => v < 2 ^ 39
    | .randomValue v => v < 2 ^ 39 := by
  cases t <;> exact Nat.mod_lt _ (by decide)

/-- While the answer is pending the UE keeps measuring for cell re-selection
and reselects when the conditions hold; a RedCap UE without CD-SSB in its
initial BWP may. -/
@[req "REQ-38331-5.3.3.3-005" "REQ-38331-5.3.13.3-016"]
def mustKeepMeasuring (redCapWithoutCdSsb : Bool) : Bool := !redCapWithoutCdSsb

/-- The slice group of highest priority among those tied to the slices that
trigger the access. -/
@[req "REQ-38331-5.3.3.2-004" "REQ-38331-5.3.13.2-006"]
def nsagToApply (candidates : List (Nat × Nat)) : Option (Nat × Nat) :=
  candidates.foldl (fun best c =>
    match best with
    | none => some c
    | some b => if b.2 < c.2 then some c else some b) none

/-! ## Receiving `RRCSetup` (5.3.3.4) -/

inductive Step where
  | ceaseForwarding
  | stopCgSdtTat
  | startPtagTat
  | stopPosSrsTat
  | stopPosSrsValidityTat
  | resetMac
  | releaseConfiguration
  | stopT319a
  | sdtNotOngoing
  | stopT390
  | barringAlleviation
  | stopT320
  | stopT331
  | measurementsStopped
  deriving Repr, DecidableEq

structure Fallback where
  ncrMt : Bool := false
  cgSdt : Bool := false
  posSrs : Bool := false
  posValidityArea : Bool := false
  multicastInactive : Bool := false
  deriving Repr, DecidableEq

/-- What a fallback from resume or re-establishment undoes first. -/
@[req "REQ-38331-5.3.3.4-002" "REQ-38331-5.3.3.4-003" "REQ-38331-5.3.3.4-004"
  "REQ-38331-5.3.3.4-005"]
def timingSteps (f : Fallback) : List Step :=
  (if f.ncrMt then [.ceaseForwarding] else [])
    ++ (if f.cgSdt then [.stopCgSdtTat, .startPtagTat] else [])
    ++ (if f.posSrs then [.stopPosSrsTat] else [])

@[req "REQ-38331-5.3.3.4-006" "REQ-38331-5.3.3.4-007" "REQ-38331-5.3.3.4-011"]
def fallbackSteps (f : Fallback) : List Step :=
  timingSteps f ++ (if f.posValidityArea then [.stopPosSrsValidityTat] else [])
    ++ (if f.multicastInactive then [.resetMac] else []) ++ [.releaseConfiguration]

theorem fallback_releases (f : Fallback) : .releaseConfiguration ∈ fallbackSteps f := by
  simp [fallbackSteps]

/-- Application layer measurement configurations not kept for idle or
inactive states are released with their reports. -/
@[req "REQ-38331-5.3.3.4-013" "REQ-38331-5.3.3.4-014" "REQ-38331-5.3.3.4-015"
  "REQ-38331-5.3.3.4-016"]
def releasedOnFallback (configs : List (Nat × Bool)) : List Nat :=
  (configs.filter fun c => !c.2).map (·.1)

@[req "REQ-38331-5.3.3.4-021" "REQ-38331-5.3.3.4-022"]
def onSetupTimers (t319a : Bool) : List Step :=
  if t319a then [.stopT319a, .sdtNotOngoing] else []

@[req "REQ-38331-5.3.3.4-023" "REQ-38331-5.3.3.4-024" "REQ-38331-5.3.3.4-027"]
def onSetupBarring (t390 : Bool) : List Step :=
  (if t390 then [.stopT390, .barringAlleviation] else []) ++ [.stopT320]

@[req "REQ-38331-5.3.3.4-028" "REQ-38331-5.3.3.4-029" "REQ-38331-5.3.3.4-032"]
def onSetupIdleMeas (t331 : Bool) : List Step :=
  if t331 then [.stopT331, .measurementsStopped] else []

/-- The sidelink parts of the message are applied as in a reconfiguration. -/
@[req "REQ-38331-5.3.3.4-034" "REQ-38331-5.3.3.4-035"]
def sidelinkParts (remoteUeConfig dedicatedConfig : Bool) : List String :=
  (if remoteUeConfig then ["sl-L2RemoteUE-Config"] else [])
    ++ (if dedicatedConfig then ["sl-ConfigDedicatedNR"] else [])

/-- The time from the failure to this connection, written in the radio link
failure report on the first `RRCSetup` after it. For a conditional handover or
LTM recovery it runs from the first failure. -/
@[req "REQ-38331-5.3.3.4-036" "REQ-38331-5.3.3.4-037" "REQ-38331-5.3.3.4-038"]
def timeUntilReconnection (now firstFailure lastFailure : Nat) (recovery : Bool) : Nat :=
  now - (if recovery then firstFailure else lastFailure)

@[req "REQ-38331-5.3.3.4-039" "REQ-38331-5.3.3.4-040"]
def lteReconnection (now lastFailure pCell : Nat) : Nat × Nat := (now - lastFailure, pCell)

/-- Configurations kept for idle and inactive states are released outside
their PLMN list. -/
@[req "REQ-38331-5.3.3.4-041" "REQ-38331-5.3.3.4-042" "REQ-38331-5.3.3.4-043"
  "REQ-38331-5.3.3.4-044"]
def releasedOutsidePlmn (rplmn : Nat) (configs : List (Nat × List Nat)) : List Nat :=
  (configs.filter fun c => !c.2.contains rplmn).map (·.1)

theorem released_are_outside (p : Nat) (c : List (Nat × List Nat)) :
    ∀ i ∈ releasedOutsidePlmn p c, ∃ l, (i, l) ∈ c ∧ p ∉ l := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
  obtain ⟨hm, hp⟩ := List.mem_filter.mp hx
  exact ⟨x.2, hm, by simpa using hp⟩

/-! ### The content of `RRCSetupComplete` -/

/-- The whole 5G-S-TMSI, or only its second part when the first went in the
request. -/
@[req "REQ-38331-5.3.3.4-045" "REQ-38331-5.3.3.4-046"]
def sTmsiValue (afterSetupRequest : Bool) (tmsi : Nat) : Nat :=
  if afterSetupRequest then tmsi / 2 ^ 39 else tmsi

/-- The two parts give the identity back. -/
theorem s_tmsi_reassembles (t : Nat) :
    sTmsiValue true t * 2 ^ 39 + t % 2 ^ 39 = t := by
  simp only [sTmsiValue, ite_true]
  omega

@[req "REQ-38331-5.3.3.4-047" "REQ-38331-5.3.3.4-048" "REQ-38331-5.3.3.4-049"
  "REQ-38331-5.3.3.4-050"]
def selectedIdentity (npnOrCag : Bool) (amfPlmn selectedPlmn amfId : Nat) :
    String × Option Nat × Nat :=
  (if npnOrCag then "npn-IdentityInfoList" else "plmn-IdentityInfoList",
    if amfPlmn != selectedPlmn then some amfPlmn else none, amfId)

structure UpperInfo where
  guamiType : Bool := false
  sNssai : Bool := false
  onboarding : Bool := false
  iabNode : Option Bool := none
  ncr : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.3.4-051" "REQ-38331-5.3.3.4-052" "REQ-38331-5.3.3.4-053"]
def upperFields (u : UpperInfo) : List String :=
  (if u.guamiType then ["guami-Type"] else []) ++ (if u.sNssai then ["s-NSSAI-List"] else [])
    ++ (if u.onboarding then ["onboardingRequest"] else [])

@[req "REQ-38331-5.3.3.4-055" "REQ-38331-5.3.3.4-056" "REQ-38331-5.3.3.4-057"]
def nodeIndications (u : UpperInfo) : List String :=
  (match u.iabNode with
    | some false => ["iab-NodeIndication"]
    | some true => ["mobileIAB-NodeIndication"]
    | none => []) ++ (if u.ncr then ["ncr-NodeIndication"] else [])

/-- A node is either an IAB node or a mobile one. -/
theorem one_iab_indication (u : UpperInfo) :
    ¬("iab-NodeIndication" ∈ nodeIndications u ∧
      "mobileIAB-NodeIndication" ∈ nodeIndications u) := by
  obtain ⟨_, _, _, i, n⟩ := u
  cases n <;> rcases i with _ | (_ | _) <;> simp [nodeIndications]

@[req "REQ-38331-5.3.3.4-058" "REQ-38331-5.3.3.4-059"]
def measAvailability (idleAsked idleStored reselAsked reselStored : Bool) : Bool × Bool :=
  (idleAsked && idleStored, reselAsked && reselStored)

@[req "REQ-38331-5.3.3.4-060" "REQ-38331-5.3.3.4-061" "REQ-38331-5.3.3.4-062"]
def logAvailability (inPlmn bt wlan : Bool) : Bool × Bool × Bool :=
  (inPlmn, inPlmn && bt, inPlmn && wlan)

@[req "REQ-38331-5.3.3.4-063" "REQ-38331-5.3.3.4-064"]
def sigLogAvailability (signalling t330Running logged : Bool) : Option Bool :=
  if signalling then (if t330Running then some true else if logged then some false else none)
  else none

@[req "REQ-38331-5.3.3.4-065" "REQ-38331-5.3.3.4-066" "REQ-38331-5.3.3.4-067"
  "REQ-38331-5.3.3.4-068"]
def reportAvailability (connEstFail rlf successHo successPsCell : Bool) : List String :=
  (if connEstFail then ["connEstFailInfoAvailable"] else [])
    ++ (if rlf then ["rlf-InfoAvailable"] else [])
    ++ (if successHo then ["successHO-InfoAvailable"] else [])
    ++ (if successPsCell then ["successPSCell-InfoAvailable"] else [])

@[req "REQ-38331-5.3.3.4-069" "REQ-38331-5.3.3.4-070" "REQ-38331-5.3.3.4-071"
  "REQ-38331-5.3.3.4-072"]
def capabilityFields (mobilityHistory appLayer segmentation maxSegments : Bool) : List String :=
  (if mobilityHistory then ["mobilityHistoryAvail"] else [])
    ++ (if appLayer then ["measConfigReportAppLayerAvailable"] else [])
    ++ (if segmentation then ["ul-RRC-Segmentation"] else [])
    ++ (if maxSegments then ["ul-RRC-MaxCapaSegments"] else [])

@[req "REQ-38331-5.3.3.4-073" "REQ-38331-5.3.3.4-074" "REQ-38331-5.3.3.4-075"]
def closingFields (speedStateInSib2 flightPath : Bool) : List String :=
  (if speedStateInSib2 then ["mobilityState"] else [])
    ++ (if flightPath then ["flightPathInfoAvailable"] else [])

/-! ## A cell change while a request is pending (5.3.3.6, 5.3.13.6) -/

inductive CellChangeOutcome where
  | goIdle (cause : String)
  | alleviateBarring
  | nothing
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.3.6-001" "REQ-38331-5.3.3.6-002" "REQ-38331-5.3.3.6-003"
  "REQ-38331-5.3.3.6-004"]
def cellChangeInSetup (t300OrT302 t390 : Bool) : CellChangeOutcome :=
  if t300OrT302 then .goIdle "RRC connection failure"
  else if t390 then .alleviateBarring else .nothing

@[req "REQ-38331-5.3.13.6-001" "REQ-38331-5.3.13.6-002" "REQ-38331-5.3.13.6-003"
  "REQ-38331-5.3.13.6-004"]
def cellChangeInResume (t319OrT302OrSdt t390 : Bool) : CellChangeOutcome :=
  if t319OrT302OrSdt then .goIdle "RRC Resume failure"
  else if t390 then .alleviateBarring else .nothing

/-- A pending request never survives a cell change. -/
theorem pending_request_abandoned (t390 : Bool) :
    cellChangeInSetup true t390 = .goIdle "RRC connection failure" ∧
      cellChangeInResume true t390 = .goIdle "RRC Resume failure" := by
  simp [cellChangeInSetup, cellChangeInResume]

inductive PosStep where
  | stopTat
  | stopValidityTat
  | releaseConfig
  | releaseHopping
  | releaseAggregatedBandwidth
  | releaseAdditionalCarriers
  | resume
  | updateTa
  | continueSrs
  deriving Repr, DecidableEq

/-- With a validity area for positioning SRS: leaving it stops and resumes,
moving inside one area keeps transmitting, changing area resumes. -/
@[req "REQ-38331-5.3.13.6-007" "REQ-38331-5.3.13.6-008" "REQ-38331-5.3.13.6-009"
  "REQ-38331-5.3.13.6-010"]
def validityArea (inside sameArea autonomousTa : Bool) : List PosStep :=
  if !inside then [.stopValidityTat, .resume]
  else if sameArea then (if autonomousTa then [.updateTa] else []) ++ [.continueSrs]
  else [.resume, .stopValidityTat]

@[req "REQ-38331-5.3.13.6-011" "REQ-38331-5.3.13.6-012"]
theorem resume_when_area_changes (inside same ta : Bool) (h : inside = false ∨ same = false) :
    .resume ∈ validityArea inside same ta ∧ .stopValidityTat ∈ validityArea inside same ta := by
  cases inside <;> cases same <;> simp_all [validityArea]

/-- The `srs-PosRRC-InactiveEnhanced` configuration. -/
structure EnhancedPosSrs where
  hopping : Bool := false
  aggregatedBandwidth : Bool := false
  additionalCarriers : Bool := false
  tatRunning : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.6-013" "REQ-38331-5.3.13.6-014" "REQ-38331-5.3.13.6-015"
  "REQ-38331-5.3.13.6-016"]
def enhancedPosReselection (c : EnhancedPosSrs) : List PosStep :=
  if c.hopping || c.aggregatedBandwidth || c.additionalCarriers then
    (if c.tatRunning then [.stopTat] else [])
    ++ (if c.hopping then [.releaseHopping] else [])
    ++ (if c.aggregatedBandwidth then [.releaseAggregatedBandwidth] else [])
    ++ (if c.additionalCarriers then [.releaseAdditionalCarriers] else [])
  else []

/-- What the cell change rules of the resume procedure look at. -/
structure ResumeCellChange where
  /-- T319 or T302 runs, or an SDT procedure is ongoing. -/
  pending : Bool := false
  t390 : Bool := false
  srsInactive : Bool := false
  validityArea : Bool := false
  srsOngoing : Bool := false
  inside : Bool := true
  sameArea : Bool := true
  autonomousTa : Bool := false
  enhanced : EnhancedPosSrs := {}
  deriving Repr, DecidableEq

/-- The `if` / `else if` chain of clause 5.3.13.6, then the separate rule for the
enhanced positioning configuration. -/
def onCellChange (c : ResumeCellChange) : CellChangeOutcome × List PosStep :=
  let chain : CellChangeOutcome × List PosStep :=
    if c.pending then (cellChangeInResume true c.t390, [])
    else if c.t390 then (cellChangeInResume false true, [])
    else if c.srsInactive then (.nothing, [.stopTat, .releaseConfig])
    else if c.validityArea && c.srsOngoing then
      (.nothing, validityArea c.inside c.sameArea c.autonomousTa)
    else (.nothing, [])
  (chain.1, chain.2 ++ enhancedPosReselection c.enhanced)

theorem pending_takes_precedence (c : ResumeCellChange) (h : c.pending = true) :
    (onCellChange c).1 = .goIdle "RRC Resume failure" := by
  simp [onCellChange, cellChangeInResume, h]

/-- With `srs-PosRRC-Inactive` and no pending request or barring, a reselection
stops the alignment timer and releases the configuration. -/
@[req "REQ-38331-5.3.13.6-005" "REQ-38331-5.3.13.6-006"]
theorem reselection_releases_pos_srs (c : ResumeCellChange) (p : c.pending = false)
    (b : c.t390 = false) (h : c.srsInactive = true) :
    .stopTat ∈ (onCellChange c).2 ∧ .releaseConfig ∈ (onCellChange c).2 := by
  simp [onCellChange, p, b, h]

/-! ## The record of a failed request (5.3.3.7, 5.3.13.5) -/

/-- After `connEstFailCount` consecutive T300 expiries on a cell, an offset
applies to it in cell re-selection. -/
@[req "REQ-38331-5.3.3.7-003"]
def offsetApplies (supported : Bool) (consecutive connEstFailCount : Nat) : Bool :=
  supported && connEstFailCount ≤ consecutive

@[req "REQ-38331-5.3.3.7-004" "REQ-38331-5.3.13.5-009"]
def mayDiscardRecord (hours : Nat) : Bool := 48 ≤ hours

/-! ## Initiating a resume (5.3.13.1d) -/

@[req "REQ-38331-5.3.13.1-002" "REQ-38331-5.3.13.1-003" "REQ-38331-5.3.13.1-004"
  "REQ-38331-5.3.13.1-005"]
def multicastCause (accessIdentities : List Nat) : String :=
  if accessIdentities.contains 1 then "mps-PriorityAccess"
  else if accessIdentities.contains 2 then "mcs-PriorityAccess"
  else if accessIdentities.any (fun i => 11 ≤ i && i ≤ 15) then "highPriorityAccess"
  else "mt-Access"

/-! ## `RRCResumeRequest` (5.3.13.3) -/

structure ResumeRequest where
  message : String
  identity : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.3-002" "REQ-38331-5.3.13.3-003" "REQ-38331-5.3.13.3-004"
  "REQ-38331-5.3.13.3-005"]
def resumeRequest (useFullResumeId : Bool) (fullIRnti shortIRnti : Nat) : ResumeRequest :=
  if useFullResumeId then ⟨"RRCResumeRequest1", fullIRnti⟩
  else ⟨"RRCResumeRequest", shortIRnti⟩

/-- `resumeMAC-I`: the 16 least significant bits of the MAC-I over
`VarResumeMAC-Input` with `K_RRCint`, COUNT, BEARER and DIRECTION all ones. -/
@[req "REQ-38331-5.3.13.3-009" "REQ-38331-5.3.13.3-010" "REQ-38331-5.3.13.3-011"]
def resumeMacI (mac : TS33501.ResumeMacInput → BitVec 32)
    (krrcInt varResumeMacInput : List UInt8) : BitVec 16 :=
  (mac (TS33501.resumeMacInput krrcInt varResumeMacInput)).truncate 16

/-! ## Examples -/

#guard ueIdentity none (2 ^ 39 + 5) = .randomValue 5
#guard multicastCause [12] = "highPriorityAccess"
#guard (onCellChange { validityArea := true, srsOngoing := true, inside := false }).2
  = [.stopValidityTat, .resume]

end FiveGLean.TS38331.ConnDetail
