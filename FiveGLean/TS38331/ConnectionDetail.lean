/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clauses 5.3.3 and 5.3.13: detail of establishment and resume

`UE.lean` models the state changes. This module covers what goes in the
messages, what is restored or released on the answer, cell changes while a
request is pending, and the record kept when a request fails.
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
@[req "REQ-38331-5.3.3.3-005" "REQ-38331-5.3.3.3-006" "REQ-38331-5.3.13.3-016"
  "REQ-38331-5.3.13.3-017"]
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
  | resume
  | updateTa
  | continueSrs
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.6-005" "REQ-38331-5.3.13.6-006"]
def reselectWithPosSrs : List PosStep := [.stopTat, .releaseConfig]

/-- With a validity area for positioning SRS: leaving it stops and resumes,
moving inside one area keeps transmitting, changing area resumes. -/
@[req "REQ-38331-5.3.13.6-007" "REQ-38331-5.3.13.6-008" "REQ-38331-5.3.13.6-009"
  "REQ-38331-5.3.13.6-010"]
def validityArea (inside sameArea autonomousTa : Bool) : List PosStep :=
  if !inside then [.stopValidityTat, .resume]
  else if sameArea then (if autonomousTa then [.updateTa] else []) ++ [.continueSrs]
  else otherArea
where
  otherArea : List PosStep := [.resume, .stopValidityTat]

@[req "REQ-38331-5.3.13.6-011" "REQ-38331-5.3.13.6-012"]
theorem resume_when_area_changes (inside same ta : Bool) (h : inside = false ∨ same = false) :
    .resume ∈ validityArea inside same ta := by
  cases inside <;> cases same <;> simp_all [validityArea, validityArea.otherArea]

@[req "REQ-38331-5.3.13.6-013" "REQ-38331-5.3.13.6-014" "REQ-38331-5.3.13.6-015"
  "REQ-38331-5.3.13.6-016"]
def enhancedPosReselection (hopping aggregated additional : Bool) : List String :=
  if hopping || aggregated || additional then
    ["inactivePosSRS-TimeAlignmentTimer"] ++ (if hopping then ["srs-PosTx-Hopping"] else [])
      ++ (if aggregated then ["srs-PosRRC-InactiveAggBW-ConfigList"] else [])
      ++ (if additional then ["srs-PosRRC-InactiveAggBW-AdditionalCarriers"] else [])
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
  deriving Repr, DecidableEq

/-- The `if` / `else if` chain of clause 5.3.13.6: the positioning rules only
apply when no request is pending and T390 does not run. -/
def onCellChange (c : ResumeCellChange) : CellChangeOutcome × List PosStep :=
  if c.pending then (cellChangeInResume true c.t390, [])
  else if c.t390 then (cellChangeInResume false true, [])
  else if c.srsInactive then (.nothing, reselectWithPosSrs)
  else if c.validityArea && c.srsOngoing then
    (.nothing, validityArea c.inside c.sameArea c.autonomousTa)
  else (.nothing, [])

theorem pending_takes_precedence (c : ResumeCellChange) (h : c.pending = true) :
    onCellChange c = (.goIdle "RRC Resume failure", []) := by
  simp [onCellChange, cellChangeInResume, h]

/-! ## The record of a failed request (5.3.3.7, 5.3.13.5) -/

structure FailRecord where
  plmn : Nat
  cell : Nat
  count : Nat
  earlier : List (Nat × Nat) := []
  deriving Repr, DecidableEq

/-- Note a failure: the counter restarts on another PLMN or cell, saturates at
8, and an earlier record for another cell of the same PLMN is kept in the
list. -/
@[req "REQ-38331-5.3.13.5-002" "REQ-38331-5.3.13.5-003" "REQ-38331-5.3.13.5-004"
  "REQ-38331-5.3.13.5-005"]
def noteFailure (maxList plmn cell : Nat) (old : Option FailRecord) : FailRecord :=
  match old with
  | none => ⟨plmn, cell, 1, []⟩
  | some r =>
    if r.plmn = plmn then
      { plmn, cell, count := if r.cell = cell then min (r.count + 1) 8 else 1,
        earlier := if r.cell ≠ cell ∧ r.earlier.length < maxList then (r.cell, r.count) :: r.earlier
          else r.earlier }
    else ⟨plmn, cell, 1, []⟩

theorem failure_count_bounded (m p c : Nat) (o : Option FailRecord) :
    (noteFailure m p c o).count ≤ 8 := by
  unfold noteFailure
  split
  · simp
  · split
    · simp
      split <;> omega
    · simp

theorem failure_list_bounded (m p c : Nat) (r : FailRecord) (h : r.earlier.length ≤ m) :
    (noteFailure m p c (some r)).earlier.length ≤ m := by
  unfold noteFailure
  split
  · contradiction
  · rename_i r' heq
    cases heq
    split
    · simp
      split
      · rename_i hh
        simp
        omega
      · exact h
    · simp

@[req "REQ-38331-5.3.13.5-006" "REQ-38331-5.3.13.5-007" "REQ-38331-5.3.13.5-008"]
def failureIdentity (snpnAccess : Bool) : String :=
  if snpnAccess then "snpn-Identity" else "plmn-Identity"

/-- After `connEstFailCount` consecutive T300 expiries on a cell, an offset
applies to it in cell re-selection. -/
@[req "REQ-38331-5.3.3.7-003"]
def offsetApplies (supported : Bool) (consecutive connEstFailCount : Nat) : Bool :=
  supported && connEstFailCount ≤ consecutive

@[req "REQ-38331-5.3.3.7-004" "REQ-38331-5.3.13.5-009"]
def mayDiscardRecord (hours : Nat) : Bool := 48 ≤ hours

/-! ## Initiating a resume (5.3.13.1d, 5.3.13.2) -/

@[req "REQ-38331-5.3.13.1-002" "REQ-38331-5.3.13.1-003" "REQ-38331-5.3.13.1-004"
  "REQ-38331-5.3.13.1-005"]
def multicastCause (accessIdentities : List Nat) : String :=
  if accessIdentities.contains 1 then "mps-PriorityAccess"
  else if accessIdentities.contains 2 then "mcs-PriorityAccess"
  else if accessIdentities.any (fun i => 11 ≤ i && i ≤ 15) then "highPriorityAccess"
  else "mt-Access"

@[req "REQ-38331-5.3.13.1-001" "REQ-38331-5.3.13.2-003" "REQ-38331-5.3.13.2-005"]
def accessCategory (answeringNetwork : Bool) (upperLayers : Option Nat) : Option Nat :=
  if answeringNetwork then some 0 else upperLayers

/-! ## `RRCResumeRequest` (5.3.13.3) -/

structure ResumeRequest where
  message : String
  identity : Nat
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.3-001" "REQ-38331-5.3.13.3-002" "REQ-38331-5.3.13.3-003"]
def resumeRequest (useFullResumeId : Bool) (fullIRnti shortIRnti : Nat) : ResumeRequest :=
  if useFullResumeId then ⟨"RRCResumeRequest1", fullIRnti⟩ else shortForm shortIRnti
where
  shortForm (s : Nat) : ResumeRequest := ⟨"RRCResumeRequest", s⟩

@[req "REQ-38331-5.3.13.3-004" "REQ-38331-5.3.13.3-005"]
theorem short_id_by_default (f s : Nat) :
    resumeRequest false f s = ⟨"RRCResumeRequest", s⟩ := rfl

/-- These parts of the inactive context are not restored before sending. -/
def notYetRestored : List String := ["masterCellGroup", "mrdc-SecondaryCellGroup", "pdcp-Config"]

/-- What of the stored context comes back before the request is sent. -/
def restoredAtRequest (stored : List String) : List String :=
  stored.filter (!notYetRestored.contains ·)

@[req "REQ-38331-5.3.13.3-006" "REQ-38331-5.3.13.3-007" "REQ-38331-5.3.13.3-008"]
theorem excluded_not_restored (stored : List String) (p : String) (h : p ∈ notYetRestored) :
    p ∉ restoredAtRequest stored := by
  simp [restoredAtRequest, h]

@[req "REQ-38331-5.3.13.3-009" "REQ-38331-5.3.13.3-010" "REQ-38331-5.3.13.3-011"]
def resumeMacI (mac : Nat) : Nat := mac % 2 ^ 16

inductive SecurityStep where
  | deriveKgnb
  | deriveAsKeys
  | applyIntegrity
  | applyCiphering
  deriving Repr, DecidableEq

/-- Keys are derived before protection is switched on. -/
@[req "REQ-38331-5.3.13.3-012" "REQ-38331-5.3.13.3-013" "REQ-38331-5.3.13.3-014"
  "REQ-38331-5.3.13.3-015"]
def resumeSecurity : List SecurityStep :=
  [.deriveKgnb, .deriveAsKeys, .applyIntegrity, .applyCiphering]

/-! ### The request as a whole -/

inductive RequestStep where
  | select (request : ResumeRequest)
  | restoreContext (parts : List String)
  | setMacI (mac : Nat)
  | security (step : SecurityStep)
  | reestablishPdcpSrb1
  | resumeSrb1
  | restoreSdtBearers (bearers : List Nat)
  | submit
  deriving Repr, DecidableEq

/-- Clause 5.3.13.3 in order; `sdt` lists the bearers configured for SDT when
the resume is for small data. -/
def requestSteps (useFull : Bool) (fullIRnti shortIRnti mac : Nat) (stored : List String)
    (sdt : Option (List Nat)) : List RequestStep :=
  [.select (resumeRequest useFull fullIRnti shortIRnti),
    .restoreContext (restoredAtRequest stored), .setMacI (resumeMacI mac)]
    ++ resumeSecurity.map .security ++ [.reestablishPdcpSrb1, .resumeSrb1]
    ++ (match sdt with
      | some l => [.restoreSdtBearers l]
      | none => [])
    ++ [.submit]

/-- Integrity protection and ciphering are configured before SRB1 is resumed
and before the request is submitted. -/
theorem protection_before_submit (u : Bool) (f s m : Nat) (c : List String)
    (sdt : Option (List Nat)) :
    (requestSteps u f s m c sdt).idxOf (.security .applyCiphering)
      < (requestSteps u f s m c sdt).idxOf .resumeSrb1 ∧
    (requestSteps u f s m c sdt).getLast? = some .submit := by
  cases sdt <;> simp [requestSteps, resumeSecurity, List.idxOf_cons]

/-! ## Receiving `RRCResume` (5.3.13.4) -/

structure ResumeMsg where
  fullConfig : Bool := false
  restoreScells : Bool := false
  restoreScg : Bool := false
  deriving Repr, DecidableEq

inductive Part where
  | mcgSCells
  | mrdc
  | masterCellGroup
  | pdcpConfig
  deriving Repr, DecidableEq

/-- What comes back from the inactive context. With `fullConfig` nothing
does. -/
@[req "REQ-38331-5.3.13.4-007" "REQ-38331-5.3.13.4-008" "REQ-38331-5.3.13.4-009"]
def restored (m : ResumeMsg) : List Part :=
  if m.fullConfig then []
  else (if m.restoreScells then [.mcgSCells] else []) ++ (if m.restoreScg then [.mrdc] else [])
    ++ [.masterCellGroup, .pdcpConfig]

/-- SCells and the SCG come back only when the network says so. -/
theorem restore_only_on_request (m : ResumeMsg) :
    (.mcgSCells ∈ restored m → m.restoreScells = true) ∧
      (.mrdc ∈ restored m → m.restoreScg = true) := by
  obtain ⟨f, a, b⟩ := m
  cases f <;> cases a <;> cases b <;> decide

/-- The restored SCells, with whether each is activated: none is. -/
def restoredSCells (m : ResumeMsg) (scells : List Nat) : List (Nat × Bool) :=
  if m.fullConfig then [] else scells.map (·, false)

@[req "REQ-38331-5.3.13.4-011"]
theorem restored_scells_deactivated (m : ResumeMsg) (scells : List Nat) :
    ∀ c ∈ restoredSCells m scells, c.2 = false := by
  intro c hc
  unfold restoredSCells at hc
  split at hc
  · simp at hc
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hc
    rfl

@[req "REQ-38331-5.3.13.4-003" "REQ-38331-5.3.13.4-005" "REQ-38331-5.3.13.4-006"]
def resumeTimerSteps (t319a t331 : Bool) : List Step :=
  (if t319a then [.stopT319a, .sdtNotOngoing] else [])
    ++ (if t331 then [.stopT331, .measurementsStopped] else [])

@[req "REQ-38331-5.3.13.4-014" "REQ-38331-5.3.13.4-015" "REQ-38331-5.3.13.4-016"
  "REQ-38331-5.3.13.4-017"]
def resumeLowerSteps (multicast cgSdt posSrs : Bool) : List Step :=
  (if multicast then [.resetMac] else []) ++ (if cgSdt then [.stopCgSdtTat, .startPtagTat] else [])
    ++ (if posSrs then [.stopPosSrsTat] else [])

@[req "REQ-38331-5.3.13.4-018"]
def stopsValidityTat (nonPreConfigured preConfigured cellListed : Bool) : Bool :=
  nonPreConfigured || (preConfigured && !cellListed)

/-- The configuration parts of the message, each handled by its own
procedure. -/
@[req "REQ-38331-5.3.13.4-020" "REQ-38331-5.3.13.4-021" "REQ-38331-5.3.13.4-022"
  "REQ-38331-5.3.13.4-023"]
def procedureOf (field : String) : Option String :=
  if field = "masterCellGroup" then some "5.3.5.5"
  else if field = "nr-SCG" then some "5.3.5.3"
  else if field = "eutra-SCG" then some "36.331 5.3.5.3"
  else if field = "radioBearerConfig" then some "5.3.5.6"
  else none

/-- A `setup` turns a reporting on, a `release` turns it off. -/
@[req "REQ-38331-5.3.13.4-026" "REQ-38331-5.3.13.4-027" "REQ-38331-5.3.13.4-028"
  "REQ-38331-5.3.13.4-029"]
def setupRelease (configured : Bool) : Option Bool → Bool
  | none => configured
  | some isSetup => isSetup

@[req "REQ-38331-5.3.13.4-030" "REQ-38331-5.3.13.4-031"]
def eutraGapReporting := setupRelease

@[req "REQ-38331-5.3.13.4-032" "REQ-38331-5.3.13.4-033" "REQ-38331-5.3.13.4-034"
  "REQ-38331-5.3.13.4-035"]
def releasedOnResume := releasedOutsidePlmn

/-- Stored reports of idle and inactive states are sent after the answer if
allowed, else their configurations are released. -/
@[req "REQ-38331-5.3.13.4-036" "REQ-38331-5.3.13.4-037" "REQ-38331-5.3.13.4-038"
  "REQ-38331-5.3.13.4-039"]
def idleAppLayer (reportAllowed : Bool) (configs : List Nat) : List Nat × List Nat :=
  if reportAllowed then (configs, []) else ([], configs)

@[req "REQ-38331-5.3.13.4-040" "REQ-38331-5.3.13.4-041" "REQ-38331-5.3.13.4-042"
  "REQ-38331-5.3.13.4-043"]
def resumeExtras (appLayer remoteUe sidelink : Bool) : List String :=
  (if appLayer then ["appLayerMeasConfig"] else [])
    ++ (if remoteUe then ["sl-L2RemoteUE-Config"] else [])
    ++ (if sidelink then ["sl-ConfigDedicatedNR"] else [])

/-! ## Examples -/

#guard ueIdentity none (2 ^ 39 + 5) = .randomValue 5
#guard (noteFailure 4 1 2 (some ⟨1, 2, 8, []⟩)).count = 8
#guard multicastCause [12] = "highPriorityAccess"
#guard restored { restoreScg := true } = [.mrdc, .masterCellGroup, .pdcpConfig]

end FiveGLean.TS38331.ConnDetail
