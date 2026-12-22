/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.TrackingArea

/-!
# TS 23.401 clause 5.3.3.2: E-UTRAN Tracking Area Update without Serving GW change

Clause 5.3.3.2 repeats most sentences of clause 5.3.3.1. Those are linked to the same
definitions (as aliases); only the differences (ISR, Modify Bearer, buffered data) are
modelled here.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Sentences shared with clause 5.3.3.1 -/

@[req "REQ-23401-5.3.3.2-001" "REQ-23401-5.3.3.2-003" "REQ-23401-5.3.3.2-005"
  "REQ-23401-5.3.3.2-006"]
def tauNoSgwRequest := mkTauRequest

@[req "REQ-23401-5.3.3.2-007" "REQ-23401-5.3.3.2-008" "REQ-23401-5.3.3.2-009"
  "REQ-23401-5.3.3.2-010"]
def tauNoSgwRequestFlags := mkTauRequest

@[req "REQ-23401-5.3.3.2-002" "REQ-23401-5.3.3.2-004"]
def tauNoSgwTin (c : Bool) (t : Tin) (same : Bool) (a b : Nat) : Tin × Nat :=
  (tinOnReselection c t, combinedPool same a b)

@[req "REQ-23401-5.3.3.2-011" "REQ-23401-5.3.3.2-015" "REQ-23401-5.3.3.2-016"]
def tauNoSgwAdmission := tauAdmission

@[req "REQ-23401-5.3.3.2-012" "REQ-23401-5.3.3.2-013"]
def tauNoSgwSatellite := tauSatelliteCheck

@[req "REQ-23401-5.3.3.2-014" "REQ-23401-5.3.3.2-033" "REQ-23401-5.3.3.2-034"]
def tauNoSgwCoarseLocation := coarseLocation

@[req "REQ-23401-5.3.3.2-017" "REQ-23401-5.3.3.2-018" "REQ-23401-5.3.3.2-040"
  "REQ-23401-5.3.3.2-041"]
def tauNoSgwSecurity := securityAtNewMme

@[req "REQ-23401-5.3.3.2-019"]
def tauNoSgwNeedImei := needImei

@[req "REQ-23401-5.3.3.2-022" "REQ-23401-5.3.3.2-023"]
def tauNoSgwMarkImsi := markImsi

@[req "REQ-23401-5.3.3.2-024" "REQ-23401-5.3.3.2-026"]
def tauNoSgwContextExtras := contextExtras

@[req "REQ-23401-5.3.3.2-025"]
def tauNoSgwFailedPdns := failedPdns

@[req "REQ-23401-5.3.3.2-027"]
def tauNoSgwCipher := cipherNas

@[req "REQ-23401-5.3.3.2-028"]
def tauNoSgwDelayAuth := delayAuthentication

@[req "REQ-23401-5.3.3.2-029" "REQ-23401-5.3.3.2-030"]
def tauNoSgwContinues := tauContinues

@[req "REQ-23401-5.3.3.2-031" "REQ-23401-5.3.3.2-032"]
def tauNoSgwRadioCap := tauRadioCapId

@[req "REQ-23401-5.3.3.2-054" "REQ-23401-5.3.3.2-055" "REQ-23401-5.3.3.2-056"
  "REQ-23401-5.3.3.2-035"]
def tauNoSgwUpdateLocation := tauUpdateLocation

@[req "REQ-23401-5.3.3.2-057"]
def tauNoSgwDisaster := tauDisasterUpdate

@[req "REQ-23401-5.3.3.2-058" "REQ-23401-5.3.3.2-059" "REQ-23401-5.3.3.2-060"
  "REQ-23401-5.3.3.2-061"]
def tauNoSgwSubscription := optionalSubscriptionFields

@[req "REQ-23401-5.3.3.2-062"]
def tauNoSgwTimeReference := tauTimeReference

@[req "REQ-23401-5.3.3.2-063" "REQ-23401-5.3.3.2-064"]
def tauNoSgwCsg := tauCsgCheck

@[req "REQ-23401-5.3.3.2-065"]
def tauNoSgwRemoveCsg := ueRemoveCsg

@[req "REQ-23401-5.3.3.2-066" "REQ-23401-5.3.3.2-067"]
def tauNoSgwRestriction := tauRestriction

@[req "REQ-23401-5.3.3.2-069" "REQ-23401-5.3.3.2-070"]
def tauNoSgwUserPlane := userPlaneSetup

@[req "REQ-23401-5.3.3.2-071" "REQ-23401-5.3.3.2-076" "REQ-23401-5.3.3.2-077"]
def tauNoSgwAccept := mkTauAccept

@[req "REQ-23401-5.3.3.2-075"]
def tauNoSgwHonoursFlags := mmeHonoursFlags

@[req "REQ-23401-5.3.3.2-078" "REQ-23401-5.3.3.2-086" "REQ-23401-5.3.3.2-090"]
def tauNoSgwUeAccept := ueOnTauAccept

@[req "REQ-23401-5.3.3.2-079"]
def tauNoSgwHeaderCompression := headerCompressionBearers

@[req "REQ-23401-5.3.3.2-080" "REQ-23401-5.3.3.2-081" "REQ-23401-5.3.3.2-082"]
def tauNoSgwImsVoice := tauImsVoice

@[req "REQ-23401-5.3.3.2-087" "REQ-23401-5.3.3.2-097" "REQ-23401-5.3.3.2-098"
  "REQ-23401-5.3.3.2-099"]
def tauNoSgwCoverage := tauCoverage

@[req "REQ-23401-5.3.3.2-088" "REQ-23401-5.3.3.2-089" "REQ-23401-5.3.3.2-091"
  "REQ-23401-5.3.3.2-092"]
def tauNoSgwRanInfo := tauRanInfo

@[req "REQ-23401-5.3.3.2-093" "REQ-23401-5.3.3.2-094" "REQ-23401-5.3.3.2-096"]
def tauNoSgwMusim := musimIndicated

@[req "REQ-23401-5.3.3.2-095"]
def tauNoSgwUeMusim := ueMayUseMusim

@[req "REQ-23401-5.3.3.2-100"]
def tauNoSgwRelease := releaseAfterTau

@[req "REQ-23401-5.3.3.2-101" "REQ-23401-5.3.3.2-102"]
def tauNoSgwContextAfterReject := contextAfterReject

@[req "REQ-23401-5.3.3.2-103" "REQ-23401-5.3.3.2-104" "REQ-23401-5.3.3.2-112"]
def tauNoSgwFailure := ueAfterTauFailure

@[req "REQ-23401-5.3.3.2-107"]
def tauNoSgwMaxRestriction := maxRestrictionOfContexts

@[req "REQ-23401-5.3.3.2-108" "REQ-23401-5.3.3.2-109" "REQ-23401-5.3.3.2-110"
  "REQ-23401-5.3.3.2-111"]
def tauNoSgwCapacity := bearerCapacity

@[req "REQ-23401-5.3.3.2-113"]
def tauNoSgwDetach := detachAfterAllDisconnected

/-! ## Differences -/

/-- The UE Core Network Capability of the Context Response is ignored only when one came in
the request. -/
@[req "REQ-23401-5.3.3.2-020"]
def coreCapability (fromRequest fromContext : Option Nat) : Option Nat :=
  fromRequest <|> fromContext

/-- Buffered downlink data: the user plane is set up with the TAU. -/
@[req "REQ-23401-5.3.3.2-021"]
def setupForBufferedData (waiting : Bool) : Bool := waiting

/-- The handover restriction list may go to the eNodeB with the active flag. -/
@[req "REQ-23401-5.3.3.2-068"]
def restrictionToEnb (activeFlag : Bool) (list : Nat) : Option Nat :=
  if activeFlag then some list else none

/-! ## Old S4 SGSN under ISR -/

/-- Old S4 SGSN UE context. -/
structure OldSgsnContext where
  quintets : List Nat := []
  contextTimer : Option Nat := some 1
  implicitDetach : Option Nat := none
  sgwUserPlane : Option Nat := none
  deriving DecidableEq, Repr

/-- With ISR Activated the old SGSN keeps its context, stops the timer, restarts the Implicit
Detach timer slightly above the Deactivate ISR timer and drops the S4 user plane data. -/
@[req "REQ-23401-5.3.3.2-036" "REQ-23401-5.3.3.2-037" "REQ-23401-5.3.3.2-038"]
def onIsrActivated (isr : Bool) (deactivateIsrTimer : Nat) (c : OldSgsnContext) :
    OldSgsnContext :=
  if isr then
    { c with contextTimer := none
             implicitDetach := c.implicitDetach.map fun _ => deactivateIsrTimer + 1
             sgwUserPlane := none }
  else c

theorem isr_stops_context_timer (t c) :
    (onIsrActivated true t c).contextTimer = none ∧
    (onIsrActivated true t c).sgwUserPlane = none := ⟨rfl, rfl⟩

/-- No ISR with an S-GW that lacks it, nor at an MME change; without MME change an active ISR
should be kept. -/
@[req "REQ-23401-5.3.3.2-039" "REQ-23401-5.3.3.2-044" "REQ-23401-5.3.3.2-073"
  "REQ-23401-5.3.3.2-074"]
def isrInTauAccept (sgwSupports mmeChange wasActive : Bool) : Bool :=
  sgwSupports && !mmeChange && wasActive

theorem no_isr_on_mme_change (s w : Bool) : isrInTauAccept s true w = false := by
  cases s <;> rfl

/-- UE Temporary Identifier after TAU Accept. -/
@[req "REQ-23401-5.3.3.2-072" "REQ-23401-5.3.3.2-083" "REQ-23401-5.3.3.2-084"
  "REQ-23401-5.3.3.2-085"]
def tinAfterTau (isr : Bool) (tin : Tin) : Tin :=
  if !isr then .guti
  else match tin with
    | .guti => .guti
    | .ptmsi | .ratRelatedTmsi => .ratRelatedTmsi

/-! ## Modify Bearer at the unchanged Serving GW -/

/-- Content of the Modify (Access) Bearers Request. -/
structure TauModify where
  accessOnly : Bool
  uli : Option Nat
  s11u : Bool
  deriving DecidableEq, Repr

/-- Modify Access Bearers may be used; ULI after SGSN to MME mobility; S11-U indicated for
buffered data (or optionally without). -/
@[req "REQ-23401-5.3.3.2-042" "REQ-23401-5.3.3.2-043" "REQ-23401-5.3.3.2-045"
  "REQ-23401-5.3.3.2-046"]
def tauModify (pgwNeeded fromSgsn locationReporting cpCiot mmeChange bufferUnexpired waiting
    optionalS11u : Bool) (uli : Nat) : TauModify :=
  { accessOnly := !pgwNeeded
    uli := if fromSgsn && locationReporting then some uli else none
    s11u := cpCiot && ((!mmeChange && bufferUnexpired) || (mmeChange && waiting) || optionalS11u) }

/-- S-GW forwarding to the PDN GW, pause stop, LTE-M type, and storage of the information. -/
@[req "REQ-23401-5.3.3.2-047" "REQ-23401-5.3.3.2-048" "REQ-23401-5.3.3.2-051"]
def tauSgwUpdate (changes : ReportedChanges) (paused lteM flag : Bool) :
    Option PgwUpdate × Option ReportedRat :=
  (sgwPgwUpdate changes false paused false, lteMToPgw lteM flag)

/-- PCRF update of RAT type or location, and the MS Info Change Reporting Action. -/
@[req "REQ-23401-5.3.3.2-049" "REQ-23401-5.3.3.2-050"]
def tauPcrfUpdate (dynamicPcc ratOrUli ratToEutran reportingRequired : Bool) : List String :=
  (if dynamicPcc && ratOrUli then ["IpCanSessionModification"] else []) ++
  (if ratToEutran && reportingRequired then ["MsInfoChangeReportingAction"] else [])

@[req "REQ-23401-5.3.3.2-052" "REQ-23401-5.3.3.2-053"]
def tauSgwAnswer := sgwAnswerAccess

/-- Bearer contexts that cannot be updated in a PDN GW are deactivated, without rejecting
the update. -/
@[req "REQ-23401-5.3.3.2-105" "REQ-23401-5.3.3.2-106"]
def deactivateNotUpdated (contexts updated : List Nat) : List Nat × Bool :=
  (contexts.filter (! updated.contains ·), false)

#guard tinAfterTau true .ptmsi = .ratRelatedTmsi

end FiveGLean.TS23401
