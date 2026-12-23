/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.MsgAttachAccept

/-!
# TS 24.301 clause 8.2: conditional elements of the remaining EMM messages
-/

namespace FiveGLean.TS24301.Messages

open FiveGLean.Spec

/-! ## Reject, detach and accept messages (8.2.3, 8.2.11, 8.2.24, 8.2.28, 8.2.34) -/

/-- What the network knows when it rejects or releases. -/
structure Reject where
  cause : Nat := 0
  nasCongestionActive : Bool := false
  cpCongestionActive : Bool := false
  ueSupportsT3448 : Bool := false
  needsStoreAndForward : Bool := false
  indicatesBearers : Bool := false
  deriving Repr

/-- The conditional elements of these messages. -/
inductive RejectIe where
  | t3346
  | t3442
  | t3448
  | lowerBoundTimer
  | storeAndForward
  | bearerContextStatus
  deriving DecidableEq, Repr

/-- A minimum timer value may be provided with cause #78 "PLMN not allowed to operate at the
present UE location". -/
@[req "REQ-24301-8.2.3.5A-001" "REQ-24301-8.2.11.2.5-001" "REQ-24301-8.2.24.7-001"
  "REQ-24301-8.2.28.6-001"]
def mayIncludeLowerBound (r : Reject) : Bool := r.cause == 78

/-- The mobility management back-off timer may be sent while NAS level congestion control is
active. -/
@[req "REQ-24301-8.2.3.3-001" "REQ-24301-8.2.24.3-001" "REQ-24301-8.2.28.2-001"]
def mayIncludeMmBackoff (r : Reject) : Bool := r.nasCongestionActive

/-- T3448 may be sent while control plane data congestion control is active and the UE supports
the timer. -/
@[req "REQ-24301-8.2.24.4-001"]
def mayIncludeCpBackoff (r : Reject) : Bool := r.cpCongestionActive && r.ueSupportsT3448

/-- A network that uses the permission to send the lower bound timer. -/
def lowerBound (r : Reject) : List RejectIe := ieIf (mayIncludeLowerBound r) .lowerBoundTimer

@[req "REQ-24301-8.2.3.9-001"]
def attachRejectIes (r : Reject) : List RejectIe :=
  ieIf (mayIncludeMmBackoff r) .t3346 ++ lowerBound r ++
  ieIf r.needsStoreAndForward .storeAndForward

@[req "REQ-24301-8.2.11.2.7-001"]
def detachIes (r : Reject) : List RejectIe :=
  lowerBound r ++ ieIf r.needsStoreAndForward .storeAndForward

@[req "REQ-24301-8.2.24.2-001"]
def serviceRejectTimers (r : Reject) : List RejectIe :=
  ieIf (r.cause == 39) .t3442 ++ ieIf (mayIncludeMmBackoff r) .t3346 ++
  ieIf (mayIncludeCpBackoff r) .t3448

@[req "REQ-24301-8.2.24.9-001"]
def serviceRejectExtras (r : Reject) : List RejectIe :=
  lowerBound r ++ ieIf r.needsStoreAndForward .storeAndForward

@[req "REQ-24301-8.2.28.8-001"]
def tauRejectIes (r : Reject) : List RejectIe :=
  ieIf (mayIncludeMmBackoff r) .t3346 ++ lowerBound r ++
  ieIf r.needsStoreAndForward .storeAndForward

@[req "REQ-24301-8.2.34.2-001",
  req "REQ-24301-8.2.34.3-001",
  req "REQ-24301-8.2.34.7-001"]
def serviceAcceptIes (r : Reject) : List RejectIe :=
  ieIf r.indicatesBearers .bearerContextStatus ++
  ieIf (r.cpCongestionActive && r.ueSupportsT3448) .t3448 ++
  ieIf r.needsStoreAndForward .storeAndForward

/-! ## Authentication, security mode and transport (8.2.5, 8.2.20, 8.2.21, 8.2.35) -/

/-- The AUTS authentication failure parameter is present exactly for cause #21. -/
@[req "REQ-24301-8.2.5.2-001",
  req "REQ-24301-8.2.5.2-002"]
def failureParameter (cause : Nat) (auts : List UInt8) : Option (List UInt8) :=
  if cause = 21 then some auts else none

/-- The CS service notification forwards the elements received over SGs. -/
@[req "REQ-24301-8.2.9.2-001",
  req "REQ-24301-8.2.9.3-001",
  req "REQ-24301-8.2.9.4-001",
  req "REQ-24301-8.2.9.5-001"]
def csNotificationIes (cli ssCode lcsIndicator lcsClient : Option (List UInt8)) :
    List (String × List UInt8) :=
  (cli.map (("CLI", ·))).toList ++ (ssCode.map (("SS code", ·))).toList ++
  (lcsIndicator.map (("LCS indicator", ·))).toList ++
  (lcsClient.map (("LCS client identity", ·))).toList

/-- The network daylight saving time element reports an adjusted local time zone. -/
@[req "REQ-24301-8.2.13.4-003",
  req "REQ-24301-8.2.13.5-004"]
def daylightSavingIe (adjusted : Bool) (hours : Nat) : Option Nat :=
  if adjusted then some hours else none

/-- A received time zone applies to the current tracking area and to the whole TAI list. -/
@[req "REQ-24301-8.2.13.4-002",
  req "REQ-24301-8.2.13.5-002"]
def timeZoneAreas (current : Nat) (taiList : Option (List Nat)) : List Nat :=
  current :: taiList.getD []

/-- The situation of the MME when it sends a SECURITY MODE COMMAND. -/
structure Smc where
  duringAttachOrTau : Bool := false
  requestUnprotectedOrFailed : Bool := false
  mmeSupportsAdditionalCapability : Bool := false
  requestHadAdditionalCapability : Bool := false
  deriving Repr

@[req "REQ-24301-8.2.20.5-001"]
def includesHashMme (s : Smc) : Bool := s.duringAttachOrTau && s.requestUnprotectedOrFailed

@[req "REQ-24301-8.2.20.6-001"]
def includesReplayedCapability (s : Smc) : Bool :=
  s.mmeSupportsAdditionalCapability && s.duringAttachOrTau && s.requestHadAdditionalCapability

/-- SECURITY MODE COMPLETE: the replayed NAS message is sent when the received HASH_MME differs
from the local one. -/
@[req "REQ-24301-8.2.21.2-001",
  req "REQ-24301-8.2.21.3-001",
  req "REQ-24301-8.2.21.4-001"]
def smcCompleteIes (imeisvRequested ongoingAttachOrTau : Bool) (receivedHash : Option Nat)
    (localHash : Nat) (wbS1 capabilityIdRequested : Bool) : List String :=
  ieIf imeisvRequested "IMEISV" ++
  ieIf (ongoingAttachOrTau && receivedHash.any (· != localHash)) "Replayed NAS message" ++
  ieIf (wbS1 && capabilityIdRequested) "UE radio capability ID"

/-- TRACKING AREA UPDATE COMPLETE answers an accept that changed the GUTI or assigned a TMSI. -/
@[req "REQ-24301-8.2.27-001"]
def sendsTauComplete (gutiChanged tmsiAssigned : Bool) : Bool := gutiChanged || tmsiAssigned

/-- The data container of an EMM TRANSPORT message. -/
@[req "REQ-24301-8.2.35.2-001",
  req "REQ-24301-8.2.35.2-002",
  req "REQ-24301-8.2.35.2-003"]
def emmTransportHasContainer (dataTransport overheadReductionServiceRequest : Bool) : Bool :=
  dataTransport || overheadReductionServiceRequest

end FiveGLean.TS24301.Messages
