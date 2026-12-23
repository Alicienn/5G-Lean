/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Modification

/-!
# The UE-associated EN-DC messages between the MeNB and the en-gNB (TS 36.423 clause 8.7)

The content of the messages that are not admission requests or acknowledgements.
-/

namespace FiveGLean.TS36423.EnDc

/-- The `SCG Reconfiguration Notification` IE. -/
inductive ScgReconfigurationNotification where
  | executed
  | executedDeleted
  | deleted
  deriving DecidableEq, Repr

/-- An item of `E-RABs To Be Modified List` of `SGNB MODIFICATION REQUIRED`. -/
structure RequiredModification where
  id : ErabId
  config : ResourceConfig
  /-- `New DRB ID Request` for an SN terminated bearer. -/
  newDrbIdRequest : Bool := false
  /-- `Secondary SgNB DL GTP Tunnel Endpoint at SCG` (PDCP at the MeNB). -/
  secondarySgNbDl : Option Tunnel := none
  lcid : Option Nat := none
  qosMapping : Option Nat := none
  /-- `UL Configuration`: the MCG UL configuration has changed. -/
  ulConfiguration : Option Nat := none
  deriving DecidableEq, Repr

/-- `SGNB MODIFICATION REQUIRED`. -/
structure ModificationRequired where
  toModify : List RequiredModification := []
  toRelease : List ErabId := []
  pdcpChange : Bool := false
  container : Bool := false
  coordination : Option SnCoordination := none
  location : Option Nat := none
  rlcStatus : Bool := false
  notification : Option ScgReconfigurationNotification := none
  /-- `SCG UE History Information`. -/
  scgHistory : Option Nat := none
  /-- `SCG Activation Request`: the en-gNB is about to reconfigure the SCG resources. -/
  scgActivation : Option Bool := none
  /-- `CPAC Information Required`. -/
  cpacInformation : Bool := false
  cgCandidateList : Bool := false
  /-- `RRC config indication`: full or delta configuration applied. -/
  rrcConfigIndication : Option Bool := none
  deriving DecidableEq, Repr

/-- An item of `E-RABs Admitted To Be Modified List` of `SGNB MODIFICATION CONFIRM`. -/
structure ConfirmedModification where
  id : ErabId
  config : ResourceConfig
  /-- `Secondary MeNB UL GTP Tunnel Endpoint at PDCP`. -/
  secondaryMeNbUl : Option Tunnel := none
  deriving DecidableEq, Repr

/-- The E-RABs after a required modification: those to be released are gone and those to be
modified have the new configuration. Both nodes apply it. -/
def requiredErabs (erabs : List (ErabId × ResourceConfig)) (q : ModificationRequired) :
    List (ErabId × ResourceConfig) :=
  let kept := erabs.filter fun e => !q.toRelease.contains e.1
  kept.map fun e => (e.1, ((q.toModify.find? (·.id == e.1)).map (·.config)).getD e.2)

/-- `SGNB CHANGE REQUIRED`. -/
structure ChangeRequired where
  target : Nat
  container : Bool := false
  /-- `Conditional PSCell Change Information Required`. -/
  cpcRequired : Bool := false
  /-- The message releases the target en-gNB and cancels all its prepared PSCells. -/
  cancelsPrepared : Bool := false
  multipleTargets : Bool := false
  scgHistory : Option Nat := none
  estimatedArrivalProbability : Option Nat := none
  deriving DecidableEq, Repr

/-- `SGNB CHANGE CONFIRM`. -/
structure ChangeConfirm where
  /-- E-RABs for which the MeNB requests data forwarding. -/
  forwarding : List ErabId := []
  /-- `Conditional PSCell Change Information Confirm`. -/
  cpcConfirm : Bool := false
  /-- `Additional List of Forwarding GTP Tunnel Endpoint` for further target en-gNBs. -/
  additionalForwarding : Bool := false
  deriving DecidableEq, Repr

/-- `SGNB RELEASE REQUEST`. -/
structure ReleaseRequest where
  cause : Cause := .unspecified
  /-- `SgNB UE X2AP ID`, included when the MeNB has obtained it. -/
  sgnbUeId : Option Nat := none
  /-- `UE Context Kept Indicator` set to "True". -/
  contextKept : Bool := false
  /-- `E-RABs transferred to MeNB`. -/
  transferredToMeNB : List ErabId := []
  /-- E-RABs with UL and DL forwarding tunnels in the list to be released. -/
  forwarding : List ErabId := []
  deriving DecidableEq, Repr

/-- `SGNB RELEASE REQUEST ACKNOWLEDGE`. -/
structure ReleaseRequestAck where
  sgnbUeId : Option Nat := none
  /-- E-RABs for which the uplink and downlink PDCP SN and HFN status is given. -/
  snStatus : List ErabId := []
  scgHistory : Bool := false
  deriving DecidableEq, Repr

/-- `SGNB RELEASE REQUIRED`. -/
structure ReleaseRequired where
  cause : Cause := .unspecified
  /-- `SgNB to MeNB Container` for delta configuration. -/
  container : Bool := false
  scgHistory : Bool := false
  deriving DecidableEq, Repr

/-- A message from the MeNB to the en-gNB. -/
inductive MnToSn where
  | additionRequest (r : AdditionRequest)
  /-- `SGNB RECONFIGURATION COMPLETE`: success, or rejection with a cause. -/
  | reconfigurationComplete (failure : Option Cause)
  | modificationRequest (r : ModificationRequest)
  /-- The confirm, with the MeNB resource coordination information among `ies`. -/
  | modificationConfirm (items : List ConfirmedModification) (ies : ContextIes)
  | modificationRefuse (cause : Cause)
  | changeConfirm (c : ChangeConfirm)
  | changeRefuse (cause : Cause)
  | releaseRequest (r : ReleaseRequest)
  /-- `SGNB RELEASE CONFIRM`, with the E-RABs for which forwarding is requested. -/
  | releaseConfirm (forwarding : List ErabId)
  | ueContextRelease
  deriving DecidableEq, Repr

/-- A message from the en-gNB to the MeNB. -/
inductive SnToMn where
  | additionAck (sgnbUeId : Nat) (a : AdditionAck)
  | additionReject (cause : Cause)
  | modificationAck (a : ModificationAck)
  | modificationReject (cause : Cause)
  | modificationRequired (q : ModificationRequired)
  | changeRequired (q : ChangeRequired)
  | releaseRequestAck (a : ReleaseRequestAck)
  | releaseRequestReject (cause : Cause) (sgnbUeId : Option Nat)
  | releaseRequired (r : ReleaseRequired)
  | counterCheckRequest
  /-- `SGNB ACTIVITY NOTIFICATION`: activity of the whole UE context or of E-RABs. -/
  | activityNotification (ue : Option Bool) (erabs : List (ErabId × Bool))
  deriving DecidableEq, Repr

end FiveGLean.TS36423.EnDc
