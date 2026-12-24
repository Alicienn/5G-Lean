/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.MsgAttachAccept

/-!
# TS 24.301 clause 8.3: conditional elements of the ESM messages
-/

namespace FiveGLean.TS24301.Messages.Esm

open FiveGLean.Spec

/-! ## Interworking elements of the bearer context requests (8.3.3, 8.3.6, 8.3.18) -/

/-- UE support of GERAN and UTRAN and network support of mobility to them. -/
structure Legacy where
  ueGb : Bool := false
  ueIu : Bool := false
  netGb : Bool := false
  netIu : Bool := false
  packetFlow : Bool := false
  deriving Repr

/-- Elements for mobility from S1 mode to A/Gb or Iu mode. -/
inductive LegacyIe where
  | transactionId
  | qos
  | llcSapi
  | radioPriority
  | packetFlowId
  deriving DecidableEq, Repr

/-- The mobility to some legacy mode the UE supports is supported by the network. -/
def legacyMobility (l : Legacy) : Bool := (l.ueGb || l.ueIu) && (l.netGb || l.netIu)

@[req "REQ-24301-8.3.3.2-001",
  req "REQ-24301-8.3.3.3-001"]
def dedicatedLegacyQos (l : Legacy) : List LegacyIe :=
  ieIf (legacyMobility l) .transactionId ++ ieIf (legacyMobility l) .qos

@[req "REQ-24301-8.3.3.4-001",
  req "REQ-24301-8.3.3.5-001",
  req "REQ-24301-8.3.3.6-001"]
def dedicatedGbElements (l : Legacy) : List LegacyIe :=
  ieIf (l.ueGb && l.netGb) .llcSapi ++ ieIf (l.ueGb && l.netGb) .radioPriority ++
  ieIf (l.ueGb && l.netGb && l.packetFlow) .packetFlowId

@[req "REQ-24301-8.3.6.2-001",
  req "REQ-24301-8.3.6.3-001"]
def defaultBearerLegacyQos (l : Legacy) : List LegacyIe :=
  ieIf (legacyMobility l) .transactionId ++ ieIf (legacyMobility l) .qos

@[req "REQ-24301-8.3.6.4-001",
  req "REQ-24301-8.3.6.5-001",
  req "REQ-24301-8.3.6.6-001"]
def defaultBearerGbElements (l : Legacy) : List LegacyIe :=
  ieIf (l.ueGb && l.netGb) .llcSapi ++ ieIf (l.ueGb && l.netGb) .radioPriority ++
  ieIf (l.ueGb && l.netGb && l.packetFlow) .packetFlowId

/-- MODIFY EPS BEARER CONTEXT REQUEST: the changed values. -/
structure Modified where
  epsQos : Bool := false
  r99Qos : Bool := false
  llcSapi : Bool := false
  radioPriority : Bool := false
  deriving Repr

@[req "REQ-24301-8.3.18.2-001",
  req "REQ-24301-8.3.18.4-001"]
def modifiedQos (l : Legacy) (m : Modified) (newEpsQos : Nat) : Option Nat × List LegacyIe :=
  (if m.epsQos then some newEpsQos else none, ieIf (legacyMobility l && m.r99Qos) .qos)

@[req "REQ-24301-8.3.18.5-001",
  req "REQ-24301-8.3.18.6-001",
  req "REQ-24301-8.3.18.7-001"]
def modifiedGbElements (l : Legacy) (m : Modified) : List LegacyIe :=
  ieIf (l.ueGb && l.netGb && m.llcSapi) .llcSapi ++
  ieIf (l.ueGb && l.netGb && m.radioPriority) .radioPriority ++
  ieIf (l.ueGb && l.netGb && l.packetFlow) .packetFlowId

/-! ## Values sent only when needed -/

/-- WLAN offload: sent when the network wishes to indicate it, never when all bearer contexts of
the PDN connection are being deactivated. -/
@[req "REQ-24301-8.3.3.8-001",
  req "REQ-24301-8.3.6.11-001",
  req "REQ-24301-8.3.18.10-001",
  req "REQ-24301-8.3.12.4-001"]
def wlanOffloadIe (networkWishes : Bool) (value : Nat) : Option Nat :=
  if networkWishes then some value else none

@[req "REQ-24301-8.3.12.4-002"]
def deactivateOffloadIe (deactivatesWholeConnection networkWishes : Bool) (value : Nat) :
    Option Nat :=
  if deactivatesWholeConnection then none else wlanOffloadIe networkWishes value

/-- Extended QoS or APN-AMBR is sent only if wanted and some value exceeds what the basic
element can carry. -/
@[req "REQ-24301-8.3.3.11-001",
  req "REQ-24301-8.3.8.6-001",
  req "REQ-24301-8.3.10.9-001",
  req "REQ-24301-8.3.18.15-001"]
def extendedQosIe (wantsToSend : Bool) (values : List Nat) (basicMaximum : Nat) : Bool :=
  wantsToSend && values.any (basicMaximum < ·)

@[req "REQ-24301-8.3.6.17-001",
  req "REQ-24301-8.3.18.14-001"]
def extendedAmbrIe (wantsToSendOrChanged : Bool) (values : List Nat) (basicMaximum : Nat) : Bool :=
  wantsToSendOrChanged && values.any (basicMaximum < ·)

/-! ## Default bearer activation (8.3.6) -/

/-- PDN types. -/
inductive PdnKind where
  | ipv4
  | ipv6
  | ipv4v6
  | nonIp
  | ethernet
  deriving DecidableEq, Repr

/-- Whether a PDN type is an IP type. -/
def PdnKind.isIp : PdnKind → Bool
  | .ipv4 | .ipv6 | .ipv4v6 => true
  | .nonIp | .ethernet => false

/-- The ESM cause reports an allocated PDN type that differs from the requested one. -/
@[req "REQ-24301-8.3.6.8-001"]
def activationCause (requested allocated : PdnKind) (cause : Nat) : Option Nat :=
  if requested = allocated then none else some cause

/-- Which options element carries the local IP address support of the network. -/
inductive OptionsElement where
  | pco
  | extendedPco
  deriving DecidableEq, Repr

@[req "REQ-24301-8.3.6.9-001",
  req "REQ-24301-8.3.6.15-001"]
def localAddressElement (netSupportsLocalIp : Bool) (pdn : PdnKind) (epcoEndToEnd : Bool) :
    Option OptionsElement :=
  if netSupportsLocalIp && pdn.isIp then some (if epcoEndToEnd then .extendedPco else .pco)
  else none

@[req "REQ-24301-8.3.6.10-001",
  req "REQ-24301-8.3.6.10-002",
  req "REQ-24301-8.3.6.10-003",
  req "REQ-24301-8.3.6.14-001"]
def activationIndications (lipaIndicationConfigured isLipa controlPlaneOnly : Bool) :
    List String :=
  ieIf (lipaIndicationConfigured && isLipa) "Connectivity type" ++
  ieIf controlPlaneOnly "Control plane only indication"

@[req "REQ-24301-8.3.6.13-001",
  req "REQ-24301-8.3.6.13-002",
  req "REQ-24301-8.3.6.13-003"]
def networkHeaderCompression (accepted : PdnKind) (controlPlaneCiot : Bool) : Bool :=
  accepted.isIp && controlPlaneCiot

@[req "REQ-24301-8.3.6.16-001"]
def servingRateControlIe (indicate : Bool) (maximumPerSixMinutes : Nat) : Option Nat :=
  if indicate then some maximumPerSixMinutes else none

/-! ## Reject messages and timers (8.3.7, 8.3.9, 8.3.12, 8.3.19) -/

/-- Back-off timer for a rejected bearer resource allocation: not for #65, and the Re-attempt
indicator only with the timer and never for #26. -/
@[req "REQ-24301-8.3.7.3-001",
  req "REQ-24301-8.3.7.4-001"]
def allocationRejectIes (cause : Nat) (backoff : Bool) : List String :=
  ieIf (backoff && cause != 65) "Back-off timer value" ++
  ieIf (backoff && cause != 65 && cause != 26) "Re-attempt indicator"

@[req "REQ-24301-8.3.9.4-001",
  req "REQ-24301-8.3.9.3-001"]
def modificationRejectIes (cause : Nat) (backoff : Bool) : List String :=
  ieIf backoff "Back-off timer value" ++ ieIf (backoff && cause != 26) "Re-attempt indicator"

@[req "REQ-24301-8.3.12.3-001"]
def deactivationT3396 (cause : Nat) (value : Option Nat) : Option Nat :=
  if cause = 26 then value else none

/-- Causes of a PDN connectivity reject that exclude a back-off timer. -/
def noBackoffCauses : List Nat := [28, 50, 51, 54, 57, 58, 61, 65]

/-- Causes of a PDN connectivity reject that allow a Re-attempt indicator by themselves. -/
def reattemptCauses : List Nat := [28, 50, 51, 57, 58, 61, 66]

@[req "REQ-24301-8.3.19.3-001"]
def connectivityRejectBackoff (cause : Nat) (value : Option Nat) : Option Nat :=
  if cause ∈ noBackoffCauses then none else value

@[req "REQ-24301-8.3.19.4-001"]
def connectivityRejectReattempt (cause : Nat) (backoffIncluded : Bool) : Bool :=
  decide (cause ∈ reattemptCauses) || (backoffIncluded && cause != 26)

/-! ## Protocol configuration options (8.3.14 and 8.3.20) -/

/-- The request for a PDN connection during attach. -/
structure Options where
  duringAttach : Bool := false
  wishesProtectedData : Bool := false
  supportsLocalIp : Bool := false
  nbS1 : Bool := false
  pdn : PdnKind := .ipv4
  uasApn : Bool := false
  deriving Repr

/-- The legacy element is used in WB-S1 mode for IP types that are not for UAS services. -/
def usesPco (o : Options) : Bool := !o.nbS1 && o.pdn.isIp && !o.uasApn

/-- The UE has something to put in an options element. -/
def localIpRequested (o : Options) : Bool := o.supportsLocalIp && o.pdn.isIp

@[req "REQ-24301-8.3.14.3-001",
  req "REQ-24301-8.3.14.3-002",
  req "REQ-24301-8.3.14.3-003",
  req "REQ-24301-8.3.14.3-004"]
def responsePcoForData (o : Options) : Bool := o.duringAttach && o.wishesProtectedData && usesPco o

@[req "REQ-24301-8.3.14.3-005",
  req "REQ-24301-8.3.14.3-006",
  req "REQ-24301-8.3.14.3-007",
  req "REQ-24301-8.3.14.3-008"]
def responsePcoForLocalIp (o : Options) : Bool := localIpRequested o && usesPco o

@[req "REQ-24301-8.3.14.4-001",
  req "REQ-24301-8.3.14.4-002",
  req "REQ-24301-8.3.14.4-003",
  req "REQ-24301-8.3.14.4-004"]
def responseEpcoForData (o : Options) : Bool := o.duringAttach && o.wishesProtectedData && !usesPco o

@[req "REQ-24301-8.3.14.4-005",
  req "REQ-24301-8.3.14.4-006",
  req "REQ-24301-8.3.14.4-007"]
def responseEpcoForLocalIp (o : Options) : Bool := localIpRequested o && !usesPco o

@[req "REQ-24301-8.3.14.3-009"]
def responseElements (o : Options) : List OptionsElement :=
  ieIf (responsePcoForData o || responsePcoForLocalIp o) .pco ++
  ieIf (responseEpcoForData o || responseEpcoForLocalIp o) .extendedPco

@[req "REQ-24301-8.3.20.4-001",
  req "REQ-24301-8.3.20.4-002",
  req "REQ-24301-8.3.20.4-003",
  req "REQ-24301-8.3.20.4-004"]
def requestPcoForData (o : Options) : Bool := o.wishesProtectedData && usesPco o

@[req "REQ-24301-8.3.20.4-005",
  req "REQ-24301-8.3.20.4-006",
  req "REQ-24301-8.3.20.4-007",
  req "REQ-24301-8.3.20.4-008"]
def requestPcoForLocalIp (o : Options) : Bool := localIpRequested o && usesPco o

@[req "REQ-24301-8.3.20.8-001",
  req "REQ-24301-8.3.20.8-002",
  req "REQ-24301-8.3.20.8-003",
  req "REQ-24301-8.3.20.8-004"]
def requestEpcoForData (o : Options) : Bool := o.wishesProtectedData && !usesPco o

@[req "REQ-24301-8.3.20.8-005",
  req "REQ-24301-8.3.20.8-006",
  req "REQ-24301-8.3.20.8-007"]
def requestEpcoForLocalIp (o : Options) : Bool := localIpRequested o && !usesPco o

@[req "REQ-24301-8.3.20.4-009"]
def requestElements (o : Options) : List OptionsElement :=
  ieIf (requestPcoForData o || requestPcoForLocalIp o) .pco ++
  ieIf (requestEpcoForData o || requestEpcoForLocalIp o) .extendedPco

/-- The two elements exclude each other. -/
@[req "REQ-24301-8.3.14.3-010" "REQ-24301-8.3.14.4-008"]
theorem response_elements_exclusive (o : Options) :
    ¬ (.pco ∈ responseElements o ∧ .extendedPco ∈ responseElements o) := by
  simp [responseElements, ieIf, responsePcoForData, responsePcoForLocalIp, responseEpcoForData,
    responseEpcoForLocalIp]
  cases usesPco o <;> simp

/-- The two elements of a request exclude each other. -/
@[req "REQ-24301-8.3.20.4-010" "REQ-24301-8.3.20.8-008"]
theorem request_elements_exclusive (o : Options) :
    ¬ (.pco ∈ requestElements o ∧ .extendedPco ∈ requestElements o) := by
  simp [requestElements, ieIf, requestPcoForData, requestPcoForLocalIp, requestEpcoForData,
    requestEpcoForLocalIp]
  cases usesPco o <;> simp

/-! ## PDN CONNECTIVITY REQUEST and device properties (8.3.20, 8.3.8, 8.3.10) -/

@[req "REQ-24301-8.3.8.3-001",
  req "REQ-24301-8.3.10.5-001",
  req "REQ-24301-8.3.20.5-001"]
def devicePropertiesIe (lowPriorityConfigured : Bool) : Option String :=
  if lowPriorityConfigured then some "MS is configured for NAS signalling low priority" else none

@[req "REQ-24301-8.3.20.2-001"]
def esmInformationFlag (duringAttach protectedOptions wantsToSendApn : Bool) : Bool :=
  duringAttach && (protectedOptions || wantsToSendApn)

/-- No access point name inside an attach request or for emergency or RLOS requests. -/
@[req "REQ-24301-8.3.20.3-001"]
def requestApn (insideAttachRequest emergencyOrHandover rlos : Bool) (apn : Option Nat) :
    Option Nat :=
  if insideAttachRequest || emergencyOrHandover || rlos then none else apn

@[req "REQ-24301-8.3.20.7-001",
  req "REQ-24301-8.3.20.7-002",
  req "REQ-24301-8.3.20.7-003",
  req "REQ-24301-8.3.20.7-004"]
def ueHeaderCompression (pdn : PdnKind) (controlPlaneCiot supportsCompression : Bool) : Bool :=
  pdn.isIp && controlPlaneCiot && supportsCompression

end FiveGLean.TS24301.Messages.Esm
