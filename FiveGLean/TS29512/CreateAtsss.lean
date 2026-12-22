/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Create

/-!
# TS 29.512 clause 4.2.2.17: ATSSS support at SM Policy Association establishment

The SMF derives the value of "atsssCapab" from the UE capabilities, the DNN
configuration and the UPF capability.
-/

namespace FiveGLean.TS29512

/-- ATSSS capabilities reported by the UE. -/
structure UeAtsss where
  /-- "MPTCP functionality with any steering mode supported". -/
  mptcp : Bool := false
  /-- "MPQUIC-UDP functionality with any steering mode supported". -/
  mpquic : Bool := false
  /-- "ATSSS-LL functionality with any steering mode allowed for ATSSS-LL". -/
  atsssLl : Bool := false
  /-- "ATSSS-LL functionality with only Active-Standby steering mode". -/
  atsssLlStandby : Bool := false
  deriving DecidableEq, Repr

/-- Steering allowed by the DNN configuration for ATSSS-LL. -/
inductive LlSteering where
  | none | activeStandbyOnly | anyMode
  deriving DecidableEq, Repr

/-- DNN configuration and UPF capability. -/
structure DnnAtsss where
  mptcp : Bool := false
  mpquic : Bool := false
  atsssLl : LlSteering := .none
  /-- Whether the UPF supports RTT measurement without the PMF protocol. -/
  upfRttWithoutPmf : Bool := true
  deriving DecidableEq, Repr

/-- Value selected for one set of transport functionalities: the combined value
when the UE and the DNN allow ATSSS-LL with any steering mode; for a UE limited
to Active-Standby, according to the DNN configuration and the UPF. -/
def selectCapab (ue : UeAtsss) (dnn : DnnAtsss)
    (any asModeUl exSdMode asModeDlUl : AtsssCapability) : Option AtsssCapability :=
  if ue.atsssLl && dnn.atsssLl == .anyMode then some any
  else if ue.atsssLlStandby && dnn.atsssLl == .anyMode then
    some (if dnn.upfRttWithoutPmf then asModeUl else exSdMode)
  else if ue.atsssLlStandby && dnn.atsssLl == .activeStandbyOnly then some asModeDlUl
  else none

/-- ATSSS-LL only: the UE supports it and the DNN allows any steering mode. -/
@[req "REQ-29512-4.2.2.17-006"]
def capabLlOnly (ue : UeAtsss) (dnn : DnnAtsss) : Option AtsssCapability :=
  if ue.atsssLl && dnn.atsssLl == .anyMode then some .atsssLl else none

/-- MPTCP with ATSSS-LL. -/
@[req "REQ-29512-4.2.2.17-003" "REQ-29512-4.2.2.17-004" "REQ-29512-4.2.2.17-005"
  "REQ-29512-4.2.2.17-007"]
def capabMptcp (ue : UeAtsss) (dnn : DnnAtsss) : Option AtsssCapability :=
  selectCapab ue dnn .mptcpAtsssLl .mptcpAtsssLlAsModeUl .mptcpAtsssLlExSdModeDlAsModeUl
    .mptcpAtsssLlAsModeDlUl

/-- MPQUIC-UDP with ATSSS-LL. -/
@[req "REQ-29512-4.2.2.17-008" "REQ-29512-4.2.2.17-009" "REQ-29512-4.2.2.17-010"
  "REQ-29512-4.2.2.17-011"]
def capabMpquic (ue : UeAtsss) (dnn : DnnAtsss) : Option AtsssCapability :=
  selectCapab ue dnn .mpquicAtsssLl .mpquicAtsssLlAsModeUl
    .mpquicAtsssLlExSdModeDlAsModeUl .mpquicAtsssLlAsModeDlUl

/-- MPTCP and MPQUIC-UDP with ATSSS-LL. -/
@[req "REQ-29512-4.2.2.17-012" "REQ-29512-4.2.2.17-013" "REQ-29512-4.2.2.17-014"
  "REQ-29512-4.2.2.17-015"]
def capabBoth (ue : UeAtsss) (dnn : DnnAtsss) : Option AtsssCapability :=
  selectCapab ue dnn .mptcpMpquicAtsssLl .mptcpMpquicAtsssLlAsModeUl
    .mptcpMpquicAtsssLlExSdModeDlAsModeUl .mptcpMpquicAtsssLlAsModeDlUl

/-- Value of the "atsssCapab" attribute, `none` when no listed combination
applies. MPQUIC-UDP values need the SMF support of "EnATSSS_v2". -/
def atsssCapability (smf : Features) (ue : UeAtsss) (dnn : DnnAtsss) :
    Option AtsssCapability :=
  match ue.mptcp && dnn.mptcp, ue.mpquic && dnn.mpquic && smf.has "EnATSSS_v2" with
  | false, false => capabLlOnly ue dnn
  | true, false => capabMptcp ue dnn
  | false, true => capabMpquic ue dnn
  | true, true => capabBoth ue dnn

#guard atsssCapability [] { mptcp := true, atsssLl := true }
  { mptcp := true, atsssLl := .anyMode } = some .mptcpAtsssLl
#guard atsssCapability [] { mptcp := true, atsssLlStandby := true }
  { mptcp := true, atsssLl := .activeStandbyOnly } = some .mptcpAtsssLlAsModeDlUl
#guard atsssCapability ["EnATSSS_v2"] { mpquic := true, atsssLlStandby := true }
  { mpquic := true, atsssLl := .anyMode, upfRttWithoutPmf := false }
    = some .mpquicAtsssLlExSdModeDlAsModeUl
#guard atsssCapability [] { mpquic := true, atsssLlStandby := true }
  { mpquic := true, atsssLl := .anyMode } = none
#guard atsssCapability ["EnATSSS_v2"] { mptcp := true, mpquic := true, atsssLl := true }
  { mptcp := true, mpquic := true, atsssLl := .anyMode } = some .mptcpMpquicAtsssLl
#guard atsssCapability [] { atsssLl := true } { atsssLl := .anyMode } = some .atsssLl

/-- The MA PDU session indication of the SMF. `allowed` is the decision taken
from the subscription data and the operator policy. -/
@[req "REQ-29512-4.2.2.17-016"]
def maPduIndication (ueRequest ueUpgradeAllowed allowed : Bool) : Option MaPduIndication :=
  if ueRequest && allowed then some .request
  else if ueUpgradeAllowed && allowed then some .networkUpgradeAllowed
  else none

/-- Attributes added by an SMF supporting ATSSS or EnATSSS_v3. -/
@[req "REQ-29512-4.2.2.17-001" "REQ-29512-4.2.2.17-002"]
def addAtsss (smf : Features) (capab : Option AtsssCapability) (ind : Option MaPduIndication)
    (c : SmPolicyContextData) : SmPolicyContextData :=
  if smf.has "ATSSS" || smf.has "EnATSSS_v3" then
    { c with atsssCapab := capab, maPduInd := ind }
  else c

/-- A PCF without ATSSS support provisions no ATSSS policy. -/
@[req "REQ-29512-4.2.2.17-017"]
def pcfAtsssRules (pcf : Features) (atsssRules : List PccRule) : List PccRule :=
  if pcf.has "ATSSS" then atsssRules else []

end FiveGLean.TS29512
