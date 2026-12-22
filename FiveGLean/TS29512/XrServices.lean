/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.AuthorizedQos

/-!
# TS 29.512 clause 4.2.6.10: extended reality and interactive media services
-/

namespace FiveGLean.TS29512

/-- A media flow of a multi-modal service. -/
structure MediaFlow where
  kind : String
  serviceId : String
  deriving DecidableEq, Repr

/-- PCC rules of the flows of one service, with its identifier under
"MultiModaIId" and QoS monitoring per flow. -/
structure MediaRule where
  rule : PccRuleData
  multiModalId : Option String := none
  qosMonitored : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.10.1-001" "REQ-29512-4.2.6.10.1-002" "REQ-29512-4.2.6.10.1-003"
  "REQ-29512-4.2.6.10.1-004"]
def multiModalRules (f : Features) (ruleOf : MediaFlow → PccRuleData) (monitor : Bool)
    (flows : List MediaFlow) : List MediaRule :=
  flows.map fun m =>
    { rule := ruleOf m
      multiModalId := if f.has "MultiModaIId" then some m.serviceId else none
      qosMonitored := monitor }

@[req "REQ-29512-4.2.6.10.1-005" "REQ-29512-4.2.6.10.1-006" "REQ-29512-4.2.6.10.1-007"
  "REQ-29512-4.2.6.10.1-008"]
theorem multiModalRules_ids (f r m l) (h : f.has "MultiModaIId" = true) :
    (multiModalRules f r m l).map (·.multiModalId) = l.map (some ·.serviceId) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp_all [multiModalRules]

/-- The policies a PCF may give for traffic of one service data flow, with the
features they need. -/
inductive MediaPolicy where
  | n6TrafficParameters
  | pduSet
  | endOfBurst
  | multiplexedMedia
  | burstSize
  | expeditedReflective
  | onPathN6
  | timeToNextBurst
  | ulBitrateRecommendation
  deriving DecidableEq, Repr

@[req "REQ-29512-4.2.6.10.2-001" "REQ-29512-4.2.6.10.4-001" "REQ-29512-4.2.6.10.5-001"
  "REQ-29512-4.2.6.10.6-001"]
def MediaPolicy.feature : MediaPolicy → String
  | .n6TrafficParameters => "PowerSaving"
  | .pduSet => "PDUSetHandling"
  | .endOfBurst => "PowerSaving"
  | .multiplexedMedia => "MpxMedia"
  | .burstSize => "TrafficCharChange"
  | .expeditedReflective => "TrafficCharChange"
  | .onPathN6 => "OnPathN6MediaInfo"
  | .timeToNextBurst => "TrafficCharChange"
  | .ulBitrateRecommendation => "ExtQoSR19"

@[req "REQ-29512-4.2.6.10.7-001" "REQ-29512-4.2.6.10.8-001" "REQ-29512-4.2.6.10.9-001"
  "REQ-29512-4.2.6.10.10-001"]
def MediaPolicy.allowed (f : Features) (p : MediaPolicy) : Bool := f.has p.feature

/-- The attributes of a media policy in the PCC rule or its traffic control
data. -/
structure MediaTrafficControl where
  datEndMarkInd : Bool := false
  datBurstSizeInd : Bool := false
  expTranInd : Bool := false
  reflectiveQos : Bool := false
  timetoNextBurstInd : Bool := false
  ulBrRecInd : Bool := false
  onPathN6SigInfo : Option String := none
  mpxMediaUlInfos : Option String := none
  mpxMediaDlInfos : Option String := none
  protoDescUl : Option String := none
  protoDescDl : Option String := none
  deriving DecidableEq, Repr

/-- The UE may identify PDU Sets from the protocol description of the QoS rule. -/
@[req "REQ-29512-4.2.6.10.3-001" "REQ-29512-4.2.6.10.3-003"]
def protocolDescriptions (ul dl : Option String) (t : MediaTrafficControl) :
    MediaTrafficControl :=
  { t with protoDescUl := ul, protoDescDl := dl }

/-- PDU Set parameters given explicitly, or a preconfigured rule activated. -/
@[req "REQ-29512-4.2.6.10.3-002"]
def pduSetProvision (explicit : Option PduSetQos) (preconfiguredRule : String) :
    PduSetQos ⊕ String :=
  match explicit with
  | some q => .inl q
  | none => .inr preconfiguredRule

/-- The end of data burst marking. -/
@[req "REQ-29512-4.2.6.10.4-002" "REQ-29512-4.2.6.10.4-003" "REQ-29512-4.2.6.10.4-004"]
def markEndOfBurst (dl : String) (t : MediaTrafficControl) : MediaTrafficControl :=
  { t with datEndMarkInd := true, protoDescDl := some dl }

/-- The multiplexed media information, only for a UE that supports it. -/
@[req "REQ-29512-4.2.6.10.5-002" "REQ-29512-4.2.6.10.5-003"]
def multiplexedInfo (ueSupports : Bool) (ul dl : Option String) (t : MediaTrafficControl) :
    MediaTrafficControl :=
  if ueSupports then { t with mpxMediaUlInfos := ul, mpxMediaDlInfos := dl } else t

@[req "REQ-29512-4.2.6.10.6-002" "REQ-29512-4.2.6.10.6-003" "REQ-29512-4.2.6.10.6-004"]
def markBurstSize (dl : String) (t : MediaTrafficControl) : MediaTrafficControl :=
  { t with datBurstSizeInd := true, protoDescDl := some dl }

/-- Expedited transfer with reflective QoS needs both indications of the UE. -/
@[req "REQ-29512-4.2.6.10.7-002" "REQ-29512-4.2.6.10.7-003" "REQ-29512-4.2.6.10.7-004"]
def expedite (refQosIndication expeditedIndication : Bool) (dl : String)
    (t : MediaTrafficControl) : MediaTrafficControl :=
  if refQosIndication && expeditedIndication then
    { t with expTranInd := true, reflectiveQos := true, protoDescDl := some dl }
  else t

theorem expedite_needs_both (b) (d t) : expedite false b d t = t := rfl

@[req "REQ-29512-4.2.6.10.8-002" "REQ-29512-4.2.6.10.8-003"]
def onPathInfo (info dl : String) (t : MediaTrafficControl) : MediaTrafficControl :=
  { t with onPathN6SigInfo := some info, protoDescDl := some dl }

@[req "REQ-29512-4.2.6.10.9-002" "REQ-29512-4.2.6.10.9-003" "REQ-29512-4.2.6.10.9-004"]
def markNextBurst (dl : String) (t : MediaTrafficControl) : MediaTrafficControl :=
  { t with timetoNextBurstInd := true, protoDescDl := some dl }

@[req "REQ-29512-4.2.6.10.10-002" "REQ-29512-4.2.6.10.10-003" "REQ-29512-4.2.6.10.10-004"]
def recommendUlBitrate (t : MediaTrafficControl) : MediaTrafficControl :=
  { t with ulBrRecInd := true }

end FiveGLean.TS29512
