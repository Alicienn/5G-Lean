/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.UpdateSession

/-!
# TS 29.512 clauses 4.2.4.27 to 4.2.4.33: DDN events, rate and usage control,
BAT offset, offloading and non-3GPP devices
-/

namespace FiveGLean.TS29512

/-! ## Downlink data notification events (4.2.4.27) -/

/-- The two events. -/
inductive DdnEvent where
  | failure | dddStatus
  deriving DecidableEq, Repr

/-- The "notifCtrlInds" value of an event. -/
def DdnEvent.ind : DdnEvent → String
  | .failure => "DDN_FAILURE"
  | .dddStatus => "DDD_STATUS"

/-- Downlink data notification control of a PCC rule. -/
structure DdNotifCtrl where
  notifCtrlInds : List DdnEvent
  typesOfNotif : List String := []
  deriving DecidableEq, Repr

/-- A PCC rule as far as DDN events are concerned. -/
structure DdnRule where
  pccRuleId : String
  flowInfos : List String
  precedence : Nat
  /-- Whether the rule also does policy and charging control of the flow. -/
  policyControl : Bool
  /-- "ddNotifCtrl" or, with "DDNEventPolicyControl2", "ddNotifCtrl2". -/
  ddNotifCtrl : Option DdNotifCtrl := none
  defQosFlowIndication : Bool := false
  deriving DecidableEq, Repr

def ddnSupported (f : Features) : Bool :=
  f.has "DDNEventPolicyControl" || f.has "DDNEventPolicyControl2"

/-- The request of the SMF for a subscribed event: the trigger of the event, the
traffic descriptors, and for DDD status the types of notification. -/
@[req "REQ-29512-4.2.4.27-001" "REQ-29512-4.2.4.27-002" "REQ-29512-4.2.4.27-009"
  "REQ-29512-4.2.4.27-010"]
def ddnRequest (f : Features) (provisioned : List String) (e : DdnEvent)
    (descriptors types : List String) : Option (List String × List String × List String) :=
  let trigger := match e with
    | .failure => "DDN_FAILURE"
    | .dddStatus => "DDN_DELIVERY_STATUS"
  let needed := match e with
    | .failure => "DDN_FAILURE"
    | .dddStatus => "DDN_DELIVERY_STATUS"
  if ddnSupported f && provisioned.contains needed then
    some ([trigger], descriptors,
      match e with | .dddStatus => types | .failure => [])
  else none

/-- The control data after adding an event to the existing one. -/
def addEvent (e : DdnEvent) (types : List String) (c : Option DdNotifCtrl) : DdNotifCtrl :=
  let old := c.getD { notifCtrlInds := [] }
  { notifCtrlInds :=
      if old.notifCtrlInds.contains e then old.notifCtrlInds else old.notifCtrlInds ++ [e]
    typesOfNotif := if e == .dddStatus then types else old.typesOfNotif }

/-- Updating an existing rule with the same traffic descriptors: a detection rule
of the other event then detects both, and a policy rule gets the control data. -/
@[req "REQ-29512-4.2.4.27-003" "REQ-29512-4.2.4.27-004" "REQ-29512-4.2.4.27-011"
  "REQ-29512-4.2.4.27-012"]
def updateDdnRule (e : DdnEvent) (types : List String) (r : DdnRule) : DdnRule :=
  { r with ddNotifCtrl := some (addEvent e types r.ddNotifCtrl) }

/-- The requested event is always among the "notifCtrlInds". -/
@[req "REQ-29512-4.2.4.27-005" "REQ-29512-4.2.4.27-007" "REQ-29512-4.2.4.27-013"
  "REQ-29512-4.2.4.27-015"]
theorem addEvent_mem (e : DdnEvent) (types c) :
    e ∈ (addEvent e types c).notifCtrlInds := by
  simp only [addEvent]
  split
  · rename_i h; simpa using h
  · simp

/-- Without a matching rule the PCF makes a new one from the previously matching
rule: the descriptors as "flowInfos", a lower precedence value, the control data,
and the other information unchanged. -/
@[req "REQ-29512-4.2.4.27-006" "REQ-29512-4.2.4.27-014"]
def newDdnRule (id : String) (e : DdnEvent) (types descriptors : List String)
    (matching : DdnRule) : DdnRule :=
  { matching with
    pccRuleId := id, flowInfos := descriptors, precedence := matching.precedence - 1
    -- the new rule exists only to detect the event
    policyControl := false
    ddNotifCtrl := some (addEvent e types none) }

/-- A rule bound to the default QoS flow is flagged in its QoS data. -/
@[req "REQ-29512-4.2.4.27-008" "REQ-29512-4.2.4.27-016"]
def bindDefaultFlow (toDefault : Bool) (r : DdnRule) : DdnRule :=
  { r with defQosFlowIndication := toDefault }

/-- Cancellation request of the SMF, with "DDNEventPolicyControl2" and the
cancellation triggers. -/
@[req "REQ-29512-4.2.4.27-017"]
def ddnCancel (f : Features) (provisioned : List String) (e : DdnEvent) (ruleId : String) :
    Option (String × String) :=
  let trigger := match e with
    | .failure => "DDN_FAILURE_CANCELLATION"
    | .dddStatus => "DDN_DELIVERY_STATUS_CANCELLATION"
  if f.has "DDNEventPolicyControl2" && provisioned.contains trigger then some (trigger, ruleId)
  else none

/-- Handling of a cancellation: a rule used only for this event is removed; a
rule used for both events loses this one (without DDD status, "typesOfNotif" is
emptied); a rule also doing policy control loses the control data. -/
@[req "REQ-29512-4.2.4.27-018" "REQ-29512-4.2.4.27-019" "REQ-29512-4.2.4.27-022"
  "REQ-29512-4.2.4.27-023"]
def cancelDdn (e : DdnEvent) (r : DdnRule) : Option DdnRule :=
  match r.ddNotifCtrl with
  | none => some r
  | some c =>
    let rest := c.notifCtrlInds.filter (· != e)
    if rest.isEmpty then
      if r.policyControl then some { r with ddNotifCtrl := none } else none
    else
      some { r with ddNotifCtrl := some
                      { notifCtrlInds := rest
                        typesOfNotif := if e == .dddStatus then [] else c.typesOfNotif } }

/-- Removing one of the two events omits it, and for DDD status also empties
"typesOfNotif". -/
@[req "REQ-29512-4.2.4.27-020" "REQ-29512-4.2.4.27-021"]
theorem cancelDdn_omits (e : DdnEvent) (r r' : DdnRule) (c : DdNotifCtrl)
    (h : cancelDdn e r = some r') (hc : r'.ddNotifCtrl = some c)
    (hr : r.ddNotifCtrl.isSome) :
    e ∉ c.notifCtrlInds ∧ (e = .dddStatus → c.typesOfNotif = []) := by
  obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 hr
  simp only [cancelDdn, hc0] at h
  by_cases h1 : (c0.notifCtrlInds.filter (· != e)).isEmpty = true
  · by_cases h2 : r.policyControl = true
    · simp [h1, h2] at h
      subst h
      simp at hc
    · simp [h1, h2] at h
  · simp [h1] at h
    subst h
    simp at hc
    subst hc
    exact ⟨by simp, fun he => by simp [he]⟩

/-- What the SMF does for a received rule with DDN control: PDR and FAR at the
UPF for buffered or discarded packets, direct detection for transmitted ones,
and the notifications to the NEF or AMF. -/
@[req "REQ-29512-4.2.4.27-024" "REQ-29512-4.2.4.27-025" "REQ-29512-4.2.4.27-027"
  "REQ-29512-4.2.4.27-028"]
def smfDdnActions (c : DdNotifCtrl) : List String :=
  (if c.notifCtrlInds.contains .dddStatus && c.typesOfNotif.contains "BUFFERED" then
    ["PDR/FAR: report first buffered downlink packet"] else []) ++
  (if c.notifCtrlInds.contains .dddStatus && c.typesOfNotif.contains "TRANSMITTED" then
    ["detect transmitted packets and notify"] else []) ++
  (if c.notifCtrlInds.contains .failure ||
      (c.notifCtrlInds.contains .dddStatus && c.typesOfNotif.contains "DISCARDED") then
    ["PDR/FAR: report first discarded downlink packet"] else [])

/-- On the report of the UPF the SMF notifies the NEF for buffered packets, and
the AMF and/or the NEF for discarded ones. -/
@[req "REQ-29512-4.2.4.27-026" "REQ-29512-4.2.4.27-029"]
def smfOnUpfReport (buffered toAmf toNef : Bool) : List String :=
  if buffered then ["NEF"] else
    (if toAmf then ["AMF"] else []) ++ (if toNef then ["NEF"] else [])

/-! ## Rate, slice usage and offloading (4.2.4.28, .29, .31, .32) -/

/-- When the Update changes the Session-AMBR or GBR rule MBR: the PCF may check
the slice and then applies slice data rate control, and may apply group control. -/
@[req "REQ-29512-4.2.4.28-001" "REQ-29512-4.2.4.28-002" "REQ-29512-4.2.4.29-001"]
def updateDataRate (rateChange checkSlice applyGroup sliceControlled : Bool)
    (sliceCap groupCap wanted : Ambr) : Ambr :=
  if !rateChange then wanted
  else
    let a := if checkSlice && sliceControlled then wanted.cap sliceCap else wanted
    if applyGroup then a.cap groupCap else a

/-- Slice usage control information of the Update response. -/
@[req "REQ-29512-4.2.4.31-001" "REQ-29512-4.2.4.31-002"]
def updateSliceUsageResponse (f : Features) (check controlled : Bool) (timer : Nat)
    (d : SmPolicyDecision) : SmPolicyDecision :=
  if f.has "NetSliceUsageCtrl" && check && controlled then
    { d with sliceUsgCtrlInfo := some timer }
  else d

/-- The offloading policy of the VPLMN after the reported triggers. A change of
HR-SBO support to false removes it; support, or a new VPLMN with support, leads
to an analysis giving a new or updated policy. -/
@[req "REQ-29512-4.2.4.32-001" "REQ-29512-4.2.4.32-002" "REQ-29512-4.2.4.32-003"
  "REQ-29512-4.2.4.32-004"]
def vplmnOffloadUpdate (f : Features) (triggers : List String) (supported : Bool)
    (analyse : Option (List String)) (current : List String) (subscribed : List String) :
    List String × List String :=
  if !f.has "HR-SBO" then (current, subscribed)
  else
    let indChange := triggers.contains "HR_SBO_IND_CHG"
    let subscribed' :=
      if indChange && supported && !subscribed.contains "PLMN_CH" then
        subscribed ++ ["PLMN_CH"]
      else subscribed
    if indChange && !supported then ([], subscribed')
    else if supported && (indChange || triggers.contains "PLMN_CH") then
      (analyse.getD current, subscribed')
    else (current, subscribed')

/-! ## BAT offset (4.2.4.30) -/

/-- The report of a BAT offset. -/
structure BatOffsetReport where
  triggers : List String
  batOffset : Int
  refPccRuleIds : List String
  adjustedPeriodicity : Option Nat := none
  deriving DecidableEq, Repr

/-- With "BAT_OFFSET_INFO" set, the offset of the NG-RAN is reported, adjusted
with the clock drift reported by the UPF when there is one. -/
@[req "REQ-29512-4.2.4.30-001" "REQ-29512-4.2.4.30-002" "REQ-29512-4.2.4.30-003"
  "REQ-29512-4.2.4.30-004"]
def batOffsetReport (triggers affected : List String) (ranOffset : Int) (drift : Option Int)
    (periodicity : Option Nat) : Option BatOffsetReport :=
  if triggers.contains "BAT_OFFSET_INFO" then
    some { triggers := ["BAT_OFFSET_INFO"],
           batOffset := match drift with | some d => ranOffset + d | none => ranOffset,
           refPccRuleIds := affected, adjustedPeriodicity := periodicity }
  else none

/-- With notification control, the offset received with "GFBR can no longer be
guaranteed" goes in the same request as the QoS notification. -/
@[req "REQ-29512-4.2.4.30-005"]
def batWithQnc (triggers : List String) (notificationControl : Bool) (qncTriggers : List String)
    (affected : List String) (offset : Int) : List String × Option (Int × List String) :=
  if triggers.contains "BAT_OFFSET_INFO" && notificationControl then
    (qncTriggers ++ ["BAT_OFFSET_INFO"], some (offset, affected))
  else (qncTriggers, none)

/-! ## Non-3GPP devices (4.2.4.33) -/

/-- On reported devices the PCF may provision policies, but rejects the request
with "N3G_DEV_ID_UNAVAILABLE" when the information of some device is unknown. -/
@[req "REQ-29512-4.2.4.33-001" "REQ-29512-4.2.4.33-002"]
def pcfDeviceReport (f : Features) (triggers reported known : List String)
    (rulesFor : String → List PccRule) : Sum UpdateError (List PccRule) :=
  if f.has "Non3gppDevice" && triggers.contains "N3G_DEV_INFO" then
    if reported.all known.contains then .inr (reported.flatMap rulesFor)
    else .inl .n3gDevIdUnavailable
  else .inr []

/-- Rules of devices that are no longer reported are removed, or updated when a
still reported device shares them, without asking the UDR. -/
@[req "REQ-29512-4.2.4.33-003"]
def pcfRemovedDevices (f : Features) (previous reported : List String)
    (rulesFor : String → List PccRule) (update : PccRule → PccRule) :
    List (RuleChange PccRule) :=
  if !f.has "Non3gppDevice" then []
  else
    let kept := (reported.flatMap rulesFor).map (·.pccRuleId)
    (previous.filter fun d => !reported.contains d).flatMap fun d =>
      (rulesFor d).map fun r =>
        if kept.contains r.pccRuleId then .provision (update r) else .remove r.pccRuleId

end FiveGLean.TS29512
