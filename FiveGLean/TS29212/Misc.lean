/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Grouped

/-!
# TS 29.212 clause 5.3: remaining AVPs

Bit masks, value ranges, application detection, TDF information and the AVPs whose value is an
octet string defined elsewhere.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- Bit `n` of a bit mask, bit 0 being the least significant. -/
@[req "REQ-29212-5.3.102-002" "REQ-29212-5.3.102-003" "REQ-29212-5.3.115-002"
  "REQ-29212-5.3.115-003"]
def maskBit (mask n : Nat) : Bool := mask.testBit n

theorem maskBit_zero (mask : Nat) : maskBit mask 0 = (mask % 2 == 1) := by
  simp only [maskBit, Nat.testBit_zero]
  rfl

/-- The bits of `Credit-Management-Status`. -/
inductive CreditStatus where
  | endUserServiceDenied | creditControlNotApplicable | authorizationRejected | userUnknown
  | ratingFailed | noGynSessionAllowed | noGynSessionNotAllowed
  deriving DecidableEq, Repr

def CreditStatus.bit : CreditStatus → Nat
  | .endUserServiceDenied => 0 | .creditControlNotApplicable => 1 | .authorizationRejected => 2
  | .userUnknown => 3 | .ratingFailed => 4 | .noGynSessionAllowed => 5
  | .noGynSessionNotAllowed => 6

/-- The statuses a `Credit-Management-Status` mask announces. -/
@[req "REQ-29212-5.3.102-001" "REQ-29212-5.3.102-004"]
def creditStatuses (mask : Nat) : List CreditStatus :=
  [.endUserServiceDenied, .creditControlNotApplicable, .authorizationRejected, .userUnknown,
    .ratingFailed, .noGynSessionAllowed, .noGynSessionNotAllowed].filter
    (fun s => maskBit mask s.bit)

theorem creditStatuses_zero : creditStatuses 0 = [] := by
  rfl

/-- `Monitoring-Flags`: bit 0 excludes the flow from session-level usage monitoring. -/
@[req "REQ-29212-5.3.115-001" "REQ-29212-5.3.115-004" "REQ-29212-5.3.115-005"]
def excludedFromSessionUsage (flags : Nat) : Bool := maskBit flags 0

/-- Who subscribes to the UE status of a presence reporting area node. -/
structure PresenceNode where
  ocs : Bool
  pcrf : Bool
  deriving DecidableEq, Repr

/-- `Presence-Reporting-Area-Node`: bit 0 is the OCS, bit 1 the PCRF. -/
@[req "REQ-29212-5.3.141-001" "REQ-29212-5.3.141-002" "REQ-29212-5.3.141-003"
  "REQ-29212-5.3.141-004"]
def presenceNode (mask : Nat) : PresenceNode := ⟨maskBit mask 0, maskBit mask 1⟩

/-- Voice packet loss ratio, in tenths of percent, 0 to 1000. -/
@[req "REQ-29212-5.3.138-001" "REQ-29212-5.3.139-001"]
def validPlr (tenthsOfPercent : Nat) : Bool := tenthsOfPercent ≤ 1000

/-- A choice of address family. -/
inductive IpVersion where
  | ipv4 | ipv6
  deriving DecidableEq, Repr

/-- Address of a given family: 4 or 16 octets. -/
structure TypedAddress where
  version : IpVersion
  octets : List UInt8
  deriving DecidableEq, Repr

/-- Care-of, home, H(e)NB local and UE local addresses may be IPv4 or IPv6. -/
@[req "REQ-29212-5.3.70-001" "REQ-29212-5.3.73-001" "REQ-29212-5.3.81-001"
  "REQ-29212-5.3.95-001"]
def TypedAddress.valid (a : TypedAddress) : Bool :=
  a.octets.length == (match a.version with | .ipv4 => 4 | .ipv6 => 16)

@[req "REQ-29212-5.3.96-001"]
theorem TypedAddress.valid_ipv4 (o : List UInt8) (h : o.length = 4) :
    TypedAddress.valid ⟨.ipv4, o⟩ = true := by
  simp [TypedAddress.valid, h]

/-- The application detection filter a PCC rule refers to is named by an application identifier. -/
@[req "REQ-29212-5.3.77-001"]
def detectionFilter (catalogue : List (String × List String)) (applicationId : String) :
    List String :=
  (catalogue.find? (fun p => p.1 == applicationId)).map Prod.snd |>.getD []

/-- TDF-Information, sent in the initial CCR. -/
structure TdfInformation where
  realm : Option String
  host : Option String
  address : Option TypedAddress
  deriving Repr

/-- Either the realm and host, or the IP address. -/
@[req "REQ-29212-5.3.78-002" "REQ-29212-5.3.78-004"]
def TdfInformation.valid (t : TdfInformation) : Bool :=
  (t.realm.isSome && t.host.isSome) || t.address.isSome

/-- With valid TDF information in the initial request the PCRF creates the TDF session. -/
@[req "REQ-29212-5.3.78-001" "REQ-29212-5.3.78-003"]
def createsTdfSession (initialRequest : Bool) (info : Option TdfInformation) : Bool :=
  initialRequest && (info.map TdfInformation.valid).getD false

/-- Redirection information of detected traffic. -/
structure RedirectInfo where
  redirect : Bool
  serverAddress : Option String
  addressType : Option Nat
  deriving DecidableEq, Repr

/-- A server address comes with its type. -/
@[req "REQ-29212-5.3.82-001" "REQ-29212-5.3.82-002"]
def RedirectInfo.valid (r : RedirectInfo) : Bool := r.serverAddress.isNone || r.addressType.isSome

/-- Application-Detection-Information. -/
structure DetectionInformation where
  applicationId : String
  instanceId : Option String
  flows : List FlowInformation
  stop : Bool
  deriving Repr

/-- The identifier is mandatory; flows come with an instance identifier and carry description and
direction. -/
@[req "REQ-29212-5.3.91-001" "REQ-29212-5.3.91-002" "REQ-29212-5.3.91-003"
  "REQ-29212-5.3.91-004"]
def DetectionInformation.valid (d : DetectionInformation) : Bool :=
  (d.flows.isEmpty || d.instanceId.isSome) &&
  d.flows.all (fun f => f.description.isSome && f.direction.isSome)

/-- The matching event trigger. -/
@[req "REQ-29212-5.3.91-005"]
def DetectionInformation.trigger (d : DetectionInformation) : Trigger :=
  if d.stop then .applicationStop else .applicationStart

/-- A stop report for an instance carries the same instance identifier as the start. -/
@[req "REQ-29212-5.3.91-006" "REQ-29212-5.3.92-001"]
def stopOf (start : DetectionInformation) : DetectionInformation :=
  { start with stop := true, flows := [] }

theorem stopOf_instance (s : DetectionInformation) : (stopOf s).instanceId = s.instanceId := rfl

/-- Mute-Notification is only for solicited reporting; without it start and stop are notified. -/
@[req "REQ-29212-5.3.98-002" "REQ-29212-5.3.98-003"]
def notifies (solicited : Bool) (mute : Option MuteNotificationValue) : Bool :=
  !solicited || mute.isNone

/-- `Monitoring-Time` and `Execution-Time`: an NTP time at which new values apply. -/
@[req "REQ-29212-5.3.99-001" "REQ-29212-5.3.127-001" "REQ-29212-5.3.128-003"]
def inEffect {α : Type} (time now : Nat) (old new : α) : α := if time ≤ now then new else old

/-- After the AN-Gateway fails, the PCRF holds back decisions until it recovers. -/
@[req "REQ-29212-5.3.38-001" "REQ-29212-5.3.100-001" "REQ-29212-5.3.140-001"]
def mayPush (gatewayFailed ueSuspended : Bool) : Bool := !gatewayFailed && !ueSuspended

/-- These rule failure values are not used when a modification only removes rules. -/
@[req "REQ-29212-5.3.38-002" "REQ-29212-5.3.100-002" "REQ-29212-5.3.140-002"]
def gatewayFailureCodeAllowed (removalOnly : Bool) : Bool := !removalOnly

/-- APN AMBR with a condition: at least one direction, plain or extended, and at least one of the
IP-CAN type and RAT type. -/
structure ConditionalApnAmbr where
  ulPlain : Option Nat
  dlPlain : Option Nat
  ulExtended : Option Nat
  dlExtended : Option Nat
  ipCan : Option Nat
  rat : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29212-5.3.105-001" "REQ-29212-5.3.105-002" "REQ-29212-5.3.128-001"
  "REQ-29212-5.3.128-002"]
def ConditionalApnAmbr.hasValue (a : ConditionalApnAmbr) : Bool :=
  a.ulPlain.isSome || a.dlPlain.isSome || a.ulExtended.isSome || a.dlExtended.isSome

@[req "REQ-29212-5.3.105-003" "REQ-29212-5.3.105-004"]
def ConditionalApnAmbr.valid (a : ConditionalApnAmbr) : Bool :=
  a.hasValue && (a.ipCan.isSome || a.rat.isSome)

/-- `RAN-NAS-Release-Cause`: the RAN/NAS Cause IE of TS 29.274 from octet 5 on. -/
@[req "REQ-29212-5.3.106-001"]
def releaseCauseValue (informationElement : List UInt8) : List UInt8 := informationElement.drop 4

/-- Presence reporting area identifier: octets 5 to 7 of the TS 29.274 information element, in
binary. -/
@[req "REQ-29212-5.3.108-001" "REQ-29212-5.3.108-002"]
def presenceAreaIdentifier (informationElement : List UInt8) : List UInt8 :=
  (informationElement.drop 4).take 3

theorem presenceAreaIdentifier_length (ie : List UInt8) (h : 7 ≤ ie.length) :
    (presenceAreaIdentifier ie).length = 3 := by
  simp [presenceAreaIdentifier]
  omega

/-- Core-network pre-configured areas carry no element list; a UE-dedicated one may be read from
the subscription repository. -/
@[req "REQ-29212-5.3.109-001" "REQ-29212-5.3.109-002"]
def presenceElements (preconfigured : Bool) (fromRepository : List String) : List String :=
  if preconfigured then [] else fromRepository

/-- Adds a failed rule to the report of its failure code, or opens a new report. -/
def addRoutingReport (rule : String) (code : RoutingRuleFailureCode) :
    List (RoutingRuleFailureCode × List String) → List (RoutingRuleFailureCode × List String)
  | [] => [(code, [rule])]
  | (c, rules) :: rest =>
    if c = code then (c, rule :: rules) :: rest
    else (c, rules) :: addRoutingReport rule code rest

/-- One Routing-Rule-Report per failure code. -/
@[req "REQ-29212-5.3.118-001"]
def routingReports (failed : List (String × RoutingRuleFailureCode)) :
    List (RoutingRuleFailureCode × List String) :=
  failed.foldr (fun f acc => addRoutingReport f.1 f.2 acc) []

theorem addRoutingReport_codes (r : String) (c : RoutingRuleFailureCode)
    (l : List (RoutingRuleFailureCode × List String)) :
    (addRoutingReport r c l).map Prod.fst =
      if c ∈ l.map Prod.fst then l.map Prod.fst else l.map Prod.fst ++ [c] := by
  induction l with
  | nil => simp [addRoutingReport]
  | cons h t ih =>
    obtain ⟨d, rules⟩ := h
    by_cases hd : d = c
    · subst hd
      simp [addRoutingReport]
    · have hd' : ¬c = d := fun e => hd e.symm
      by_cases hm : c ∈ t.map Prod.fst
      · rw [ite_eq_left hm] at ih
        simp only [addRoutingReport, hd, ite_false, List.map_cons, ih]
        rw [ite_eq_left (List.mem_cons_of_mem _ hm)]
      · rw [ite_eq_right hm] at ih
        have : c ∉ d :: t.map Prod.fst := by simp [hd', hm]
        simp only [addRoutingReport, hd, ite_false, List.map_cons, ih]
        rw [ite_eq_right this]
        rfl

theorem routingReports_codes_nodup (f : List (String × RoutingRuleFailureCode)) :
    ((routingReports f).map Prod.fst).Nodup := by
  induction f with
  | nil => simp [routingReports]
  | cons h t ih =>
    have e : routingReports (h :: t) = addRoutingReport h.1 h.2 (routingReports t) := rfl
    rw [e, addRoutingReport_codes]
    split
    · exact ih
    · rename_i hn
      exact List.nodup_append.mpr ⟨ih, by simp, by
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        exact hn (hb ▸ hab ▸ ha)⟩

/-- The AVP table of clause 5.3.0: access types and supported feature of each AVP are recorded per
AVP; only the identity of the vendor is shared by all of them. -/
@[req "REQ-29212-5.3.0-001"]
def avpVendorId : Nat := 10415

end FiveGLean.TS29212
