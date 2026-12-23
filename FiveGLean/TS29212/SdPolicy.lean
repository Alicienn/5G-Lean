/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.SdUsage

/-!
# TS 29.212 clause 4b.5.8 onwards: detection reporting, QoS, charging and sponsoring on Sd

Application start and stop reports, the bandwidth of a TDF session, charging addresses and
characteristics, downlink marking, traffic steering, sponsored data and session linking.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The PCRF instructs the TDF to detect an application: a dynamic rule names it in the
definition, a predefined one is named by the rule; start and stop are reported when the triggers
are subscribed. -/
@[req "REQ-29212-4.6-504" "REQ-29212-4.6-505" "REQ-29212-4.6-506"]
def detectionInstruction (dynamic : Option AdcRule) (predefined : Option String)
    (report : Bool) : List AdcOp × List String :=
  ((dynamic.map AdcOp.define).toList ++ (predefined.map AdcOp.activate).toList,
   if report then ["APPLICATION_START", "APPLICATION_STOP"] else [])

theorem detectionInstruction_silent (d : Option AdcRule) (p : Option String) :
    (detectionInstruction d p false).2 = [] := rfl

/-- A detection is reported even if the traffic is discarded by the rule. -/
@[req "REQ-29212-4.6-507"]
def reportsDetection (subscribed muted _discarded : Bool) : Bool := subscribed && !muted

theorem reportsDetection_discarded (s m : Bool) :
    reportsDetection s m true = reportsDetection s m false := rfl

/-- The report of an application start or stop: identifier, instance identifier if deducible,
flows with description and direction, and the matching trigger. -/
@[req "REQ-29212-4.6-508" "REQ-29212-4.6-509" "REQ-29212-4.6-510" "REQ-29212-4.6-511"]
def detectionContent (appId : String) (stop deducible : Bool) (flows : List FlowInformation)
    (instanceId : String) : DetectionInformation :=
  { applicationId := appId
    instanceId := if deducible then some instanceId else none
    flows := if deducible && !stop then flows else []
    stop := stop }

@[req "REQ-29212-4.6-512" "REQ-29212-4.6-513"]
theorem detectionContent_trigger (a : String) (s d : Bool) (f : List FlowInformation)
    (i : String) : (detectionContent a s d f i).trigger =
      (if s then .applicationStop else .applicationStart) := rfl

theorem detectionContent_instance (a i : String) (f : List FlowInformation) :
    (detectionContent a false true f i).instanceId = (detectionContent a true true f i).instanceId :=
  rfl

/-- After a report the PCRF may update the PCC rules, the QoS rules and the ADC rules. -/
@[req "REQ-29212-4.6-514"]
def updatesAfterDetection (bberf : Bool) : List String :=
  if bberf then ["PCEF", "BBERF", "TDF"] else ["PCEF", "TDF"]

/-- A removed or changed packet flow description which makes the stop undetectable ends the
reported application. -/
@[req "REQ-29212-4.6-515"]
def stopOnDescriptionChange (usedByRule startReported stopDetectable : Bool) : Bool :=
  usedByRule && startReported && !stopDetectable

/-- The bandwidth of a TDF session or rule: maximum bit rates only, at command level or in a
rule. -/
@[req "REQ-29212-4.6-537"]
structure TdfBandwidth where
  maxUl : Option Nat := none
  maxDl : Option Nat := none
  guaranteed : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-29212-4.6-538" "REQ-29212-4.6-539" "REQ-29212-4.6-540"]
def TdfBandwidth.valid (b : TdfBandwidth) : Bool := b.guaranteed.isNone

@[req "REQ-29212-4.6-541" "REQ-29212-4.6-542"]
def sessionLimit (b : TdfBandwidth) (uplink : Bool) (offered : Nat) : Nat :=
  match (if uplink then b.maxUl else b.maxDl) with
  | some m => min offered m
  | none => offered

theorem sessionLimit_le (b : TdfBandwidth) (u : Bool) (n : Nat) : sessionLimit b u n ≤ n := by
  unfold sessionLimit
  split
  · exact Nat.min_le_left _ _
  · exact Nat.le_refl _

/-- A primary and a secondary address. -/
structure AddressPair where
  primary : String
  secondary : String
  deriving DecidableEq, Repr

/-- Charging addresses of the initial provisioning; they overwrite those predefined. -/
@[req "REQ-29212-4.6-543" "REQ-29212-4.6-544" "REQ-29212-4.6-545" "REQ-29212-4.6-546"]
def chargingAddressesAt (predefined provided : Option AddressPair) : Option AddressPair :=
  provided.orElse (fun _ => predefined)

theorem chargingAddressesAt_provided (p : Option AddressPair) (a : AddressPair) :
    chargingAddressesAt p (some a) = some a := rfl

/-- Without any OCS address the TDF builds the home network domain name from the MCC and MNC of
the IMSI (TS 23.003 clause 25). -/
@[req "REQ-29212-4.6-547"]
def ocsDomain (configured : Option AddressPair) (mcc mnc : String) : String :=
  match configured with
  | some a => a.primary
  | none => "ocs.mnc" ++ mnc ++ ".mcc" ++ mcc ++ ".3gppnetwork.org"

/-- The charging method of a rule without one: the default of the PCRF, else the preconfigured
one. -/
@[req "REQ-29212-4.6-548" "REQ-29212-4.6-549" "REQ-29212-4.6-550" "REQ-29212-4.6-551"]
def tdfChargingMethod {α : Type} (rule pcrfDefault : Option α) (preconfigured : α) : α :=
  rule.getD (pcrfDefault.getD preconfigured)

/-- Charging characteristics of the PCEF go to the TDF; explicit charging information supersedes
what they imply. -/
@[req "REQ-29212-4.6-552" "REQ-29212-4.6-553" "REQ-29212-4.6-554"]
def chargingAt {α : Type} (fromCharacteristics explicit : Option α) : Option α :=
  explicit.orElse (fun _ => fromCharacteristics)

theorem chargingAt_explicit {α : Type} (c : Option α) (e : α) : chargingAt c (some e) = some e :=
  rfl

/-- Downlink marking of a detected application: the DSCP value goes into the outer header, or the
inner one when a tunnel hides it from the transport network. -/
@[req "REQ-29212-4.6-555" "REQ-29212-4.6-556" "REQ-29212-4.6-557"]
def markedHeader (tunnel : Bool) : String := if tunnel then "inner" else "outer"

/-- Traffic steering by a policy for detected applications or service data flows, also by
predefined rules; with a TSSF the TDF follows TS 23.203 clause 6.1.17. -/
@[req "REQ-29212-4.6-558" "REQ-29212-4.6-559" "REQ-29212-4.6-560"]
def steeringOps (predefined : Option String) (rule : Option AdcRule) : List AdcOp :=
  (predefined.map AdcOp.activate).toList ++ (rule.map AdcOp.define).toList

/-- With a TSSF, the marking of a traffic steering policy identifier matches what the TSSF
detects. -/
@[req "REQ-29212-4.6-561" "REQ-29212-4.6-562" "REQ-29212-4.6-563"]
def markingAligned (identifier detected : Nat) : Bool := identifier == detected

/-- Sponsored data connectivity for ADC rules: the AF gives the sponsor and provider, and has not
disabled it. -/
@[req "REQ-29212-4.6-564" "REQ-29212-4.6-565" "REQ-29212-4.6-566" "REQ-29212-4.6-567"]
def sponsorAdcRule (s : Sponsorship) (r : Rule) : Rule := sponsorRule s r

/-- At sponsored connectivity level both identities are present. -/
@[req "REQ-29212-4.6-568"]
theorem sponsorAdcRule_identities (s : Sponsorship) (r : Rule) (h : s.enabled = true) :
    sponsorReportingValid true (sponsorAdcRule s r) = true := sponsorRule_reporting s r h

/-- Thresholds from the AF lead to a monitoring key of the sponsor and usage monitoring. -/
@[req "REQ-29212-4.6-569"]
def sponsorAdcKey (s : Sponsorship) : Option (String × Nat) := sponsorMonitoringKey s

/-- When sponsoring ends the rules leave the sponsored level, drop the identities, may change the
charging key, and monitoring of the key is disabled. -/
@[req "REQ-29212-4.6-570" "REQ-29212-4.6-571" "REQ-29212-4.6-572"]
def endAdcSponsorship (newKey : Option Nat) (r : Rule) : Rule := endSponsorship newKey r

/-- The first request of an address without TDF session is an initial one, later ones are
updates; the answer of an IPv6 session may carry the prefix. -/
@[req "REQ-29212-4.6-573" "REQ-29212-4.6-574" "REQ-29212-4.6-575" "REQ-29212-4.6-576"]
def tdfRequestType (sessions : List Nat) (address : Nat) : GwRequestType :=
  if sessions.contains address then .updateRequest else .initialRequest

theorem tdfRequestType_new (s : List Nat) (a : Nat) (h : a ∉ s) :
    tdfRequestType s a = .initialRequest := by
  simp [tdfRequestType, h]

/-- The report of an unsolicited detection: identifier, trigger, and, at start, the flows and the
instance identifier if deducible. -/
@[req "REQ-29212-4.6-577" "REQ-29212-4.6-578" "REQ-29212-4.6-579" "REQ-29212-4.6-580"]
def unsolicitedContent (appId : String) (stop deducible : Bool) (flows : List FlowInformation)
    (instanceId : String) : DetectionInformation :=
  detectionContent appId stop deducible flows instanceId

@[req "REQ-29212-4.6-581"]
theorem unsolicitedContent_instance (a i : String) (f : List FlowInformation) :
    (unsolicitedContent a false true f i).instanceId = some i := rfl

/-- One TDF session per IPv4 address or IPv6 prefix; the PCRF links them to the same IP-CAN
session, using the APN if it has it. -/
@[req "REQ-29212-4.6-582" "REQ-29212-4.6-583" "REQ-29212-4.6-584" "REQ-29212-4.6-585"]
def linkTdfSessions (matching : String → String → Bool) (apn : Option String)
    (sessions : List (Nat × Option String)) : List Nat :=
  (sessions.filter (fun s => apnMatches matching apn s.2 || apn.isNone)).map Prod.fst

theorem linkTdfSessions_noApn (m : String → String → Bool) (s : List (Nat × Option String)) :
    linkTdfSessions m none s = s.map Prod.fst := by
  simp [linkTdfSessions, List.filter_eq_self.mpr]

end FiveGLean.TS29212
