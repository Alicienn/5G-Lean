/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Slicing.Nsac
import FiveGLean.TS23502.Nsac

/-!
# TS 23.502: UDR, UDSF, NSACF, UPF and other NF services (clauses 5.2.12 to 5.2.29)

The optional information of the service operations as catalogues, and the rules
those operations impose as executable functions.
-/

namespace FiveGLean.TS23502.OtherServices

open FiveGLean.Spec
open FiveGLean.TS23501.Slicing (Access)
open FiveGLean.TS23501.Slicing.Nsac (UeCounter SessionCounter)
open FiveGLean.TS23502.Nsac (Result)

/-- The UDR data sets are extensible: new and operator specific identifiers can be added. -/
@[req "REQ-23502-5.2.12.1-001" "REQ-23502-5.2.12.1-002" "REQ-23502-5.2.12.1-003"]
def dataSets (extensions : List String) : List String :=
  ["Subscription Data", "Policy Data", "Application data", "Data for Exposure"] ++ extensions

/-- A query, create or update may also subscribe to changes, and PCFs may subscribe. -/
@[req "REQ-23502-5.2.12.2.1-001" "REQ-23502-5.2.12.2.1-002"]
def implicitSubscribe (subscribers : List Nat) (consumer : Nat) (indicator : Bool) : List Nat :=
  if indicator && !subscribers.contains consumer then subscribers ++ [consumer] else subscribers

/-- The PCF may implicitly subscribe to suspected stale registrations. -/
@[req "REQ-23502-5.2.13.2.2-001"]
def watchesStale (pcfSubscribes : Bool) (ageLimit age : Nat) : Bool := pcfSubscribes && ageLimit < age

/-- The SUPI may be found from the UE address, DNN and S-NSSAI. -/
@[req "REQ-23502-5.2.13.2.4-001"]
def supiOf (bindings : List ((Nat × Nat × Nat) × Nat)) (key : Nat × Nat × Nat) : Option Nat :=
  (bindings.find? (·.1 == key)).map (·.2)

/-- Any NF may run and search timers in the UDSF and be notified on expiry. -/
@[req "REQ-23502-5.2.14.3.1-001"]
def expired (timers : List (Nat × Nat)) (now : Nat) : List Nat :=
  (timers.filter (·.2 ≤ now)).map (·.1)

/-- The NSACF may return the availability status, the percentage of the maximum number
of UEs registered, for load balancing among NSACFs. -/
@[req "REQ-23502-5.2.21.2.2-001" "REQ-23502-5.2.21.2.2-002"]
def availabilityStatus (maximum current : Nat) : Nat := current * 100 / maximum

/-- Nnsacf_NSAC_NumOfUEsUpdate with the "increase" flag: a UE already counted is not
counted again and is not refused; a new one is added unless the maximum is reached. -/
@[req "REQ-23502-5.2.21.2.2-003"]
def ueAdmission (c : UeCounter) (maximum ue : Nat) (a : Access) : Result × UeCounter :=
  match c.register maximum ue a with
  | some c' => (.notReached, c')
  | none => (.maximumReached, c)

/-- A UE already counted is never refused, even when the slice is full. -/
theorem ueAdmission_counted (c : UeCounter) (m u : Nat) (a : Access) (h : c.has u = true) :
    (ueAdmission c m u a).1 = .notReached := by
  simp [ueAdmission, UeCounter.register, h]

/-- The update keeps the number of UEs within the maximum. -/
theorem ueAdmission_within_max (c : UeCounter) (m u : Nat) (a : Access) (h : c.count ≤ m) :
    (ueAdmission c m u a).2.count ≤ m := by
  unfold ueAdmission
  split
  · rename_i c' hc
    exact FiveGLean.TS23501.Slicing.Nsac.register_within_max hc h
  · exact h

/-- Early Admission Control is activated above a threshold of registered UEs and deactivated below another one. -/
@[req "REQ-23502-5.2.21.2.3-001"]
def eacMode (activate deactivate current : Nat) (on : Bool) : Bool :=
  if activate < current then true else if current < deactivate then false else on

/-- Nnsacf_NSAC_NumOfPDUsUpdate with the "increase" flag, over (UE, PDU Session ID)
pairs: a session already counted (another access of a MA PDU Session) is not counted
again; a new one is added unless the maximum is reached. The result names the access. -/
@[req "REQ-23502-5.2.21.2.4-001" "REQ-23502-5.2.21.2.4-002"]
def sessionAdmission (c : SessionCounter) (maximum : Nat) (session : Nat × Nat)
    (accessTypes : List Access) : (Result × List Access) × SessionCounter :=
  if c.contains session then ((.notReached, accessTypes), c)
  else if c.length < maximum then ((.notReached, accessTypes), session :: c)
  else ((.maximumReached, accessTypes), c)

theorem sessionAdmission_within_max (c : SessionCounter) (m : Nat) (s : Nat × Nat)
    (a : List Access) (h : c.length ≤ m) : (sessionAdmission c m s a).2.length ≤ m := by
  unfold sessionAdmission
  split
  · exact h
  · split
    · simp only [List.length_cons]; omega
    · exact h

/-- A threshold is a number or a percentage of the maximum. -/
@[req "REQ-23502-5.2.21.4.2-001"]
def thresholdValue (maximum : Nat) : Nat ⊕ Nat → Nat
  | .inl n => n
  | .inr percent => maximum * percent / 100

/-- The current number of UEs may be reported as those with at least one PDU Session. -/
@[req "REQ-23502-5.2.21.4.4-001"]
def reportedUes (ues : List Nat) (onlyWithSession : Bool) : Nat :=
  if onlyWithSession then (ues.filter (0 < ·)).length else ues.length

/-- QoS monitoring event of the UPF. -/
@[req "REQ-23502-5.2.26.2.1-001" "REQ-23502-5.2.26.2.1-002" "REQ-23502-5.2.26.2.1-003"
  "REQ-23502-5.2.26.2.1-004"]
def qosMonitoringEvent : List String :=
  ["uplinkDelay", "downlinkDelay", "roundTripDelay", "defaultQosRuleFlow"]

/-- Usage measure events per session, matching an event filter. -/
@[req "REQ-23502-5.2.26.2.1-005" "REQ-23502-5.2.26.2.1-006" "REQ-23502-5.2.26.2.1-007"
  "REQ-23502-5.2.26.2.1-008"]
def usageEventFields : List String :=
  ["usageMeasures", "usageTrends", "eventFilter", "nwdafCollection", "smfSubscription"]

/-- Event filter parameters. -/
@[req "REQ-23502-5.2.26.2.1-009" "REQ-23502-5.2.26.2.1-010" "REQ-23502-5.2.26.2.1-011"
  "REQ-23502-5.2.26.2.1-012"]
def eventFilterFields : List String :=
  ["dnn", "snssai", "applicationIds", "trafficFiltering", "volumeMeasurement",
   "throughputMeasurement"]

/-- Application information and usage trends. -/
@[req "REQ-23502-5.2.26.2.1-013" "REQ-23502-5.2.26.2.1-014" "REQ-23502-5.2.26.2.1-015"
  "REQ-23502-5.2.26.2.1-016"]
def measurementFields : List String :=
  ["urls", "domains", "throughputStatistics"]

/-- Application related measurements need an application identifier or traffic filter; a subscription for any UE is measured per matching session. -/
@[req "REQ-23502-5.2.26.2.1-014" "REQ-23502-5.2.26.2.1-017"]
def measurable (applicationInfo : Bool) (filterGiven : Bool) : Bool := !applicationInfo || filterGiven

/-- An NWDAF targeting any UE chooses the information to collect from the analytics ID; subscription is direct or through the SMF. -/
@[req "REQ-23502-5.2.26.2.1-018" "REQ-23502-5.2.26.2.1-019"]
def subscriptionPath (viaSmf : Bool) : String := if viaSmf then "SMF" else "UPF"

/-- Energy consumption event content. -/
@[req "REQ-23502-5.2.28.2.1-001"]
def energyEvent : List String :=
  ["energyConsumption", "granularity"]

/-- Targets and thresholds of signalling characteristics reports. -/
@[req "REQ-23502-5.2.29.2.1-001" "REQ-23502-5.2.29.2.1-002"]
def signallingTargets : List String :=
  ["nfType", "nfInstance", "nfSet", "nfService", "nfServiceInstance", "transactionThreshold",
   "failureRatio", "timeWindow"]

end FiveGLean.TS23502.OtherServices
