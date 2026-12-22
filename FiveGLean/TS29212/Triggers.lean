/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Enums

/-!
# TS 29.212 clause 5.3.7: the event triggers

The value of each event trigger, the AVPs which travel with its report and whether the PCEF
reports it without being asked. Values 8, 9, 10, 38 and 41 are obsolete.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- `Event-Trigger` (AVP 1006). It is sent by the PCRF to subscribe to a re-request of the
rules, and by the PCEF to say what happened. -/
@[req "REQ-29212-5.3.7-001" "REQ-29212-5.3.7-003"]
inductive Trigger where
  | sgsnChange
  | qosChange
  | ratChange
  | tftChange
  | plmnChange
  | lossOfBearer
  | recoveryOfBearer
  | ipCanChange
  | qosChangeExceedingAuthorization
  | raiChange
  | userLocationChange
  | noEventTriggers
  | outOfCredit
  | reallocationOfCredit
  | revalidationTimeout
  | ueIpAddressAllocate
  | ueIpAddressRelease
  | defaultEpsBearerQosChange
  | anGwChange
  | successfulResourceAllocation
  | resourceModificationRequest
  | pgwTraceControl
  | ueTimeZoneChange
  | taiChange
  | ecgiChange
  | chargingCorrelationExchange
  | apnAmbrModificationFailure
  | userCsgInformationChange
  | usageReport
  | defaultQosModificationFailure
  | csgHybridSubscribedChange
  | csgHybridUnsubscribedChange
  | routingRuleChange
  | applicationStart
  | applicationStop
  | csToPsHandover
  | ueLocalIpAddressChange
  | henbLocalIpAddressChange
  | accessNetworkInfoReport
  | creditManagementSessionFailure
  | defaultQosChange
  | presenceAreaChange
  | additionOfAccess
  | removalOfAccess
  | unavailabilityOfAccess
  | availabilityOfAccess
  | resourceRelease
  | enodebChange
  | psDataOffChange
  | ueStatusResume
  | successfulQosUpdate
  deriving DecidableEq, Repr

/-- Wire value. -/
def Trigger.code : Trigger → Nat
  | .sgsnChange => 0
  | .qosChange => 1
  | .ratChange => 2
  | .tftChange => 3
  | .plmnChange => 4
  | .lossOfBearer => 5
  | .recoveryOfBearer => 6
  | .ipCanChange => 7
  | .qosChangeExceedingAuthorization => 11
  | .raiChange => 12
  | .userLocationChange => 13
  | .noEventTriggers => 14
  | .outOfCredit => 15
  | .reallocationOfCredit => 16
  | .revalidationTimeout => 17
  | .ueIpAddressAllocate => 18
  | .ueIpAddressRelease => 19
  | .defaultEpsBearerQosChange => 20
  | .anGwChange => 21
  | .successfulResourceAllocation => 22
  | .resourceModificationRequest => 23
  | .pgwTraceControl => 24
  | .ueTimeZoneChange => 25
  | .taiChange => 26
  | .ecgiChange => 27
  | .chargingCorrelationExchange => 28
  | .apnAmbrModificationFailure => 29
  | .userCsgInformationChange => 30
  | .usageReport => 33
  | .defaultQosModificationFailure => 34
  | .csgHybridSubscribedChange => 35
  | .csgHybridUnsubscribedChange => 36
  | .routingRuleChange => 37
  | .applicationStart => 39
  | .applicationStop => 40
  | .csToPsHandover => 42
  | .ueLocalIpAddressChange => 43
  | .henbLocalIpAddressChange => 44
  | .accessNetworkInfoReport => 45
  | .creditManagementSessionFailure => 46
  | .defaultQosChange => 47
  | .presenceAreaChange => 48
  | .additionOfAccess => 49
  | .removalOfAccess => 50
  | .unavailabilityOfAccess => 51
  | .availabilityOfAccess => 52
  | .resourceRelease => 53
  | .enodebChange => 54
  | .psDataOffChange => 55
  | .ueStatusResume => 56
  | .successfulQosUpdate => 57

/-- Decoder of the wire value. -/
def Trigger.ofCode (n : Nat) : Option Trigger :=
  [.sgsnChange, .qosChange, .ratChange, .tftChange, .plmnChange, .lossOfBearer, .recoveryOfBearer, .ipCanChange, .qosChangeExceedingAuthorization, .raiChange, .userLocationChange, .noEventTriggers, .outOfCredit, .reallocationOfCredit, .revalidationTimeout, .ueIpAddressAllocate, .ueIpAddressRelease, .defaultEpsBearerQosChange, .anGwChange, .successfulResourceAllocation, .resourceModificationRequest, .pgwTraceControl, .ueTimeZoneChange, .taiChange, .ecgiChange, .chargingCorrelationExchange, .apnAmbrModificationFailure, .userCsgInformationChange, .usageReport, .defaultQosModificationFailure, .csgHybridSubscribedChange, .csgHybridUnsubscribedChange, .routingRuleChange, .applicationStart, .applicationStop, .csToPsHandover, .ueLocalIpAddressChange, .henbLocalIpAddressChange, .accessNetworkInfoReport, .creditManagementSessionFailure, .defaultQosChange, .presenceAreaChange, .additionOfAccess, .removalOfAccess, .unavailabilityOfAccess, .availabilityOfAccess, .resourceRelease, .enodebChange, .psDataOffChange, .ueStatusResume, .successfulQosUpdate].find? (fun x => x.code == n)

theorem Trigger.ofCode_code (x : Trigger) : Trigger.ofCode x.code = some x := by
  cases x <;> rfl

/-- The obsolete values are not decoded. -/
@[req "REQ-29212-5.3.7-004"]
theorem Trigger.obsolete :
    [8, 9, 10, 38, 41].map Trigger.ofCode = [none, none, none, none, none] := rfl

/-- The AVPs sent with the report of a trigger, as far as they apply. -/
def Trigger.avps : Trigger → List String
  | .sgsnChange => ["3GPP-SGSN-Address"]
  | .qosChange => ["Bearer-Identifier"]
  | .ratChange => ["RAT-Type", "AN-Trusted"]
  | .tftChange => ["Bearer-Identifier", "TFT-Packet-Filter-Information"]
  | .plmnChange => ["3GPP-SGSN-MCC-MNC"]
  | .lossOfBearer => ["Charging-Rule-Report", "Bearer-Identifier"]
  | .recoveryOfBearer => ["Charging-Rule-Report", "Bearer-Identifier"]
  | .ipCanChange => ["IP-CAN-Type", "RAT-Type", "AN-Trusted", "AN-GW-Address"]
  | .qosChangeExceedingAuthorization => ["Bearer-Identifier"]
  | .raiChange => ["RAI"]
  | .userLocationChange => ["3GPP-User-Location-Info"]
  | .noEventTriggers => []
  | .outOfCredit => ["Charging-Rule-Report"]
  | .reallocationOfCredit => ["Charging-Rule-Report"]
  | .revalidationTimeout => []
  | .ueIpAddressAllocate => ["Framed-IP-Address"]
  | .ueIpAddressRelease => ["Framed-IP-Address"]
  | .defaultEpsBearerQosChange => ["Default-EPS-Bearer-QoS"]
  | .anGwChange => ["AN-GW-Address"]
  | .successfulResourceAllocation => ["Charging-Rule-Report", "Content-Version"]
  | .resourceModificationRequest => ["Packet-Filter-Operation", "Packet-Filter-Information"]
  | .pgwTraceControl => []
  | .ueTimeZoneChange => ["3GPP-MS-TimeZone"]
  | .taiChange => ["3GPP-User-Location-Info"]
  | .ecgiChange => ["3GPP-User-Location-Info"]
  | .chargingCorrelationExchange => ["Access-Network-Charging-Identifier-Gx"]
  | .apnAmbrModificationFailure => ["QoS-Information"]
  | .userCsgInformationChange => ["User-CSG-Information"]
  | .usageReport => ["Usage-Monitoring-Information", "Monitoring-Key", "Used-Service-Unit"]
  | .defaultQosModificationFailure => ["Default-EPS-Bearer-QoS"]
  | .csgHybridSubscribedChange => ["User-CSG-Information"]
  | .csgHybridUnsubscribedChange => ["User-CSG-Information"]
  | .routingRuleChange => ["Routing-Rule-Definition"]
  | .applicationStart => ["Application-Detection-Information", "TDF-Application-Identifier"]
  | .applicationStop => ["Application-Detection-Information"]
  | .csToPsHandover => []
  | .ueLocalIpAddressChange => ["UE-Local-IP-Address", "UDP-Source-Port"]
  | .henbLocalIpAddressChange => ["HeNB-Local-IP-Address", "UDP-Source-Port"]
  | .accessNetworkInfoReport => []
  | .creditManagementSessionFailure => ["Credit-Management-Status"]
  | .defaultQosChange => ["Default-QoS-Information"]
  | .presenceAreaChange => ["Presence-Reporting-Area-Information", "Presence-Reporting-Area-Identifier", "Presence-Reporting-Area-Status"]
  | .additionOfAccess => ["IP-CAN-Type", "RAT-Type", "Routing-Rule-Install"]
  | .removalOfAccess => ["IP-CAN-Type", "Charging-Rule-Report"]
  | .unavailabilityOfAccess => ["IP-CAN-Type", "Access-Availability-Change-Reason"]
  | .availabilityOfAccess => ["IP-CAN-Type", "Access-Availability-Change-Reason"]
  | .resourceRelease => ["Charging-Rule-Report", "RAN-NAS-Release-Cause"]
  | .enodebChange => ["3GPP-User-Location-Info"]
  | .psDataOffChange => ["3GPP-PS-Data-Off-Status"]
  | .ueStatusResume => []
  | .successfulQosUpdate => []

/-- Triggers reported even when the PCRF did not provision them. -/
def Trigger.alwaysReported : Trigger → Bool
  | .ueIpAddressAllocate | .ueIpAddressRelease | .defaultEpsBearerQosChange | .resourceModificationRequest => true
  | _ => false

@[req "REQ-29212-5.3.7-005" "REQ-29212-5.3.7-006"]
theorem Trigger.sgsnChange_spec :
    Trigger.sgsnChange.code = 0 ∧ Trigger.sgsnChange.avps = ["3GPP-SGSN-Address"] ∧
      Trigger.sgsnChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-007" "REQ-29212-5.3.7-008" "REQ-29212-5.3.7-009"]
theorem Trigger.qosChange_spec :
    Trigger.qosChange.code = 1 ∧ Trigger.qosChange.avps = ["Bearer-Identifier"] ∧
      Trigger.qosChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-010" "REQ-29212-5.3.7-011"]
theorem Trigger.ratChange_spec :
    Trigger.ratChange.code = 2 ∧ Trigger.ratChange.avps = ["RAT-Type", "AN-Trusted"] ∧
      Trigger.ratChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-012" "REQ-29212-5.3.7-013" "REQ-29212-5.3.7-014" "REQ-29212-5.3.7-015"]
theorem Trigger.tftChange_spec :
    Trigger.tftChange.code = 3 ∧ Trigger.tftChange.avps = ["Bearer-Identifier", "TFT-Packet-Filter-Information"] ∧
      Trigger.tftChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-016" "REQ-29212-5.3.7-017"]
theorem Trigger.plmnChange_spec :
    Trigger.plmnChange.code = 4 ∧ Trigger.plmnChange.avps = ["3GPP-SGSN-MCC-MNC"] ∧
      Trigger.plmnChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-018" "REQ-29212-5.3.7-019" "REQ-29212-5.3.7-020"]
theorem Trigger.lossOfBearer_spec :
    Trigger.lossOfBearer.code = 5 ∧ Trigger.lossOfBearer.avps = ["Charging-Rule-Report", "Bearer-Identifier"] ∧
      Trigger.lossOfBearer.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-021" "REQ-29212-5.3.7-022" "REQ-29212-5.3.7-023"]
theorem Trigger.recoveryOfBearer_spec :
    Trigger.recoveryOfBearer.code = 6 ∧ Trigger.recoveryOfBearer.avps = ["Charging-Rule-Report", "Bearer-Identifier"] ∧
      Trigger.recoveryOfBearer.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-024" "REQ-29212-5.3.7-025" "REQ-29212-5.3.7-026"]
theorem Trigger.ipCanChange_spec :
    Trigger.ipCanChange.code = 7 ∧ Trigger.ipCanChange.avps = ["IP-CAN-Type", "RAT-Type", "AN-Trusted", "AN-GW-Address"] ∧
      Trigger.ipCanChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-027" "REQ-29212-5.3.7-028"]
theorem Trigger.qosChangeExceedingAuthorization_spec :
    Trigger.qosChangeExceedingAuthorization.code = 11 ∧ Trigger.qosChangeExceedingAuthorization.avps = ["Bearer-Identifier"] ∧
      Trigger.qosChangeExceedingAuthorization.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-029" "REQ-29212-5.3.7-030" "REQ-29212-5.3.7-031"]
theorem Trigger.raiChange_spec :
    Trigger.raiChange.code = 12 ∧ Trigger.raiChange.avps = ["RAI"] ∧
      Trigger.raiChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-032" "REQ-29212-5.3.7-033" "REQ-29212-5.3.7-034"]
theorem Trigger.userLocationChange_spec :
    Trigger.userLocationChange.code = 13 ∧ Trigger.userLocationChange.avps = ["3GPP-User-Location-Info"] ∧
      Trigger.userLocationChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-035"]
theorem Trigger.noEventTriggers_spec :
    Trigger.noEventTriggers.code = 14 ∧ Trigger.noEventTriggers.avps = [] ∧
      Trigger.noEventTriggers.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-036"]
theorem Trigger.outOfCredit_spec :
    Trigger.outOfCredit.code = 15 ∧ Trigger.outOfCredit.avps = ["Charging-Rule-Report"] ∧
      Trigger.outOfCredit.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-037"]
theorem Trigger.reallocationOfCredit_spec :
    Trigger.reallocationOfCredit.code = 16 ∧ Trigger.reallocationOfCredit.avps = ["Charging-Rule-Report"] ∧
      Trigger.reallocationOfCredit.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-038"]
theorem Trigger.revalidationTimeout_spec :
    Trigger.revalidationTimeout.code = 17 ∧ Trigger.revalidationTimeout.avps = [] ∧
      Trigger.revalidationTimeout.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-039" "REQ-29212-5.3.7-040"]
theorem Trigger.ueIpAddressAllocate_spec :
    Trigger.ueIpAddressAllocate.code = 18 ∧ Trigger.ueIpAddressAllocate.avps = ["Framed-IP-Address"] ∧
      Trigger.ueIpAddressAllocate.alwaysReported = true := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-041" "REQ-29212-5.3.7-042"]
theorem Trigger.ueIpAddressRelease_spec :
    Trigger.ueIpAddressRelease.code = 19 ∧ Trigger.ueIpAddressRelease.avps = ["Framed-IP-Address"] ∧
      Trigger.ueIpAddressRelease.alwaysReported = true := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-043" "REQ-29212-5.3.7-044" "REQ-29212-5.3.7-045"]
theorem Trigger.defaultEpsBearerQosChange_spec :
    Trigger.defaultEpsBearerQosChange.code = 20 ∧ Trigger.defaultEpsBearerQosChange.avps = ["Default-EPS-Bearer-QoS"] ∧
      Trigger.defaultEpsBearerQosChange.alwaysReported = true := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-046" "REQ-29212-5.3.7-047"]
theorem Trigger.anGwChange_spec :
    Trigger.anGwChange.code = 21 ∧ Trigger.anGwChange.avps = ["AN-GW-Address"] ∧
      Trigger.anGwChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-048" "REQ-29212-5.3.7-049"]
theorem Trigger.successfulResourceAllocation_spec :
    Trigger.successfulResourceAllocation.code = 22 ∧ Trigger.successfulResourceAllocation.avps = ["Charging-Rule-Report", "Content-Version"] ∧
      Trigger.successfulResourceAllocation.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-050" "REQ-29212-5.3.7-051" "REQ-29212-5.3.7-052"]
theorem Trigger.resourceModificationRequest_spec :
    Trigger.resourceModificationRequest.code = 23 ∧ Trigger.resourceModificationRequest.avps = ["Packet-Filter-Operation", "Packet-Filter-Information"] ∧
      Trigger.resourceModificationRequest.alwaysReported = true := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-053" "REQ-29212-5.3.7-054"]
theorem Trigger.ueTimeZoneChange_spec :
    Trigger.ueTimeZoneChange.code = 25 ∧ Trigger.ueTimeZoneChange.avps = ["3GPP-MS-TimeZone"] ∧
      Trigger.ueTimeZoneChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-055" "REQ-29212-5.3.7-056" "REQ-29212-5.3.7-057"]
theorem Trigger.taiChange_spec :
    Trigger.taiChange.code = 26 ∧ Trigger.taiChange.avps = ["3GPP-User-Location-Info"] ∧
      Trigger.taiChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-058" "REQ-29212-5.3.7-059" "REQ-29212-5.3.7-060"]
theorem Trigger.ecgiChange_spec :
    Trigger.ecgiChange.code = 27 ∧ Trigger.ecgiChange.avps = ["3GPP-User-Location-Info"] ∧
      Trigger.ecgiChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-061" "REQ-29212-5.3.7-062"]
theorem Trigger.chargingCorrelationExchange_spec :
    Trigger.chargingCorrelationExchange.code = 28 ∧ Trigger.chargingCorrelationExchange.avps = ["Access-Network-Charging-Identifier-Gx"] ∧
      Trigger.chargingCorrelationExchange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-063" "REQ-29212-5.3.7-064"]
theorem Trigger.apnAmbrModificationFailure_spec :
    Trigger.apnAmbrModificationFailure.code = 29 ∧ Trigger.apnAmbrModificationFailure.avps = ["QoS-Information"] ∧
      Trigger.apnAmbrModificationFailure.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-065" "REQ-29212-5.3.7-066"]
theorem Trigger.userCsgInformationChange_spec :
    Trigger.userCsgInformationChange.code = 30 ∧ Trigger.userCsgInformationChange.avps = ["User-CSG-Information"] ∧
      Trigger.userCsgInformationChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-067" "REQ-29212-5.3.7-068"]
theorem Trigger.usageReport_spec :
    Trigger.usageReport.code = 33 ∧ Trigger.usageReport.avps = ["Usage-Monitoring-Information", "Monitoring-Key", "Used-Service-Unit"] ∧
      Trigger.usageReport.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-069" "REQ-29212-5.3.7-070"]
theorem Trigger.defaultQosModificationFailure_spec :
    Trigger.defaultQosModificationFailure.code = 34 ∧ Trigger.defaultQosModificationFailure.avps = ["Default-EPS-Bearer-QoS"] ∧
      Trigger.defaultQosModificationFailure.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-071" "REQ-29212-5.3.7-072"]
theorem Trigger.csgHybridSubscribedChange_spec :
    Trigger.csgHybridSubscribedChange.code = 35 ∧ Trigger.csgHybridSubscribedChange.avps = ["User-CSG-Information"] ∧
      Trigger.csgHybridSubscribedChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-073" "REQ-29212-5.3.7-074"]
theorem Trigger.csgHybridUnsubscribedChange_spec :
    Trigger.csgHybridUnsubscribedChange.code = 36 ∧ Trigger.csgHybridUnsubscribedChange.avps = ["User-CSG-Information"] ∧
      Trigger.csgHybridUnsubscribedChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-075"]
theorem Trigger.routingRuleChange_spec :
    Trigger.routingRuleChange.code = 37 ∧ Trigger.routingRuleChange.avps = ["Routing-Rule-Definition"] ∧
      Trigger.routingRuleChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-076" "REQ-29212-5.3.7-077"]
theorem Trigger.applicationStart_spec :
    Trigger.applicationStart.code = 39 ∧ Trigger.applicationStart.avps = ["Application-Detection-Information", "TDF-Application-Identifier"] ∧
      Trigger.applicationStart.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-078" "REQ-29212-5.3.7-079"]
theorem Trigger.applicationStop_spec :
    Trigger.applicationStop.code = 40 ∧ Trigger.applicationStop.avps = ["Application-Detection-Information"] ∧
      Trigger.applicationStop.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-080"]
theorem Trigger.csToPsHandover_spec :
    Trigger.csToPsHandover.code = 42 ∧ Trigger.csToPsHandover.avps = [] ∧
      Trigger.csToPsHandover.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-081"]
theorem Trigger.ueLocalIpAddressChange_spec :
    Trigger.ueLocalIpAddressChange.code = 43 ∧ Trigger.ueLocalIpAddressChange.avps = ["UE-Local-IP-Address", "UDP-Source-Port"] ∧
      Trigger.ueLocalIpAddressChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-082"]
theorem Trigger.henbLocalIpAddressChange_spec :
    Trigger.henbLocalIpAddressChange.code = 44 ∧ Trigger.henbLocalIpAddressChange.avps = ["HeNB-Local-IP-Address", "UDP-Source-Port"] ∧
      Trigger.henbLocalIpAddressChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-083" "REQ-29212-5.3.7-084" "REQ-29212-5.3.7-085"]
theorem Trigger.accessNetworkInfoReport_spec :
    Trigger.accessNetworkInfoReport.code = 45 ∧ Trigger.accessNetworkInfoReport.avps = [] ∧
      Trigger.accessNetworkInfoReport.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-086"]
theorem Trigger.creditManagementSessionFailure_spec :
    Trigger.creditManagementSessionFailure.code = 46 ∧ Trigger.creditManagementSessionFailure.avps = ["Credit-Management-Status"] ∧
      Trigger.creditManagementSessionFailure.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-087" "REQ-29212-5.3.7-088"]
theorem Trigger.defaultQosChange_spec :
    Trigger.defaultQosChange.code = 47 ∧ Trigger.defaultQosChange.avps = ["Default-QoS-Information"] ∧
      Trigger.defaultQosChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-089" "REQ-29212-5.3.7-090"]
theorem Trigger.presenceAreaChange_spec :
    Trigger.presenceAreaChange.code = 48 ∧ Trigger.presenceAreaChange.avps = ["Presence-Reporting-Area-Information", "Presence-Reporting-Area-Identifier", "Presence-Reporting-Area-Status"] ∧
      Trigger.presenceAreaChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-091" "REQ-29212-5.3.7-092"]
theorem Trigger.resourceRelease_spec :
    Trigger.resourceRelease.code = 53 ∧ Trigger.resourceRelease.avps = ["Charging-Rule-Report", "RAN-NAS-Release-Cause"] ∧
      Trigger.resourceRelease.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-093" "REQ-29212-5.3.7-094"]
theorem Trigger.enodebChange_spec :
    Trigger.enodebChange.code = 54 ∧ Trigger.enodebChange.avps = ["3GPP-User-Location-Info"] ∧
      Trigger.enodebChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-095"]
theorem Trigger.psDataOffChange_spec :
    Trigger.psDataOffChange.code = 55 ∧ Trigger.psDataOffChange.avps = ["3GPP-PS-Data-Off-Status"] ∧
      Trigger.psDataOffChange.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-096"]
theorem Trigger.ueStatusResume_spec :
    Trigger.ueStatusResume.code = 56 ∧ Trigger.ueStatusResume.avps = [] ∧
      Trigger.ueStatusResume.alwaysReported = false := ⟨rfl, rfl, rfl⟩

@[req "REQ-29212-5.3.7-097"]
theorem Trigger.successfulQosUpdate_spec :
    Trigger.successfulQosUpdate.code = 57 ∧ Trigger.successfulQosUpdate.avps = [] ∧
      Trigger.successfulQosUpdate.alwaysReported = false := ⟨rfl, rfl, rfl⟩

/-- The PCEF reports an event that was provisioned or is always reported, with the AVPs that
changed and the trigger. -/
def reportTrigger (armed : List Nat) (t : Trigger) : Option (List String) :=
  if t.alwaysReported || armed.contains t.code then some ("Event-Trigger" :: t.avps) else none

/-- On an RAR subscription the PCEF sends the current values in the RAA without
`Event-Trigger`; for the access network information report it sends nothing and follows clause
4.5.22. -/
@[req "REQ-29212-5.3.7-002" "REQ-29212-5.3.7-084" "REQ-29212-5.3.7-085"]
def subscriptionValues (t : Trigger) (current : String → Bool) : List String :=
  if t = .accessNetworkInfoReport then [] else t.avps.filter current

/-- When the location is unknown after a handover, the area code part is sent as `0x0000`. -/
def locationOrUnknown (lac : Option Nat) : Nat := lac.getD 0

theorem locationOrUnknown_unknown : locationOrUnknown none = 0 := rfl

end FiveGLean.TS29212
