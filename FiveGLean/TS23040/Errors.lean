/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.040: error indications and their mappings (clauses 3.3, 3.4, 10.2 and 11)

The error indications returned to the SC, their permanent or temporary status, the reasons
for absence, and the mappings between MAP errors and RP-Causes.
-/

namespace FiveGLean.TS23040.Errors

open FiveGLean.Spec

/-! ## Errors of mobile terminated transfer (table 1) -/

/-- The error indications the SMS-GMSC can return to the SC. -/
inductive MtError where
  | unknownSubscriber
  | teleserviceNotProvisioned
  | callBarred
  | facilityNotSupported
  | absentSubscriber
  | msBusyForMtSms
  | lowerLayersNotProvisioned
  | errorInMs
  | illegalSubscriber
  | illegalEquipment
  | systemFailure
  | memoryCapacityExceeded
  deriving DecidableEq, Repr

/-- Whether the mobile is likely to be reachable again: a temporary error means the SC
keeps the message, a permanent one that it discards it. -/
@[req "REQ-23040-3.3.0-001" "REQ-23040-3.3.0-002"]
def permanent : MtError → Bool
  | .unknownSubscriber => true
  | .teleserviceNotProvisioned => true
  | .illegalSubscriber => true
  | .illegalEquipment => true
  | _ => false

theorem permanent_table :
    [MtError.unknownSubscriber, .teleserviceNotProvisioned, .illegalSubscriber,
      .illegalEquipment].all permanent = true
      ∧ permanent .absentSubscriber = false ∧ permanent .memoryCapacityExceeded = false := by
  decide

/-- What the SC does with a message after an error. -/
inductive ScAction where
  | keepForLater
  | discard
  deriving DecidableEq, Repr

@[req "REQ-23040-3.3.2-002" "REQ-23040-3.3.1-001"]
def scAction (e : MtError) : ScAction := if permanent e then .discard else .keepForLater

/-- The reason values sent with "Absent subscriber" (table 1a). -/
inductive AbsentReason where
  | noPagingResponseMsc
  | imsiDetached
  | roamingRestriction
  | deregisteredNonGprs
  | purgedNonGprs
  | noPagingResponseSgsn
  | gprsDetached
  | deregisteredGprs
  | purgedGprs
  | unidentifiedViaMsc
  | unidentifiedViaSgsn
  | deregisteredIms
  | noResponseIpSmGw
  | temporarilyUnavailable
  deriving DecidableEq, Repr

def AbsentReason.value : AbsentReason → Nat
  | .noPagingResponseMsc => 0
  | .imsiDetached => 1
  | .roamingRestriction => 2
  | .deregisteredNonGprs => 3
  | .purgedNonGprs => 4
  | .noPagingResponseSgsn => 5
  | .gprsDetached => 6
  | .deregisteredGprs => 7
  | .purgedGprs => 8
  | .unidentifiedViaMsc => 9
  | .unidentifiedViaSgsn => 10
  | .deregisteredIms => 11
  | .noResponseIpSmGw => 12
  | .temporarilyUnavailable => 13

/-- The value is an octet, values above 13 being reserved. -/
def AbsentReason.ofValue : Nat → Option AbsentReason
  | 0 => some .noPagingResponseMsc
  | 1 => some .imsiDetached
  | 2 => some .roamingRestriction
  | 3 => some .deregisteredNonGprs
  | 4 => some .purgedNonGprs
  | 5 => some .noPagingResponseSgsn
  | 6 => some .gprsDetached
  | 7 => some .deregisteredGprs
  | 8 => some .purgedGprs
  | 9 => some .unidentifiedViaMsc
  | 10 => some .unidentifiedViaSgsn
  | 11 => some .deregisteredIms
  | 12 => some .noResponseIpSmGw
  | 13 => some .temporarilyUnavailable
  | _ => none

theorem AbsentReason.ofValue_value (r : AbsentReason) : AbsentReason.ofValue r.value = some r := by
  cases r <;> rfl

/-- A diagnostic TPDU from the mobile is optional; when sent, the network must carry it to
the SC, which must accept it. -/
@[req "REQ-23040-3.3.2-001" "REQ-23040-3.3.2-003" "REQ-23040-3.3.2-004"
  "REQ-23040-3.3.0-003"]
def forwardDiagnostic {α : Type} (error : MtError) (diagnostic : Option α) :
    MtError × Option α :=
  (error, diagnostic)

theorem forwardDiagnostic_transparent {α : Type} (e : MtError) (d : Option α) :
    (forwardDiagnostic e d).2 = d := rfl

/-! ## RP-Causes and MAP errors (clause 11) -/

/-- The MAP errors of the operations involved. -/
inductive MapError where
  | dataMissing
  | unexpectedDataValue
  | unknownSubscriber
  | facilityNotSupported
  | systemFailure
  | teleserviceNotProvisioned
  | callBarredBarring
  | callBarredOperator
  | absentSubscriberSm
  | unknownSc
  | scCongestion
  | invalidSmeAddress
  | subscriberNotScSubscriber
  | memoryCapacityExceeded
  | equipmentProtocolError
  | equipmentNotSmEquipped
  | absentSubscriber
  deriving DecidableEq, Repr

/-- The failure reported by the MSC, SGSN or IP-SM-GW for a mobile terminated delivery. -/
inductive RadioFailure where
  /-- RP-ERROR from the mobile with this cause. -/
  | rpError (cause : Nat)
  | lowerLayer
  | noSmCapability
  | timeout
  | sipTransactionTimeout
  | sipTransportError
  deriving DecidableEq, Repr

/-- The MAP return error of ForwardShortMessage (clause 11.1). -/
@[req "REQ-23040-11.1-001"]
def mapErrorOfRadio : RadioFailure → MapError
  | .rpError 22 => .memoryCapacityExceeded
  | .rpError _ => .equipmentProtocolError
  | .lowerLayer => .equipmentProtocolError
  | .noSmCapability => .equipmentNotSmEquipped
  | .timeout => .equipmentProtocolError
  | .sipTransactionTimeout => .absentSubscriber
  | .sipTransportError => .equipmentProtocolError

/-- RP-Cause for an error of "ReadyForSM" (memory available notification). -/
@[req "REQ-23040-11.2-001"]
def causeOfReadyForSm : MapError → Nat
  | .unknownSubscriber => 30
  | .facilityNotSupported => 69
  | _ => 38

/-- RP-Cause for an error of "sendInfoForMO-SMS"; this operation is not used by the
SGSN. -/
@[req "REQ-23040-11.3-001"]
def causeOfSendInfo : MapError → Nat
  | .teleserviceNotProvisioned => 50
  | .callBarredBarring => 10
  | .callBarredOperator => 8
  | _ => 38

/-- RP-Cause for a failure of "forwardShortMessage" towards the SC; local and lower layer
failures give cause 38. -/
@[req "REQ-23040-11.3-002" "REQ-23040-3.4.1-001"]
def causeOfForward : MapError → Nat
  | .facilityNotSupported => 69
  | .unknownSc => 1
  | .scCongestion => 42
  | .invalidSmeAddress => 21
  | .subscriberNotScSubscriber => 28
  | _ => 38

theorem causeOfForward_table :
    causeOfForward .unknownSc = 1 ∧ causeOfForward .scCongestion = 42
      ∧ causeOfForward .systemFailure = 38 ∧ causeOfForward .facilityNotSupported = 69
      ∧ causeOfForward .invalidSmeAddress = 21
      ∧ causeOfForward .subscriberNotScSubscriber = 28 := by
  decide

/-! ## Errors of the HLR interrogation (clause 10.2) -/

/-- The error the SMS-IWMSC returns to the MSC or SGSN after a failure of
"sendRoutingInfoForShortMsg". -/
@[req "REQ-23040-10.2-002"]
def forwardErrorOfRouting : MapError → MapError
  | .dataMissing => .systemFailure
  | .unexpectedDataValue => .systemFailure
  | .systemFailure => .systemFailure
  | _ => .invalidSmeAddress

/-- An informSC message is ignored by the SMS-IWMSC. -/
@[req "REQ-23040-10.2-001"]
def iwmscHandlesInformSc : Bool := false

/-! ## Errors of mobile originated transfer (clause 3.4) -/

/-- What the mobile gets back: the cause from the MSC or SGSN, and the diagnostic TPDU of
the SC when there is one. -/
@[req "REQ-23040-3.4-001" "REQ-23040-3.4-002" "REQ-23040-3.4.2-001"
  "REQ-23040-3.4.2-002"]
def moFailure {α : Type} (e : MapError) (diagnostic : Option α) : Nat × Option α :=
  (causeOfForward e, diagnostic)

/-- The diagnostic TPDU is optional at the SC but, when sent, carried to the mobile. -/
@[req "REQ-23040-3.4.2-003" "REQ-23040-3.4.2-004"]
theorem moFailure_diagnostic {α : Type} (e : MapError) (d : Option α) :
    (moFailure e d).2 = d := rfl

end FiveGLean.TS23040.Errors
