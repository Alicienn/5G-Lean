/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.212 clause 5.5: result codes of the Gx application
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- Permanent failures (clause 5.5.3). -/
inductive PermanentFailure where
  | userUnknown | lateOverlappingRequest | timedOutRequest | initialParameters | triggerEvent
  | pccRuleEvent | bearerNotAuthorized | trafficMappingInfoRejected | conflictingRequest
  | adcRuleEvent | nbifomNotAuthorized
  deriving DecidableEq, Repr

/-- Experimental-Result-Code value. -/
def PermanentFailure.code : PermanentFailure → Nat
  | .userUnknown => 5030 | .lateOverlappingRequest => 5453 | .timedOutRequest => 5454
  | .initialParameters => 5140 | .triggerEvent => 5141 | .pccRuleEvent => 5142
  | .bearerNotAuthorized => 5143 | .trafficMappingInfoRejected => 5144
  | .conflictingRequest => 5147 | .adcRuleEvent => 5148 | .nbifomNotAuthorized => 5149

/-- Transient failures (clause 5.5.4). -/
inductive TransientFailure where
  | pccBearerEvent | anGwFailed | pendingTransaction | ueStatusSuspend
  deriving DecidableEq, Repr

def TransientFailure.code : TransientFailure → Nat
  | .pccBearerEvent => 4141 | .anGwFailed => 4143 | .pendingTransaction => 4144
  | .ueStatusSuspend => 4145

/-- The failure classes of the Diameter base protocol: 4xxx may be retried, 5xxx must not. -/
@[req "REQ-29212-5.5.3-001"]
def mayRetry (code : Nat) : Bool := 4000 ≤ code && code < 5000

theorem permanent_no_retry (e : PermanentFailure) : mayRetry e.code = false := by
  cases e <;> rfl

theorem transient_retry (e : TransientFailure) : mayRetry e.code = true := by
  cases e <;> rfl

/-- The situation the PCRF or PCEF reports. -/
inductive Situation where
  | unknownUser | olderThanSession | timedOutAtOrigin | incompleteInformation
  | incoherentTrigger | ruleInstallFailure | qosExceedsSubscription | tftRejected
  | overlapsNetworkAllocation | adcInstallFailure | nbifomRefused
  deriving DecidableEq, Repr

/-- Permanent code for a situation. -/
@[req "REQ-29212-5.5.3-002" "REQ-29212-5.5.3-003" "REQ-29212-5.5.3-004" "REQ-29212-5.5.3-005"]
def Situation.failure : Situation → PermanentFailure
  | .unknownUser => .userUnknown
  | .olderThanSession => .lateOverlappingRequest
  | .timedOutAtOrigin => .timedOutRequest
  | .incompleteInformation => .initialParameters
  | .incoherentTrigger => .triggerEvent
  | .ruleInstallFailure => .pccRuleEvent
  | .qosExceedsSubscription => .bearerNotAuthorized
  | .tftRejected => .trafficMappingInfoRejected
  | .overlapsNetworkAllocation => .conflictingRequest
  | .adcInstallFailure => .adcRuleEvent
  | .nbifomRefused => .nbifomNotAuthorized

@[req "REQ-29212-5.5.3-006" "REQ-29212-5.5.3-007" "REQ-29212-5.5.3-008" "REQ-29212-5.5.3-010"]
theorem situation_codes_1 :
    Situation.incoherentTrigger.failure.code = 5141 ∧
    Situation.ruleInstallFailure.failure.code = 5142 ∧
    Situation.qosExceedsSubscription.failure.code = 5143 ∧
    Situation.tftRejected.failure.code = 5144 := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-29212-5.5.3-011" "REQ-29212-5.5.3-013" "REQ-29212-5.5.3-015"]
theorem situation_codes_2 :
    Situation.overlapsNetworkAllocation.failure.code = 5147 ∧
    Situation.adcInstallFailure.failure.code = 5148 ∧
    Situation.nbifomRefused.failure.code = 5149 := ⟨rfl, rfl, rfl⟩

/-- On these answers the PCEF refuses the bearer or resource request that caused them. -/
@[req "REQ-29212-5.5.3-009" "REQ-29212-5.5.3-012"]
def pcefRejectsRequest : PermanentFailure → Bool
  | .bearerNotAuthorized | .conflictingRequest => true
  | _ => false

/-- Transient situations. -/
inductive TransientSituation where
  | ruleEnforcementFailed | anGatewayFailed | ongoingTransaction | ueSuspended
  deriving DecidableEq, Repr

@[req "REQ-29212-5.5.4-002" "REQ-29212-5.5.4-003" "REQ-29212-5.5.4-004" "REQ-29212-5.5.4-005"]
def TransientSituation.failure : TransientSituation → TransientFailure
  | .ruleEnforcementFailed => .pccBearerEvent
  | .anGatewayFailed => .anGwFailed
  | .ongoingTransaction => .pendingTransaction
  | .ueSuspended => .ueStatusSuspend

/-- The Vendor-Id of the Experimental-Result is that of 3GPP. -/
@[req "REQ-29212-5.5.1-001"]
def experimentalVendorId : Nat := 10415

/-- An ADC failure answer carries the affected rules with reason and status. -/
structure AdcFailureReport where
  affectedRules : List String
  status : String
  failureCode : Nat
  deriving DecidableEq, Repr

@[req "REQ-29212-5.5.3-014"]
def adcReport (affected : List String) (failureCode : Nat) : AdcFailureReport :=
  ⟨affected, "INACTIVE", failureCode⟩

end FiveGLean.TS29212
