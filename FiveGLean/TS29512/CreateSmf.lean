/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.CreateAtsss
import FiveGLean.TS29512.CreateFeatures

/-!
# TS 29.512 clause 4.2.2: the NF service consumer (SMF) of the Create operation
-/

namespace FiveGLean.TS29512

/-- Forwarding of the origination time stamp received with the SM context
request, when the SMF handles late arriving requests and the operator enables
the procedure. -/
@[req "REQ-29512-4.2.2.2-040" "REQ-29512-4.2.2.2-041"]
def forwardedTimestamp (handlesLate operatorEnabled : Bool) (ts : Option Nat) : Option Nat :=
  if handlesLate && operatorEnabled then ts else none

/-- The POST request sent by the SMF, with its optional custom header. -/
structure CreateRequest where
  header : Option Nat
  body : SmPolicyContextData
  deriving DecidableEq, Repr

/-- What the SMF adds to the common content according to the procedures of
clauses 4.2.2.3 to 4.2.2.21. -/
structure SmfProcedureInfo where
  defaultMethod : Option ChargingMethod := none
  ueAtsss : UeAtsss := {}
  dnnAtsss : DnnAtsss := {}
  ueMaRequest : Bool := false
  ueMaUpgradeAllowed : Bool := false
  maAllowed : Bool := false
  psDataOffActive : Bool := false
  chargingId : Option Nat := none
  chargingEntity : Option String := none
  gpsi : Option String := none
  onboardingProvisioning : Bool := false
  provisioningServers : List PvsInfo := []

/-- The complete "SmPolicyContextData" of the SMF. -/
def composeContext (f : Features) (pcfStringId : Option Bool) (i : SmfSessionInfo)
    (p : SmfProcedureInfo) : SmPolicyContextData :=
  addGpsi p.gpsi <|
  addOnboarding f p.onboardingProvisioning p.provisioningServers <|
  addAccessCharging
    (p.chargingId.bind (smfAccNetChId (f.has "AccNetChargId_String") pcfStringId))
    p.chargingEntity <|
  addPsDataOff f p.psDataOffActive <|
  addAtsss f (atsssCapability f p.ueAtsss p.dnnAtsss)
    (maPduIndication p.ueMaRequest p.ueMaUpgradeAllowed p.maAllowed) <|
  addSmfDefaultMethod p.defaultMethod (buildContext f i)

/-- Reaction of the SMF to a CreateSMContext request: no interaction with the PCF
when requested so, otherwise the Create request. -/
@[req "REQ-29512-4.2.2.2-001" "REQ-29512-4.2.2.2-002"]
def smfOnCreateSmContext (noPcfInteraction handlesLate operatorEnabled : Bool)
    (f : Features) (pcfStringId : Option Bool) (i : SmfSessionInfo) (p : SmfProcedureInfo)
    (header : Option Nat) : Option CreateRequest :=
  if noPcfInteraction then none
  else some { header := forwardedTimestamp handlesLate operatorEnabled header,
              body := composeContext f pcfStringId i p }

/-- Configured action of the SMF when the PCF denies the policy context. -/
inductive FailureAction where
  | rejectSession | allowWithLocalPolicy
  deriving DecidableEq, Repr

/-- What the SMF does with the answer of the PCF. -/
inductive SmfOutcome where
  | established (policyUri : String) (decision : SmPolicyDecision)
  | rejected
  | proceedWithLocalPolicy
  | retry (uri : String)
  deriving DecidableEq, Repr

/-- Handling of the Create response by the SMF. -/
@[req "REQ-29512-4.2.2.2-026" "REQ-29512-4.2.2.2-034" "REQ-29512-4.2.2.2-036"
  "REQ-29512-4.2.2.2-039"]
def smfOnCreateResponse (onDenied : FailureAction) : CreateResponse → SmfOutcome
  | .created uri d => .established uri d
  | .redirect uri => .retry uri
  | .error .policyContextDenied =>
    match onDenied with
    | .rejectSession => .rejected
    | .allowWithLocalPolicy => .proceedWithLocalPolicy
  | .error _ => .rejected

end FiveGLean.TS29512
