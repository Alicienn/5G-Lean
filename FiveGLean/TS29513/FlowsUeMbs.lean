/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29513.Calls
import FiveGLean.TS29513.FlowsPolicy

/-!
# TS 29.513 clauses 5.6 to 5.8: UE policy, MBS policy and URSP enforcement flows
-/

namespace FiveGLean.TS29513.Flows

open FiveGLean.Spec

/-! ### UE policy association, clause 5.6 -/

/-- The cases in which the UE policy association establishment procedure is performed. -/
inductive UeTrigger where
  | initialRegistration | epsTo5gsWithoutAssociation | amfRelocationNewPcf
  | uePolicyContainerForEpsUrsp
  deriving DecidableEq, Repr

@[req "REQ-29513-5.6.1.1-001"]
def establishmentTriggers : List UeTrigger :=
  [.initialRegistration, .epsTo5gsWithoutAssociation, .amfRelocationNewPcf,
    .uePolicyContainerForEpsUrsp]

/-- The UE policy association of a PCF. -/
structure UeCtx where
  features : List String := []
  ueSupportsEpsUrsp : Bool := false
  afInfluencedUrsp : Bool := false
  wantsUdrNotifications : Bool := false
  registeredAtBsf : Bool := false
  deriving Repr

/-- The service parameter data is retrieved when AF influence or the V2X, A2X, ProSe or
ranging features call for it. -/
@[req "REQ-29513-5.6.1.2-001"]
def serviceParameterQuery (c : UeCtx) : List Call :=
  onlyIf ((supports c.features "AfGuideURSP" && c.afInfluencedUrsp) ||
      supports c.features "A2X" || supports c.features "ProSe" ||
      supports c.features "Ranging_SL")
    ⟨.pcf, .udr, "Nudr_DataRepository_Query", .get, "Service Parameter Data"⟩

@[req "REQ-29513-5.6.1.2-002" "REQ-29513-5.6.1.3-002"]
def uePolicySubscribe (c : UeCtx) : List Call :=
  onlyIf c.wantsUdrNotifications
    ⟨.pcf, .udr, "Nudr_DataRepository_Subscribe", .post, "PolicyDataSubscriptions"⟩

/-- The (V-)PCF decides whether and which UE policy is provisioned, and the triggers. -/
@[req "REQ-29513-5.6.1.2-003" "REQ-29513-5.6.1.3-003"]
def uePolicyDecision (current wanted : List String) : List String :=
  wanted.filter fun p => !current.contains p

/-- BSF registration as the PCF of the UE, for ProSe or EPS URSP provisioning, when not already
registered at the AM policy association. -/
@[req "REQ-29513-5.6.1.2-004" "REQ-29513-5.6.1.3-001"]
def ueBsfRegistration (c : UeCtx) : List Call :=
  onlyIf ((supports c.features "ProSe" ||
      (supports c.features "EpsUrsp" && c.ueSupportsEpsUrsp)) && !c.registeredAtBsf)
    ⟨.pcf, .bsf, "Nbsf_Management_Register", .post, "PCF for a UE Bindings"⟩

theorem ueBsfRegistration_once (c : UeCtx) (h : c.registeredAtBsf = true) :
    ueBsfRegistration c = [] := by
  simp [ueBsfRegistration, onlyIf, h]

@[req "REQ-29513-5.6.1.2-005"]
def storeEpsUrspSupport (c : UeCtx) : List Call :=
  onlyIf (supports c.features "EpsUrsp" && c.ueSupportsEpsUrsp)
    ⟨.pcf, .udr, "Nudr_DataRepository_Update", .patch, "UEPolicySet"⟩

/-- The (V-)PCF tells the AMF about trigger changes, forwarded triggers, or the delivery of
ANDSP and WLANSP. -/
@[req "REQ-29513-5.6.2.2.2-001" "REQ-29513-5.6.2.2.3-001"]
def ueUpdateNotify (triggersChanged reportDelivery : Bool) : List Call :=
  onlyIf (triggersChanged || reportDelivery)
    ⟨.vpcf, .amf, "Npcf_UEPolicyControl_UpdateNotify", .post, "{notificationUri}/update"⟩

/-- At termination, the H-PCF deregisters from the BSF when neither an AM nor a UE policy
association remains. -/
@[req "REQ-29513-5.6.3.1.3-001"]
def ueBsfDeregistration (registered amRemains ueRemains : Bool) : List Call :=
  onlyIf (registered && !amRemains && !ueRemains)
    ⟨.hpcf, .bsf, "Nbsf_Management_Deregister", .delete, "PCF for a UE Binding"⟩

@[req "REQ-29513-5.6.3.1.3-002"]
def ueSpendingAtTermination (c : CounterCtx) : List Call := spendingLimitAtTermination c

@[req "REQ-29513-5.6.3.1.2-002" "REQ-29513-5.6.3.1.3-003"]
def ueStoreSpending (slamup store : Bool) : List Call :=
  onlyIf (slamup && store)
    ⟨.pcf, .udr, "Nudr_DataRepository_Update", .patch, "UEPolicySet"⟩

/-- PCF initiated termination of the UE policy: remove the policies (or apply a default
profile) through the AMF or the V-PCF, or keep the association. -/
@[req "REQ-29513-5.6.3.2.2-001" "REQ-29513-5.6.3.2.2-002" "REQ-29513-5.6.3.2.2-003"]
def ueTermination (keepWithDefault : Bool) : List Call :=
  if keepWithDefault then
    [⟨.pcf, .amf, "Npcf_UEPolicyControl_UpdateNotify", .post, "{notificationUri}/update"⟩]
  else
    [⟨.pcf, .amf, "Npcf_UEPolicyControl_UpdateNotify", .post, "{notificationUri}/terminate"⟩]

@[req "REQ-29513-5.6.3.2.3-001" "REQ-29513-5.6.3.2.3-002" "REQ-29513-5.6.3.2.3-003"]
def ueTerminationRoaming (keepWithDefault : Bool) : List Call :=
  if keepWithDefault then
    [⟨.hpcf, .vpcf, "Npcf_UEPolicyControl_UpdateNotify", .post, "{notificationUri}/update"⟩]
  else
    [⟨.hpcf, .vpcf, "Npcf_UEPolicyControl_UpdateNotify", .post,
      "{notificationUri}/terminate"⟩]

/-! ### MBS policy association, clause 5.7 -/

/-- Whether the AF, NEF or MBSF interacts with the PCF is its local decision. -/
@[req "REQ-29513-5.7.2-001" "REQ-29513-5.7.3.1-001" "REQ-29513-5.7.3.2-001"]
def mbsPcfInteraction (localPolicy : Bool) : List Call :=
  onlyIf localPolicy
    ⟨.af, .pcf, "Npcf_MBSPolicyAuthorization_Create", .post, "contexts"⟩

@[req "REQ-29513-5.7.2-002"]
def mbsUdrData (stored : List (Nat × String)) (mbsSessionId : Nat) : Option String :=
  stored.lookup mbsSessionId

/-- After authorization, a PCF that does not yet handle the session registers at the BSF. -/
@[req "REQ-29513-5.7.2-003"]
def mbsBsfRegistration (authorized handling : Bool) : List Call :=
  onlyIf (authorized && !handling)
    ⟨.pcf, .bsf, "Nbsf_Management_Register", .post, "PCF for an MBS Session Bindings"⟩

/-- The data of an MBS policy context update: request triggers and new service information;
with nothing to return the PCF answers "204 No Content". -/
structure MbsUpdate where
  triggers : List String := []
  serviceInfo : Option String := none
  deriving Repr

@[req "REQ-29513-5.7.3.2-003"]
def mbsUpdate (triggers : List String) (info : Option String) : MbsUpdate :=
  ⟨triggers, info⟩

@[req "REQ-29513-5.7.3.2-002"]
def mbsUpdateStatus (answer : Option String) : Nat := if answer.isSome then 200 else 204

/-! ### URSP rule enforcement information, clause 5.8 -/

/-- Forwarding in the non-roaming and home routed cases, and for LBO roaming through the
V-PCF. -/
structure UrspCtx where
  ueSupports : Bool
  featureSupported : Bool
  askedInRule : Bool
  deriving Repr

/-- The (H-)PCF for the UE asks for reporting in URSP rules only for UEs that support it, and
the home or visited SMF then includes the information the UE reports. -/
@[req "REQ-29513-5.8.2-001" "REQ-29513-5.8.3-002"]
def askReporting (ueSupports wanted : Bool) : Bool := ueSupports && wanted

@[req "REQ-29513-5.8.2-002" "REQ-29513-5.8.3-003"]
def smfIncludes (c : UrspCtx) (fromUe : Option String) : Option String :=
  if c.featureSupported then fromUe else none

/-- For LBO roaming the H-PCF sends the "URSP_ENF_INFO" trigger to the V-PCF. -/
@[req "REQ-29513-5.8.3-001"]
def urspEnfTrigger (lbo wanted : Bool) : List String :=
  if lbo && wanted then ["URSP_ENF_INFO"] else []

/-- The PCF for the UE subscribes at the PCF for the PDU session, and then may adjust the URSP
rules from the notifications, according to operator policy. -/
@[req "REQ-29513-5.8.2-003" "REQ-29513-5.8.3-004"]
def urspSubscription (c : UrspCtx) (handlesRuleTraffic : Bool) : List Call :=
  onlyIf (c.featureSupported && handlesRuleTraffic)
    ⟨.pcfForUe, .pcf, "Npcf_PolicyAuthorization_Subscribe", .put, "Events Subscription"⟩

@[req "REQ-29513-5.8.2-004" "REQ-29513-5.8.3-005"]
def adjustUrsp (rules : List String) (enforced : List String) (adjust : String → Bool) :
    List String :=
  rules.filter fun r => enforced.contains r || !adjust r

end FiveGLean.TS29513.Flows
