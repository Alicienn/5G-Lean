/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.General.Semantics

/-!
# Remaining behavioural sentences of clause 8 (TS 38.413)

Six sentences of clause 8 that the procedure groups did not link: what the SMF does with an
additional transport layer information, the service information of a HANDOVER REQUEST, the
QoS flows that fail to resume, the suspend request indication, CAG access and the target gNB
identification. Features that are optional ("if supported") are a parameter `supports`.
-/

namespace FiveGLean.TS38413.General

open FiveGLean.ASN1 FiveGLean.Spec

/-- Erase the named root component of a SEQUENCE value (set it to absent). -/
def Layout.erase (L : Layout) (v : Val) (n : String) : Val :=
  match L, v with
  | .seq root _, .seq comps ext =>
    match root.findIdx? (· == n) with
    | some i => .seq (comps.set i none) ext
    | none => v
  | _, _ => v

/-- 8.3.1.2: the splitting PDU session is used when the NG-RAN node answers with *Additional DL
QoS Flow per TNL Information*. Otherwise the SMF removes the additional transport layer
information it had proposed (`proposed`), if any. -/
@[req "REQ-38413-8.3.1.2-010"]
def smfAdditionalTnlKept {α : Type} (proposed : List α) (responseTransfer : Val) : List α :=
  if (lPDUSessionResourceSetupResponseTransfer.get responseTransfer
      "additionalDLQosFlowPerTNLInformation").isSome then proposed else []

/-- 8.3.6.2: the NG-RAN node takes the *Ranging and Sidelink Positioning Service Information* of a
HANDOVER REQUEST into account, if supported: the value handed to that service. -/
@[req "REQ-38413-8.3.6.2-007"]
def rangingServiceInfo (supports : Bool) (m : NgMsg) : Option Val :=
  if supports && decide (m.ep = .handoverResourceAllocation ∧ m.kind = .initiating) then
    msgGet lHandoverRequest m "SLPositioningRangingServiceInfo"
  else none

/-- 8.3.12.2: the SMF indicates the QoS flows it is not able to admit in the *QoS Flow Failed to
Resume List* of the *UE Context Resume Response Transfer*; `cause` is the (implementation chosen)
cause of the failure. -/
@[req "REQ-38413-8.3.12.2-005"]
def resumeResponseTransfer (requested admitted : List Nat) (cause : Cause) : Val :=
  let failed := requested.filter fun q => !admitted.contains q
  .seq [if failed.isEmpty then none else
          some (.seqOf (failed.map fun (q : Nat) => .seq [some (.int (q : Int)), some cause.toVal, none] [])),
        none] []

/-- The QoS flows reported as failed to resume. -/
def failedToResume (requested admitted : List Nat) : List Nat :=
  requested.filter fun q => !admitted.contains q

theorem resume_list_present_iff (requested admitted : List Nat) (c : Cause) :
    (lUEContextResumeResponseTransfer.get (resumeResponseTransfer requested admitted c)
      "qosFlowFailedToResumeList").isSome = true ↔ failedToResume requested admitted ≠ [] := by
  unfold resumeResponseTransfer failedToResume lUEContextResumeResponseTransfer
  generalize requested.filter (fun q => !admitted.contains q) = f
  cases f <;> simp [Layout.get, List.findIdx?_cons]

theorem failed_not_admitted (requested admitted : List Nat) (q : Nat)
    (h : q ∈ failedToResume requested admitted) : q ∈ requested ∧ q ∉ admitted := by
  simp [failedToResume, List.mem_filter] at h
  exact h

/-- 8.3.12.2: with the *Suspend Request Indication* in the UE CONTEXT RESUME REQUEST, the AMF, if
supported, considers that the NG-RAN node requests an immediate transition to RRC IDLE with
Suspend. -/
@[req "REQ-38413-8.3.12.2-008"]
def immediateSuspendRequested (supports : Bool) (m : NgMsg) : Bool :=
  supports && decide (m.ep = .ueContextResume ∧ m.kind = .initiating) &&
    (msgGet lUEContextResumeRequest m "Suspend-Request-Indication").isSome

/-- The *Allowed PNI-NPN List* carried in the *Mobility Restriction List* of a DOWNLINK NAS
TRANSPORT (alternative 1 of `NPN-MobilityInformation` is the PNI-NPN mobility information). -/
def allowedPniNpnList (m : NgMsg) : Option Val :=
  (msgGet lDownlinkNASTransport m "MobilityRestrictionList").bind fun mrl =>
    (lMobilityRestrictionList.get mrl "NPN-MobilityInformation").bind fun
      | .choice 1 v => lPNI_NPN_MobilityInformation.get v "allowed-PNI-NPI-List"
      | _ => none

/-- 8.6.2.2: roaming or access to CAG cells is only allowed if the *Allowed PNI-NPN List* IE is
contained in the DOWNLINK NAS TRANSPORT message. -/
@[req "REQ-38413-8.6.2.2-009"]
def cagAccessAllowed (m : NgMsg) : Bool :=
  decide (m.ep = .downlinkNASTransport ∧ m.kind = .initiating) && (allowedPniNpnList m).isSome

/-- The *Allowed PNI-NPN List* carried in the *Mobility Restriction List* of a HANDOVER REQUEST
or of an INITIAL CONTEXT SETUP REQUEST. -/
def requestPniNpnList (m : NgMsg) : Option Val :=
  ((msgGet lHandoverRequest m "MobilityRestrictionList").or
      (msgGet lInitialContextSetupRequest m "MobilityRestrictionList")).bind fun mrl =>
    (lMobilityRestrictionList.get mrl "NPN-MobilityInformation").bind fun
      | .choice 1 v => lPNI_NPN_MobilityInformation.get v "allowed-PNI-NPI-List"
      | _ => none

/-- 8.4.2.2 and 8.3.1.2: roaming or access to CAG cells is only allowed if the *Allowed
PNI-NPN List* IE is contained in the HANDOVER REQUEST or INITIAL CONTEXT SETUP REQUEST. -/
@[req "REQ-38413-8.4.2.2-037" "REQ-38413-8.3.1.2-015"]
def requestAllowsCag (m : NgMsg) : Bool :=
  decide (m.kind = .initiating ∧
      (m.ep = .handoverResourceAllocation ∨ m.ep = .initialContextSetup)) &&
    (requestPniNpnList m).isSome

theorem cagAccess_requires_list (m : NgMsg) (h : cagAccessAllowed m = true) :
    (allowedPniNpnList m).isSome = true := by
  simp only [cagAccessAllowed, Bool.and_eq_true] at h
  exact h.2

/-- How the AMF identifies the target gNB of a SON configuration transfer. -/
inductive TargetGnbId where
  | byNrCgi (cgi : Val)
  | byGlobalRanNodeId (id : Val)
  | unidentified
  deriving Repr, BEq

/-- 8.8.1.2: if the *NR CGI* is included in the *Target RAN Node ID*, the AMF, if supported,
ignores the *Global RAN Node ID* and uses the NR CGI to identify the target gNB. -/
@[req "REQ-38413-8.8.1.2-002"]
def targetGnbIdentity (supports : Bool) (target : Val) : TargetGnbId :=
  match supports, lTargetRANNodeID_SON.get target "NR-CGI" with
  | true, some cgi => .byNrCgi cgi
  | _, _ =>
    match lTargetRANNodeID_SON.get target "globalRANNodeID" with
    | some g => .byGlobalRanNodeId g
    | none => .unidentified

theorem nrCgi_takes_precedence (target cgi : Val)
    (h : lTargetRANNodeID_SON.get target "NR-CGI" = some cgi) :
    targetGnbIdentity true target = .byNrCgi cgi := by
  simp [targetGnbIdentity, h]

end FiveGLean.TS38413.General
