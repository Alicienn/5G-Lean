/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.ProcCreate

/-!
# TS 29.502 clause 5.2.2.8.2: Update towards the H-SMF or SMF

One request builder for each case of the clause, applied to the common request of clause
5.2.2.8.2.1, and the behaviour of the H-SMF or SMF.
-/

namespace FiveGLean.TS29502.Procedures.Update

open FiveGLean.Spec FiveGLean.TS29502.Enums FiveGLean.TS29502.Procedures

/-- The content of the POST request to the individual PDU session resource. -/
structure Request where
  method : String := "POST"
  resource : String := ""
  requestIndication : RequestIndication := .nwReqPduSesMod
  modificationInfo : List String := []
  n1SmInfoFromUe : Option String := none
  hoPreparationIndication : Option Bool := none
  anType : Option String := none
  cause : Option Cause := none
  ulClBpInserted : Option Bool := none
  psaIndication : List PsaIndication := []
  dnaiListInserted : List String := []
  dnaiListRemoved : List String := []
  newIpv6Prefix : Option String := none
  removedIpv6Prefix : Option String := none
  icnTunnelInfo : Option String := none
  vcnTunnelInfo : Option String := none
  epsBearerIds : Option (List Nat) := none
  secondaryRatReports : List String := []
  psaNfId : Option String := none
  ulClBpNfId : Option String := none
  n4Report : Option String := none
  n4Dnai : Option String := none
  sessionUri : Option String := none
  intermediateId : Option String := none
  serviceInstanceId : Option String := none
  disasterRoamingInd : Bool := false
  supportedFeatures : Option Nat := none
  qosFlowsRelNotifyList : List Nat := []
  notifyList : List (Nat × NotificationCause) := []
  securityStatus : Option String := none
  anTypeCanBeChanged : Bool := false
  moExceptionCounter : Option Nat := none
  vplmnQos : Option String := none
  vsmfRejectedQosFlows : List Nat := []
  upSecurityInfo : Option String := none
  upCnxState : Option UpCnxState := none
  revokeEbiList : List Nat := []
  satelliteBackhaulCat : Option String := none
  udmGroupId : Option String := none
  amfResynchedInd : Bool := false
  hrsboInfo : Bool := false
  ecsAddrConfigInfos : Bool := false
  localOffloadMgtInfo : Bool := false
  deriving DecidableEq, Repr

/-- The common request: a POST on the session resource with the request indication, by default
`NW_REQ_PDU_SES_MOD`, and the modification instructions and N1 information. -/
@[req "REQ-29502-5.2.2.8.2.1-001" "REQ-29502-5.2.2.8.2.1-002"
  "REQ-29502-5.2.2.8.2.1-003" "REQ-29502-5.2.2.8.2.1-004"]
def common (ref : String) (info : List String := []) : Request :=
  { resource := "/pdu-sessions/" ++ ref ++ "/modify", modificationInfo := info }

@[req "REQ-29502-5.2.2.8.2.1-005" "REQ-29502-5.2.2.8.2.1-006"]
theorem default_indication (r : String) (i : List String) :
    (common r i).requestIndication = .nwReqPduSesMod ∧ (common r i).modificationInfo = i :=
  ⟨rfl, rfl⟩

/-- `hoPreparationIndication` false is sent only in handover execution, cancel and failure. -/
@[req "REQ-29502-5.2.2.8.2.1-007"]
def withHoPreparationFalse (r : Request) (handoverProcedure : Bool) : Request :=
  if handoverProcedure then { r with hoPreparationIndication := some false } else r

/-- Information listed as pending is not sent alone, but piggybacked. -/
@[req "REQ-29502-5.2.2.8.2.1-008" "REQ-29502-5.2.2.8.2.1-009"]
def worthSending (pending changed : List String) : Bool :=
  changed.any fun c => !pending.contains c

#guard !worthSending ["UE_LOCATION"] ["UE_LOCATION"]
#guard worthSending ["UE_LOCATION"] ["UE_LOCATION", "N1"]

@[req "REQ-29502-5.2.2.8.2.1-010" "REQ-29502-5.2.2.8.2.1-011" "REQ-29502-5.2.2.8.2.1-012"]
def withHrSbo (r : Request) (authorization ecsModified : Bool) : Request :=
  { r with hrsboInfo := authorization, ecsAddrConfigInfos := ecsModified }

@[req "REQ-29502-5.2.2.8.2.1-013" "REQ-29502-5.2.2.8.2.1-014"]
def withLocalOffload (r : Request) (ismf : Bool) : Request :=
  { r with localOffloadMgtInfo := ismf }

/-- The response: 204 when there is nothing to return, else 200. -/
structure Response where
  status : Nat
  epsPdnCnxInfo : Option String := none
  hrsboInfo : Bool := false
  localOffloadMgtInfo : Bool := false
  n1SmInfoToUe : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.8.2.1-015" "REQ-29502-5.2.2.8.2.1-016"]
def respond (content : Bool) (movableWithN26 : Bool) (oldEps newEps : Option String) :
    Response :=
  let eps := if movableWithN26 && newEps != oldEps then newEps else none
  { status := if content || eps.isSome then 200 else 204, epsPdnCnxInfo := eps }

/-- The consumer overwrites its EPS PDN connection context with a received one. -/
@[req "REQ-29502-5.2.2.8.2.1-017"]
theorem eps_overwritten (s n : String) : overwriteEpsContext s (some n) = n := rfl

@[req "REQ-29502-5.2.2.8.2.1-018" "REQ-29502-5.2.2.8.2.1-019"]
def optionalResponse (r : Response) (hrSbo localOffload : Bool) : Response :=
  { r with hrsboInfo := hrSbo, localOffloadMgtInfo := localOffload }

/-- A failure is an `HsmfUpdateError`. -/
structure ErrorResponse where
  status : Nat
  cause : String
  n1SmCause : Option Nat
  n1SmInfoToUe : Option String
  pti : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.8.2.1-020" "REQ-29502-5.2.2.8.2.1-021"
  "REQ-29502-5.2.2.8.2.1-022" "REQ-29502-5.2.2.8.2.1-023"]
def errorResponse (status : Nat) (cause : String) (hadN1 : Bool) (fiveGsm : Nat) : ErrorResponse :=
  ⟨status, cause, if hadN1 then some fiveGsm else none, none, none⟩

@[req "REQ-29502-5.2.2.8.2.1-024" "REQ-29502-5.2.2.8.2.1-025"]
def withN1AndPti (e : ErrorResponse) (toUe : Option String) (ueRequested : Bool) (pti : Nat) :
    ErrorResponse :=
  { e with n1SmInfoToUe := toUe, pti := if ueRequested then some pti else none }

/-- The SMF received `hoPreparationIndication` false without an earlier true: the request is
not part of a handover preparation and nothing has to be switched. -/
@[req "REQ-29502-5.2.2.8.2.1-026"]
def switchOnHoFalse (preparing : Bool) (ind : Option Bool) : Bool :=
  preparing && ind == some false

theorem stray_ho_false_ignored : switchOnHoFalse false (some false) = false := rfl

/-! ### UE requested modification and release -/

@[req "REQ-29502-5.2.2.8.2.2-001" "REQ-29502-5.2.2.8.2.2-002" "REQ-29502-5.2.2.8.2.2-003"]
def ueModification (ref n1 : String) : Request :=
  { common ref with requestIndication := .ueReqPduSesMod, n1SmInfoFromUe := some n1 }

@[req "REQ-29502-5.2.2.8.2.2-004" "REQ-29502-5.2.2.8.2.2-005"
  "REQ-29502-5.2.2.8.2.2-006" "REQ-29502-5.2.2.8.2.2-007"]
def qosReport (ref : String) (released : List Nat) (notify : List (Nat × NotificationCause)) :
    Request :=
  { common ref with qosFlowsRelNotifyList := released, notifyList := notify }

/-- The notification cause of a flow from the NG-RAN report: not fulfilled, or fulfilled. -/
@[req "REQ-29502-5.2.2.8.2.2-005" "REQ-29502-5.2.2.8.2.2-006" "REQ-29502-5.2.2.8.2.2-007"]
def notificationCauseOf (fulfilled : Bool) : NotificationCause :=
  if fulfilled then .qosFulfilled else .qosNotFulfilled

@[req "REQ-29502-5.2.2.8.2.2-008" "REQ-29502-5.2.2.8.2.2-009" "REQ-29502-5.2.2.8.2.2-010"]
def securityAndAccessReport (ref : String) (status : Option String) (changeable : Bool)
    (counter : Option Nat) : Request :=
  { common ref with securityStatus := status, anTypeCanBeChanged := changeable,
                    moExceptionCounter := counter }

@[req "REQ-29502-5.2.2.8.2.2-011" "REQ-29502-5.2.2.8.2.2-012"]
def vplmnAndRejected (ref : String) (vqos : Bool) (qos : Option String) (rejected : List Nat) :
    Request :=
  { common ref with vplmnQos := if vqos then qos else none, vsmfRejectedQosFlows := rejected }

/-- The SMF may apply slice admission control before the transfer to 3GPP access. -/
@[req "REQ-29502-5.2.2.8.2.2-013"]
def admitTransfer (nsacApplied admitted : Bool) : Bool := !nsacApplied || admitted

@[req "REQ-29502-5.2.2.8.2.3-001" "REQ-29502-5.2.2.8.2.3-002" "REQ-29502-5.2.2.8.2.3-003"]
def ueRelease (ref : String) : Request :=
  { common ref with requestIndication := .ueReqPduSesRel }

/-! ### Handover execution, failure and cancel -/

/-- What the anchor does in the user plane. -/
structure UserPlane where
  downlink : String
  prepared : Option String
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.8.2.4-001" "REQ-29502-5.2.2.8.2.4-002" "REQ-29502-5.2.2.8.2.4-003"]
def n2HandoverExecution (ref : String) (homeRouted : Bool) (ebis : List Nat) (tunnel : String)
    (reports : List String) : Request :=
  { common ref with
    requestIndication := .pduSesMob
    epsBearerIds := some ebis
    vcnTunnelInfo := if homeRouted then some tunnel else none
    icnTunnelInfo := if homeRouted then none else some tunnel
    hoPreparationIndication := some false
    secondaryRatReports := reports }

/-- 200 and the DL user plane switches to the N9 tunnel received before. -/
@[req "REQ-29502-5.2.2.8.2.4-004" "REQ-29502-5.2.2.8.2.4-005"]
def switchDownlink (u : UserPlane) : UserPlane × Nat :=
  ({ downlink := u.prepared.getD u.downlink, prepared := none }, 200)

@[req "REQ-29502-5.2.2.8.2.4-006" "REQ-29502-5.2.2.8.2.4-007"]
def handoverFailureRequest (ref : String) (homeRouted : Bool) (tunnel : String)
    (upSecRejected : List Nat) : Request :=
  { common ref with
    requestIndication := .pduSesMob
    cause := some .hoFailure
    epsBearerIds := some []
    vcnTunnelInfo := if homeRouted then some tunnel else none
    icnTunnelInfo := if homeRouted then none else some tunnel
    notifyList := upSecRejected.map fun q => (q, .upSecNotFulfilled)
    hoPreparationIndication := some false }

/-- After a failed preparation the SMF keeps the session on the tunnel it received, or releases
the prepared resources. -/
@[req "REQ-29502-5.2.2.8.2.4-008" "REQ-29502-5.2.2.8.2.4-009"]
def afterFailedPreparation (u : UserPlane) (keep : Bool) : UserPlane × Nat :=
  (if keep then (switchDownlink u).1 else { u with prepared := none }, 200)

@[req "REQ-29502-5.2.2.8.2.12-001" "REQ-29502-5.2.2.8.2.12-002" "REQ-29502-5.2.2.8.2.12-003"]
def xnOrEpsExecution (ref : String) (failedFlows : List Nat) : Request :=
  { common ref with hoPreparationIndication := some false, qosFlowsRelNotifyList := failedFlows }

@[req "REQ-29502-5.2.2.8.2.12-004" "REQ-29502-5.2.2.8.2.12-005"]
theorem execution_switches (u : UserPlane) (t : String) (h : u.prepared = some t) :
    (switchDownlink u).1.downlink = t := by
  simp [switchDownlink, h]

@[req "REQ-29502-5.2.2.8.2.12-006" "REQ-29502-5.2.2.8.2.12-007"]
def ismfHandoverFailure (ref : String) (upSecRejected : List Nat) : Request :=
  { common ref with
    cause := some .hoFailure
    notifyList := upSecRejected.map fun q => (q, .upSecNotFulfilled)
    hoPreparationIndication := some false }

@[req "REQ-29502-5.2.2.8.2.12-008" "REQ-29502-5.2.2.8.2.12-009"]
def ismfAfterFailure (u : UserPlane) (keep hasContent : Bool) : UserPlane × Nat :=
  ((afterFailedPreparation u keep).1, if hasContent then 200 else 204)

/-- Releases the resources prepared for a handover; the PDN connection stays. -/
def releasePrepared (u : UserPlane) : UserPlane := { u with prepared := none }

@[req "REQ-29502-5.2.2.8.2.13-001" "REQ-29502-5.2.2.8.2.13-002"]
def handoverCancel (ref : String) : Request :=
  { common ref with cause := some .hoCancel, hoPreparationIndication := some false }

@[req "REQ-29502-5.2.2.8.2.13-003" "REQ-29502-5.2.2.8.2.13-004"]
def cancelled (u : UserPlane) (hasContent : Bool) : UserPlane × Nat :=
  (releasePrepared u, if hasContent then 200 else 204)

@[req "REQ-29502-5.2.2.8.2.14-001" "REQ-29502-5.2.2.8.2.14-002"]
def epsHandoverCancel (ref : String) : Request :=
  { common ref with
    requestIndication := .pduSesMob
    cause := some .hoCancel
    epsBearerIds := some []
    hoPreparationIndication := some false }

@[req "REQ-29502-5.2.2.8.2.14-003" "REQ-29502-5.2.2.8.2.14-004" "REQ-29502-5.2.2.8.2.14-005"]
theorem cancel_keeps_connection (u : UserPlane) (h : Bool) :
    (cancelled u h).1.downlink = u.downlink ∧ (cancelled u h).1.prepared = none := ⟨rfl, rfl⟩

@[req "REQ-29502-5.2.2.8.2.17-001" "REQ-29502-5.2.2.8.2.17-002"]
def epsHandoverFailure (ref : String) : Request :=
  { epsHandoverCancel ref with cause := some .hoFailure }

@[req "REQ-29502-5.2.2.8.2.17-003" "REQ-29502-5.2.2.8.2.17-004" "REQ-29502-5.2.2.8.2.17-005"]
theorem failure_keeps_connection (u : UserPlane) :
    (releasePrepared u).downlink = u.downlink := rfl

/-! ### Access change and network requested changes -/

@[req "REQ-29502-5.2.2.8.2.5-001" "REQ-29502-5.2.2.8.2.5-002"
  "REQ-29502-5.2.2.8.2.5-003" "REQ-29502-5.2.2.8.2.5-004"]
def accessHandover (ref target : String) : Request :=
  { common ref with requestIndication := .pduSesMob, anType := some target }

/-- QoS and EPS information of the response for the target access. -/
structure AccessResponse where
  status : Nat
  qosInfo : List Nat
  epsInfo : Bool
  upSecurity : Bool
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.2.8.2.5-005" "REQ-29502-5.2.2.8.2.5-006"
  "REQ-29502-5.2.2.8.2.5-007" "REQ-29502-5.2.2.8.2.5-008"]
def accessResponse (flows : List Nat) (to3gpp movable : Bool) : AccessResponse :=
  ⟨200, flows, to3gpp && movable, to3gpp⟩

/-- The consumer replaces the information of the source access by the new one. -/
@[req "REQ-29502-5.2.2.8.2.5-009" "REQ-29502-5.2.2.8.2.5-010"]
def replaceAccessInfo (_old new : List Nat) : List Nat := new

/-- After a move to 3GPP access, the SMF may ask for EPS bearer IDs. -/
@[req "REQ-29502-5.2.2.8.2.5-011"]
def mayRequestEbis (to3gpp movable : Bool) : Bool := to3gpp && movable

@[req "REQ-29502-5.2.2.8.2.5-012"]
def failedFlows (ref : String) (failed : List Nat) : Request :=
  { common ref with qosFlowsRelNotifyList := failed }

/-- The SMF may reject when slice admission control fails for the target access. -/
@[req "REQ-29502-5.2.2.8.2.5-013"]
def rejectForNsac (nsacApplied admitted : Bool) : Bool := nsacApplied && !admitted

@[req "REQ-29502-5.2.2.8.2.6-001" "REQ-29502-5.2.2.8.2.6-002"
  "REQ-29502-5.2.2.8.2.6-003" "REQ-29502-5.2.2.8.2.6-004"]
def releaseForReactivation (ref : String) : Request :=
  { common ref with requestIndication := .nwReqPduSesRel, cause := some .relDueToReactivation }

/-! ### UL CL, BP and PSA changes -/

@[req "REQ-29502-5.2.2.8.2.7-001" "REQ-29502-5.2.2.8.2.7-002"
  "REQ-29502-5.2.2.8.2.7-003" "REQ-29502-5.2.2.8.2.7-004"]
def psaInserted (ref : String) (dnais : List String) (prefix_ : Option String)
    (tunnel : Option String) : Request :=
  { common ref with ulClBpInserted := some true, dnaiListInserted := dnais,
                    newIpv6Prefix := prefix_, icnTunnelInfo := tunnel }

@[req "REQ-29502-5.2.2.8.2.7-005" "REQ-29502-5.2.2.8.2.7-006" "REQ-29502-5.2.2.8.2.7-007"]
theorem inserted_contents (r : String) (d : List String) (p t : Option String) :
    (psaInserted r d p t).dnaiListInserted = d ∧ (psaInserted r d p t).newIpv6Prefix = p ∧
      (psaInserted r d p t).icnTunnelInfo = t := ⟨rfl, rfl, rfl⟩

@[req "REQ-29502-5.2.2.8.2.8-001" "REQ-29502-5.2.2.8.2.8-002"
  "REQ-29502-5.2.2.8.2.8-003" "REQ-29502-5.2.2.8.2.8-004"]
def psaRemoved (ref : String) (dnais : List String) (prefix_ : Option String) (tunnel : String) :
    Request :=
  { common ref with ulClBpInserted := some false, dnaiListRemoved := dnais,
                    removedIpv6Prefix := prefix_, icnTunnelInfo := some tunnel }

@[req "REQ-29502-5.2.2.8.2.8-005" "REQ-29502-5.2.2.8.2.8-006" "REQ-29502-5.2.2.8.2.8-007"]
theorem removed_contents (r t : String) (d : List String) (p : Option String) :
    (psaRemoved r d p t).dnaiListRemoved = d ∧ (psaRemoved r d p t).removedIpv6Prefix = p ∧
      (psaRemoved r d p t).icnTunnelInfo = some t := ⟨rfl, rfl, rfl⟩

@[req "REQ-29502-5.2.2.8.2.9-001" "REQ-29502-5.2.2.8.2.9-002"
  "REQ-29502-5.2.2.8.2.9-003" "REQ-29502-5.2.2.8.2.9-004"]
def psaReplaced (ref : String) (inserted removed : List String)
    (newPrefix oldPrefix : Option String) : Request :=
  { common ref with psaIndication := [.psaInserted, .psaRemoved],
                    dnaiListInserted := inserted, dnaiListRemoved := removed,
                    newIpv6Prefix := newPrefix, removedIpv6Prefix := oldPrefix }

@[req "REQ-29502-5.2.2.8.2.9-005" "REQ-29502-5.2.2.8.2.9-006"
  "REQ-29502-5.2.2.8.2.9-007" "REQ-29502-5.2.2.8.2.9-008"]
theorem replaced_contents (r : String) (i o : List String) (n p : Option String) :
    (psaReplaced r i o n p).dnaiListRemoved = o ∧ (psaReplaced r i o n p).newIpv6Prefix = n :=
  ⟨rfl, rfl⟩

@[req "REQ-29502-5.2.2.8.2.22-001" "REQ-29502-5.2.2.8.2.22-002"
  "REQ-29502-5.2.2.8.2.22-003" "REQ-29502-5.2.2.8.2.22-004"]
def ismfPsaInsertion (ref : String) (dnais : List String) (prefix_ psa ulcl : Option String) :
    Request :=
  { common ref with psaIndication := [.psaInserted], dnaiListInserted := dnais,
                    newIpv6Prefix := prefix_, psaNfId := psa, ulClBpNfId := ulcl }

@[req "REQ-29502-5.2.2.8.2.22-005" "REQ-29502-5.2.2.8.2.22-006"
  "REQ-29502-5.2.2.8.2.22-007" "REQ-29502-5.2.2.8.2.22-008"]
theorem insertion_contents (r : String) (d : List String) (p a u : Option String) :
    (ismfPsaInsertion r d p a u).psaNfId = a ∧ (ismfPsaInsertion r d p a u).ulClBpNfId = u :=
  ⟨rfl, rfl⟩

@[req "REQ-29502-5.2.2.8.2.22-009" "REQ-29502-5.2.2.8.2.22-010" "REQ-29502-5.2.2.8.2.22-011"]
def ismfPsaRemoval (ref : String) (dnais : List String) (prefix_ : Option String) : Request :=
  { common ref with psaIndication := [.psaRemoved], dnaiListRemoved := dnais,
                    removedIpv6Prefix := prefix_ }

/-! ### I-SMF or V-SMF change -/

structure NewIntermediate where
  uri : String
  id : String
  serviceInstance : Option String := none
  disasterRoaming : Bool := false
  features : Nat := 0
  ueRequested : Bool := false

@[req "REQ-29502-5.2.2.8.2.10-001" "REQ-29502-5.2.2.8.2.10-002"
  "REQ-29502-5.2.2.8.2.10-003" "REQ-29502-5.2.2.8.2.10-004"]
def intermediateChange (ref : String) (n : NewIntermediate) : Request :=
  { common ref with
    requestIndication := if n.ueRequested then .ueReqPduSesMod else .nwReqPduSesMod
    sessionUri := some n.uri
    intermediateId := some n.id
    serviceInstanceId := n.serviceInstance
    disasterRoamingInd := n.disasterRoaming
    supportedFeatures := if n.features == 0 then none else some n.features }

@[req "REQ-29502-5.2.2.8.2.10-005" "REQ-29502-5.2.2.8.2.10-007"
  "REQ-29502-5.2.2.8.2.10-008" "REQ-29502-5.2.2.8.2.10-009"]
theorem change_contents (r : String) (n : NewIntermediate) :
    (intermediateChange r n).sessionUri = some n.uri ∧
      (intermediateChange r n).intermediateId = some n.id := ⟨rfl, rfl⟩

/-- The anchor builds the callbacks from the new URI and replaces the stored information. -/
@[req "REQ-29502-5.2.2.8.2.10-006" "REQ-29502-5.2.2.8.2.10-011"]
def storeIntermediate (_old : NewIntermediate) (new : NewIntermediate) :
    NewIntermediate × String :=
  (new, callbackUriFor new.uri "modify")

@[req "REQ-29502-5.2.2.8.2.10-010" "REQ-29502-5.2.2.8.2.10-012"]
def responseFeatures (request : Option Nat) (supported : Nat) : Option Nat :=
  match request with
  | some f => if f &&& supported == 0 then none else some (f &&& supported)
  | none => none

/-! ### Traffic usage, 5G-AN release and Xn handover -/

@[req "REQ-29502-5.2.2.8.2.11-001" "REQ-29502-5.2.2.8.2.11-002"
  "REQ-29502-5.2.2.8.2.11-003" "REQ-29502-5.2.2.8.2.11-004"]
def usageReport (ref report : String) (dnai : Option String) : Request :=
  { common ref with n4Report := some report, n4Dnai := dnai }

@[req "REQ-29502-5.2.2.8.2.11-005" "REQ-29502-5.2.2.8.2.11-006"
  "REQ-29502-5.2.2.8.2.11-007" "REQ-29502-5.2.2.8.2.11-008"]
def usageReportResponse (r : Request) : Option String × Option String :=
  (r.n4Report.map fun _ => "PFCP Session Report Response", r.n4Dnai)

@[req "REQ-29502-5.2.2.8.2.15-001" "REQ-29502-5.2.2.8.2.15-002" "REQ-29502-5.2.2.8.2.15-003"]
def anReleased (ref : String) : Request :=
  { common ref with requestIndication := .relDueTo5gAnRequest }

/-- The SMF keeps the session (user plane deactivated) or releases it, telling the UE. -/
@[req "REQ-29502-5.2.2.8.2.15-004" "REQ-29502-5.2.2.8.2.15-005" "REQ-29502-5.2.2.8.2.15-006"]
def answerAnRelease (keep : Bool) : Response :=
  { status := 200
    n1SmInfoToUe := if keep then none else some "PDU Session Release Command" }

theorem kept_without_n1 : (answerAnRelease true).n1SmInfoToUe = none := rfl

@[req "REQ-29502-5.2.2.8.2.16-001" "REQ-29502-5.2.2.8.2.16-002"
  "REQ-29502-5.2.2.8.2.16-003" "REQ-29502-5.2.2.8.2.16-004"]
def xnHandover (ref : String) (upSecurity : Option String) (failed : List Nat) : Request :=
  { common ref with upSecurityInfo := upSecurity, qosFlowsRelNotifyList := failed }

/-- With a change of intermediate SMF, the request also carries its information. -/
@[req "REQ-29502-5.2.2.8.2.16-005"]
def xnHandoverWithChange (ref : String) (n : NewIntermediate) (sec : Option String)
    (failed : List Nat) : Request :=
  { intermediateChange ref n with requestIndication := .nwReqPduSesMod,
                                  upSecurityInfo := sec, qosFlowsRelNotifyList := failed }

@[req "REQ-29502-5.2.2.8.2.16-006" "REQ-29502-5.2.2.8.2.16-007" "REQ-29502-5.2.2.8.2.16-008"]
def xnSecurityCheck (received local_ : String) : Option String := verifyUpSecurity received local_

@[req "REQ-29502-5.2.2.8.2.20-001" "REQ-29502-5.2.2.8.2.20-002" "REQ-29502-5.2.2.8.2.20-003"]
def n2HandoverFailedFlows (ref : String) (failed : List Nat) : Request := failedFlows ref failed

@[req "REQ-29502-5.2.2.8.2.20-004" "REQ-29502-5.2.2.8.2.20-005"]
def n2HandoverWithChange (ref : String) (n : NewIntermediate) (failed : List Nat) : Request :=
  { intermediateChange ref n with qosFlowsRelNotifyList := failed }

/-! ### Other cases -/

@[req "REQ-29502-5.2.2.8.2.18-001" "REQ-29502-5.2.2.8.2.18-002"
  "REQ-29502-5.2.2.8.2.18-003" "REQ-29502-5.2.2.8.2.18-004"]
def ebiRevocation (ref : String) (ebis : List Nat) : Request :=
  { common ref with requestIndication := .ebiAssignmentReq, revokeEbiList := ebis }

/-- The SMF removes the association of each revoked EBI with its QFI. -/
@[req "REQ-29502-5.2.2.8.2.18-005"]
def disassociate (assoc : List (Nat × Nat)) (revoked : List Nat) : List (Nat × Nat) :=
  assoc.filter fun a => !revoked.contains a.1

theorem revoked_gone (a : List (Nat × Nat)) (r : List Nat) (p : Nat × Nat)
    (h : p.1 ∈ r) : p ∉ disassociate a r := by
  simp [disassociate, h]

@[req "REQ-29502-5.2.2.8.2.19-001" "REQ-29502-5.2.2.8.2.19-002" "REQ-29502-5.2.2.8.2.19-003"]
def networkRelease (ref : String) : Request :=
  { common ref with requestIndication := .nwReqPduSesRel }

/-- The satellite backhaul category to report: the new one, or `NON_SATELLITE` when there is no
satellite backhaul any more; nothing when it did not change or 5GSAT is not supported. -/
@[req "REQ-29502-5.2.2.8.2.21-001" "REQ-29502-5.2.2.8.2.21-002"
  "REQ-29502-5.2.2.8.2.21-004" "REQ-29502-5.2.2.8.2.21-006"]
def satelliteReport (supported interAmfMobility : Bool) (signalled received : Option String) :
    Option String :=
  if !supported then none
  else
    match received with
    | some r => if signalled == some r then none else some r
    | none =>
      if interAmfMobility && signalled.isSome && signalled != some "NON_SATELLITE" then
        some "NON_SATELLITE"
      else none

@[req "REQ-29502-5.2.2.8.2.21-003" "REQ-29502-5.2.2.8.2.21-005"]
def satelliteRequest (ref : String) (value : String) : Request :=
  { common ref with satelliteBackhaulCat := some value }

#guard satelliteReport true true (some "GEO") none == some "NON_SATELLITE"
#guard satelliteReport true false (some "GEO") none == none
#guard satelliteReport true true (some "GEO") (some "GEO") == none

@[req "REQ-29502-5.2.2.8.2.23-001" "REQ-29502-5.2.2.8.2.23-002"
  "REQ-29502-5.2.2.8.2.23-003" "REQ-29502-5.2.2.8.2.23-004"]
def serviceRequest (ref : String) (established : Bool) : Request :=
  { common ref with upCnxState := some (if established then .activated else .activating) }

@[req "REQ-29502-5.2.2.8.2.23-006" "REQ-29502-5.2.2.8.2.23-007"]
def userPlaneEstablished (ref : String) (previouslyActivating : Bool) : Option Request :=
  if previouslyActivating then some (serviceRequest ref true) else none

/-- The SMF behaviour of TS 23.502 for each value of `upCnxState`. -/
@[req "REQ-29502-5.2.2.8.2.23-005" "REQ-29502-5.2.2.8.2.23-008"]
def smfProcedureFor : UpCnxState → String
  | .activating => "TS 23.502 4.3.3.3, 4.23.4.2 step 7a, 4.23.4.3 step 8a"
  | .activated => "TS 23.502 4.23.4.2 step 16, 4.23.4.3 steps 20a and 20b"
  | _ => ""

@[req "REQ-29502-5.2.2.8.2.24-001" "REQ-29502-5.2.2.8.2.24-002" "REQ-29502-5.2.2.8.2.24-003"]
def remoteUeReport (ref n1 : String) : Request :=
  { common ref with n1SmInfoFromUe := some n1 }

@[req "REQ-29502-5.2.2.8.2.25-001" "REQ-29502-5.2.2.8.2.25-002" "REQ-29502-5.2.2.8.2.25-003"]
def udmGroupChange (ref group : String) : Request := { common ref with udmGroupId := some group }

@[req "REQ-29502-5.2.2.8.2.25-004"]
def storeUdmGroup (stored : Option String) (received : String) : Option String :=
  if stored == some received then stored else some received

theorem udm_group_updated (s : Option String) (r : String) : storeUdmGroup s r = some r := by
  unfold storeUdmGroup
  split
  · exact eq_of_beq (by assumption)
  · rfl

@[req "REQ-29502-5.2.2.8.2.26-001" "REQ-29502-5.2.2.8.2.26-002"]
def amfResynched (ref : String) : Request := { common ref with amfResynchedInd := true }

/-- The SMF resynchronizes when a data restoration resynchronization is pending. -/
@[req "REQ-29502-5.2.2.8.2.26-003"]
def mustResynchronize (pending indicated : Bool) : Bool := pending && indicated

@[req "REQ-29502-5.2.2.8.2.27-001" "REQ-29502-5.2.2.8.2.27-002" "REQ-29502-5.2.2.8.2.27-003"]
def non3gppDeviceReport (ref info : String) : Request :=
  { common ref with n1SmInfoFromUe := some info }

@[req "REQ-29502-5.2.2.8.2.27-004"]
def storeDeviceInfo (_stored : Option String) (received : String) : Option String :=
  some received

/-- QoS monitoring of packet delay without a N3 DL tunnel: the change of the NG-RAN resource is
reported, and the anchor may stop or restart the monitoring. -/
@[req "REQ-29502-5.2.2.8.2.28-001" "REQ-29502-5.2.2.8.2.28-002"
  "REQ-29502-5.2.2.8.2.28-003" "REQ-29502-5.2.2.8.2.28-005"]
def reportRanResource (ref : String) (monitoring noN3DlTeidNeeded : Bool)
    (established : Option Bool) : Option Request :=
  match established with
  | some e =>
    if monitoring && noN3DlTeidNeeded then
      some { common ref with upCnxState := some (if e then .activated else .deactivated) }
    else none
  | none => none

@[req "REQ-29502-5.2.2.8.2.28-004"]
def monitoringInPsa (dlFteidAvailable stopWhenUnavailable : Bool) : Bool :=
  dlFteidAvailable || !stopWhenUnavailable

end FiveGLean.TS29502.Procedures.Update
