/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23502.UeServiceRequest
import FiveGLean.TS23502.NwServiceRequest

/-!
# TS 23.502 clauses 4.2.3.2 and 4.2.3.3: Service Request rules

Rules of the Service Request procedures stated with the condition, the addressee and the
choice of the sentence.
-/

namespace FiveGLean.TS23502

open FiveGLean.Spec FiveGLean.TS23501

/-! ## UE triggered Service Request -/

/-- Start of the PDU Session Release procedure in the network for one session. -/
structure NetworkSessionRelease where
  /-- The PDU Session to release. -/
  session : PduSessionId
  deriving DecidableEq, Repr

/-- Based on the PDU Session status, the AMF may initiate the release of the sessions that
the UE indicated as not available. -/
@[req "REQ-23502-4.2.3.2-026"]
def amfInitiatesSessionRelease (a : AmfCtx) (m : SrMsg) (initiates : Bool) :
    List NetworkSessionRelease :=
  if initiates then (sessionsToRelease a m).map fun i => ⟨i⟩ else []

/-- When the AMF rejects for the Service Gap, it may also provide a Mobility Management
Back-off timer set to the remaining value of the Service Gap timer. -/
@[req "REQ-23502-4.2.3.2-027"]
def amfMayProvideGapBackoff (a : AmfCtx) (c : RejectCause) (provides : Bool) : Option Nat :=
  if c = .serviceGap ∧ provides = true then some a.serviceGapRemaining else none

/-- What is recommended to the AMF for a Service Request. -/
inductive SrRecommendation where
  | shouldAccept
  deriving DecidableEq, Repr

/-- The AMF should accept the Service Request of a UE in a Non-Allowed Area that is marked
as exempted from the restriction. -/
@[req "REQ-23502-4.2.3.2-034"]
def amfExemptedSrRecommendation (a : AmfCtx) (m : SrMsg) : Option SrRecommendation :=
  if a.nonAllowedArea = true ∧ m.exempt = true then some .shouldAccept else none

/-- What made the procedure run, as far as the N2 SM information of the SMF is concerned. -/
inductive SmfN2Trigger where
  /-- Triggered by the SMF in response to paging or NAS notification indicating an access. -/
  | pagingOrNotification (indicated : Access)
  /-- The procedure is invoked from this step on, following step 4a of clause 4.2.3.3. -/
  | followingStep4a
  | other
  deriving DecidableEq, Repr

/-- Whether the AMF sends the N2 information that the SMF provided in step 3a: not when the
procedure follows paging or notification for 3GPP access, or step 4a, and the UE is outside
the area of validity or no area was provided. -/
@[req "REQ-23502-4.2.3.2-037"]
def amfSendsStoredN2 (t : SmfN2Trigger) (area : Option (List Nat)) (loc : Nat) : Bool :=
  match t with
  | .pagingOrNotification .threeGpp | .followingStep4a =>
    area.any fun tais => decide (loc ∈ tais)
  | _ => true

/-- An Nsmf_PDUSession_UpdateSMContext Request with the SMF it is sent to. -/
structure AddressedUpdateSmReq where
  /-- The SMF associated with the PDU Session. -/
  smf : Nat
  /-- The request. -/
  request : UpdateSmReq
  deriving DecidableEq, Repr

/-- The AMF determines the sessions whose user plane is to be activated and sends an
"UP activate" request to the SMF of each of them; `smfOf` associates sessions to SMFs. -/
@[req "REQ-23502-4.2.3.2-038"]
def amfUpActivationRequests (smfOf : PduSessionId → Nat) (a : AmfCtx) (m : SrMsg)
    (ueIdle : Bool) : List AddressedUpdateSmReq :=
  (smfRequests (activateSet a m ueIdle)).map fun r => ⟨smfOf r.id, r⟩

/-- Start of the AN release procedure of clause 4.2.6 towards one NG-RAN node. -/
structure AnReleaseStart where
  /-- The NG-RAN node whose NAS signalling connection for the UE is released. -/
  towardsNgRan : Nat
  deriving DecidableEq, Repr

/-- The AMF that kept an old NAS signalling connection triggers the AN release towards the
old NG-RAN node, also when it is the node of the new connection. -/
@[req "REQ-23502-4.2.3.2-043"]
def amfTriggersOldAnRelease (oldRan : Option Nat) : Option AnReleaseStart :=
  oldRan.map fun r => ⟨r⟩

/-- Start of the PDU Session Modification procedure that removes QoS Flows. -/
structure FlowRemovalModification where
  /-- The PDU Session. -/
  session : PduSessionId
  /-- The QoS Flows to remove. -/
  removedFlows : List Nat
  deriving DecidableEq, Repr

/-- After the procedure is completed, the SMF initiates a PDU Session Modification to remove
the QoS Flows the NG-RAN did not accept. -/
@[req "REQ-23502-4.2.3.2-078"]
def smfFlowRemovals (r : RanResponse) (procedureCompleted : Bool) :
    List FlowRemovalModification :=
  if procedureCompleted then
    (r.rejectedFlows.filter fun p => !p.2.isEmpty).map fun p => ⟨p.1, p.2⟩
  else []

/-! ## Network triggered Service Request -/

/-- A step of the AMF around a UE Configuration Update. -/
inductive ConfigUpdateStep where
  | networkTriggeredServiceRequest
  | ueConfigurationUpdate
  deriving DecidableEq, Repr

/-- The AMF may trigger the Network Triggered Service Request before it sends a UE
Configuration Update. -/
@[req "REQ-23502-4.2.3.3-004"]
def amfConfigUpdateSteps (triggersFirst : Bool) : List ConfigUpdateStep :=
  if triggersFirst then [.networkTriggeredServiceRequest, .ueConfigurationUpdate]
  else [.ueConfigurationUpdate]

/-- The immediate answer of the AMF to the SMF for a UE that it is paging. -/
structure AttemptingToReachAnswer where
  /-- The Namf_Communication_N1N2MessageTransfer response sent to the SMF. -/
  responseToSmf : N1N2Response
  /-- The AMF ignores the N2 SM information of step 3a once the UE is reachable. -/
  ignoresN2SmInfoWhenReachable : Bool
  /-- The SMF is asked to provide the N2 SM information again. -/
  asksSmfForN2SmInfoAgain : Bool
  deriving DecidableEq, Repr

/-- For a UE in CM-IDLE that the AMF is able to page, the AMF answers at once that it is
attempting to reach the UE; it may ignore the N2 SM information of step 3a once the UE is
reachable and ask the SMF to provide it again. -/
@[req "REQ-23502-4.2.3.3-011"]
def amfAttemptingToReach (cmIdle ableToPage ignoresN2 asksAgain : Bool) :
    Option AttemptingToReachAnswer :=
  if cmIdle && ableToPage then some ⟨.attemptingToReach, ignoresN2, ignoresN2 && asksAgain⟩
  else none

/-- CAG information of one PLMN, as carried in an N2 Paging message. -/
structure PagingCagInfo where
  /-- The PLMN ID. -/
  plmnId : Nat
  /-- The Allowed CAG list. -/
  allowedCagList : List Nat
  /-- Whether the UE may only access 5GS via CAG cells; absent if not indicated. -/
  cagCellsOnly : Option Bool := none
  deriving DecidableEq, Repr

/-- The AMF may include in the N2 Paging message the CAG information, per PLMN ID, of the
serving PLMN and of the equivalent PLMNs that the NG-RAN supports, if available. -/
@[req "REQ-23502-4.2.3.3-054"]
def amfPagingCagInfo (serving : Option PagingCagInfo) (equivalent : List PagingCagInfo)
    (ngRanSupports : List Nat) (includes : Bool) : List PagingCagInfo :=
  if includes then
    (serving.toList ++ equivalent).filter fun i => decide (i.plmnId ∈ ngRanSupports)
  else []

/-- When the UE and the NG-eNB support WUS and the NGAP Paging message has the Assistance
Data for Recommended Cells, the NG-eNB broadcasts the Wake Up Signal only in the last used
cell. -/
@[req "REQ-23502-4.2.3.3-056"]
def wusCellsWithRecommendedData (ueSupportsWus ngEnbSupportsWus hasRecommendedData : Bool)
    (lastUsedCell : Nat) : Option (List Nat) :=
  if ueSupportsWus && ngEnbSupportsWus && hasRecommendedData then some [lastUsedCell] else none

end FiveGLean.TS23502
