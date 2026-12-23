/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.502 clauses 6.1.3 and 6.1.5: resources, operations and responses

Generated from the response tables of the specification: status codes, body types,
application errors and which entity may originate a response.
-/

namespace FiveGLean.TS29502.Api

open FiveGLean.Spec

/-- A response of an operation, as one row of its response table. -/
structure Response where
  status : Nat
  body : String
  /-- Application errors that the row lists. -/
  causes : List String := []
  /-- The row is only for errors originated by an SCP or a SEPP. -/
  proxyOnly : Bool := false
  /-- As an exception the SMF may return it with an empty content. -/
  emptyFromSmf : Bool := false
  deriving DecidableEq, Repr

/-- An operation of the API. -/
structure Operation where
  method : String
  path : String
  request : String
  responses : List Response

/-- Whether the operation may answer with this status and application error. -/
def Operation.allows (o : Operation) (status : Nat) (cause : String) : Bool :=
  o.responses.any fun r => r.status == status && r.causes.contains cause

/-! ### CreateSmContext, clause 6.1.3.2.3.1 -/

namespace CreateSmContext

def r201SmContextCreatedData : Response :=
  { status := 201, body := "SmContextCreatedData" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.2.3.1-003" "REQ-29502-6.1.3.2.3.1-010" "REQ-29502-6.1.3.2.3.1-014" "REQ-29502-6.1.3.2.3.1-017"]
def r400SmContextCreateError : Response :=
  { status := 400, body := "SmContextCreateError" }

@[req "REQ-29502-6.1.3.2.3.1-004" "REQ-29502-6.1.3.2.3.1-005" "REQ-29502-6.1.3.2.3.1-007" "REQ-29502-6.1.3.2.3.1-008"]
def r400ProblemDetails : Response :=
  { status := 400, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

@[req "REQ-29502-6.1.3.2.3.1-006" "REQ-29502-6.1.3.2.3.1-009" "REQ-29502-6.1.3.2.3.1-021"]
def r403SmContextCreateError : Response :=
  { status := 403, body := "SmContextCreateError",
    causes := ["N1_SM_ERROR", "N2_SM_ERROR", "SNSSAI_DENIED", "DNN_DENIED", "PDUTYPE_DENIED",
      "SSC_DENIED", "SUBSCRIPTION_DENIED", "DNN_NOT_SUPPORTED", "PDUTYPE_NOT_SUPPORTED",
      "SSC_NOT_SUPPORTED", "HOME_ROUTED_ROAMING_REQUIRED", "OUT_OF_LADN_SERVICE_AREA",
      "NO_EPS_5GS_CONTINUITY", "INTEGRITY_PROTECTED_MDR_NOT_ACCEPTABLE",
      "DEFAULT_EPS_BEARER_INACTIVE", "NOT_SUPPORTED_WITH_ISMF",
      "SERVICE_NOT_AUTHORIZED_BY_NEXT_HOP", "EXCEEDED_UE_SLICE_DATA_RATE",
      "EXCEEDED_SLICE_DATA_RATE"] }

@[req "REQ-29502-6.1.3.2.3.1-011" "REQ-29502-6.1.3.2.3.1-012" "REQ-29502-6.1.3.2.3.1-019" "REQ-29502-6.1.3.2.3.1-020"]
def r403ProblemDetails : Response :=
  { status := 403, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r404SmContextCreateError : Response :=
  { status := 404, body := "SmContextCreateError",
    causes := ["CONTEXT_NOT_FOUND"] }

def r413ExtProblemDetails : Response :=
  { status := 413, body := "ExtProblemDetails" }

def r415ExtProblemDetails : Response :=
  { status := 415, body := "ExtProblemDetails" }

def r429ExtProblemDetails : Response :=
  { status := 429, body := "ExtProblemDetails" }

@[req "REQ-29502-6.1.3.2.3.1-018"]
def r500SmContextCreateError : Response :=
  { status := 500, body := "SmContextCreateError",
    causes := ["INSUFFICIENT_RESOURCES_SLICE", "INSUFFICIENT_RESOURCES_SLICE_DNN"] }

@[req "REQ-29502-6.1.3.2.3.1-022"]
def r500ProblemDetails : Response :=
  { status := 500, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

@[req "REQ-29502-6.1.3.2.3.1-013"]
def r502SmContextCreateError : Response :=
  { status := 502, body := "SmContextCreateError" }

@[req "REQ-29502-6.1.3.2.3.1-015" "REQ-29502-6.1.3.2.3.1-016"]
def r502ExtProblemDetails : Response :=
  { status := 502, body := "ExtProblemDetails" }

def r503SmContextCreateError : Response :=
  { status := 503, body := "SmContextCreateError",
    causes := ["DNN_CONGESTION", "S_NSSAI_CONGESTION"] }

def r503ProblemDetails : Response :=
  { status := 503, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r504SmContextCreateError : Response :=
  { status := 504, body := "SmContextCreateError",
    causes := ["PEER_NOT_RESPONDING", "NETWORK_FAILURE"] }

def r504ProblemDetails : Response :=
  { status := 504, body := "ProblemDetails", proxyOnly := true }

@[req "REQ-29502-6.1.3.2.3.1-001" "REQ-29502-6.1.3.2.3.1-002"]
def operation : Operation where
  method := "POST"
  path := "/sm-contexts"
  request := "SmContextCreateData"
  responses := [
    r201SmContextCreatedData, r307RedirectResponse, r308RedirectResponse,
    r400SmContextCreateError, r400ProblemDetails, r403SmContextCreateError,
    r403ProblemDetails, r404SmContextCreateError, r413ExtProblemDetails,
    r415ExtProblemDetails, r429ExtProblemDetails, r500SmContextCreateError,
    r500ProblemDetails, r502SmContextCreateError, r502ExtProblemDetails,
    r503SmContextCreateError, r503ProblemDetails, r504SmContextCreateError,
    r504ProblemDetails]

end CreateSmContext

/-! ### UpdateSmContext, clause 6.1.3.3.4.2.2 -/

namespace UpdateSmContext

def r200SmContextUpdatedData : Response :=
  { status := 200, body := "SmContextUpdatedData" }

def r204Empty : Response :=
  { status := 204, body := "n/a" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.3.4.2.2-002" "REQ-29502-6.1.3.3.4.2.2-009" "REQ-29502-6.1.3.3.4.2.2-013" "REQ-29502-6.1.3.3.4.2.2-016"]
def r400SmContextUpdateError : Response :=
  { status := 400, body := "SmContextUpdateError" }

@[req "REQ-29502-6.1.3.3.4.2.2-003" "REQ-29502-6.1.3.3.4.2.2-004" "REQ-29502-6.1.3.3.4.2.2-006" "REQ-29502-6.1.3.3.4.2.2-007"]
def r400ProblemDetails : Response :=
  { status := 400, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

@[req "REQ-29502-6.1.3.3.4.2.2-005" "REQ-29502-6.1.3.3.4.2.2-008" "REQ-29502-6.1.3.3.4.2.2-020"]
def r403SmContextUpdateError : Response :=
  { status := 403, body := "SmContextUpdateError",
    causes := ["N1_SM_ERROR", "N2_SM_ERROR", "SUBSCRIPTION_DENIED", "OUT_OF_LADN_SERVICE_AREA",
      "PRIORITIZED_SERVICES_ONLY", "PDU_SESSION_ANCHOR_CHANGE", "NO_DATA_FORWARDING",
      "S_NSSAI_UNAVAILABLE_DUE_TO_NSAC"] }

@[req "REQ-29502-6.1.3.3.4.2.2-010" "REQ-29502-6.1.3.3.4.2.2-011" "REQ-29502-6.1.3.3.4.2.2-018" "REQ-29502-6.1.3.3.4.2.2-019"]
def r403ProblemDetails : Response :=
  { status := 403, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r404SmContextUpdateError : Response :=
  { status := 404, body := "SmContextUpdateError",
    causes := ["CONTEXT_NOT_FOUND"] }

def r413ExtProblemDetails : Response :=
  { status := 413, body := "ExtProblemDetails" }

def r415ExtProblemDetails : Response :=
  { status := 415, body := "ExtProblemDetails" }

def r429ExtProblemDetails : Response :=
  { status := 429, body := "ExtProblemDetails" }

@[req "REQ-29502-6.1.3.3.4.2.2-017"]
def r500SmContextUpdateError : Response :=
  { status := 500, body := "SmContextUpdateError" }

@[req "REQ-29502-6.1.3.3.4.2.2-021" "REQ-29502-6.1.3.3.4.2.2-022"]
def r500ProblemDetails : Response :=
  { status := 500, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

@[req "REQ-29502-6.1.3.3.4.2.2-012"]
def r502SmContextUpdateError : Response :=
  { status := 502, body := "SmContextUpdateError" }

@[req "REQ-29502-6.1.3.3.4.2.2-014" "REQ-29502-6.1.3.3.4.2.2-015"]
def r502ExtProblemDetails : Response :=
  { status := 502, body := "ExtProblemDetails" }

def r503SmContextUpdateError : Response :=
  { status := 503, body := "SmContextUpdateError",
    causes := ["DNN_CONGESTION", "S_NSSAI_CONGESTION"] }

def r503ProblemDetails : Response :=
  { status := 503, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r504SmContextUpdateError : Response :=
  { status := 504, body := "SmContextUpdateError",
    causes := ["UPF_NOT_RESPONDING"] }

def r504ProblemDetails : Response :=
  { status := 504, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

@[req "REQ-29502-6.1.3.3.4.2.2-001"]
def operation : Operation where
  method := "POST"
  path := "/sm-contexts/{smContextRef}/modify"
  request := "SmContextUpdateData"
  responses := [
    r200SmContextUpdatedData, r204Empty, r307RedirectResponse, r308RedirectResponse,
    r400SmContextUpdateError, r400ProblemDetails, r403SmContextUpdateError,
    r403ProblemDetails, r404SmContextUpdateError, r413ExtProblemDetails,
    r415ExtProblemDetails, r429ExtProblemDetails, r500SmContextUpdateError,
    r500ProblemDetails, r502SmContextUpdateError, r502ExtProblemDetails,
    r503SmContextUpdateError, r503ProblemDetails, r504SmContextUpdateError,
    r504ProblemDetails]

end UpdateSmContext

/-! ### ReleaseSmContext, clause 6.1.3.3.4.3.2 -/

namespace ReleaseSmContext

def r200SmContextReleasedData : Response :=
  { status := 200, body := "SmContextReleasedData" }

def r204Empty : Response :=
  { status := 204, body := "n/a" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.3.4.3.2-001"]
def operation : Operation where
  method := "POST"
  path := "/sm-contexts/{smContextRef}/release"
  request := "SmContextReleaseData"
  responses := [
    r200SmContextReleasedData, r204Empty, r307RedirectResponse, r308RedirectResponse]

end ReleaseSmContext

/-! ### RetrieveSmContext, clause 6.1.3.3.4.4.2 -/

namespace RetrieveSmContext

def r200SmContextRetrievedData : Response :=
  { status := 200, body := "SmContextRetrievedData" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.3.4.4.2-002"]
def r403ProblemDetails : Response :=
  { status := 403, body := "ProblemDetails",
    causes := ["TARGET_MME_CAPABILITY", "DEFAULT_EBI_NOT_TRANSFERRED"] }

@[req "REQ-29502-6.1.3.3.4.4.2-003"]
def r504ProblemDetails : Response :=
  { status := 504, body := "ProblemDetails",
    causes := ["UPF_NOT_RESPONDING"] }

@[req "REQ-29502-6.1.3.3.4.4.2-001"]
def operation : Operation where
  method := "POST"
  path := "/sm-contexts/{smContextRef}/retrieve"
  request := "SmContextRetrieveData"
  responses := [
    r200SmContextRetrievedData, r307RedirectResponse, r308RedirectResponse,
    r403ProblemDetails, r504ProblemDetails]

end RetrieveSmContext

/-! ### SendMoData, clause 6.1.3.3.4.5.2 -/

namespace SendMoData

def r204Empty : Response :=
  { status := 204, body := "n/a" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

def r400ExtProblemDetails : Response :=
  { status := 400, body := "ExtProblemDetails" }

def r401ExtProblemDetails : Response :=
  { status := 401, body := "ExtProblemDetails" }

def r403ExtProblemDetails : Response :=
  { status := 403, body := "ExtProblemDetails" }

def r404ExtProblemDetails : Response :=
  { status := 404, body := "ExtProblemDetails" }

def r413ExtProblemDetails : Response :=
  { status := 413, body := "ExtProblemDetails" }

def r415ExtProblemDetails : Response :=
  { status := 415, body := "ExtProblemDetails" }

def r429ExtProblemDetails : Response :=
  { status := 429, body := "ExtProblemDetails" }

def r500ExtProblemDetails : Response :=
  { status := 500, body := "ExtProblemDetails" }

def r503ExtProblemDetails : Response :=
  { status := 503, body := "ExtProblemDetails" }

@[req "REQ-29502-6.1.3.3.4.5.2-001"]
def operation : Operation where
  method := "POST"
  path := "/sm-contexts/{smContextRef}/send-mo-data"
  request := "SendMoDataReqData"
  responses := [
    r204Empty, r307RedirectResponse, r308RedirectResponse, r400ExtProblemDetails,
    r401ExtProblemDetails, r403ExtProblemDetails, r404ExtProblemDetails,
    r413ExtProblemDetails, r415ExtProblemDetails, r429ExtProblemDetails,
    r500ExtProblemDetails, r503ExtProblemDetails]

end SendMoData

/-! ### CreatePduSession, clause 6.1.3.5.3.1 -/

namespace CreatePduSession

def r201PduSessionCreatedData : Response :=
  { status := 201, body := "PduSessionCreatedData" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.5.3.1-003" "REQ-29502-6.1.3.5.3.1-010" "REQ-29502-6.1.3.5.3.1-013"]
def r400PduSessionCreateError : Response :=
  { status := 400, body := "PduSessionCreateError" }

@[req "REQ-29502-6.1.3.5.3.1-004" "REQ-29502-6.1.3.5.3.1-005" "REQ-29502-6.1.3.5.3.1-007" "REQ-29502-6.1.3.5.3.1-008"]
def r400ProblemDetails : Response :=
  { status := 400, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

@[req "REQ-29502-6.1.3.5.3.1-006" "REQ-29502-6.1.3.5.3.1-009" "REQ-29502-6.1.3.5.3.1-016"]
def r403PduSessionCreateError : Response :=
  { status := 403, body := "PduSessionCreateError",
    causes := ["N1_SM_ERROR", "SNSSAI_DENIED", "DNN_DENIED", "PDUTYPE_DENIED", "SSC_DENIED",
      "SUBSCRIPTION_DENIED", "DNN_NOT_SUPPORTED", "PDUTYPE_NOT_SUPPORTED",
      "SSC_NOT_SUPPORTED", "NO_EPS_5GS_CONTINUITY",
      "INTEGRITY_PROTECTED_MDR_NOT_ACCEPTABLE", "NOT_SUPPORTED_WITH_ISMF",
      "EXCEEDED_UE_SLICE_DATA_RATE", "EXCEEDED_SLICE_DATA_RATE"] }

@[req "REQ-29502-6.1.3.5.3.1-011" "REQ-29502-6.1.3.5.3.1-012" "REQ-29502-6.1.3.5.3.1-014" "REQ-29502-6.1.3.5.3.1-015"]
def r403ProblemDetails : Response :=
  { status := 403, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r404PduSessionCreateError : Response :=
  { status := 404, body := "PduSessionCreateError",
    causes := ["CONTEXT_NOT_FOUND"] }

def r500PduSessionCreateError : Response :=
  { status := 500, body := "PduSessionCreateError",
    causes := ["INSUFFICIENT_RESOURCES_SLICE", "INSUFFICIENT_RESOURCES_SLICE_DNN"] }

@[req "REQ-29502-6.1.3.5.3.1-017"]
def r500ProblemDetails : Response :=
  { status := 500, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r503PduSessionCreateError : Response :=
  { status := 503, body := "PduSessionCreateError",
    causes := ["DNN_CONGESTION", "S_NSSAI_CONGESTION"] }

def r503ProblemDetails : Response :=
  { status := 503, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r504PduSessionCreateError : Response :=
  { status := 504, body := "PduSessionCreateError",
    causes := ["PEER_NOT_RESPONDING", "NETWORK_FAILURE"] }

def r504ProblemDetails : Response :=
  { status := 504, body := "ProblemDetails", proxyOnly := true }

@[req "REQ-29502-6.1.3.5.3.1-001" "REQ-29502-6.1.3.5.3.1-002"]
def operation : Operation where
  method := "POST"
  path := "/pdu-sessions"
  request := "PduSessionCreateData"
  responses := [
    r201PduSessionCreatedData, r307RedirectResponse, r308RedirectResponse,
    r400PduSessionCreateError, r400ProblemDetails, r403PduSessionCreateError,
    r403ProblemDetails, r404PduSessionCreateError, r500PduSessionCreateError,
    r500ProblemDetails, r503PduSessionCreateError, r503ProblemDetails,
    r504PduSessionCreateError, r504ProblemDetails]

end CreatePduSession

/-! ### UpdatePduSession, clause 6.1.3.6.4.2.2 -/

namespace UpdatePduSession

def r200HsmfUpdatedData : Response :=
  { status := 200, body := "HsmfUpdatedData" }

def r204Empty : Response :=
  { status := 204, body := "n/a" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.6.4.2.2-002" "REQ-29502-6.1.3.6.4.2.2-009" "REQ-29502-6.1.3.6.4.2.2-012"]
def r400HsmfUpdateError : Response :=
  { status := 400, body := "HsmfUpdateError" }

@[req "REQ-29502-6.1.3.6.4.2.2-003" "REQ-29502-6.1.3.6.4.2.2-004" "REQ-29502-6.1.3.6.4.2.2-006" "REQ-29502-6.1.3.6.4.2.2-007"]
def r400ProblemDetails : Response :=
  { status := 400, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

@[req "REQ-29502-6.1.3.6.4.2.2-005" "REQ-29502-6.1.3.6.4.2.2-008"]
def r403HsmfUpdateError : Response :=
  { status := 403, body := "HsmfUpdateError",
    causes := ["N1_SM_ERROR", "SUBSCRIPTION_DENIED", "PDU_SESSION_ANCHOR_CHANGE",
      "S_NSSAI_UNAVAILABLE_DUE_TO_NSAC", "INTEGRITY_PROTECTED_MDR_NOT_ACCEPTABLE"] }

@[req "REQ-29502-6.1.3.6.4.2.2-010" "REQ-29502-6.1.3.6.4.2.2-011" "REQ-29502-6.1.3.6.4.2.2-013" "REQ-29502-6.1.3.6.4.2.2-014"]
def r403ProblemDetails : Response :=
  { status := 403, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r404HsmfUpdateError : Response :=
  { status := 404, body := "HsmfUpdateError",
    causes := ["CONTEXT_NOT_FOUND"] }

def r500HsmfUpdateError : Response :=
  { status := 500, body := "HsmfUpdateError" }

def r500ProblemDetails : Response :=
  { status := 500, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r503HsmfUpdateError : Response :=
  { status := 503, body := "HsmfUpdateError",
    causes := ["DNN_CONGESTION", "S_NSSAI_CONGESTION"] }

def r503ProblemDetails : Response :=
  { status := 503, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

@[req "REQ-29502-6.1.3.6.4.2.2-001"]
def operation : Operation where
  method := "POST"
  path := "/pdu-sessions/{pduSessionRef}/modify"
  request := "HsmfUpdateData"
  responses := [
    r200HsmfUpdatedData, r204Empty, r307RedirectResponse, r308RedirectResponse,
    r400HsmfUpdateError, r400ProblemDetails, r403HsmfUpdateError, r403ProblemDetails,
    r404HsmfUpdateError, r500HsmfUpdateError, r500ProblemDetails, r503HsmfUpdateError,
    r503ProblemDetails]

end UpdatePduSession

/-! ### ReleasePduSession, clause 6.1.3.6.4.3.2 -/

namespace ReleasePduSession

def r200ReleasedData : Response :=
  { status := 200, body := "ReleasedData" }

def r204Empty : Response :=
  { status := 204, body := "n/a" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.6.4.3.2-001"]
def operation : Operation where
  method := "POST"
  path := "/pdu-sessions/{pduSessionRef}/release"
  request := "ReleaseData"
  responses := [
    r200ReleasedData, r204Empty, r307RedirectResponse, r308RedirectResponse]

end ReleasePduSession

/-! ### RetrievePduSession, clause 6.1.3.6.4.4.2 -/

namespace RetrievePduSession

def r204Empty : Response :=
  { status := 204, body := "n/a" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.6.4.4.2-001"]
def operation : Operation where
  method := "POST"
  path := "/pdu-sessions/{pduSessionRef}/retrieve"
  request := "TransferMoDataReqData"
  responses := [
    r204Empty, r307RedirectResponse, r308RedirectResponse]

end RetrievePduSession

/-! ### TransferMoData, clause 6.1.3.6.4.5.2 -/

namespace TransferMoData

def r200RetrievedData : Response :=
  { status := 200, body := "RetrievedData" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.6.4.5.2-002"]
def r504ProblemDetails : Response :=
  { status := 504, body := "ProblemDetails",
    causes := ["UPF_NOT_RESPONDING"] }

@[req "REQ-29502-6.1.3.6.4.5.2-001"]
def operation : Operation where
  method := "POST"
  path := "/pdu-sessions/{pduSessionRef}/transfer-mo-data"
  request := "RetrieveData"
  responses := [
    r200RetrievedData, r307RedirectResponse, r308RedirectResponse, r504ProblemDetails]

end TransferMoData

/-! ### NotifyStatus, clause 6.1.3.7.3.1 -/

namespace NotifyStatus

def r204Empty : Response :=
  { status := 204, body := "n/a" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.7.3.1-001" "REQ-29502-6.1.3.7.3.1-002"]
def operation : Operation where
  method := "POST"
  path := "{vsmfPduSessionUri}"
  request := "StatusNotification"
  responses := [
    r204Empty, r307RedirectResponse, r308RedirectResponse]

end NotifyStatus

/-! ### VsmfUpdate, clause 6.1.3.7.4.2.2 -/

namespace VsmfUpdate

def r200VsmfUpdatedData : Response :=
  { status := 200, body := "VsmfUpdatedData" }

def r204Empty : Response :=
  { status := 204, body := "n/a" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.7.4.2.2-002" "REQ-29502-6.1.3.7.4.2.2-010" "REQ-29502-6.1.3.7.4.2.2-013"]
def r400VsmfUpdateError : Response :=
  { status := 400, body := "VsmfUpdateError" }

@[req "REQ-29502-6.1.3.7.4.2.2-003" "REQ-29502-6.1.3.7.4.2.2-004" "REQ-29502-6.1.3.7.4.2.2-006" "REQ-29502-6.1.3.7.4.2.2-007"]
def r400ProblemDetails : Response :=
  { status := 400, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

@[req "REQ-29502-6.1.3.7.4.2.2-005" "REQ-29502-6.1.3.7.4.2.2-008" "REQ-29502-6.1.3.7.4.2.2-016"]
def r403VsmfUpdateError : Response :=
  { status := 403, body := "VsmfUpdateError",
    causes := ["N1_SM_ERROR", "UNABLE_TO_PAGE_UE", "UE_NOT_RESPONDING", "REJECTED_BY_UE",
      "REJECTED_DUE_VPLMN_POLICY", "HO_TAU_IN_PROGRESS", "EBI_EXHAUSTED",
      "EBI_REJECTED_LOCAL_POLICY", "EBI_REJECTED_NO_N26"] }

@[req "REQ-29502-6.1.3.7.4.2.2-011" "REQ-29502-6.1.3.7.4.2.2-012" "REQ-29502-6.1.3.7.4.2.2-014" "REQ-29502-6.1.3.7.4.2.2-015"]
def r403ProblemDetails : Response :=
  { status := 403, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r404VsmfUpdateError : Response :=
  { status := 404, body := "VsmfUpdateError",
    causes := ["CONTEXT_NOT_FOUND"] }

@[req "REQ-29502-6.1.3.7.4.2.2-009"]
def r409VsmfUpdateError : Response :=
  { status := 409, body := "VsmfUpdateError",
    causes := ["HIGHER_PRIORITY_REQUEST_ONGOING", "UE_IN_CM_IDLE_STATE"] }

def r500VsmfUpdateError : Response :=
  { status := 500, body := "VsmfUpdateError" }

@[req "REQ-29502-6.1.3.7.4.2.2-017"]
def r500ProblemDetails : Response :=
  { status := 500, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r503VsmfUpdateError : Response :=
  { status := 503, body := "VsmfUpdateError" }

def r503ProblemDetails : Response :=
  { status := 503, body := "ProblemDetails", proxyOnly := true, emptyFromSmf := true }

def r504VsmfUpdateError : Response :=
  { status := 504, body := "VsmfUpdateError",
    causes := ["PEER_NOT_RESPONDING", "NETWORK_FAILURE"] }

def r504ProblemDetails : Response :=
  { status := 504, body := "ProblemDetails", proxyOnly := true }

@[req "REQ-29502-6.1.3.7.4.2.2-001"]
def operation : Operation where
  method := "POST"
  path := "{vsmfPduSessionUri}/modify"
  request := "VsmfUpdateData"
  responses := [
    r200VsmfUpdatedData, r204Empty, r307RedirectResponse, r308RedirectResponse,
    r400VsmfUpdateError, r400ProblemDetails, r403VsmfUpdateError, r403ProblemDetails,
    r404VsmfUpdateError, r409VsmfUpdateError, r500VsmfUpdateError, r500ProblemDetails,
    r503VsmfUpdateError, r503ProblemDetails, r504VsmfUpdateError, r504ProblemDetails]

end VsmfUpdate

/-! ### TransferMtData, clause 6.1.3.7.4.3.2 -/

namespace TransferMtData

def r204Empty : Response :=
  { status := 204, body := "n/a" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.3.7.4.3.2-002" "REQ-29502-6.1.3.7.4.3.2-003"]
def r504TransferMtDataError : Response :=
  { status := 504, body := "TransferMtDataError",
    causes := ["UE_NOT_REACHABLE"] }

@[req "REQ-29502-6.1.3.7.4.3.2-001"]
def operation : Operation where
  method := "POST"
  path := "{vsmfPduSessionUri}/transfer-mt-data"
  request := "TransferMtDataReqData"
  responses := [
    r204Empty, r307RedirectResponse, r308RedirectResponse, r504TransferMtDataError]

end TransferMtData

/-! ### SmContextStatusNotification, clause 6.1.5.2.2 -/

namespace SmContextStatusNotification

def r204Empty : Response :=
  { status := 204, body := "n/a" }

def r307RedirectResponse : Response :=
  { status := 307, body := "RedirectResponse" }

def r308RedirectResponse : Response :=
  { status := 308, body := "RedirectResponse" }

@[req "REQ-29502-6.1.5.2.2-001" "REQ-29502-6.1.5.2.2-002" "REQ-29502-6.1.5.2.2-003"]
def operation : Operation where
  method := "POST"
  path := "{smContextStatusUri}"
  request := "SmContextStatusNotification"
  responses := [
    r204Empty, r307RedirectResponse, r308RedirectResponse]

end SmContextStatusNotification

/-- A Create SM Context may be rejected with 403 `DNN_DENIED`. -/
theorem createSmContext_dnnDenied :
    CreateSmContext.operation.allows 403 "DNN_DENIED" = true := by decide

end FiveGLean.TS29502.Api
