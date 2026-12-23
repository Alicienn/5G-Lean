/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Ngap
import FiveGLean.TS38413.UeContext.Views
import FiveGLean.TS38413.Mobility.Views

/-!
# The lists that the NGAP machines build fit the ASN.1 of TS 38.413

The procedure machines work on abstract values, so nothing in their proofs says that a message
they build can be encoded. Each builder that puts a list in a message is called here and every
list is PER encoded with the type that the schema gives to that IE in that message.
-/

namespace InteropCheck

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.TS38413.UeContext FiveGLean.TS38413.Mobility

def outerOf : MsgKind → String
  | .initiating => "InitiatingMessage"
  | .successful => "SuccessfulOutcome"
  | .unsuccessful => "UnsuccessfulOutcome"

/-- Whether the IE `id` of `m` is present and encodes with its schema type. -/
def ieFits (m : NgMsg) (id : Nat) : Bool :=
  match openType (outerOf m.kind) m.ep.code, m.find? id with
  | some message, some v =>
    match openType (ngapEnv.names[message]?.getD "") id with
    | some t => (PER.aperEncode ngapEnv (.ref t) v).isSome
    | none => false
  | _, _ => false

def one : List (Nat × List UInt8) := [(1, [0])]
def cause : Cause := .radioNetwork 0
def sst1 : Val := .seq [some (.octets [1]), none, none] []

#guard ieFits (releaseRequest 1 1 one cause false) idPDUSessionResourceListCxtRelReq
#guard ieFits (icsResponse 1 1 one one) idPDUSessionResourceSetupListCxtRes
#guard ieFits (icsResponse 1 1 one one) idPDUSessionResourceFailedToSetupListCxtRes
#guard ieFits (icsFailure 1 1 one cause) idPDUSessionResourceFailedToSetupListCxtFail
#guard ieFits (resumeResponse 1 1
  [UeContext.ie idPDUSessionResourceResumeListRESRes .reject (UeContext.pduList one),
   UeContext.ie idPDUSessionResourceFailedToResumeListRESRes .reject (pduCauseList [(2, cause)])])
  idPDUSessionResourceResumeListRESRes
#guard ieFits (resumeResponse 1 1
  [UeContext.ie idPDUSessionResourceFailedToResumeListRESRes .reject (pduCauseList [(2, cause)])])
  idPDUSessionResourceFailedToResumeListRESRes
#guard ieFits (mtRequest 1 1 .activate one) idPDUSessionListMTCommHReq

#guard ieFits (mkHandoverRequired 1 1 0 cause .null none one []) idPDUSessionResourceListHORqd
#guard ieFits (mkHandoverRequest 1
  { handoverType := 0, cause, ambr := .null, ueSecCap := .null, secContext := .null,
    sessions := [(1, sst1, [0])], allowedNssai := .null, container := [], guami := .null })
  idPDUSessionResourceSetupListHOReq
#guard ieFits (mkHandoverRequestAcknowledge 1 1 one one []) idPDUSessionResourceAdmittedList
#guard ieFits (mkHandoverRequestAcknowledge 1 1 one one [])
  idPDUSessionResourceFailedToSetupListHOAck
#guard ieFits (mkHandoverCommand 1 1 0 none (some one) (some one) [])
  idPDUSessionResourceHandoverList
#guard ieFits (mkHandoverCommand 1 1 0 none (some one) (some one) [])
  idPDUSessionResourceToReleaseListHOCmd
#guard ieFits (mkPathSwitchRequest 1 1 .null .null one one) idPDUSessionResourceToBeSwitchedDLList
#guard ieFits (mkPathSwitchRequest 1 1 .null .null one one)
  idPDUSessionResourceFailedToSetupListPSReq
#guard ieFits (mkPathSwitchRequestAcknowledge 1 1 .null .null one one)
  idPDUSessionResourceSwitchedList
#guard ieFits (mkPathSwitchRequestAcknowledge 1 1 .null .null one one)
  idPDUSessionResourceReleasedListPSAck
#guard ieFits (mkPathSwitchRequestFailure 1 1 one) idPDUSessionResourceReleasedListPSFail

end InteropCheck
