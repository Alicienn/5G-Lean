/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# The procedures that use each message (clause 7.2)

Clause 7.2 lists, message by message and interface by interface, the procedures
of TS 23.401, TS 23.402 and TS 23.060 that send it. `Proc` names them and each
list below records one such enumeration.
-/

namespace FiveGLean.TS29274.Procedures

open FiveGLean.Spec

/-- Procedures named by the message clauses. -/
inductive Proc where
  | eutranAttach | uePdnConnectivity | nbifomAdd3gpp | pdnRestorationPgwChange
  | pdnRestorationSgwFailure | non3gppToEutranGtp | non3gppToEutranPmip | non3gppToGeranGtp
  | non3gppToGeranPmip | s1x2HandoverSgwChange | x2HandoverNoSgwChange | iuToEutranHo
  | gbToEutranHo | utranCombinedRelocationGnGp | gnGpTau | tauRatChange | tauSgwChangeForwarding
  | eutranToIuHo | eutranToGbHo | rauSgwUnchanged | interSgsnRauS4 | iuRau | servingRnsRelocation
  | combinedHoSrns | combinedCellUraSrns | enhancedSrns | iuToGbIntra | gbToIuIntra | iuToGbInter
  | gbToIuInter | pagingNoUserPlaneS4 | pdpContextActivation | geranSrvccToHspa | srvccToEutran
  | pcscfRestoration3gpp | pcscfRestorationWlan | connectionResume | moExceptionData
  | s1uCiotEstablishment | rabAssignment | srvccDtm | rauSgwChangeForwarding | detach
  | pdnDisconnection | sgsnDetach | gprsImsiAttach | sgsnDefaultBearerDeactivation | epdgDetach
  | epdgPdnDisconnection | aaaDetachS2b | twanDetach | aaaDetachS2a | bearerDeactivation
  | sgsnBearerDeactivation | pgwBearerDeactivationS4 | pgwModificationQos | hssQosModification
  | pgwModificationNoQos | ueBearerModification | ueBearerAllocation | uuaa | uavReauthorization
  | secondaryDnAuth | pgwEpsModification | msModification | sgsnEpsModification | rabReleaseS4
  | iuReleaseS4 | readyToStandby | ueServiceRequest | tauNoSgwChangeActive
  deriving DecidableEq, Repr

/-- Create Session Request on S11 and S5/S8: attach, access change and connectivity. -/
@[req "REQ-29274-7.2.1-003" "REQ-29274-7.2.1-004" "REQ-29274-7.2.1-005" "REQ-29274-7.2.1-006"]
def createSessionS11Attach : List Proc :=
  [.eutranAttach, .non3gppToEutranGtp, .uePdnConnectivity, .nbifomAdd3gpp]

/-- Create Session Request after a PGW-C/SMF change. -/
@[req "REQ-29274-7.2.1-007"]
def createSessionRestorePgw : List Proc :=
  [.pdnRestorationPgwChange]

/-- Create Session Request on S4: non-3GPP access change to UTRAN/GERAN. -/
@[req "REQ-29274-7.2.1-010" "REQ-29274-7.2.1-011"]
def createSessionS4 : List Proc :=
  [.non3gppToGeranGtp, .nbifomAdd3gpp]

/-- Create Session Request on S11 at a handover or update with SGW change. -/
@[req "REQ-29274-7.2.1-014" "REQ-29274-7.2.1-015" "REQ-29274-7.2.1-016" "REQ-29274-7.2.1-017"]
def createSessionS11Handover : List Proc :=
  [.s1x2HandoverSgwChange, .iuToEutranHo, .gbToEutranHo, .utranCombinedRelocationGnGp]

/-- Create Session Request at a Gn/Gp update, SGW failure or PMIP access change. -/
@[req "REQ-29274-7.2.1-018" "REQ-29274-7.2.1-019" "REQ-29274-7.2.1-021"]
def createSessionS11Tau : List Proc :=
  [.gnGpTau, .pdnRestorationSgwFailure, .non3gppToEutranPmip]

/-- Modify Bearer Request: inter RAT handovers and tracking area update. -/
@[req "REQ-29274-7.2.7-006" "REQ-29274-7.2.7-007" "REQ-29274-7.2.7-008" "REQ-29274-7.2.7-010"]
def modifyBearerS5First : List Proc :=
  [.iuToEutranHo, .gbToEutranHo, .tauRatChange, .non3gppToEutranGtp]

/-- Modify Bearer Request: connectivity, relocation and SRVCC. -/
@[req "REQ-29274-7.2.7-011" "REQ-29274-7.2.7-012" "REQ-29274-7.2.7-013" "REQ-29274-7.2.7-014"]
def modifyBearerS5Second : List Proc :=
  [.uePdnConnectivity, .utranCombinedRelocationGnGp, .x2HandoverNoSgwChange, .srvccToEutran]

/-- Modify Bearer Request: P-CSCF restoration, resume and CIoT. -/
@[req "REQ-29274-7.2.7-015" "REQ-29274-7.2.7-016" "REQ-29274-7.2.7-017" "REQ-29274-7.2.7-024"]
def modifyBearerS5Third : List Proc :=
  [.pcscfRestoration3gpp, .connectionResume, .moExceptionData, .s1uCiotEstablishment]

/-- Modify Bearer Request with PMIP on S5/S8 and SGW change. -/
@[req "REQ-29274-7.2.7-020" "REQ-29274-7.2.7-021"]
def modifyBearerPmip : List Proc :=
  [.non3gppToEutranPmip, .tauSgwChangeForwarding]

/-- Modify Bearer Request on S4: routing area updates and handovers. -/
@[req "REQ-29274-7.2.7-026" "REQ-29274-7.2.7-027" "REQ-29274-7.2.7-028" "REQ-29274-7.2.7-029"]
def modifyBearerS4First : List Proc :=
  [.rauSgwUnchanged, .eutranToIuHo, .eutranToGbHo, .interSgsnRauS4]

/-- Modify Bearer Request on S4: Iu mode update and SRNS relocation. -/
@[req "REQ-29274-7.2.7-030" "REQ-29274-7.2.7-031" "REQ-29274-7.2.7-032" "REQ-29274-7.2.7-033"]
def modifyBearerS4Second : List Proc :=
  [.iuRau, .servingRnsRelocation, .combinedHoSrns, .combinedCellUraSrns]

/-- Modify Bearer Request on S4: enhanced relocation and intra SGSN changes. -/
@[req "REQ-29274-7.2.7-034" "REQ-29274-7.2.7-036" "REQ-29274-7.2.7-037" "REQ-29274-7.2.7-038"]
def modifyBearerS4Third : List Proc :=
  [.enhancedSrns, .iuToGbIntra, .gbToIuIntra, .iuToGbInter]

/-- Modify Bearer Request on S4: activation and paging. -/
@[req "REQ-29274-7.2.7-039" "REQ-29274-7.2.7-040" "REQ-29274-7.2.7-041" "REQ-29274-7.2.7-042"]
def modifyBearerS4Fourth : List Proc :=
  [.gbToIuInter, .pagingNoUserPlaneS4, .pdpContextActivation, .non3gppToGeranGtp]

/-- Modify Bearer Request on S4: SRVCC, P-CSCF restoration and RAB assignment. -/
@[req "REQ-29274-7.2.7-043" "REQ-29274-7.2.7-044" "REQ-29274-7.2.7-046" "REQ-29274-7.2.7-047"]
def modifyBearerS4Fifth : List Proc :=
  [.geranSrvccToHspa, .pcscfRestoration3gpp, .rabAssignment, .srvccDtm]

/-- Modify Bearer Request on S4: PMIP access change and SGW change. -/
@[req "REQ-29274-7.2.7-048" "REQ-29274-7.2.7-049"]
def modifyBearerS4Sixth : List Proc :=
  [.non3gppToGeranPmip, .rauSgwChangeForwarding]

/-- Delete Session Request from the MME: attach and detach. -/
@[req "REQ-29274-7.2.9.1-003" "REQ-29274-7.2.9.1-004"]
def deleteSessionMme : List Proc :=
  [.eutranAttach, .detach]

/-- Delete Session Request on S2b. -/
@[req "REQ-29274-7.2.9.1-008" "REQ-29274-7.2.9.1-009" "REQ-29274-7.2.9.1-010"]
def deleteSessionS2b : List Proc :=
  [.epdgDetach, .epdgPdnDisconnection, .aaaDetachS2b]

/-- Delete Session Request on S2a. -/
@[req "REQ-29274-7.2.9.1-012" "REQ-29274-7.2.9.1-013"]
def deleteSessionS2a : List Proc :=
  [.twanDetach, .aaaDetachS2a]

/-- Delete Bearer Request on S5/S8 and S4/S11. -/
@[req "REQ-29274-7.2.9.2-003" "REQ-29274-7.2.9.2-005" "REQ-29274-7.2.9.2-006"
 "REQ-29274-7.2.9.2-002"]
def deleteBearerEps : List Proc :=
  [.bearerDeactivation, .sgsnBearerDeactivation, .pgwBearerDeactivationS4]

/-- Delete Session Response: the attach, detach and disconnection cases. -/
@[req "REQ-29274-7.2.10.1-002" "REQ-29274-7.2.10.1-003" "REQ-29274-7.2.10.1-004"
 "REQ-29274-7.2.10.1-006"]
def deleteSessionResponseMme : List Proc :=
  [.eutranAttach, .detach, .pdnDisconnection, .sgsnDetach]

/-- Delete Session Response on S4. -/
@[req "REQ-29274-7.2.10.1-007" "REQ-29274-7.2.10.1-008"]
def deleteSessionResponseS4 : List Proc :=
  [.gprsImsiAttach, .sgsnDefaultBearerDeactivation]

/-- Delete Session Response on S2b. -/
@[req "REQ-29274-7.2.10.1-010" "REQ-29274-7.2.10.1-011" "REQ-29274-7.2.10.1-012"]
def deleteSessionResponseS2b : List Proc :=
  [.epdgDetach, .epdgPdnDisconnection, .aaaDetachS2b]

/-- Delete Session Response on S2a. -/
@[req "REQ-29274-7.2.10.1-014" "REQ-29274-7.2.10.1-015"]
def deleteSessionResponseS2a : List Proc :=
  [.twanDetach, .aaaDetachS2a]

/-- Update Bearer Request forwarded to the MME: QoS changes. -/
@[req "REQ-29274-7.2.15-002" "REQ-29274-7.2.15-003" "REQ-29274-7.2.15-004" "REQ-29274-7.2.15-005"]
def updateBearerMmeFirst : List Proc :=
  [.pgwModificationQos, .hssQosModification, .pgwModificationNoQos]

/-- Update Bearer Request: UE requested changes and P-CSCF restoration. -/
@[req "REQ-29274-7.2.15-006" "REQ-29274-7.2.15-007" "REQ-29274-7.2.15-008" "REQ-29274-7.2.15-009"]
def updateBearerMmeSecond : List Proc :=
  [.ueBearerModification, .ueBearerAllocation, .pcscfRestoration3gpp, .uuaa]

/-- Update Bearer Request: UAV and secondary DN authorisation. -/
@[req "REQ-29274-7.2.15-010" "REQ-29274-7.2.15-011"]
def updateBearerMmeThird : List Proc :=
  [.uavReauthorization, .secondaryDnAuth]

/-- Update Bearer Request forwarded to the SGSN. -/
@[req "REQ-29274-7.2.15-013" "REQ-29274-7.2.15-014" "REQ-29274-7.2.15-015" "REQ-29274-7.2.15-016"]
def updateBearerS4 : List Proc :=
  [.pgwEpsModification, .msModification, .sgsnEpsModification, .pcscfRestoration3gpp]

/-- Update Bearer Request to the TWAN or ePDG. -/
@[req "REQ-29274-7.2.15-019" "REQ-29274-7.2.15-020"]
def updateBearerWlan : List Proc :=
  [.hssQosModification, .pcscfRestorationWlan]

/-- Release Access Bearers Request from the SGSN. -/
@[req "REQ-29274-7.2.21-004" "REQ-29274-7.2.21-005" "REQ-29274-7.2.21-006"]
def releaseAccessBearers : List Proc :=
  [.rabReleaseS4, .iuReleaseS4, .readyToStandby]

/-- Release Access Bearers Response to the SGSN. -/
@[req "REQ-29274-7.2.22-003" "REQ-29274-7.2.22-004" "REQ-29274-7.2.22-005"]
def releaseAccessBearersResponse : List Proc :=
  [.rabReleaseS4, .iuReleaseS4, .readyToStandby]

/-- Modify Access Bearers Request from the MME. -/
@[req "REQ-29274-7.2.24-003" "REQ-29274-7.2.24-007" "REQ-29274-7.2.24-011" "REQ-29274-7.2.24-012"]
def modifyAccessBearers : List Proc :=
  [.ueServiceRequest, .tauNoSgwChangeActive, .connectionResume, .s1uCiotEstablishment]

/-- All enumerations. -/
def all : List (List Proc) := [createSessionS11Attach, createSessionRestorePgw, createSessionS4,
  createSessionS11Handover, createSessionS11Tau, modifyBearerS5First, modifyBearerS5Second,
  modifyBearerS5Third, modifyBearerPmip, modifyBearerS4First, modifyBearerS4Second,
  modifyBearerS4Third, modifyBearerS4Fourth, modifyBearerS4Fifth, modifyBearerS4Sixth,
  deleteSessionMme, deleteSessionS2b, deleteSessionS2a, deleteBearerEps,
  deleteSessionResponseMme, deleteSessionResponseS4, deleteSessionResponseS2b,
  deleteSessionResponseS2a, updateBearerMmeFirst, updateBearerMmeSecond, updateBearerMmeThird,
  updateBearerS4, updateBearerWlan, releaseAccessBearers, releaseAccessBearersResponse,
  modifyAccessBearers]

/-- Every enumeration names at least one procedure, none twice. -/
theorem all_wellFormed : all.all (fun l => !l.isEmpty && decide l.Nodup) = true := by decide

/-- Whether a procedure is one of those in an enumeration. -/
def usedIn (p : Proc) (l : List Proc) : Bool := l.contains p

#guard usedIn .eutranAttach createSessionS11Attach
#guard !usedIn .detach createSessionS11Attach

end FiveGLean.TS29274.Procedures
