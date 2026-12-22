/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.DataPduSessionUpdatedData

/-!
# TS 29.502 clauses 6.1.6.2.27 to 6.1.6.2.38: context retrieval, tunnel, status and errors
-/

namespace FiveGLean.TS29502.Data.SmContextRetrieved

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContextRetrievedData`. -/
inductive A where
  | ueEpsPdnConnection | smContext | smallDataRateStatus | apnRateStatus | dlDataWaitingInd
  | afCoordinationInfo
  deriving DecidableEq, Repr

/-- Facts of the context: what the request asked for (`smContextType` absent or
EPS_PDN_CONNECTION, complete context, AF coordination) and the state of the session. -/
inductive F where
  | askedEpsPdnConnection | askedCompleteContext | askedAfCoordination
  | n26SmallDataStatus | n26ApnStatus | bufferedDownlinkForEps
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.27-001"]
def ueEpsPdnConnection : R :=
  shall .ueEpsPdnConnection (.is .askedEpsPdnConnection)
    ["MME/SGSN UE EPS PDN connection"] (.is .askedEpsPdnConnection)

@[req "REQ-29502-6.1.6.2.27-002"]
def ueEpsPdnConnectionEmpty : R :=
  shall .ueEpsPdnConnection (.or (.is .askedCompleteContext) (.is .askedAfCoordination)) [""]
    (.or (.is .askedCompleteContext) (.is .askedAfCoordination))

@[req "REQ-29502-6.1.6.2.27-003"]
def smContext : R := shall .smContext (.is .askedCompleteContext)

@[req "REQ-29502-6.1.6.2.27-004" "REQ-29502-6.1.6.2.27-005"]
def smallDataRateStatus : R :=
  shall .smallDataRateStatus (.is .n26SmallDataStatus) ["small data rate control status"]

@[req "REQ-29502-6.1.6.2.27-006" "REQ-29502-6.1.6.2.27-007"]
def apnRateStatus : R :=
  shall .apnRateStatus (.is .n26ApnStatus) ["APN rate control status"]

@[req "REQ-29502-6.1.6.2.27-008" "REQ-29502-6.1.6.2.27-009"]
def dlDataWaitingInd : R :=
  shall .dlDataWaitingInd
    (.and (.is .askedEpsPdnConnection) (.is .bufferedDownlinkForEps)) ["true", "false"]

@[req "REQ-29502-6.1.6.2.27-010"]
def afCoordinationInfo : R := shall .afCoordinationInfo (.is .askedAfCoordination)

/-- All rules of the table. -/
def rules : List R :=
  [ueEpsPdnConnection, ueEpsPdnConnectionEmpty, smContext, smallDataRateStatus, apnRateStatus,
    dlDataWaitingInd, afCoordinationInfo]

#guard !valid rules (ctx [.askedCompleteContext]) (msg [])

end FiveGLean.TS29502.Data.SmContextRetrieved

namespace FiveGLean.TS29502.Data.TunnelInfo

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `TunnelInfo`. -/
inductive A where
  | ipv4Addr | ipv6Addr | gtpTeid | anType
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | maPduOverN16
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.28-001" "REQ-29502-6.1.6.2.28-002" "REQ-29502-6.1.6.2.28-003"]
def ipv4Addr : R := shall .ipv4Addr (.not (.has .ipv6Addr)) ["GTP tunnel IPv4 address"]

@[req "REQ-29502-6.1.6.2.28-004" "REQ-29502-6.1.6.2.28-005" "REQ-29502-6.1.6.2.28-006"]
def ipv6Addr : R := shall .ipv6Addr (.not (.has .ipv4Addr)) ["GTP tunnel IPv6 address"]

@[req "REQ-29502-6.1.6.2.28-007"]
def gtpTeid : R := shall .gtpTeid .always ["4-octet GTP TEID"]

/-- With both addresses, the single TEID is shared by both. -/
@[req "REQ-29502-6.1.6.2.28-008"]
def teidOf (teid : BitVec 32) (_address : String) : BitVec 32 := teid

/-- The TEID does not depend on which address of the tunnel is used. -/
@[req "REQ-29502-6.1.6.2.28-008"]
theorem teid_shared (teid : BitVec 32) (v4 v6 : String) : teidOf teid v4 = teidOf teid v6 := rfl

@[req "REQ-29502-6.1.6.2.28-009"]
def anType : R := shall .anType (.is .maPduOverN16) ["access type of the N9 tunnel"]

/-- All rules of the table. -/
def rules : List R := [ipv4Addr, ipv6Addr, gtpTeid, anType]

#guard !valid rules (ctx []) (msg [(.gtpTeid, "4-octet GTP TEID")])
#guard valid rules (ctx []) (msg [(.gtpTeid, "4-octet GTP TEID"),
  (.ipv6Addr, "GTP tunnel IPv6 address")])

/-- A valid tunnel information has at least one address. -/
@[req "REQ-29502-6.1.6.2.28-002" "REQ-29502-6.1.6.2.28-005"]
theorem has_address (f : F → Bool) (m : Msg A String) (h : valid rules f m = true) :
    (m .ipv4Addr).isSome = true ∨ (m .ipv6Addr).isSome = true := by
  cases hv : (m .ipv6Addr).isSome with
  | true => exact Or.inr rfl
  | false =>
    exact Or.inl (valid_required (r := ipv4Addr) h (by simp [rules]) rfl
      (by simp [ipv4Addr, shall, Cond.eval, hv]))

end FiveGLean.TS29502.Data.TunnelInfo

namespace FiveGLean.TS29502.Data.StatusInfo

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `StatusInfo`. -/
inductive A where
  | resourceStatus | cause | remoteError | cnAssistedRanPara | anType
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | sentByVsmfOrIsmfToAmf | hrOrIsmfSession | causeFromRemote | causeCnAssistedRanTuning
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.29-001"]
def resourceStatus : R := shall .resourceStatus .always ["status of the resource"]

@[req "REQ-29502-6.1.6.2.29-002"]
def cause : R := permitted .cause .always ["cause of the status change"]

@[req "REQ-29502-6.1.6.2.29-003" "REQ-29502-6.1.6.2.29-004"]
def remoteError : R :=
  permitted .remoteError (.is .sentByVsmfOrIsmfToAmf) ["true", "false"]

@[req "REQ-29502-6.1.6.2.29-005"]
def remoteErrorTrue : R :=
  shall .remoteError (.and (.is .hrOrIsmfSession) (.is .causeFromRemote)) ["true"]
    (.is .causeFromRemote)

@[req "REQ-29502-6.1.6.2.29-006" "REQ-29502-6.1.6.2.29-007"]
def cnAssistedRanPara : R :=
  shall .cnAssistedRanPara (.is .causeCnAssistedRanTuning) ["CN assisted RAN parameters tuning"]

@[req "REQ-29502-6.1.6.2.29-008"]
def anType : R := permitted .anType .always ["access type of the PDU session"]

/-- All rules of the table. -/
def rules : List R := [resourceStatus, cause, remoteError, remoteErrorTrue, cnAssistedRanPara,
  anType]

#guard !valid rules (ctx []) (msg [])

end FiveGLean.TS29502.Data.StatusInfo

namespace FiveGLean.TS29502.Data.VsmfUpdateError

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `VsmfUpdateError` (`fiveGMmCauseValue` is `5gMmCauseValue`). -/
inductive A where
  | error | pti | n1smCause | n1SmInfoFromUe | unknownN1SmInfo | failedToAssignEbiList
  | ngApCause | fiveGMmCauseValue | recoveryTime | n4Info | n4InfoExt1 | n4InfoExt2 | n4InfoExt3
  | retryAfter | maxWaitingTime
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | ptiAvailable | n1smCauseAvailable | knownN1SmNotInterpreted | unknownN1SmReceived
  | ebiAssignFailed | ngapCauseForwardable | fivegmmCauseForwardable | n4Response
  | n4ExtraResponse | n4PsaChange | n4BpAndPsaChange | retryAfterFromAmf | maxWaitingTimeFromAmf
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.30-001"]
def error : R := shall .error .always ["ProblemDetails with a cause"]

@[req "REQ-29502-6.1.6.2.30-002" "REQ-29502-6.1.6.2.30-003"]
def pti : R := shall .pti (.is .ptiAvailable) ["PTI received from the UE"]

@[req "REQ-29502-6.1.6.2.30-004" "REQ-29502-6.1.6.2.30-005"]
def n1smCause : R := shall .n1smCause (.is .n1smCauseAvailable) ["5GSM cause from the UE"]

/-- A 5GSM cause as two hexadecimal characters of the cause value. -/
@[req "REQ-29502-6.1.6.2.30-006"]
def encodeN1smCause (cause : BitVec 8) : List Char :=
  FiveGLean.TS29502.Data.HsmfUpdateError.encode5gsmCause cause

/-- "Invalid mandatory information" is encoded as "60". -/
@[req "REQ-29502-6.1.6.2.30-007"]
theorem encode_cause_60 : encodeN1smCause 0x60 = ['6', '0'] := by decide

@[req "REQ-29502-6.1.6.2.30-008" "REQ-29502-6.1.6.2.30-009"]
def n1SmInfoFromUe : R :=
  shall .n1SmInfoFromUe (.is .knownN1SmNotInterpreted) ["n1SmInfoFromUe binary data"]

@[req "REQ-29502-6.1.6.2.30-010" "REQ-29502-6.1.6.2.30-011"]
def unknownN1SmInfo : R :=
  shall .unknownN1SmInfo (.is .unknownN1SmReceived) ["unknownN1SmInfo binary data"]

@[req "REQ-29502-6.1.6.2.30-012"]
def failedToAssignEbiList : R := shall .failedToAssignEbiList (.is .ebiAssignFailed)

@[req "REQ-29502-6.1.6.2.30-013"]
def ngApCause : R := shall .ngApCause (.is .ngapCauseForwardable) ["NGAP cause"]

@[req "REQ-29502-6.1.6.2.30-014"]
def fiveGMmCauseValue : R := shall .fiveGMmCauseValue (.is .fivegmmCauseForwardable)

@[req "REQ-29502-6.1.6.2.30-015"]
def n4Info : R := permitted .n4Info (.is .n4Response)

@[req "REQ-29502-6.1.6.2.30-016"]
def n4InfoExt1 : R := permitted .n4InfoExt1 (.is .n4ExtraResponse)

@[req "REQ-29502-6.1.6.2.30-017"]
def n4InfoExt2 : R := permitted .n4InfoExt2 (.is .n4PsaChange)

@[req "REQ-29502-6.1.6.2.30-018"]
def n4InfoExt3 : R := permitted .n4InfoExt3 (.is .n4BpAndPsaChange)

@[req "REQ-29502-6.1.6.2.30-019"]
def retryAfter : R := permitted .retryAfter (.is .retryAfterFromAmf)

@[req "REQ-29502-6.1.6.2.30-021" "REQ-29502-6.1.6.2.30-022"]
def maxWaitingTime : R :=
  shall .maxWaitingTime (.is .maxWaitingTimeFromAmf) ["maximum waiting time in seconds"]

/-- During the indicated period the (H-)SMF should not send a new Update request. -/
@[req "REQ-29502-6.1.6.2.30-020" "REQ-29502-6.1.6.2.30-023"]
def shouldHoldUpdate (now : Nat) (deadline : Option Nat) : Bool :=
  match deadline with
  | some d => decide (now < d)
  | none => false

/-- All rules of the table. -/
def rules : List R :=
  [error, pti, n1smCause, n1SmInfoFromUe, unknownN1SmInfo, failedToAssignEbiList, ngApCause,
    fiveGMmCauseValue, n4Info, n4InfoExt1, n4InfoExt2, n4InfoExt3, retryAfter, maxWaitingTime]

#guard !valid rules (ctx []) (msg [])
#guard shouldHoldUpdate 5 (some 10)

end FiveGLean.TS29502.Data.VsmfUpdateError

namespace FiveGLean.TS29502.Data.EpsPdnCnxInfo

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `EpsPdnCnxInfo`. -/
inductive A where
  | pgwS8cFteid | pgwNodeName | pgwChangeInfo | linkedBearerId
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | pgwNodeNameAvailable
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.31-001"]
def pgwNodeName : R := shall .pgwNodeName (.is .pgwNodeNameAvailable)

@[req "REQ-29502-6.1.6.2.31-002"]
def linkedBearerId : R :=
  shall .linkedBearerId .always ["default bearer ID of the PDU session moved to EPS"]

/-- All rules of the table. -/
def rules : List R := [pgwNodeName, linkedBearerId]

#guard !valid rules (ctx []) (msg [])

end FiveGLean.TS29502.Data.EpsPdnCnxInfo

namespace FiveGLean.TS29502.Data.EbiArpMapping

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `EbiArpMapping`. -/
inductive A where
  | epsBearerId | arp
  deriving DecidableEq, Repr

abbrev R := Rule A Unit String

@[req "REQ-29502-6.1.6.2.34-001"]
def epsBearerId : R := shall .epsBearerId .always ["EPS bearer identity"]

@[req "REQ-29502-6.1.6.2.34-002"]
def arp : R := shall .arp .always ["ARP of the EBI"]

/-- All rules of the table. -/
def rules : List R := [epsBearerId, arp]

#guard !valid rules (ctx []) (msg [(.arp, "ARP of the EBI")])

end FiveGLean.TS29502.Data.EbiArpMapping

namespace FiveGLean.TS29502.Data.SmContextCreateError

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContextCreateError`. -/
inductive A where
  | error | n1SmMsg | n2SmInfo | n2SmInfoType | recoveryTime
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | n1SmReceivedAndReturnable | n2ReturnOnXnSmfChange
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.35-001"]
def error : R := shall .error .always ["ProblemDetails with a cause"]

@[req "REQ-29502-6.1.6.2.35-002" "REQ-29502-6.1.6.2.35-003"]
def n1SmMsg : R :=
  shall .n1SmMsg (.is .n1SmReceivedAndReturnable) ["N1 SM message binary data"]

@[req "REQ-29502-6.1.6.2.35-004" "REQ-29502-6.1.6.2.35-005"]
def n2SmInfo : R :=
  shall .n2SmInfo (.is .n2ReturnOnXnSmfChange) ["N2 SM information binary data"]

@[req "REQ-29502-6.1.6.2.35-006" "REQ-29502-6.1.6.2.35-007"]
def n2SmInfoType : R := shall .n2SmInfoType (.has .n2SmInfo) ["NGAP IE type"]

/-- All rules of the table. -/
def rules : List R := [error, n1SmMsg, n2SmInfo, n2SmInfoType]

#guard !valid rules (ctx []) (msg [])

end FiveGLean.TS29502.Data.SmContextCreateError

namespace FiveGLean.TS29502.Data.SmContextUpdateError

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `SmContextUpdateError`. -/
inductive A where
  | error | n1SmMsg | n2SmInfo | n2SmInfoType | upCnxState | recoveryTime
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | n1ReturnToUe | n2ReturnToRan | upChangeRequested
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.36-001"]
def error : R := shall .error .always ["ProblemDetails with a cause"]

@[req "REQ-29502-6.1.6.2.36-002" "REQ-29502-6.1.6.2.36-003"]
def n1SmMsg : R := shall .n1SmMsg (.is .n1ReturnToUe) ["N1 SM message binary data"]

@[req "REQ-29502-6.1.6.2.36-004" "REQ-29502-6.1.6.2.36-005"]
def n2SmInfo : R := shall .n2SmInfo (.is .n2ReturnToRan) ["N2 SM information binary data"]

@[req "REQ-29502-6.1.6.2.36-006" "REQ-29502-6.1.6.2.36-007"]
def n2SmInfoType : R := shall .n2SmInfoType (.has .n2SmInfo) ["NGAP IE type"]

@[req "REQ-29502-6.1.6.2.36-008" "REQ-29502-6.1.6.2.36-009"]
def upCnxState : R := shall .upCnxState (.is .upChangeRequested)

/-- All rules of the table. -/
def rules : List R := [error, n1SmMsg, n2SmInfo, n2SmInfoType, upCnxState]

#guard !valid rules (ctx [.upChangeRequested]) (msg [(.error, "ProblemDetails with a cause")])

end FiveGLean.TS29502.Data.SmContextUpdateError

namespace FiveGLean.TS29502.Data.PduSessionCreateError

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `PduSessionCreateError`. -/
inductive A where
  | error | n1smCause | n1SmInfoToUe | backOffTimer | recoveryTime
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | requestHadN1SmInfoFromUe | n1SmNotInterpreted
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.37-001"]
def error : R := shall .error .always ["ProblemDetails with a cause"]

@[req "REQ-29502-6.1.6.2.37-002" "REQ-29502-6.1.6.2.37-003"]
def n1smCause : R := shall .n1smCause (.is .requestHadN1SmInfoFromUe) ["proposed 5GSM cause"]

/-- A 5GSM cause as two hexadecimal characters of the cause value. -/
@[req "REQ-29502-6.1.6.2.37-004"]
def encodeN1smCause (cause : BitVec 8) : List Char :=
  FiveGLean.TS29502.Data.HsmfUpdateError.encode5gsmCause cause

/-- "Invalid mandatory information" is encoded as "60". -/
@[req "REQ-29502-6.1.6.2.37-005"]
theorem encode_cause_60 : encodeN1smCause 0x60 = ['6', '0'] := by decide

@[req "REQ-29502-6.1.6.2.37-006" "REQ-29502-6.1.6.2.37-007"]
def n1SmInfoToUe : R :=
  shall .n1SmInfoToUe (.is .n1SmNotInterpreted) ["n1SmInfoToUe binary data"]

@[req "REQ-29502-6.1.6.2.37-008"]
def backOffTimer : R := permitted .backOffTimer .always ["back-off timer in seconds"]

@[req "REQ-29502-6.1.6.2.37-009"]
def recoveryTime : R :=
  permitted .recoveryTime .always ["UTC time of the (re)start of the service instance"]

/-- All rules of the table. -/
def rules : List R := [error, n1smCause, n1SmInfoToUe, backOffTimer, recoveryTime]

#guard !valid rules (ctx []) (msg [])

end FiveGLean.TS29502.Data.PduSessionCreateError

namespace FiveGLean.TS29502.Data.MmeCapabilities

open FiveGLean.Spec FiveGLean.TS29502.Data

/-- Attributes of `MmeCapabilities`. -/
inductive A where
  | nonIpSupported | ethernetSupported | upipSupported
  deriving DecidableEq, Repr

/-- Facts of the context referred to by the presence conditions. -/
inductive F where
  | nonIpSupported | ethernetSupported | upipEpsSupported
  deriving DecidableEq, Repr

abbrev R := Rule A F String

@[req "REQ-29502-6.1.6.2.38-001" "REQ-29502-6.1.6.2.38-002" "REQ-29502-6.1.6.2.38-003"]
def nonIpSupported : R :=
  shall .nonIpSupported (.is .nonIpSupported) ["true", "false"]

@[req "REQ-29502-6.1.6.2.38-004" "REQ-29502-6.1.6.2.38-005" "REQ-29502-6.1.6.2.38-006"]
def ethernetSupported : R :=
  shall .ethernetSupported (.is .ethernetSupported) ["true", "false"]

@[req "REQ-29502-6.1.6.2.38-007" "REQ-29502-6.1.6.2.38-008" "REQ-29502-6.1.6.2.38-009"]
def upipSupported : R := shall .upipSupported (.is .upipEpsSupported) ["true", "false"]

/-- All rules of the table. -/
def rules : List R :=
  [nonIpSupported, ethernetSupported, upipSupported,
    holds .nonIpSupported ["true"] (.is .nonIpSupported),
    holds .nonIpSupported ["false"] (.not (.is .nonIpSupported)),
    holds .ethernetSupported ["true"] (.is .ethernetSupported),
    holds .ethernetSupported ["false"] (.not (.is .ethernetSupported))]

#guard valid rules (ctx []) (msg [(.ethernetSupported, "false")])
#guard !valid rules (ctx [.ethernetSupported]) (msg [(.ethernetSupported, "false")])

end FiveGLean.TS29502.Data.MmeCapabilities
