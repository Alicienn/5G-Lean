/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.PdnConnectivityReject

/-!
# TS 24.301 clause 6.5.4: UE requested bearer resource modification

Computable model of the bearer resource modification procedure: preconditions (6.5.4.1), the
BEARER RESOURCE MODIFICATION REQUEST content (6.5.4.2), acceptance (6.5.4.3), the checks of the
TFT by the network and the reject (6.5.4.4.1), the handling of ESM cause #26 with timer T3396
(6.5.4.4.2). The back-off timers and the abnormal cases are in
`BearerModificationBackoff`. The back-off effects reuse the vocabulary of the PDN connectivity reject
(`BackoffIe`, `BlockEnd`, `Decision`). Every `@[req]` declaration cites at most four requirements,
all of which it encodes.
-/

namespace FiveGLean.TS24301.BearerMod

open FiveGLean.Spec
open FiveGLean.TS24301.Pdn (BackoffIe BlockEnd Decision ReattemptIndicator PtiState)

/-! ## 6.5.4.1 and 6.5.4.2 Initiation -/

/-- No modification of bearer resources for the PDN connection for emergency bearer services. -/
@[req "REQ-24301-6.5.4.1-001"]
def mayRequestModification (emergencyPdn : Bool) : Bool := !emergencyPdn

/-- A change of 3GPP PS data off status is sent even if T3396 or the back-off timer runs or is
deactivated. -/
@[req "REQ-24301-6.5.4.1-002"]
def mayInitiateDespiteBackoff (psDataOffChange timerRunningOrDeactivated : Bool) : Bool :=
  psDataOffChange || !timerRunningOrDeactivated

/-- The UE side of a modification transaction. -/
structure Txn where
  state : PtiState
  t3481 : Bool
  pti : Option Nat
  expiries : Nat := 0
  deriving DecidableEq, Repr

/-- The BEARER RESOURCE MODIFICATION REQUEST. -/
structure ModificationRequest where
  ebiForPacketFilter : Nat
  deriving DecidableEq, Repr

/-- The request sent and the transaction it starts. -/
structure Initiated where
  request : ModificationRequest
  txn : Txn
  deriving DecidableEq, Repr

/-- The UE sends the request with the EPS bearer identity of the traffic flow aggregate, starts
T3481 and enters PROCEDURE TRANSACTION PENDING. -/
@[req "REQ-24301-6.5.4.2-001", req "REQ-24301-6.5.4.2-002"]
def initiation (bearerId pti : Nat) : Initiated := ⟨⟨bearerId⟩, ⟨.pending, true, some pti, 0⟩⟩

/-- TFT operation code of the request. -/
inductive TftOp where
  | noOp | createNew | replace | add | delete | deleteExisting
  deriving DecidableEq, Repr

/-- Intention of the UE. -/
inductive Purpose where
  | changeGbrOnly | modifyFilters | releaseResources
  deriving DecidableEq, Repr

/-- A modification uses replace or add and a release uses delete; a GBR change alone uses
"no TFT operation". -/
@[req "REQ-24301-6.5.4.2-005", req "REQ-24301-6.5.4.2-008"]
def tftOpFor (p : Purpose) (addFilters : Bool) : TftOp :=
  match p with
  | .changeGbrOnly => .noOp
  | .modifyFilters => if addFilters then .add else .replace
  | .releaseResources => .delete

/-- The TFT operation of the request and the packet filter identifiers of the parameters list. -/
structure TftRequest where
  op : TftOp
  filterIds : List Nat
  deriving DecidableEq, Repr

/-- A GBR change without a change of packet filters: "no TFT operation" with the identifiers of the
filters it applies to. -/
@[req "REQ-24301-6.5.4.2-003"]
def gbrChange (filterIds : List Nat) : TftRequest := ⟨.noOp, filterIds⟩

/-- Whether the requested GBR is put in the Required traffic flow QoS IE. -/
def includesRequiredQos (p : Purpose) (gbrBearer wantsGbrChange releaseAll : Bool) : Bool :=
  match p with
  | .changeGbrOnly => true
  | .modifyFilters => gbrBearer && wantsGbrChange
  | .releaseResources => gbrBearer && !releaseAll

/-- The Required traffic flow QoS IE. -/
structure RequiredQosIe where
  qci : Nat
  gbr : Nat
  deriving DecidableEq, Repr

/-- The new GBR goes into the Required traffic flow QoS IE when the case calls for it. -/
@[req "REQ-24301-6.5.4.2-004", req "REQ-24301-6.5.4.2-007", req "REQ-24301-6.5.4.2-009"]
def requiredQos (p : Purpose) (gbrBearer wantsGbrChange releaseAll : Bool)
    (currentQci newGbr : Nat) : Option RequiredQosIe :=
  if includesRequiredQos p gbrBearer wantsGbrChange releaseAll then some ⟨currentQci, newGbr⟩
  else none

/-- When adding filters, the parameters list names one existing filter they are linked to. -/
@[req "REQ-24301-6.5.4.2-006"]
def linkedFilter (op : TftOp) (existing : Nat) : Option Nat :=
  if op == .add then some existing else none

/-- Header compression renegotiation when the network supports it. -/
@[req "REQ-24301-6.5.4.2-010"]
def includesHeaderCompression (renegotiate networkSupportsCpCiot networkSupportsHc : Bool) : Bool :=
  renegotiate && networkSupportsCpCiot && networkSupportsHc

/-- What holds after an inter-system change from N1 mode to S1 mode. -/
structure AfterN1ToS1 where
  singleRegistration : Bool
  interworkingWithoutN26Unsupported : Bool
  ipPdnType : Bool
  ueSupportsCpCiotAndHc : Bool
  networkSupportsCpCiotAndHc : Bool
  deriving DecidableEq, Repr

/-- The request that negotiates the header compression configuration. -/
structure HcNegotiation where
  configuration : Nat
  deriving DecidableEq, Repr

/-- After the change, when all conditions hold, the UE sends a request with the header compression
configuration. -/
@[req "REQ-24301-6.5.4.2-011"]
def negotiateAfterN1ToS1 (c : AfterN1ToS1) (configuration : Nat) : Option HcNegotiation :=
  if c.singleRegistration && c.interworkingWithoutN26Unsupported && c.ipPdnType &&
      c.ueSupportsCpCiotAndHc && c.networkSupportsCpCiotAndHc then
    some ⟨configuration⟩
  else none

/-- The PS data off status is set only if the network indicated support at activation, or the PDU
session was established in N1 mode. -/
@[req "REQ-24301-6.5.4.2-013", req "REQ-24301-6.5.4.2-014"]
def setsPsDataOffStatus (networkIndicatedSupport establishedInN1 : Bool) : Bool :=
  networkIndicatedSupport || establishedInN1

/-- The protocol configuration options of a PS data off change carry the status only then. -/
@[req "REQ-24301-6.5.4.2-012"]
def psDataOffOption (networkIndicatedSupport establishedInN1 status : Bool) : Option Bool :=
  if setsPsDataOffStatus networkIndicatedSupport establishedInN1 then some status else none

/-- For a dedicated bearer at least one own uplink packet filter remains, or none of its own. -/
@[req "REQ-24301-6.5.4.2-015"]
def keepsUplinkFilter (dedicated : Bool) (ownFilters ownUplinkFilters : Nat) : Bool :=
  !dedicated || ownFilters == 0 || ownUplinkFilters ≥ 1

/-- The QCI of the Required traffic flow QoS IE is the current one. -/
def requiredQci (currentQci : Nat) : Nat := currentQci

/-- The service-level-AA payload type. -/
inductive C2PayloadType where
  | c2Authorization
  deriving DecidableEq, Repr

/-- The service-level-AA container of the extended protocol configuration options. -/
structure C2Container where
  caaLevelUavId : Nat
  payloadType : Option C2PayloadType
  payload : Nat
  deriving DecidableEq, Repr

/-- To authorize C2 communication over an existing USS PDN connection the request carries the
container with the CAA level UAV ID, the payload type when provided and the payload. -/
@[req "REQ-24301-6.5.4.2-017", req "REQ-24301-6.5.4.2-018", req "REQ-24301-6.5.4.2-019",
  req "REQ-24301-6.5.4.2-020"]
def c2Container (authorizesC2 ussConnection typeProvided : Bool) (caaLevelUavId payload : Nat) :
    Option C2Container :=
  if authorizesC2 && ussConnection then
    some ⟨caaLevelUavId, if typeProvided then some .c2Authorization else none, payload⟩
  else none

/-- The request may be used for the NBIFOM procedures. -/
def mayUseForNbifom (nbifom : Bool) : Bool := nbifom

/-- Content of a Traffic flow aggregate IE that carries no information. -/
structure EmptyTft where
  length : Nat
  opCode : Nat
  eBit : Bool
  filterCount : Nat
  bearerId : Nat
  deriving DecidableEq, Repr

/-- When no traffic flow aggregate is needed, the IE has length 1, TFT operation code "000", E bit
zero and no packet filter. -/
@[req "REQ-24301-6.5.4.2-024", req "REQ-24301-6.5.4.2-025", req "REQ-24301-6.5.4.2-026",
  req "REQ-24301-6.5.4.2-027"]
def unneededAggregate (needed : Bool) (built : EmptyTft) (defaultBearerId : Nat) : EmptyTft :=
  if needed then built else ⟨1, 0, false, 0, defaultBearerId⟩

/-- Its number of packet filters is zero and its bearer identity for packet filter is that of the
default bearer. -/
@[req "REQ-24301-6.5.4.2-028", req "REQ-24301-6.5.4.2-029"]
def unneededBearer (needed : Bool) (built : EmptyTft) (defaultBearerId : Nat) : EmptyTft :=
  unneededAggregate needed built defaultBearerId

/-! ## 6.5.4.3 Accepted by the network -/

/-- Procedure the MME starts on acceptance. -/
inductive NetworkProcedure where
  | activateDedicated | modify | deactivate
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.4.3-001" "REQ-24301-6.5.4.3-002"]
def acceptedProcedure (needsNewBearer releasesBearer headerCompressionOnly : Bool) : NetworkProcedure :=
  if headerCompressionOnly then .modify
  else if needsNewBearer then .activateDedicated
  else if releasesBearer then .deactivate
  else .modify

/-- A release leaving only uplink filters may lead to deactivation of the bearer. -/
def mayDeactivate (onlyUplinkFiltersLeft : Bool) : Bool := onlyUplinkFiltersLeft

/-- A network request with the PTI of the transaction stops T3481 and ends it; the PTI is not
released at once. -/
@[req "REQ-24301-6.5.4.3-004", req "REQ-24301-6.5.4.3-005"]
def onNetworkRequest (u : Txn) (pti : Nat) : Option Txn :=
  if u.pti = some pti then some { u with state := .inactive, t3481 := false } else none

/-- The UE checks that the identity of a dedicated activation request is not used by any bearer
context. -/
@[req "REQ-24301-6.5.4.3-006"]
def dedicatedEbiUnused (usedEbis : List Nat) (ebi : Nat) : Bool := !usedEbis.contains ebi

/-- The MODIFY EPS BEARER CONTEXT REQUEST that removes replaced packet filters. -/
structure CleanupModify where
  pti : Nat
  deletedFilters : List Nat
  deriving DecidableEq, Repr

/-- After a successful dedicated activation the network may delete the filters the UE indicated and
for which it created new ones, with PTI "no procedure transaction identity assigned". -/
@[req "REQ-24301-6.5.4.3-010", req "REQ-24301-6.5.4.3-011"]
def cleanupModification (dedicatedActivated : Bool) (indicatedByUe createdNew : List Nat) :
    Option CleanupModify :=
  if dedicatedActivated then some ⟨0, indicatedByUe.filter fun f => createdNew.contains f⟩
  else none

/-! ## 6.5.4.4.1 Reject and TFT checks by the network -/

/-- A BEARER RESOURCE MODIFICATION REJECT. -/
structure ModificationReject where
  pti : Nat
  cause : Nat
  backoff : Option Nat := none
  reattempt : Option ReattemptIndicator := none
  deriving DecidableEq, Repr

/-- A request that cannot be accepted is rejected with the PTI and the cause. -/
@[req "REQ-24301-6.5.4.4.1-001", req "REQ-24301-6.5.4.4.1-002"]
def rejectContent (cannotAccept : Bool) (pti cause : Nat) : Option ModificationReject :=
  if cannotAccept then some { pti, cause } else none

/-- LIPA and SIPTO at the local network PDN connections are rejected with #60, and so is, with its
own cause, a request whose new TFT is not available. -/
@[req "REQ-24301-6.5.4.4.1-003", req "REQ-24301-6.5.4.4.1-004"]
def rejectForConnection (lipaOrSipto tftAvailable : Bool) (pti cause : Nat) :
    Option ModificationReject :=
  if lipaOrSipto then some { pti, cause := 60 }
  else if !tftAvailable then some { pti, cause }
  else none

/-- Semantic errors in TFT operations (case a). -/
inductive OpError where
  | unknownOperation   -- case 1
  | defaultWithoutTft  -- case 2
  | deleteWouldEmpty   -- case 3
  deriving DecidableEq, Repr

/-- What the network does after checking the TFT. -/
inductive TftOutcome where
  | reject (cause : Nat)
  | proceed (op : TftOp)
  | removeDefaultTft
  | deleteTftThenDeactivate
  deriving DecidableEq, Repr

/-- Case 1 is rejected with #41; case 2 becomes "create new TFT" for a replace or add. -/
@[req "REQ-24301-6.5.4.4.1-005", req "REQ-24301-6.5.4.4.1-007"]
def semanticOpOutcome (e : OpError) (op : TftOp) : Option TftOutcome :=
  match e with
  | .unknownOperation => some (.reject 41)
  | .defaultWithoutTft => some (.proceed (if op == .delete then .deleteExisting else .createNew))
  | .deleteWouldEmpty => none

/-- After the deletion of the last filters of a dedicated bearer the bearer is deactivated; for the
default bearer the TFT is removed. -/
@[req "REQ-24301-6.5.4.4.1-009"]
def deleteWouldEmptyOutcome (dedicatedBearer : Bool) : TftOutcome :=
  if dedicatedBearer then .deleteTftThenDeactivate else .removeDefaultTft

/-- What the network does with a request once the other checks of the TFT are done. -/
inductive TftResult where
  | reject (cause : Nat)
  | modify (ebi : Nat) (op : TftOp) (filterIds : List Nat)
  | deleteTftAndDeactivate
  | removeTft (ebi : Nat)
  deriving DecidableEq, Repr

/-- A delete on a default bearer without TFT: without a further error, a modification of that
bearer with "delete existing TFT". -/
@[req "REQ-24301-6.5.4.4.1-006"]
def deleteWithoutTft (laterError : Option Nat) (ebi : Nat) : TftResult :=
  match laterError with
  | some cause => .reject cause
  | none => .modify ebi .deleteExisting []

/-- A delete that would empty the TFT: without a further error, the TFT of a dedicated bearer is
deleted and the bearer deactivated, and that of the default bearer is removed. -/
@[req "REQ-24301-6.5.4.4.1-008", req "REQ-24301-6.5.4.4.1-010"]
def deleteLastFilters (dedicatedBearer : Bool) (laterError : Option Nat) (ebi : Nat) : TftResult :=
  match laterError with
  | some cause => .reject cause
  | none => if dedicatedBearer then .deleteTftAndDeactivate else .removeTft ebi

/-- A replace or delete naming a filter that does not exist is no error: without a further one, the
filters are added, or the deletion is carried out. -/
@[req "REQ-24301-6.5.4.4.1-011", req "REQ-24301-6.5.4.4.1-012"]
def missingFilter (replace : Bool) (laterError : Option Nat) (ebi : Nat) (filterIds : List Nat) :
    TftResult :=
  match laterError with
  | some cause => .reject cause
  | none => .modify ebi (if replace then .add else .delete) filterIds

/-- Syntactical errors in TFT operations (case b). -/
inductive OpSyntaxError where
  | emptyFilterList | noOpWithFilters | replaceMissing | deleteMissing | otherCoding | noOpEmptyParameters
  deriving DecidableEq, Repr

/-- The syntactical errors of TFT operations other than a missing filter give #42. -/
@[req "REQ-24301-6.5.4.4.1-013"]
def syntaxOpOutcome : OpSyntaxError → TftOutcome
  | .replaceMissing => .proceed .add
  | .deleteMissing => .proceed .delete
  | _ => .reject 42

/-- A packet filter that no packet can match, or a dedicated bearer left without an uplink filter,
is rejected with #44. -/
@[req "REQ-24301-6.5.4.4.1-014"]
def semanticFilterError (ineffective dedicatedBearer noUplinkFilter : Bool) : Option Nat :=
  if ineffective || (dedicatedBearer && noUplinkFilter) then some 44 else none

/-- Duplicate precedence values: filters of dedicated bearers are deleted and those bearers
deactivated; a default bearer filter releases the PDN connection (detach "re-attach required" for
the last connection without EMM-REGISTERED without PDN connection). -/
structure PrecedenceResolution where
  deletesOldFilters : Bool := false
  deactivatesDedicated : Bool := false
  releasesPdnConnection : Bool := false
  detachReattach : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-24301-6.5.4.4.1-015" "REQ-24301-6.5.4.4.1-016"]
def duplicatePrecedenceDedicated (processedOk : Bool) : PrecedenceResolution :=
  { deletesOldFilters := processedOk, deactivatesDedicated := processedOk }

@[req "REQ-24301-6.5.4.4.1-017" "REQ-24301-6.5.4.4.1-018"]
def duplicatePrecedenceDefault (lastPdn emmRegWithoutPdnSupported : Bool) : PrecedenceResolution :=
  { releasesPdnConnection := true, detachReattach := lastPdn && !emmRegWithoutPdnSupported }

/-- Identical identifiers after a replace or add, and other coding errors of packet filters, are
rejected with #45. -/
@[req "REQ-24301-6.5.4.4.1-019"]
def syntaxFilterError (replaceOrAdd duplicateIdentifiers otherCodingError : Bool) : Option Nat :=
  if (replaceOrAdd && duplicateIdentifiers) || otherCodingError then some 45 else none

/-- The reject may carry a Back-off timer value. -/
@[req "REQ-24301-6.5.4.4.1-020"]
def withBackoff (r : ModificationReject) (backoff : Option Nat) : ModificationReject :=
  { r with backoff }

/-- A Back-off timer value IE may be included; #26 is not used for APN based congestion control. -/
@[req "REQ-24301-6.5.4.4.1-021"]
def rejectCauseAllowed (cause : Nat) (apnCongestionControl : Bool) : Bool := !(cause == 26 && apnCongestionControl)

/-- The Re-attempt indicator may accompany a back-off timer for causes other than #26. -/
@[req "REQ-24301-6.5.4.4.1-022"]
def mayIncludeReattempt (cause : Nat) (backoffIncluded : Bool) : Bool := backoffIncluded && cause != 26

/-! ## The UE after a reject: values without a timer and after a switch off -/

/-- Without a back-off timer value the UE may send again (clause 6.3.5). -/
@[req "REQ-24301-6.5.4.4.2-012"]
def noBackoffResend (ie : BackoffIe) : Decision := if ie == .absent then { mayResend := true } else {}

/-- Remaining T3396 after switch off. -/
@[req "REQ-24301-6.5.4.4.2-013", req "REQ-24301-6.5.4.4.2-014"]
def t3396AfterSwitchOn (t1 : Nat) (elapsed : Option Nat) : Option Nat :=
  FiveGLean.TS24301.Pdn.t3396AfterSwitchOn t1 elapsed true

end FiveGLean.TS24301.BearerMod
