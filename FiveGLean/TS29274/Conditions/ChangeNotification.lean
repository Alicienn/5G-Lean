/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.BearerResponses
import FiveGLean.TS29274.Conditions.CreateSession
import FiveGLean.TS29274.Conditions.CreateSessionResponse

/-!
# TS 29.274 clauses 7.3.14 and 7.3.15: Change Notification

The sending rules and element conditions of Change Notification Request and
Response.
-/

namespace FiveGLean.TS29274.ChangeNotification

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.CreateSession (LocationPart AreaState)
open FiveGLean.TS29274.Transport (Interface)

/-! ## The request -/

/-- The MME or S4-SGSN sends the request on S11 and S4 when the PGW asked for the
reporting and the node supports it. -/
@[req "REQ-29274-7.3.14-001"]
def requestSent (requestedByPgw supported : Bool) (i : Interface) : Bool :=
  fromCore i && requestedByPgw && supported

/-- The header TEID is the peer's control plane TEID on the interface used. -/
@[req "REQ-29274-7.3.14-002" "REQ-29274-7.3.15-004"]
def headerTeid (peerOnCore peerOnPgw : Nat) (i : Interface) : Option Nat :=
  if fromCore i then some peerOnCore else if toPgw i then some peerOnPgw else none

/-- A non zero MO Exception Data Counter may be reported later, when local
configuration says so. -/
@[req "REQ-29274-7.3.14-005"]
def mayDeferExceptionReport (deferralConfigured : Bool) (counter : Nat) : Bool :=
  deferralConfigured && decide (0 < counter)

/-! ## Secondary RAT usage -/

/-- What made the MME receive secondary RAT usage data. -/
inductive UsageTrigger where
  | connectionSuspend | enodebRelease | toUtranIu | toGeranGb | sgwRelocation
  | combinedHandoverSrns | routingAreaUpdate | periodic | mmeRelease
  deriving DecidableEq, Repr

/-- The inter RAT handovers and combined relocation among the triggers. -/
@[req "REQ-29274-7.3.14-009" "REQ-29274-7.3.14-010" "REQ-29274-7.3.14-012"]
def handoverTriggers : List UsageTrigger := [.toUtranIu, .toGeranGb, .combinedHandoverSrns]

/-- The MME shall send the message with the usage report on S11 for these
triggers, when the PLMN configured the reporting and the PGW's is active. The
location being reported or not plays no part. -/
@[req "REQ-29274-7.3.14-006" "REQ-29274-7.3.14-007" "REQ-29274-7.3.14-008"
  "REQ-29274-7.3.14-011"]
def usageRequestDue (plmnConfigured pgwReporting received : Bool) (t : UsageTrigger)
    (i : Interface) : Bool :=
  i == .s11 && plmnConfigured && pgwReporting && received &&
    (handoverTriggers ++
      [UsageTrigger.connectionSuspend, .enodebRelease, .sgwRelocation]).contains t

/-- It may also send it for periodic reports and for a release it started. -/
@[req "REQ-29274-7.3.14-013"]
def usageRequestAllowed (received : Bool) (t : UsageTrigger) (i : Interface) : Presence :=
  if i == .s11 && received && (t == .periodic || t == .mmeRelease) then .may else .none

/-- The SGW forwards the report to the PGW when the IRPGW flag is set. -/
@[req "REQ-29274-7.3.14-014"]
def sgwForwardsUsage (irpgw : Bool) (report : List UInt8) (i : Interface) : Option (List UInt8) :=
  if toPgw i && irpgw then some report else none

/-- A trigger at a procedure, as opposed to a periodic report or a release the
MME started. -/
def UsageTrigger.atProcedure (t : UsageTrigger) : Bool := t != .periodic && t != .mmeRelease

/-- The report element on S11: at a procedure only while the PGW's reporting is
active, and always for data otherwise received from the eNodeB. -/
@[req "REQ-29274-7.3.14-041" "REQ-29274-7.3.14-043"]
def usageReportElement (pgwReporting received : Bool) (t : UsageTrigger) (i : Interface) : Bool :=
  i == .s11 && received && (!t.atProcedure || pgwReporting)

/-- The flags of the report as (IRSGW, IRPGW): at a procedure the data is for
the PGW only, otherwise for the SGW and also for the PGW if its reporting is
active. -/
@[req "REQ-29274-7.3.14-042" "REQ-29274-7.3.14-044"]
def usageFlags (t : UsageTrigger) (pgwReporting : Bool) : Bool × Bool :=
  if t.atProcedure then (false, true) else (true, pgwReporting)

/-! ## Identities and indication -/

/-- How the IMSI appears in a message. -/
inductive ImsiUse where
  | absent | identifier | notAnIdentifier
  deriving DecidableEq, Repr

/-- The IMSI is left out only for an emergency attached UE without UICC, and does
not identify the UE when it is emergency attached and not authenticated. -/
@[req "REQ-29274-7.3.14-015" "REQ-29274-7.3.14-016"]
def imsiUse (emergency uiccless authenticated : Bool) : ImsiUse :=
  if emergency && uiccless then .absent
  else if emergency && !authenticated then .notAnIdentifier
  else .identifier

/-- The ME identity is sent for an emergency attached UE without UICC or without
an authenticated IMSI. -/
@[req "REQ-29274-7.3.14-018"]
def meiSent (emergency uiccless authenticated : Bool) : Bool :=
  emergency && (uiccless || !authenticated)

/-- The SGW forwards the IMSI, the ME identity, the LBI and the reporting area
information to the PGW. -/
@[req "REQ-29274-7.3.14-017" "REQ-29274-7.3.14-019" "REQ-29274-7.3.14-030"
  "REQ-29274-7.3.14-037"]
def sgwForwards (received : Option (List UInt8)) (i : Interface) : Option (List UInt8) :=
  if toPgw i then received else none

/-- The Indication element is sent when one of its flags is set. -/
@[req "REQ-29274-7.3.14-020"]
def indicationSent (flags : List Bool) : Bool := ContextTransfer.indicationPresent flags

/-- The Unauthenticated IMSI flag: an IMSI is sent that was not authenticated, for
an emergency attached UE. -/
@[req "REQ-29274-7.3.14-021"]
def unauthenticatedImsiFlag (imsiPresent authenticated emergency : Bool) : Bool :=
  imsiPresent && !authenticated && emergency

/-! ## Location -/

/-- The access the UE is located in. -/
inductive Access where
  | geran | utran | gan | eutran
  deriving DecidableEq, Repr

/-- The SGSN's location parts in GERAN, UTRAN and GAN. -/
@[req "REQ-29274-7.3.14-022"]
def sgsnLocation (a : Access) (available : LocationPart → Bool) : List LocationPart :=
  if a == .eutran then [] else [.cgi, .sai, .rai].filter available

/-- What the Change Reporting Action asked the MME for. -/
inductive LocationRequest where
  | ecgi | tai | ecgiAndTai | taiAndMacroEnodeb | macroEnodeb
  deriving DecidableEq, Repr

/-- The MME's location parts in E-UTRAN, according to what was asked. -/
@[req "REQ-29274-7.3.14-023"]
def mmeLocation (a : Access) (r : LocationRequest) : List LocationPart :=
  if a != .eutran then []
  else match r with
    | .ecgi => [.ecgi]
    | .tai => [.tai]
    | .ecgiAndTai => [.ecgi, .tai]
    | .taiAndMacroEnodeb => [.tai, .macroENodeBId]
    | .macroEnodeb => [.macroENodeBId]

/-- The SGW forwards the location and CSG information to the PGW when it supports
the feature. -/
@[req "REQ-29274-7.3.14-024" "REQ-29274-7.3.14-026"]
def sgwForwardsIfSupported (supports : Bool) (received : Option (List UInt8)) (i : Interface) :
    Option (List UInt8) :=
  if toPgw i && supports then received else none

/-- The kind of cell. -/
inductive Cell where
  | csg | hybrid | open_
  deriving DecidableEq, Repr

/-- User CSG Information in a CSG or hybrid cell, when the PGW or PCRF asked for
it. -/
@[req "REQ-29274-7.3.14-025"]
def csgInformationSent (cell : Cell) (requested : Bool) : Bool := cell != .open_ && requested

/-- The PGW's control plane address, on S4 and on S11. -/
@[req "REQ-29274-7.3.14-027" "REQ-29274-7.3.14-028"]
def pgwAddress (address : Nat) (i : Interface) : Option Nat :=
  if fromCore i then some address else none

/-- The LBI naming the PDN connection, from the MME or SGSN. -/
@[req "REQ-29274-7.3.14-029"]
def connectionBearer (bearer : Nat) (i : Interface) : Option Nat :=
  if fromCore i then some bearer else none

/-! ## Presence reporting areas -/

/-- For each area whose reporting was just started or modified, whether the UE is
inside, outside, or the area is inactive. -/
@[req "REQ-29274-7.3.14-031" "REQ-29274-7.3.14-032" "REQ-29274-7.3.14-034"]
def newAreaInformation (supports : Bool) (areas : List Nat) (state : Nat → AreaState)
    (i : Interface) : List (Nat × AreaState) :=
  BearerResponses.presenceInformation supports areas state i

/-- One entry for each active area the UE has newly entered or left. -/
@[req "REQ-29274-7.3.14-036"]
def movedAreaInformation (supports : Bool) (active : List Nat) (wasInside isInside : Nat → Bool)
    (i : Interface) : List (Nat × Bool) :=
  if supports && fromCore i then
    (active.filter fun a => wasInside a != isInside a).map fun a => (a, isInside a)
  else []

/-! ## MO Exception Data Counter and PSCell -/

/-- A non zero counter the MME needs to send, on S11. -/
@[req "REQ-29274-7.3.14-038"]
def exceptionCounter (counter : Nat) (i : Interface) : Option Nat :=
  if i == .s11 && decide (0 < counter) then some counter else none

/-- Counting an event: the timestamp is the time the counter left zero. -/
@[req "REQ-29274-7.3.14-039"]
def countException (counter : Nat × Nat) (now : Nat) : Nat × Nat :=
  (counter.1 + 1, if counter.1 = 0 then now else counter.2)

/-- The SGW includes the counter it received towards the PGW. -/
@[req "REQ-29274-7.3.14-040"]
def sgwForwardsCounter (received : Option (Nat × Nat)) (i : Interface) : Option (Nat × Nat) :=
  if toPgw i then received else none

/-- The PSCell ID the MME got from the eNodeB, on S11. -/
@[req "REQ-29274-7.3.14-048"]
def psCellSent (fromEnodeb : Option Nat) (i : Interface) : Option Nat :=
  BearerResponses.psCell fromEnodeb i

/-- In a shared network where the MME and PGW have the same PLMN, the primary PLMN
goes in the ECGI and the common one in the SAI or CGI. -/
@[req "REQ-29274-7.3.14-049"]
def sharedPlmnLocation (samePlmn : Bool) (primary common : Nat) : Option (Nat × Nat) :=
  CreateSession.sharedPlmnToPgw samePlmn primary common

/-- The core network operator is the PLMN of the TAI, RAI, UCI and Serving
Network. -/
@[req "REQ-29274-7.3.14-050"]
def notificationOperatorFields (coreOperator : Nat) : CreateSession.OperatorFields :=
  CreateSession.operatorFields coreOperator

/-! ## The response -/

/-- What an SGW may do with a Change Notification Request. -/
inductive SgwHandling where
  | process | discardSilently
  deriving DecidableEq, Repr

/-- An SGW without the feature may drop the request silently. -/
@[req "REQ-29274-7.3.15-002"]
def sgwHandling (supports : Bool) : List SgwHandling :=
  if supports then [.process] else [.process, .discardSilently]

/-- Without a response the MME or SGSN may mark the SGW as not supporting the
feature, and otherwise sends again at the next change of location. -/
@[req "REQ-29274-7.3.15-003"]
def sendsAtNextChange (markedUnsupported locationChanged : Bool) : Bool :=
  !markedUnsupported && locationChanged

/-- The receiver drops the message silently when it does not know the IMSI, or,
for an emergency attached UE without UICC or authenticated IMSI, the IMEI. -/
@[req "REQ-29274-7.3.15-006"]
def discardResponse (imsiKnown imeiKnown emergency uiccless authenticated : Bool) : Bool :=
  if meiSent emergency uiccless authenticated then !imeiKnown else !imsiKnown

/-- What the MME or SGSN does about a PDN connection that was not found. -/
inductive NotFoundAction where
  | stopReporting | disconnectPdn | deleteLocally
  deriving DecidableEq, Repr

/-- With the CS bit set the connection is unknown to the PGW: reporting stops for
all its bearers and it is disconnected. With the bit clear it is unknown to the
SGW: reporting stops and it is deleted locally. -/
@[req "REQ-29274-7.3.15-007" "REQ-29274-7.3.15-008" "REQ-29274-7.3.15-010"]
def onNotFound (csBit : Bool) : List NotFoundAction :=
  if csBit then [.stopReporting, .disconnectPdn] else [.stopReporting, .deleteLocally]

/-- An SGW that does not have the connection answers with the CS bit clear. -/
@[req "REQ-29274-7.3.15-009"]
def sgwNotFoundBit (existsInSgw : Bool) : Option Bool :=
  if existsInSgw then none else some false

/-- A reported counter is reset when the response arrives. -/
@[req "REQ-29274-7.3.15-012"]
def afterResponse (counterWasSent : Bool) (counter : Nat × Nat) : Nat × Nat :=
  if counterWasSent then (0, counter.2) else counter

/-- The identity elements of the response. -/
inductive Identity where
  | imsi | mei
  deriving DecidableEq, Repr

/-- The IMSI and the ME identity are in the response when the request had them. -/
@[req "REQ-29274-7.3.15-013" "REQ-29274-7.3.15-014"]
def responseIdentities (requestHadImsi requestHadMei : Bool) : List Identity :=
  (if requestHadImsi then [.imsi] else []) ++ (if requestHadMei then [.mei] else [])

/-- The reporting actions, when the mechanism is started, stopped or modified, the
PGW giving the value of the action. -/
@[req "REQ-29274-7.3.15-011" "REQ-29274-7.3.15-015" "REQ-29274-7.3.15-016"]
def responseReportingAction (action : Option Nat) (i : Interface) : Option Nat :=
  CreateBearer.reportingAction action i

/-- The Presence Reporting Area Action on S5, S8, S11 and S4. -/
@[req "REQ-29274-7.3.15-017"]
def responseAreaAction (action : Option Nat) (i : Interface) : Option Nat :=
  CreateSessionResponse.areaAction action i

end FiveGLean.TS29274.ChangeNotification
