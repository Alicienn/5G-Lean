/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: RRC inactive, connection suspend/resume and N2 notification (clause 4.8)

Executable model of the Connection Inactive, Suspend and Resume procedures and of
the UE state transition notification.
-/

namespace FiveGLean.TS23502.RrcState

open FiveGLean.Spec

/-- What the serving NG-RAN node knows about a connected UE. -/
structure RanUe where
  rrcConnected : Bool
  inactiveAssistance : Bool
  mtHandlingRequested : Bool
  edrxSeconds : Nat
  activePduSessions : Nat
  cpUpOptimisation : Bool
  deriving DecidableEq, Repr

/-- The node may initiate the Connection Inactive procedure for a connected UE
with RRC Inactive Assistance Information. -/
@[req "REQ-23502-4.8.1.1-001"]
def mayInactivate (u : RanUe) : Bool := u.rrcConnected && u.inactiveAssistance

/-- It may also initiate it when CN based MT handling is requested for a UE with
an inactive eDRX cycle above 10.24 s and an active PDU session. -/
@[req "REQ-23502-4.8.1.1-002"]
def mayInactivateForMt (u : RanUe) : Bool :=
  u.rrcConnected && u.mtHandlingRequested && 1024 < u.edrxSeconds * 100 &&
    0 < u.activePduSessions

/-- The RRC configuration that moves a UE to RRC_INACTIVE. -/
structure InactiveConfiguration where
  /-- The configured eDRX value. -/
  edrx : Nat
  deriving DecidableEq, Repr

/-- The NG-RAN may move a connected UE to RRC_INACTIVE, with RRC configuring an eDRX value. -/
@[req "REQ-23502-4.8.1.1-003"]
def initiateInactive (u : RanUe) (chooses : Bool) (edrx : Nat) : Option InactiveConfiguration :=
  if u.rrcConnected && chooses then some ⟨edrx⟩ else none

/-- The request of the NG-RAN towards the core network after the RRC configuration. -/
structure CnRequest where
  /-- When the NG-RAN sends it. -/
  sentAt : Nat
  deriving DecidableEq, Repr

/-- The NG-RAN sends the request towards the core network immediately after configuring the UE,
or delays it. -/
@[req "REQ-23502-4.8.1.1-004"]
def requestToCoreNetwork (configuredAt : Nat) (delayed : Option Nat) : CnRequest :=
  ⟨configuredAt + delayed.getD 0⟩

/-- The NG-eNB may initiate Connection Suspend for a connected UE with an active
user plane when the AMF indicated User Plane CIoT 5GS Optimisation. -/
@[req "REQ-23502-4.8.1.2-001"]
def maySuspend (u : RanUe) : Bool :=
  u.rrcConnected && 0 < u.activePduSessions && u.cpUpOptimisation

/-- Content of the N2 Suspend Request. -/
structure SuspendRequest where
  cause : Option Nat
  n2SmInfo : List Nat
  pagingCells : Option (List Nat)
  deriving DecidableEq, Repr

/-- The NG-RAN may include cause and N2 SM information; recommended cells for
paging are included by a WUS capable NG-eNB, and optionally otherwise. -/
@[req "REQ-23502-4.8.1.2-002" "REQ-23502-4.8.1.2-003"]
def suspendRequest (cause : Option Nat) (sm : List Nat) (cells : List Nat)
    (wus optionalInclude : Bool) : SuspendRequest :=
  ⟨cause, sm, if wus || optionalInclude then some cells else none⟩

/-- A WUS capable node always includes the recommended cells. -/
theorem suspendRequest_wus (c : Option Nat) (s cells : List Nat) (o : Bool) :
    (suspendRequest c s cells true o).pagingCells = some cells := by
  simp [suspendRequest]

/-- The AMF stores the paging information when it is available. -/
@[req "REQ-23502-4.8.1.2-004"]
def storePagingInfo (stored new : Option (List Nat)) : Option (List Nat) :=
  new.orElse fun _ => stored

/-- How the previous connection was initiated, for Service Gap Control. -/
inductive Initiation where
  | pagingMt
  | mobilityRegistrationNoFollowOn
  | regulatoryPrioritized
  | other
  deriving DecidableEq, Repr

/-- State of the Service Gap timer. -/
structure ServiceGap where
  applied : Bool
  running : Bool
  deriving DecidableEq, Repr

/-- Entering CM-IDLE starts the Service Gap timer unless the connection came from
paging, a mobility registration without follow-on request or a registration for
regulatory prioritized services. The same rule runs in the AMF and in the UE. -/
@[req "REQ-23502-4.8.1.2-005" "REQ-23502-4.8.1.2-008"]
def onEnterIdle (g : ServiceGap) (i : Initiation) : ServiceGap :=
  if g.applied && !g.running && i == .other then { g with running := true } else g

/-- A running timer is never stopped by entering idle. -/
theorem onEnterIdle_running (g : ServiceGap) (i : Initiation) (h : g.running = true) :
    (onEnterIdle g i).running = true := by
  simp [onEnterIdle, h]

/-- N3 tunnel information kept by the SMF across suspension. -/
structure TunnelInfo where
  anTunnel : Nat
  cnTunnel : Nat
  buffering : Bool
  deriving DecidableEq, Repr

/-- On suspension the SMF keeps AN and CN tunnel information and tells the UPF
whether to buffer downlink PDUs. -/
@[req "REQ-23502-4.8.1.2-007"]
def smfSuspend (buffer : Bool) (t : TunnelInfo) : TunnelInfo := { t with buffering := buffer }

/-- The tunnel information survives the suspension. -/
theorem smfSuspend_tunnels (b : Bool) (t : TunnelInfo) :
    (smfSuspend b t).anTunnel = t.anTunnel ∧ (smfSuspend b t).cnTunnel = t.cnTunnel :=
  ⟨rfl, rfl⟩

/-- What the UPF does with an incoming downlink PDU. -/
inductive DownlinkHandling where
  /-- Buffer it. -/
  | buffer
  /-- Do not buffer it. -/
  | doNotBuffer
  deriving DecidableEq, Repr

/-- The "Buffering on/off" indication says whether the UPF buffers incoming downlink PDUs. -/
@[req "REQ-23502-4.8.1.2-006" "REQ-23502-4.8.2.3-003"]
def upfOnDownlinkPdu (bufferingOn : Bool) : DownlinkHandling :=
  if bufferingOn then .buffer else .doNotBuffer

/-- RRC state after a resume request. -/
inductive RrcTarget where
  | connected
  | inactive
  deriving DecidableEq, Repr

/-- The NG-RAN determines whether the UE goes to RRC_CONNECTED or stays in RRC_INACTIVE: it stays
for Small Data Transmission, and for any other reason that the NG-RAN has. -/
@[req "REQ-23502-4.8.2.2-001"]
def resumeTarget (smallData keepForOtherReason : Bool) : RrcTarget :=
  if smallData || keepForOtherReason then .inactive else .connected

/-- With the PDU Set indication the SMF may activate PDU Set based handling. -/
@[req "REQ-23502-4.8.2.2-002"]
def activatePduSetHandling (indication choose : Bool) : Bool := indication && choose

/-- A UE reconfigured with inactive eDRX above 10.24 s may lead the NG-RAN to
tell the CN so that the CN handles MT communication. -/
@[req "REQ-23502-4.8.2.2-003"]
def mayReportEdrx (edrxSeconds : Nat) : Bool := 1024 < edrxSeconds * 100

/-- The RAN Paging message carries the Voice Service Indication when both sides
support it and the downlink data is voice related. -/
@[req "REQ-23502-4.8.2.2-004"]
def voiceIndication (ranSupports ueSupports voiceData : Bool) : Bool :=
  ranSupports && ueSupports && voiceData

/-- ARP or RAN paging priority values indicative of MPS give MPS priority. -/
@[req "REQ-23502-4.8.2.2-005"]
def mpsPriority (arpMps priorityMps : Bool) : Bool := arpMps || priorityMps

/-- Source that triggers a network triggered connection resume. -/
inductive Trigger where
  | mtData
  | n1FromSmf
  | otherNf
  deriving DecidableEq, Repr

/-- The network triggered resume starts for mobile terminated data or for an N1 procedure of SMF
and UPF. -/
@[req "REQ-23502-4.8.2.2-006"]
def networkResumeTriggered (mtData n1Procedure : Bool) : Bool := mtData || n1Procedure

/-- Paging policy parameters of one QoS Flow. -/
structure FlowInfo where
  qfi : Nat
  ppi : Option Nat
  arp : Option Nat
  fiveQi : Option Nat
  dlDataSize : Option Nat
  deriving DecidableEq, Repr

/-- By local configuration, the information of a new request may override the information stored
from the previous one, also when it is about another QoS Flow. Otherwise the stored information
stays, and a QoS Flow that was not yet known is added to it. -/
@[req "REQ-23502-4.8.2.2-009"]
def storeFlow (override_ : Bool) (stored : List FlowInfo) (new : FlowInfo) : List FlowInfo :=
  if override_ then [new]
  else if stored.any (·.qfi == new.qfi) then stored
  else stored ++ [new]

/-- `Namf_MT_EnableUEReachability` of the SMF. -/
structure EnableReachability where
  /-- The UE. -/
  supi : Nat
  /-- PPI, ARP, 5QI, downlink data size and QFI of the QoS Flow that triggered the request. -/
  triggeringFlow : Option FlowInfo
  deriving DecidableEq, Repr

/-- The SMF may send in the request the paging policy parameters of the QoS Flow that triggered
it. -/
@[req "REQ-23502-4.8.2.2-008"]
def smfEnableReachability (supi : Nat) (triggering : FlowInfo) (includes : Bool) :
    EnableReachability :=
  ⟨supi, if includes then some triggering else none⟩

/-- The downlink data sizes, per QoS Flow, that the AMF stores and the ones that it provides to
the NG-RAN: by local configuration it keeps those received from the SMF. -/
@[req "REQ-23502-4.8.2.2-010"]
def dlDataSizes (configuredToStore : Bool) (received : List FlowInfo) :
    List (Nat × Nat) × List (Nat × Nat) :=
  let stored :=
    if configuredToStore then received.filterMap fun f => f.dlDataSize.map (f.qfi, ·) else []
  (stored, stored)

/-- A RAN Paging Request. -/
structure RanPagingRequest where
  /-- The UE whose RRC connection is to be resumed. -/
  ue : Nat
  /-- Paging parameters per QoS Flow. -/
  perFlow : List FlowInfo
  deriving DecidableEq, Repr

/-- The AMF asks the NG-RAN by RAN paging to resume the UE and may include the PPI, ARP,
downlink data size, 5QI and QFI of each QoS Flow. -/
@[req "REQ-23502-4.8.2.2-011" "REQ-23502-4.8.2.2-012"]
def ranPagingForResume (ue : Nat) (flows : List FlowInfo) (amfIncludes : Bool) :
    RanPagingRequest :=
  ⟨ue, if amfIncludes then flows else []⟩

/-- UE context retrieval is needed only when the context is not held locally. -/
@[req "REQ-23502-4.8.2.3-001"]
def needsContextRetrieval (localContext : Bool) : Bool := !localContext

/-- The (H-)SMF is updated for every RRC connection triggered for MO exception
data. -/
@[req "REQ-23502-4.8.2.3-002"]
def notifiedSmfs (moExceptionData : Bool) (smfs : List Nat) : List Nat :=
  if moExceptionData then smfs else []

/-- Result of resuming one PDU session. -/
inductive ResumeResult where
  | resumed
  | failed (cause : Nat)
  deriving DecidableEq, Repr

/-- A failed resume is reported by the SMF in the N2 SM information. -/
@[req "REQ-23502-4.8.2.3-004"]
def resumeInfo (results : List (Nat × ResumeResult)) : List (Nat × Nat) :=
  results.filterMap fun (s, r) => match r with | .failed c => some (s, c) | .resumed => none

/-- AMF options in the resume acknowledgement. -/
structure ResumeAck where
  extendedConnectedTime : Option Nat
  reconfigure : Bool
  deriving DecidableEq, Repr

/-- The AMF may give an Extended Connected Time that the NG-RAN may use to judge
inactivity, and the NG-RAN may reconfigure RRC from the resume result. -/
@[req "REQ-23502-4.8.2.3-006"]
def inactivityThreshold (ack : ResumeAck) (dflt : Nat) (useIt : Bool) : Nat × Bool :=
  (match ack.extendedConnectedTime with
    | some t => if useIt then t else dflt
    | none => dflt, ack.reconfigure)

/-- The AMF may provide an Extended Connected Time value to the NG-RAN. -/
@[req "REQ-23502-4.8.2.3-005"]
def amfResumeAck (value : Nat) (provides : Bool) (reconfigure : Bool) : ResumeAck :=
  ⟨if provides then some value else none, reconfigure⟩

/-- The new RRC configuration that follows a resume result. -/
structure RrcReconfiguration where
  /-- Sessions whose radio bearers stay. -/
  resumed : List Nat
  /-- Sessions whose radio bearers are removed. -/
  released : List Nat
  deriving DecidableEq, Repr

/-- The NG-RAN may reconfigure the RRC connection from the resume result of each PDU Session
that the AMF returned. -/
@[req "REQ-23502-4.8.2.3-007"]
def reconfigureFromResume (results : List (Nat × ResumeResult)) (chooses : Bool) :
    Option RrcReconfiguration :=
  if chooses then
    some ⟨(results.filter fun r => r.2 == .resumed).map (·.1),
      (results.filter fun r => r.2 != .resumed).map (·.1)⟩
  else none

/-- A UE Configuration Update that assigns a new 5G-GUTI. -/
structure GutiReassignment where
  /-- The new 5G-GUTI. -/
  newGuti : Nat
  deriving DecidableEq, Repr

/-- When the AMF paged the UE to trigger the resume, it initiates the UE Configuration Update
procedure to assign a new 5G-GUTI. -/
@[req "REQ-23502-4.8.2.3-008"]
def updateAfterPaging (paged : Bool) (newGuti : Nat) : Option GutiReassignment :=
  if paged then some ⟨newGuti⟩ else none

/-- AS Release Assistance information of the UE in MO EDT. -/
inductive ReleaseAssistance where
  | noFurtherData
  | singleDownlink
  deriving DecidableEq, Repr

/-- The UE may include AS Release Assistance information that says that no further uplink or
downlink data is expected, or only one downlink transmission after the uplink one. -/
@[req "REQ-23502-4.8.2.4-001" "REQ-23502-4.8.2.4-002" "REQ-23502-4.8.2.4-003"]
def ueReleaseAssistance (includes noFurtherData singleDownlink : Bool) :
    Option ReleaseAssistance :=
  if !includes then none
  else if noFurtherData then some .noFurtherData
  else if singleDownlink then some .singleDownlink
  else none

/-- State of the MO EDT resume at the NG-eNB. -/
structure EdtRequest where
  resumeCause : Nat
  smInfo : List Nat
  immediateIdle : Bool
  pagingAssistance : Bool
  recommendedCells : Bool
  deriving DecidableEq, Repr

/-- The NG-eNB forwards deciphered EDT data on the stored uplink TEID and sends
the N2 Resume Request with cause and N2 SM information. -/
@[req "REQ-23502-4.8.2.4-005"]
def forwardEdt (ulTeid : Nat) (payload : List UInt8) (cause : Nat) (sm : List Nat) :
    (Nat × List UInt8) × EdtRequest :=
  ((ulTeid, payload), ⟨cause, sm, false, false, false⟩)

/-- The NG-eNB deciphers the EDT uplink data and forwards it to the UPF with the N3 uplink TEID
of the AS context. -/
@[req "REQ-23502-4.8.2.4-004"]
def forwardEdtUplink (decipher : List UInt8 → List UInt8) (asContextUlTeid : Nat)
    (received : List UInt8) : Nat × List UInt8 :=
  (asContextUlTeid, decipher received)

/-- With "no further data" the NG-eNB may request immediate suspension to
RRC_IDLE, adding paging assistance for CE capable UEs and recommended cells when
it supports WUS. -/
@[req "REQ-23502-4.8.2.4-006" "REQ-23502-4.8.2.4-007"]
def edtRequest (r : EdtRequest) (a : Option ReleaseAssistance) (ask ce : Bool) : EdtRequest :=
  if a == some .noFurtherData && ask then
    { r with immediateIdle := true, pagingAssistance := ce }
  else r

/-- With "single downlink" assistance the connection stays up for that one
transmission; a WUS capable node adds recommended cells on immediate idle. -/
@[req "REQ-23502-4.8.2.4-008"]
def edtCells (r : EdtRequest) (wus : Bool) : EdtRequest :=
  { r with recommendedCells := r.immediateIdle && wus }

/-- The connection is never released immediately when a downlink transmission is
still expected. -/
theorem edtRequest_singleDl (r : EdtRequest) (ask ce : Bool) :
    edtRequest r (some .singleDownlink) ask ce = r := by
  simp [edtRequest]

/-- When the AMF knows of pending mobile terminating data or signalling, it may include the
Extended Connected Time value to the NG-RAN. -/
@[req "REQ-23502-4.8.2.4-009"]
def resumeResponseTime (mtPending amfIncludes : Bool) (value : Nat) : Option Nat :=
  if mtPending && amfIncludes then some value else none

/-- RRC states reported by the notification procedure. -/
inductive NotifiedState where
  | connected
  | inactive
  deriving DecidableEq, Repr

/-- Reporting type of a UE State Transition Notification Request. -/
inductive ReportingType where
  | everyTransition
  | singleConnected
  deriving DecidableEq, Repr

/-- A notification subscription for one UE. -/
structure Subscription where
  ue : Nat
  reporting : ReportingType
  deriving DecidableEq, Repr

/-- A subscription for RRC state information used for MT control, paging
assistance, O&M, statistics or other NFs identifies the UE and a reporting
type. -/
def subscribe (subs : List Subscription) (s : Subscription) : List Subscription :=
  s :: subs.filter (·.ue != s.ue)

/-- A UE State Transition Notification Request. -/
structure TransitionRequest where
  /-- The UE for which notifications are asked. -/
  ue : Nat
  /-- The optional reporting type. -/
  reporting : Option ReportingType
  deriving DecidableEq, Repr

/-- The request identifies the UE and may contain a reporting type. -/
@[req "REQ-23502-4.8.3-002"]
def transitionRequest (ue : Nat) (reporting : Option ReportingType) : TransitionRequest :=
  ⟨ue, reporting⟩

/-- Report produced on a state transition and the remaining subscriptions. -/
@[req "REQ-23502-4.8.3-003"]
def onTransition (subs : List Subscription) (ue : Nat) (st : NotifiedState) :
    Option NotifiedState × List Subscription :=
  match subs.find? (·.ue == ue) with
  | none => (none, subs)
  | some s =>
    match s.reporting with
    | .everyTransition => (some st, subs)
    | .singleConnected =>
      if st == .connected then (some st, subs.filter (·.ue != ue)) else (none, subs)

/-- The AMF cancels notifications with a Cancel UE State Notification, meant for
subscriptions to every transition. -/
@[req "REQ-23502-4.8.3-004" "REQ-23502-4.8.3-005"]
def cancel (subs : List Subscription) (ue : Nat) : Option (List Subscription) :=
  if subs.any (fun s => s.ue == ue && s.reporting == .everyTransition) then
    some (subs.filter (·.ue != ue))
  else none

/-- A UE with an ongoing Service Request procedure does not start another. -/
@[req "REQ-23502-4.2.3.1-001"]
def mayStartServiceRequest (ongoing : Bool) : Bool := !ongoing

end FiveGLean.TS23502.RrcState
