/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Timer
import FiveGLean.Core.Compose
import FiveGLean.TS38413.Criticality
import FiveGLean.TS38413.Mobility.Rules

/-!
# Common types of the mobility machines (TS 38.413 clause 8.4)

The configuration of a node (`Cfg`), the environment inputs and outputs of the NG-RAN node
(`GnbEnv`, `GnbOut`) and of the AMF (`AmfEnv`, `AmfOut`), and the views of the message
contents that the abnormal-condition rules of clause 8.4 look at (security algorithms, NSSAI
lists, PDU session lists, DRB status items).

Implementation choices are parameters or environment inputs: whether a feature is supported
(`Cfg.supports`), the cause returned for a failure (`Cfg.cause`), the lists of allowed
algorithms, the decisions of the cell (PLMN, access), the timer values, the result of the
admission control, the ordering of a mobility decision. See `Gnb.lean` and `Amf.lean`.
-/

namespace FiveGLean.TS38413.Mobility

open FiveGLean.Core FiveGLean.ASN1 FiveGLean.TS38413

/-! ## Configuration -/

/-- The reasons why a node rejects a procedure; `Cfg.cause` maps them to the "appropriate
cause value" of the specification. -/
inductive FailReason where
  | encryptionAlgorithms
  | integrityAlgorithms
  | servingPlmnUnknown
  | servingPlmnNotSupported
  | accessNotAllowed
  | nssaiInconsistent
  | noResources
  | duplicatePduSession
  | other
  deriving DecidableEq, Repr, Inhabited, BEq

/-! ## Readings of the contested sentences -/

/-- The two readings of a contested sentence of clause 8.4.2 (see `Waivers.md`, `ambiguities.md`
AMB-6201 to AMB-6208).

* `strict`: the sentence is an obligation of the node whenever its condition holds. The model
  forces it: a Handover Request Acknowledge Transfer IE that lacks the content is not reported
  as admitted (`ackTransferOk`).
* `relaxed`: the presence of the content is a decision of the node (the sentence gives nothing
  to check it against); the model does not check it. -/
inductive Reading where
  | strict
  | relaxed
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The reading of each contested sentence. The defaults are the readings the model followed
before the parameter existed. -/
structure Readings where
  /-- REQ-38413-8.4.2.2-008: the Data Forwarding Accepted IE for each QoS flow whose data
  forwarding is accepted (AMB-6201). -/
  dataFwdAccepted : Reading := .relaxed
  /-- REQ-38413-8.4.2.2-011: the security result of the PDU session (AMB-6202). -/
  securityResult : Reading := .relaxed
  /-- REQ-38413-8.4.2.2-020: the Global RAN Node ID of the Secondary NG-RAN Node (AMB-6203). -/
  secondaryNode : Reading := .relaxed
  /-- REQ-38413-8.4.2.2-023: the DL Forwarding UP TNL Information of an intra-system handover
  (AMB-6204). -/
  dlFwdTnl : Reading := .relaxed
  /-- REQ-38413-8.4.2.2-024: the UL Forwarding UP TNL Information of an intra-system handover
  (AMB-6205). -/
  ulFwdTnl : Reading := .relaxed
  /-- REQ-38413-8.4.2.2-027: the DL Forwarding UP TNL Information of a DRB (AMB-6206). -/
  drbFwdTnl : Reading := .relaxed
  /-- REQ-38413-8.4.2.2-030: the DL Forwarding UP TNL Information of an inter-system handover
  with indirect forwarding (AMB-6207). -/
  interSysFwdTnl : Reading := .relaxed
  /-- Failure behaviour (finding F7, AMB-6208): `strict`, an acknowledge that lacks the content
  the clause requires of the Target to Source Transparent Container (DAPS Response Information,
  Direct Forwarding Path Availability, NPN Access Information) is replaced by a HANDOVER FAILURE;
  `relaxed`, the acknowledge built by the node is sent as it is (only the cases of 8.4.2.3, no
  admitted session or a failure of the preparation, give a HANDOVER FAILURE). -/
  failure : Reading := .strict
  deriving Repr, Inhabited

/-- The configuration of a node: everything the specification leaves to the
implementation. -/
structure Cfg where
  /-- The PER codec of the transfer IEs and transparent containers. -/
  codec : Codec
  /-- Whether the node supports the optional feature of the IE handling rule `key`. -/
  supports : String → Bool
  /-- Whether the node has information that the functionality associated with the NGAP
  protocol IE with this `ProtocolIE-ID` is supported on the interface instance. -/
  supportsIe : Nat → Bool
  /-- `TNGRELOCprep`, in ticks. -/
  tPrep : Nat
  /-- `TNGRELOCoverall`, in ticks. -/
  tOverall : Nat
  /-- The configured list of allowed encryption algorithms: `i` is NEA`i` (gNB),
  `eutraAlg i` is EEA`i` (ng-eNB). -/
  allowedEnc : List Nat
  /-- The configured list of allowed integrity algorithms: `i` is NIA`i` (gNB),
  `eutraAlg i` is EIA`i` (ng-eNB). -/
  allowedInt : List Nat
  /-- The serving PLMN can be determined without the Mobility Restriction List IE. -/
  plmnDeterminable : NgMsg → Bool
  /-- The serving PLMN indicated by the Mobility Restriction List IE is supported by the
  target cell. -/
  plmnSupported : NgMsg → Bool
  /-- The Allowed PNI-NPN List and the Serving NID of the Mobility Restriction List IE allow
  access to the target cell. -/
  accessAllowed : NgMsg → Bool
  /-- The cause value for each reason of failure. -/
  cause : FailReason → Cause
  /-- The error handling of clause 10 of the node (for the logical error of clause 8.4.1.4). -/
  receiver : Receiver
  /-- The UE is an IAB-MT (mobile or not). -/
  ueIsIabMt : Bool := false
  /-- The UE is a mobile IAB-MT. -/
  ueIsMobileIabMt : Bool := false
  /-- One of the QoS flows of the request includes the particular ARP value that lifts the
  roaming and access restrictions (TS 23.501). -/
  arpExempt : NgMsg → Bool := fun _ => false
  /-- The `Allowed PNI-NPN List` IE is present in the Mobility Restriction List. -/
  allowedPniNpn : NgMsg → Bool := fun _ => false
  /-- The reading of each contested sentence of clause 8.4.2. -/
  readings : Readings := {}

/-! ## Timers of the source NG-RAN node -/

/-- The timers of clause 9.6 used by the mobility procedures of the source NG-RAN node. -/
inductive GTimer where
  /-- `TNGRELOCprep`: maximum time of the Handover Preparation procedure. -/
  | prep
  /-- `TNGRELOCoverall`: protection of the overall handover procedure. -/
  | overall
  deriving DecidableEq, Repr, Inhabited, BEq

instance : Enum GTimer where
  all := [.prep, .overall]
  complete t := by cases t <;> simp
  nodup := by decide

/-! ## Environment of the NG-RAN node -/

/-- The content of a HANDOVER REQUIRED message decided by the source node. -/
structure HoStart where
  handoverType : Nat
  cause : Cause
  targetId : Val
  directFwd : Option Nat := none
  sessions : List (Nat × List UInt8) := []
  container : List UInt8 := []

/-- The result of the admission control of the target for one requested PDU session. -/
inductive SessionResult where
  /-- Resources set up: the Handover Request Acknowledge Transfer IE. -/
  | admitted (transfer : List UInt8)
  /-- Not set up: the Handover Resource Allocation Unsuccessful Transfer IE. -/
  | failed (transfer : List UInt8)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The outcome of the resource allocation at the target NG-RAN node. -/
inductive AllocOutcome where
  /-- Resources allocated; per-session results (a requested session without a result is
  reported as failed with `defaultFailure`), the Target to Source Transparent Container, and
  further optional IEs of the acknowledge message. -/
  | done (results : List (Nat × SessionResult)) (container : List UInt8) (extra : List NgIE)
  /-- A failure occurred during the preparation: the cause and the Target to Source Failure
  Transparent Container (which may carry the information requested in the NGAP IE Support
  Information Request List, or the Cell CAG Information). -/
  | failure (cause : Cause) (failureContainer : Option (List UInt8))

/-- The forwarding decisions of the target node (the conditions of the contested sentences of
clause 8.4.2.2; "accepts the data forwarding" is a decision of the node). -/
structure FwdChoice where
  /-- (PDU session, QoS flow) pairs for which the node accepts the data forwarding. -/
  dataFwdAccepted : List (Nat × Nat) := []
  /-- PDU sessions for which the node accepts the downlink data forwarding of at least one QoS
  flow (intra-system: 8.4.2.2-023; inter-system, indirect: 8.4.2.2-030). -/
  dlFwd : List Nat := []
  /-- PDU sessions for which the node accepts the uplink data forwarding (8.4.2.2-024). -/
  ulFwd : List Nat := []
  /-- PDU sessions for which the node accepts the data forwarding of a configured DRB
  (8.4.2.2-027). -/
  drbFwd : List Nat := []
  /-- PDU sessions (of type ethernet) whose redundancy is fulfilled with a secondary NG-RAN
  node (8.4.2.2-020). -/
  secondary : List Nat := []
  deriving Repr, Inhabited, BEq

/-- The result of the allocation, with the choices of the target node. -/
structure AllocResult where
  /-- The `RAN UE NGAP ID` the target allocates to the new UE-associated connection. -/
  ran : Nat
  /-- The target uses Full Configuration for this handover (TS 38.300). -/
  fullConfig : Bool := false
  /-- The transfer IE sent for a requested session without a result. -/
  defaultFailure : List UInt8 := []
  /-- The direct forwarding path between the target and the source node is available. -/
  directPathAvailable : Bool := false
  /-- The target cell is a CAG cell. -/
  targetCellCag : Bool := false
  /-- The forwarding decisions of the node. -/
  fwd : FwdChoice := {}
  outcome : AllocOutcome

/-- How the source node reacts to an AMF initiated PDU session management procedure that
arrives while the handover preparation is ongoing (clause 8.4.1.2, interactions). -/
inductive PduMgmtChoice where
  /-- Cancel the Handover Preparation, then continue the procedure. -/
  | cancelFirst (cause : Cause)
  /-- Terminate the PDU session management procedure with this cause and go on. -/
  | terminate (cause : Cause)
  deriving Repr, Inhabited

/-- The content of a PATH SWITCH REQUEST message. -/
structure PsStart where
  /-- The new `RAN UE NGAP ID`. -/
  ran : Nat
  /-- The `AMF UE NGAP ID` of the source connection (sent as `Source AMF UE NGAP ID`). -/
  srcAmf : Nat
  uli : Val
  ueSecCap : Val
  switched : List (Nat × List UInt8)
  failedSetup : List (Nat × List UInt8) := []
  /-- The GUAMI of the AMF currently serving the UE, if available at the node. -/
  guami : Option Val := none
  extra : List NgIE := []

/-- A DRB of a RAN status transfer: the identifier and the `DRBStatusUL`, `DRBStatusDL`
values. -/
structure DrbStatus where
  drb : Nat
  ul : Val
  dl : Val
  deriving Repr, Inhabited, BEq

/-- Inputs from the environment of an NG-RAN node (upper layers, lower layers, decisions). -/
inductive GnbEnv where
  /-- Source: start a handover (send HANDOVER REQUIRED). -/
  | startHandover (h : HoStart)
  /-- Source: cancel the handover (decision of the node, with the cause). -/
  | cancelHandover (cause : Cause)
  /-- The AMF initiated PDU session management procedure is received on the connection,
  with the choice of the node. -/
  | amfPduMgmt (choice : PduMgmtChoice)
  /-- Source: the node becomes aware that an expected HANDOVER CANCEL ACKNOWLEDGE is
  missing. -/
  | cancelAckMissing
  /-- Source: send the uplink RAN status (DRBs for which status preservation applies). -/
  | sendUlStatus (drbs : List DrbStatus)
  /-- Source: send the uplink RAN early status (DAPS handover). -/
  | sendUlEarlyStatus (drbs : List DrbStatus)
  /-- Target: the admission control finished. -/
  | allocation (r : AllocResult)
  /-- Target: the UE has been identified in the target cell. -/
  | ueArrived (uli : Val) (notifySource : Bool)
  /-- Path switch: start the procedure. -/
  | startPathSwitch (p : PsStart)
  /-- Path switch: QoS related parameters of the acknowledge cannot be applied for these
  sessions. -/
  | qosParamsNotApplicable (ids : List Nat)
  /-- The RRC state of the UE changed (`true`: RRC_INACTIVE), with the user location. -/
  | rrcStateChange (inactive : Bool) (uli : Val)
  deriving Inhabited

/-- Why a received message or IE is ignored. -/
inductive IgnoreReason where
  /-- The message refers to a context that does not exist (or an unexpected state). -/
  | noContext
  /-- Received after the initiation of the Handover Cancel procedure. -/
  | afterCancel
  /-- No prepared handover exists at the target. -/
  | noPreparedHandover
  /-- The target uses Full Configuration. -/
  | fullConfiguration
  /-- The UE ID pair of the message differs from the established one. -/
  | idMismatch
  /-- The PDU session list is ignored (mobile IAB-MT without PDU session). -/
  | noPduSessionList
  /-- A procedure is already ongoing for this UE. -/
  | procedureOngoing
  /-- The environment gave a transfer IE that lacks content the specification requires. -/
  | invalidTransfer
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Outputs of an NG-RAN node to its environment. -/
inductive GnbOut where
  /-- An IE handling rule fired. -/
  | directive (d : Directive)
  /-- Source: the handover command, to be executed toward the UE; the PDU sessions that
  could not be admitted are in `release`. -/
  | handoverCommand (container : List UInt8) (admitted release : List Nat)
  /-- Source: the handover preparation failed (cause, failure container). -/
  | preparationFailed (cause : Cause) (container : Option (List UInt8))
  /-- Source: the handover cancellation terminated (acknowledged, or acknowledge missing). -/
  | cancelCompleted
  /-- Source: continue the AMF initiated PDU session management procedure. -/
  | continuePduMgmt
  /-- Source: terminate the AMF initiated PDU session management procedure with a cause. -/
  | terminatePduMgmt (cause : Cause)
  /-- Source: the UE accessed the target (HANDOVER SUCCESS received). -/
  | handoverSuccessReceived
  /-- Target: run the admission control on this HANDOVER REQUEST. -/
  | admit (m : NgMsg)
  /-- Target: the NGAP IE Support Information of the Target to Source (Failure) Transparent
  Container: for each requested IE ID, supported or not, present in the request or not. -/
  | supportInfo (items : List (Nat × Bool × Bool))
  /-- Target: the handover request was rejected locally (reason). -/
  | requestRejected (why : FailReason)
  /-- Target: apply the DRB status of a DOWNLINK RAN STATUS TRANSFER. -/
  | applyStatus (drbs : List DrbStatus) (receiveStatusPresent : Bool)
  /-- Target: apply the first DL COUNT of a DOWNLINK RAN EARLY STATUS TRANSFER. -/
  | applyEarlyStatus (drbs : List DrbStatus)
  /-- Release the QoS flows of these PDU sessions (regarded as released). -/
  | releaseSessions (ids : List Nat)
  /-- Path switch: completed. -/
  | pathSwitched
  /-- Path switch: failed, the sessions regarded as released. -/
  | pathSwitchFailed (released : List Nat)
  /-- Send a PDU SESSION RESOURCE NOTIFY message for these sessions. -/
  | pduSessionNotify (ids : List Nat)
  /-- Target: the roaming and access restrictions that apply to the UE (clause 8.4.2.2):
  `restricted` when restrictions apply, `cagAllowed` when roaming or access to CAG cells is
  allowed. -/
  | accessRestrictions (restricted cagAllowed : Bool)
  /-- Source: the timer `TNGRELOCoverall` expired; the NG-RAN node requests the AMF to release
  the UE context with this cause (UE CONTEXT RELEASE REQUEST of clause 8.3.2). -/
  | requestUeContextRelease (cause : Cause)
  /-- A message or IE is ignored. -/
  | ignored (why : IgnoreReason)
  /-- Error handling of clause 10 (logical error of clause 8.4.1.4). -/
  | clause10 (v : Verdict)
  deriving Inhabited

/-! ## Environment of the AMF -/

/-- The content of a HANDOVER COMMAND message decided by the AMF. -/
structure HoCmd where
  handoverType : Nat
  nasSecurity : Option Val := none
  handoverList : Option (List (Nat × List UInt8)) := none
  release : Option (List (Nat × List UInt8)) := none
  container : List UInt8 := []

/-- The result of the core network for a PATH SWITCH REQUEST. -/
structure PsResult where
  /-- The `AMF UE NGAP ID` of the new connection. -/
  amf : Nat
  secContext : Val
  allowedNssai : Val
  /-- Sessions switched (with the Path Switch Request Acknowledge Transfer). -/
  switched : List (Nat × List UInt8)
  /-- Sessions released (with the Path Switch Request Unsuccessful Transfer). -/
  released : List (Nat × List UInt8)
  extra : List NgIE := []

/-- Inputs from the core network and decisions of the AMF. -/
inductive AmfEnv where
  /-- Source association: the preparation at the target side is ready. -/
  | handoverPrepared (c : HoCmd)
  /-- Source association: the preparation failed. -/
  | handoverPrepareFailed (cause : Cause) (container : Option (List UInt8))
  /-- Target association: send a HANDOVER REQUEST. -/
  | requestHandover (amf : Nat) (c : HoRequestContent)
  /-- Target association: forward a RAN status transfer (uplink status from the source). -/
  | sendDlStatus (container : Val)
  /-- Target association: forward an early status transfer. -/
  | sendDlEarlyStatus (container : Val)
  /-- Source association: notify the source node of the success (HANDOVER SUCCESS). -/
  | sendHandoverSuccess
  /-- Path switch: the core network finished the switch. -/
  | pathSwitchResult (r : PsResult)
  /-- The AMF cannot honour a Notify Source request (feature not supported). -/
  | noop

/-- Outputs of the AMF to the core network and to the other association. -/
inductive AmfOut where
  | directive (d : Directive)
  /-- Transfer the transfer IE of each of these PDU sessions transparently to its SMF. -/
  | transferToSmf (items : List (Nat × List UInt8))
  /-- HANDOVER REQUIRED received: relocation toward the target requested (the message). -/
  | relocationRequired (m : NgMsg)
  /-- The handover preparation is cancelled. -/
  | preparationCancelled
  /-- The target admitted the sessions of the HANDOVER REQUEST ACKNOWLEDGE (message). -/
  | targetPrepared (m : NgMsg)
  /-- The target rejected the HANDOVER REQUEST (cause). -/
  | targetFailed (cause : Option Cause)
  /-- Uplink status received from the source, to be forwarded to the target. -/
  | statusFromSource (container : Val) (early : Bool)
  /-- The UE arrived at the target; the source is to be notified when requested. -/
  | handoverNotified (notifySource : Bool)
  /-- Notify the source node: feed `sendHandoverSuccess` to its association. -/
  | notifySourceNode
  /-- Deactivate MT communication handling (path switch). -/
  | deactivateMtCommunication
  /-- A path switch is requested toward the core. -/
  | pathSwitchRequested (m : NgMsg)
  /-- The PDU Session ID list indicates no PDU session identity (mobile IAB-MT): the list is
  ignored. -/
  | noPduSession
  | ignored (why : IgnoreReason)
  deriving Inhabited

/-! ## Views of the contents -/

/-- Indices (shifted by one: NEA1 is 1) of the algorithms flagged in a bit string; 0 stands
for the null algorithm, which every UE supports (TS 33.501). -/
def bitIdx : Nat → List Bool → List Nat
  | _, [] => []
  | n, b :: bs => (if b then [n + 1] else []) ++ bitIdx (n + 1) bs

/-- The algorithms of the UE (the null algorithm included) from a bit string. -/
def ueAlgs (v : Val) : List Nat :=
  match v with
  | .bits bs => 0 :: bitIdx 0 bs
  | _ => [0]

/-- The code of the E-UTRA algorithm EEA`i` or EIA`i` in the configured lists of an ng-eNB
(the NR algorithm NEA`i` or NIA`i` of a gNB has the code `i`). -/
def eutraAlg (i : Nat) : Nat := 100 + i

/-- The encryption and integrity algorithms of the `UE Security Capabilities` IE
(`.seq [nrEnc, nrInt, eutraEnc, eutraInt]`), null algorithms included: the NR ones and the
E-UTRA ones (`eutraAlg`), so that the configured list of a gNB is matched against the former
and that of an ng-eNB against the latter. -/
def ueSecCaps (m : NgMsg) : Option (List Nat × List Nat) :=
  match m.find? idUESecurityCapabilities with
  | some (.seq (some e :: some i :: some ee :: some ei :: _) _) =>
      some (ueAlgs e ++ (ueAlgs ee).map eutraAlg, ueAlgs i ++ (ueAlgs ei).map eutraAlg)
  | some (.seq (some e :: some i :: _) _) => some (ueAlgs e, ueAlgs i)
  | _ => none

/-- The UE and the node share an algorithm. -/
def algMatch (ue allowed : List Nat) : Bool := ue.any fun a => allowed.contains a

/-- The S-NSSAI values of an `AllowedNSSAI` or `Partially-Allowed-NSSAI` IE (each item is
`.seq [some s-NSSAI, ext]`). -/
def nssaiList : Val → List Val
  | .seqOf es => es.filterMap fun
      | .seq (some s :: _) _ => some s
      | _ => none
  | _ => []

/-- Maximum number of S-NSSAIs in the Allowed and Partially Allowed NSSAI together. -/
def maxNssai : Nat := 8

/-- The NSSAI consistency check of the specification: the Allowed and Partially Allowed
NSSAI together hold more than eight S-NSSAIs, or an S-NSSAI of the Partially Allowed NSSAI is
also in the Allowed NSSAI. -/
def nssaiInconsistent (m : NgMsg) : Bool :=
  match m.find? idPartiallyAllowedNSSAI with
  | none => false
  | some p =>
    let q := nssaiList p
    let a := match m.find? idAllowedNSSAI with | some v => nssaiList v | none => []
    decide (a.length + q.length > maxNssai) || q.any fun s => a.contains s

/-- The items of a DRB status list container (`RANStatusTransfer-TransparentContainer`:
`.seq [some (.seqOf items)]`, an item is `.seq [some drb, some ul, some dl, _]`). -/
def drbItems : Val → List DrbStatus
  | .seq (some (.seqOf es) :: _) _ => es.filterMap fun
      | .seq (some d :: some u :: some l :: _) _ => d.nat?.map fun n => ⟨n, u, l⟩
      | _ => none
  | _ => []

/-- The early status container (`.seq [some (.choice 0 (.seq [some (.seqOf items)]))]`, an
item is `.seq [some drb, some dl, _]`) has these DRBs (`ul` is `.null`). -/
def earlyItems : Val → List DrbStatus
  | .seq (some (.choice 0 (.seq (some (.seqOf es) :: _) _)) :: _) _ => es.filterMap fun
      | .seq (some d :: some l :: _) _ => d.nat?.map fun n => ⟨n, .null, l⟩
      | _ => none
  | _ => []

/-- The `Receive Status of UL PDCP SDUs` is present in a `DRBStatusUL` value
(`.choice _ (.seq [count, some receiveStatus])`). -/
def receiveStatusPresent (ul : Val) : Bool :=
  match ul with
  | .choice _ (.seq (_ :: some _ :: _) _) => true
  | _ => false

/-- The value of a RAN status container built from DRB items. -/
def statusVal (drbs : List DrbStatus) : Val :=
  .seq [some (.seqOf (drbs.map fun d => .seq [some (.int d.drb), some d.ul, some d.dl, none] []))] []

/-- The value of an early status container built from DRB items. -/
def earlyVal (drbs : List DrbStatus) : Val :=
  .seq [some (.choice 0 (.seq [some (.seqOf (drbs.map fun d =>
    .seq [some (.int d.drb), some d.dl, none] []))] []))] []

/-- The DRB status items of a RAN status transfer message (the container is a
`SEQUENCE`, not an octet string). -/
def msgDrbs (m : NgMsg) : List DrbStatus :=
  (m.find? idRANStatusTransferTransparentContainer).elim [] drbItems

/-- The DRB items of an early status transfer message. -/
def msgEarlyDrbs (m : NgMsg) : List DrbStatus :=
  (m.find? idEarlyStatusTransferTransparentContainer).elim [] earlyItems

/-- The `Handover Type` of a message. -/
def _root_.FiveGLean.TS38413.NgMsg.handoverType? (m : NgMsg) : Option Nat := (m.find? idHandoverType).bind Val.enum?

/-- `Handover Type` `intra5gs`. -/
def hoIntra5gs : Nat := 0

/-- `Handover Type` `eps-to-5gs`: inter-system handover from E-UTRAN. -/
def hoEpsTo5gs : Nat := 2

/-- The PDU session IDs are not all different. -/
def hasDuplicates : List Nat → Bool
  | [] => false
  | x :: xs => xs.contains x || hasDuplicates xs

/-- "No PDU session identity assigned" (TS 24.007): the PDU session ID 0. -/
def noPduSessionId : Nat := 0

end FiveGLean.TS38413.Mobility
