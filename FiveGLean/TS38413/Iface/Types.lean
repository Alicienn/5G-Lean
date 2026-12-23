/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS
import FiveGLean.Core.Compose
import FiveGLean.TS38413.ApId
import FiveGLean.TS38413.Iface.Views

/-!
# NG interface model: state, configuration, environment (TS 38.413 clauses 8.5 to 8.8)

The state of one NG interface instance as seen by the NG-RAN node (`GnbState`)
and by the AMF (`AmfState`), the static parameters of each node (`GnbCfg`,
`AmfCfg`), the triggers from the environment (`GnbEnv`, `AmfEnv`) and the
effects toward the environment (`GnbOut`, `AmfOut`).

Time is measured in seconds (one `tick` input per second); only the *Time to
Wait* IE uses it.

Implementation choices are parameters: which IEs a node supports or chooses
to use (`supports`), the cells of the node, whether a TNL association can be
set up, whether an update can be accepted and with which cause.
-/

namespace FiveGLean.TS38413.Iface

open FiveGLean.ASN1 FiveGLean.TS38413 FiveGLean.Spec FiveGLean.Core

/-- A cell served by the NG-RAN node. -/
structure Cell where
  id : Nat
  tai : Tai
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Phase of the NG interface instance (clause 8.7.1). -/
inductive NgPhase where
  /-- No NG Setup done (the TNL association may be operational). -/
  | down
  /-- NG SETUP REQUEST sent, no outcome yet. -/
  | setupPending
  /-- NG Setup done. -/
  | up
  deriving DecidableEq, Repr, Inhabited, BEq

instance : LawfulBEq NgPhase where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))
  rfl {a} := by cases a <;> rfl

/-- One UE-associated logical NG-connection item of an NG Reset (AMF UE NGAP ID,
RAN UE NGAP ID); both may be absent (empty item). -/
abbrev ConnItem := Option Nat × Option Nat

/-- What an NG Reset resets: the whole interface, or the listed connections. -/
inductive ResetScope where
  | all
  | part (items : List ConnItem)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- An overload action received in an OVERLOAD START message. `guamis = []`
means the whole AMF. -/
structure Overload where
  guamis : List Guami
  action : Option Nat
  reduction : Option Nat
  nssai : Option Val
  deriving Repr, Inhabited, BEq

/-- One item of an AMF STATUS INDICATION: an unavailable GUAMI, whether the Timer
Approach for GUAMI Removal IE is present, the Backup AMF Name and whether the
Extended Backup AMF Name extension is present. -/
structure Unavail where
  guami : Guami
  timer : Bool
  backup : Option Val
  /-- The Extended Backup AMF Name. -/
  extBackup : Option (List Nat)
  deriving Repr, Inhabited, BEq

/-- Information that the NG-RAN node stores in the UE context upon DOWNLINK NAS
TRANSPORT (clause 8.6.2.2). -/
structure UeCtx where
  /-- Last Mobility Restriction List received (overwritten each time). -/
  mrl : Option Val := none
  ambr : Option Val := none
  oldAmf : Option Val := none
  srvcc : Option Val := none
  enhancedCoverage : Option Val := none
  ueDiff : Option Val := none
  ceModeB : Option Val := none
  radioCap : Option Val := none
  partiallyAllowed : Option Val := none
  mobileIab : Option Val := none
  masked : Option Val := none
  /-- `Allowed PNI-NPN List` of the last Mobility Restriction List received: roaming or access
  to CAG cells is allowed only if it is present (REQ-38413-8.6.2.2-009). -/
  allowedPniNpn : Option Val := none
  /-- `End Indication` is "no further data". -/
  noFurtherNas : Bool := false
  /-- The AMF asked for the UE capability information and it was not yet retrieved. -/
  capRequested : Bool := false
  deriving Repr, Inhabited, BEq

/-! ## NG-RAN node -/

/-- Static parameters of the NG-RAN node. -/
structure GnbCfg where
  cells : List Cell := []
  /-- Whether the node supports (and chooses to use) the optional feature
  carried by the IE with this identifier. -/
  supports : Nat → Bool := fun _ => true
  /-- Result of the establishment of a TNL association toward an AMF address
  (`none`: established; `some c`: failed with cause `c`). -/
  tnlEstablish : TnlAddr → Option Cause := fun _ => none
  /-- Whether the node can accept an AMF CONFIGURATION UPDATE (`none`) or the
  cause and Time to Wait of the failure. -/
  amfUpdateVerdict : NgMsg → Option (Cause × Option Nat) := fun _ => none
  /-- The node supports A-IoT and talks directly to an AIOTF. -/
  aiotf : Bool := false
  /-- The node only supports A-IoT radio. -/
  aiotOnly : Bool := false
  /-- Whether empty items of an NG RESET are returned in the acknowledgement. -/
  echoEmpty : Bool := false
  /-- One IPsec tunnel is used for all NG and Xn traffic (IPsec star topology). -/
  ipsecStar : Bool := false
  /-- Decodes the content of an open type (extension IEs), as `Cfg.decodeOpen` of the other
  procedures of this specification. -/
  decodeOpen : OpenDec := defaultOpenDec
  /-- Whether a signalling request that is subject to a traffic load reduction by the given
  percentage (OVERLOAD START) falls in the reduced fraction and is rejected. -/
  shed : Nat → Bool := fun _ => false
  /-- The NG-RAN node TNL endpoint used for a TNL association toward the given AMF endpoint. -/
  ranEndpointFor : Endpoint → Endpoint := fun _ => ⟨[], some 0⟩

/-- State of the NG-RAN node for one NG interface instance. -/
structure GnbState where
  phase : NgPhase := .down
  now : Nat := 0
  /-- Remaining seconds before NG Setup / RAN Configuration Update may be re-initiated. -/
  waitSetup : Nat := 0
  waitRanCfg : Nat := 0
  /-- A RAN CONFIGURATION UPDATE (the sent message) awaits its outcome. -/
  ranCfgPending : Option NgMsg := none
  /-- Number of NG RESET messages sent and not yet acknowledged. -/
  resetPending : Nat := 0
  removalPending : Bool := false
  /-- The NG SETUP REQUEST proposed to retain the UE contexts. -/
  proposedRetain : Bool := false
  retained : Bool := false
  amfName : Option (List Nat) := none
  amfExtName : Option (List Nat) := none
  backupAmfs : List Val := []
  /-- Extended Backup AMF Names of the served GUAMIs (kept if the node supports them). -/
  extBackupAmfs : List (List Nat) := []
  servedGuamis : List Guami := []
  /-- PLMNs supported by the AMF. -/
  plmnSupport : List Nat := []
  /-- SNPNs supported by the AMF (PLMN Support Items with an NPN Support IE); the
  Onboarding Support is kept only if the node supports it. -/
  snpnSupport : List PlmnItem := []
  /-- The PLMN Support List as received (slice lists and other information per PLMN/SNPN). -/
  plmnSupportList : Option Val := none
  /-- The GUAMI Types of the served GUAMIs that have one (pairs of GUAMI and GUAMI Type). -/
  guamiType : Option Val := none
  iabSupported : Bool := false
  mobileIabSupported : Bool := false
  unavailable : List Guami := []
  overloads : List Overload := []
  amfOverloaded : Bool := false
  /-- LP-WUS Disable Indication of the last PAGING message that carried it (stored if supported). -/
  lpwusDisable : Option Val := none
  /-- TNL associations with the AMF (AMF endpoint, NG-RAN node endpoint). -/
  tnl : List TnlAssoc := []
  conns : List Conn := []
  nextRan : Nat := 1
  ues : List (Nat × UeCtx) := []
  /-- INITIAL UE MESSAGEs sent, by RAN UE NGAP ID (needed to reroute them). -/
  initialMsgs : List (Nat × NgMsg) := []
  deriving Repr, Inhabited, BEq

/-- Content of an INITIAL UE MESSAGE that comes from the radio interface. -/
structure InitialUeParams where
  nas : Val
  uli : Val
  rrcCause : Nat
  tmsi : Option Val := none
  guami : Option Val := none
  guamiType : Option Val := none
  requestedNssai : Option Val := none
  /-- Other optional IEs (UE Context Request, selected PLMN, ...). -/
  extra : List NgIE := []
  deriving Repr, Inhabited, BEq

/-- Content of an NG SETUP REQUEST. -/
structure SetupReq where
  ranNodeId : Val
  name : Option (List Nat) := none
  tacs : List Nat
  plmns : List Nat
  defaultPagingDrx : Nat := 0
  retain : Bool := false
  /-- S-NSSAIs supported for the broadcast PLMNs. -/
  slices : List SNssai := defaultSlices
  /-- SNPNs supported per TAC, with their S-NSSAIs. -/
  snpn : List SnpnTaSupport := []
  extra : List NgIE := []
  deriving Repr, Inhabited, BEq

/-- Content of a RAN CONFIGURATION UPDATE (absent = unchanged). -/
structure RanCfgUpdate where
  name : Option (List Nat) := none
  tacs : Option (List Nat) := none
  plmns : List Nat := []
  defaultPagingDrx : Option Nat := none
  ranNodeId : Option Val := none
  tnlToRemove : Option Val := none
  /-- S-NSSAIs supported for the broadcast PLMNs of `tacs`. -/
  slices : List SNssai := defaultSlices
  snpn : List SnpnTaSupport := []
  extra : List NgIE := []
  deriving Repr, Inhabited, BEq

/-- An effect of the NG-RAN node toward its environment. -/
inductive GnbOut where
  /-- One page on the radio interface in a cell, with the IEs used. -/
  | page (cell : Nat) (rxTime : Nat) (used : List NgIE)
  /-- Multicast group paging of an MBS session. `allOccasions`: in all paging occasions
  of at least one default paging cycle (no UE Paging List / DRX given). -/
  | mcastPage (rxTime : Nat) (used : List NgIE) (allOccasions : Bool)
  | deliverNas (ran : Nat) (pdu : Val)
  /-- An optional IE is handed to the function that uses it (other specifications). -/
  | useIe (ep : EP) (id : Nat) (v : Val)
  | reroute (amfSetId : Val) (msg : NgMsg)
  | releaseUe (ran : Nat)
  | abortProcedures (ran : Nat)
  | procedureFailed (ep : EP)
  | refused (ep : EP)
  /-- An RRC connection establishment (with this RRC establishment cause) is rejected because of
  an AMF overload (clause 8.7.7). -/
  | rrcRejected (cause : Nat)
  | triggerUeCapInfo (ran : Nat)
  | amfReselect (items : List Unavail)
  | establishTnl (addr : TnlAddr)
  | removeTnl (assoc : TnlAssoc)
  | setupDone
  | setupFailed (cause : Cause) (wait : Option Nat)
  | updateFailed (ep : EP) (cause : Cause) (wait : Option Nat)
  | errorIndicationRx (amf ran : Option Nat) (tmsi : Option Val) (cause : Option Cause)
      (diag : Option CritDiag)
  | resetDone
  | removalDone
  | removalFailed (cause : Cause)
  | overloadStarted (o : Overload)
  | overloadStopped (guamis : List Guami)
  /-- A SON configuration transfer received; `ignoreIpsec`: the IP-Sec Transport Layer
  Address is ignored because all traffic uses one IPsec tunnel. -/
  | sonTransfer (ies : List NgIE) (ignoreIpsec : Bool)
  | localError (ep : EP)
  deriving Repr, Inhabited, BEq

/-- A trigger from the environment of the NG-RAN node. -/
inductive GnbEnv where
  | tick
  | startSetup (r : SetupReq)
  | ranConfigUpdate (u : RanCfgUpdate)
  | initialUe (p : InitialUeParams)
  | uplinkNas (ran : Nat) (pdu : Val) (uli : Val)
  | nasNotDelivered (ran : Nat) (pdu : Val) (cause : Cause)
  /-- UE capability information was retrieved from the UE. -/
  | ueCapRetrieved (ran : Nat)
  /-- Loss of transaction reference information: send an NG RESET. -/
  | startReset (cause : Cause) (scope : ResetScope)
  | startRemoval (ranNodeId : Val)
  | uplinkSon (ies : List NgIE)
  /-- The TNL association became operational: NG Setup must be (re)done. -/
  | tnlUp
  /-- The conditions of clause 10 are fulfilled: send an ERROR INDICATION. -/
  | reportError (ids : Option (Nat × Nat)) (cause : Option Cause) (diag : Option CritDiag)
  deriving Repr, Inhabited, BEq

/-! ## AMF -/

/-- Static parameters of the AMF. -/
structure AmfCfg where
  supports : Nat → Bool := fun _ => true
  /-- S-NSSAIs of the items of the PLMN Support List. -/
  slices : List SNssai := defaultSlices
  /-- PLMNs the AMF identifies (the SNPNs it identifies are in `snpnSupport`). -/
  plmns : List Nat := []
  /-- RAT kinds the AMF supports: 0 NR (gNB), 1 ng-eNB, 2 N3IWF, 3 A-IoT only. -/
  ratSupported : Nat → Bool := fun _ => true
  /-- Whether the AMF can accept an NG Setup for other reasons. -/
  accept : Bool := true
  failCause : Cause := .misc 5
  failWait : Option Nat := none
  name : List Nat := []
  servedGuamis : List Guami := []
  relativeCapacity : Nat := 255
  plmnSupport : List Nat := []
  iab : Bool := false
  mobileIab : Bool := false
  /-- Whether a 5G-S-TMSI is expected in the INITIAL UE MESSAGE. -/
  tmsiExpected : NgMsg → Bool := fun _ => false
  /-- Verdict on a RAN CONFIGURATION UPDATE (`none`: accept). -/
  ranUpdateVerdict : NgMsg → Option (Cause × Option Nat) := fun _ => none
  /-- Whether the AMF accepts to remove the interface (`some cause`: refuse). -/
  removalRefusal : Option Cause := none
  echoEmpty : Bool := false
  /-- The node is an AIOTF (A-IoT variants of the procedures). -/
  aiotf : Bool := false
  /-- The AMF removes all resources of the NG-RAN node after an NG Removal (it may). -/
  releaseOnRemoval : Bool := false
  /-- Backup AMF Name of a served GUAMI, when available (REQ-38413-8.7.1.2-005). -/
  backupNames : List (Guami × List Nat) := []
  /-- Extended Backup AMF Name of a served GUAMI, when available. -/
  extBackupNames : List (Guami × List Nat) := []
  /-- SNPNs the AMF identifies and supports, announced in the PLMN Support List. -/
  snpnSupport : List PlmnItem := []
  /-- Decodes the content of an open type (extension IEs). -/
  decodeOpen : OpenDec := defaultOpenDec
  /-- Whether the AMF supports the AMF configuration of an association: unused. -/
  unit : Unit := ()

/-- Information the AMF holds about the NG-RAN node (replaced by an NG Setup). -/
structure RanInfo where
  name : Option (List Nat) := none
  extName : Option (List Nat) := none
  tacs : List Nat := []
  plmns : List Nat := []
  /-- The Supported TA List as received (the slices supported for each TA). -/
  supportedTAs : Option Val := none
  configuredTacs : List Nat := []
  pagingDrx : Option Nat := none
  nbIotDrx : Option Nat := none
  ranNodeId : Option Val := none
  additionalUli : Option Val := none
  aiot : Option Nat := none
  /-- SNPNs of the Supported TA List with their TAC and S-NSSAIs. -/
  snpnTa : List SnpnTaSupport := []
  deriving Repr, Inhabited, BEq

structure AmfState where
  phase : NgPhase := .down
  ran : RanInfo := {}
  /-- Seconds before AMF Configuration Update may be re-initiated after a failure. -/
  waitCfg : Nat := 0
  cfgPending : Option NgMsg := none
  resetPending : Nat := 0
  tnl : List TnlAssoc := []
  conns : List Conn := []
  ambrSent : List Nat := []
  nextAmf : Nat := 1
  /-- GUAMIs and name stored for the AMF itself (what it advertises). -/
  retained : Bool := false
  deriving Repr, Inhabited, BEq

/-- Content of an AMF CONFIGURATION UPDATE (absent = unchanged). -/
structure AmfCfgUpdate where
  /-- S-NSSAIs of the items of the PLMN Support List. -/
  slices : List SNssai := defaultSlices
  name : Option (List Nat) := none
  guamis : Option (List Guami) := none
  plmnSupport : Option (List Nat) := none
  snpnSupport : List PlmnItem := []
  backupNames : List (Guami × List Nat) := []
  extBackupNames : List (Guami × List Nat) := []
  /-- AMF endpoints to add (without port number: 38412 is assumed). -/
  tnlToAdd : List Endpoint := []
  /-- AMF endpoint (with port number or any port) and optional NG-RAN node endpoint. -/
  tnlToRemove : List (Endpoint × Option Endpoint) := []
  extra : List NgIE := []
  deriving Repr, Inhabited, BEq

/-- Content of a DOWNLINK NAS TRANSPORT. -/
structure DlNas where
  ran : Nat
  nas : Val
  /-- The UE-AMBR the AMF holds for the UE. -/
  ambr : Option Val := none
  extra : List NgIE := []
  deriving Repr, Inhabited, BEq

/-- The target of a SON transfer forwarded by the AMF: the NG-RAN node (Global RAN Node ID of the
Target RAN Node ID) or, when the NR CGI is present and supported, the gNB identified by the
NR CGI (the Global RAN Node ID is then ignored). -/
inductive SonTarget where
  | node (id : Val)
  | nrCgi (cgi : Val)
  deriving Repr, Inhabited, BEq

inductive AmfOut where
  | deliverNas (amf ran : Nat) (pdu : Val)
  | nasNonDelivered (amf ran : Nat) (pdu : Val) (cause : Cause)
  | triggerInitialContextSetup (amf ran : Nat)
  | useIe (ep : EP) (id : Nat) (v : Val)
  | reroutedUse (amfSetId : Val)
  | procedureFailed (ep : EP)
  | refused (ep : EP)
  | releaseUe (amf : Nat)
  | abortProcedures (amf : Nat)
  | releaseAllNg
  | setupAccepted
  | setupRejected (cause : Cause)
  | updateAccepted (ep : EP)
  | updateRejected (ep : EP) (cause : Cause)
  /-- Remove the TNL association of the NG-RAN endpoint (and AMF endpoint when given). -/
  | removeTnl (ranEndpoint : Endpoint) (amfEndpoint : Option Endpoint)
  | errorIndicationRx (amf ran : Option Nat) (tmsi : Option Val) (cause : Option Cause)
      (diag : Option CritDiag)
  | resetDone
  | removalAccepted
  | removalRefused (cause : Cause)
  | forwardSon (target : SonTarget) (msg : NgMsg)
  /-- An EN-DC or Inter-system SON Configuration Transfer IE (identifier `ieId`) handed
  unchanged towards an MME serving its target eNB; that leg is outside NGAP. -/
  | forwardSonToMme (ieId : Nat) (v : Val)
  | localError (ep : EP)
  deriving Repr, Inhabited, BEq

inductive AmfEnv where
  | tick
  | tnlUp
  | page (uePagingId : Val) (tais : List Tai) (extra : List NgIE)
  | multicastPage (ies : List NgIE)
  | downlinkNas (d : DlNas)
  | rerouteNas (ran : Nat) (amf : Option Nat) (initialUe : Val) (setId : Val)
      (allowed : Option (List SNssai)) (partial_ : Option (List SNssai)) (s2t : Option Val)
  | startCfgUpdate (u : AmfCfgUpdate)
  /-- No outcome received for the pending AMF CONFIGURATION UPDATE: re-initiate it. -/
  | retryCfgUpdate
  | startReset (cause : Cause) (scope : ResetScope)
  | statusIndication (items : List Unavail)
  | overloadStart (ies : List NgIE)
  | overloadStop (guamis : Option (List Guami))
  | downlinkSon (ies : List NgIE)
  | reportError (ids : Option (Nat × Nat)) (cause : Option Cause) (diag : Option CritDiag)
  deriving Repr, Inhabited, BEq

end FiveGLean.TS38413.Iface
