/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCmRegistration

/-!
# TS 23.501 clause 5.3.3: connection management, completion

Executable models of the connection management obligations that
`FiveGLean.TS23501.RmCm` left out: CM-IDLE and CM-CONNECTED behavior of the UE and the
AMF (paging, stored UE information, release policy), the RRC_INACTIVE exceptions,
timers, RAN paging failure handling and failure recovery, location reporting, and
the combination of the two access CM states.
-/

namespace FiveGLean.TS23501

open FiveGLean.Spec

/-! ## CM-IDLE (clause 5.3.3.2.2) -/

/-- Actions of a UE that is in CM-IDLE and RM-REGISTERED. -/
inductive UeIdleAction where
  | serviceRequestForPaging
  | serviceRequestForUplink
  deriving DecidableEq, Repr

/-- Inputs for the UE in CM-IDLE and RM-REGISTERED. -/
structure UeIdleInputs where
  pagingReceived : Bool := false
  uplinkPending : Bool := false
  mico : Bool := false
  ladnRelated : Bool := false
  ladnConditionsMet : Bool := true
  deriving DecidableEq, Repr

/-- UE actions in CM-IDLE and RM-REGISTERED: respond to paging unless in MICO mode, and
send a Service Request for pending uplink data, subject to the LADN conditions. -/
@[req "REQ-23501-5.3.3.2.2-001" "REQ-23501-5.3.3.2.2-004"]
def ueIdleActions (i : UeIdleInputs) : List UeIdleAction :=
  (if i.pagingReceived && !i.mico then [UeIdleAction.serviceRequestForPaging] else []) ++
  (if i.uplinkPending && (!i.ladnRelated || i.ladnConditionsMet)
   then [UeIdleAction.serviceRequestForUplink] else [])

/-- MICO mode suppresses the paging response. -/
@[req "REQ-23501-5.3.3.2.2-001"]
theorem mico_no_paging_response (i : UeIdleInputs) (h : i.mico = true) :
    UeIdleAction.serviceRequestForPaging ∉ ueIdleActions i := by
  simp [ueIdleActions, h]

/-- Outside MICO mode the UE answers paging. -/
@[req "REQ-23501-5.3.3.2.2-001"]
theorem paging_answered (i : UeIdleInputs) (h : i.mico = false) (hp : i.pagingReceived = true) :
    UeIdleAction.serviceRequestForPaging ∈ ueIdleActions i := by
  simp [ueIdleActions, h, hp]

/-- LADN specific conditions gate the uplink Service Request. -/
@[req "REQ-23501-5.3.3.2.2-004"]
theorem ladn_gates_uplink_request (i : UeIdleInputs) (hl : i.ladnRelated = true)
    (hc : i.ladnConditionsMet = false) :
    UeIdleAction.serviceRequestForUplink ∉ ueIdleActions i := by
  simp [ueIdleActions, hl, hc]

/-- Information the AMF keeps for a registered UE, indexed by its 5G-GUTI value. -/
abbrev UeInfoStore (α : Type) := List (Nat × α)

/-- Store the information needed to initiate communication with a UE, replacing earlier
information of the same 5G-GUTI. Information is stored only in RM-REGISTERED. -/
@[req "REQ-23501-5.3.3.2.2-005"]
def storeUeInfo {α : Type} (rm : RmState) (store : UeInfoStore α) (guti : Nat) (info : α) :
    UeInfoStore α :=
  match rm with
  | .registered => (guti, info) :: store.filter fun p => p.1 != guti
  | .deregistered => store

/-- Retrieve stored information using the 5G-GUTI. -/
@[req "REQ-23501-5.3.3.2.2-006"]
def retrieveUeInfo {α : Type} (store : UeInfoStore α) (guti : Nat) : Option α :=
  (store.find? fun p => p.1 == guti).map Prod.snd

/-- For a registered UE the stored information is retrievable by 5G-GUTI. -/
@[req "REQ-23501-5.3.3.2.2-005" "REQ-23501-5.3.3.2.2-006"]
theorem stored_info_retrievable {α : Type} (store : UeInfoStore α) (guti : Nat) (info : α) :
    retrieveUeInfo (storeUeInfo .registered store guti info) guti = some info := by
  simp [storeUeInfo, retrieveUeInfo]

/-- Filtering out one key does not change the lookup of another key. -/
theorem find?_filter_ne {α : Type} (l : List (Nat × α)) (g h : Nat) (hne : h ≠ g) :
    (l.filter fun p => p.1 != g).find? (fun p => p.1 == h) = l.find? (fun p => p.1 == h) := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    by_cases hp : p.1 = g
    · have h1 : (g == h) = false := by simp [Ne.symm hne]
      simp [hp, h1, ih]
    · have h2 : (p.1 != g) = true := by simp [hp]
      simp [h2, List.find?_cons, ih]

/-- Storing for another 5G-GUTI does not disturb the first one. -/
@[req "REQ-23501-5.3.3.2.2-006"]
theorem stored_info_other_guti {α : Type} (store : UeInfoStore α) (g h : Nat) (info : α)
    (hne : h ≠ g) :
    retrieveUeInfo (storeUeInfo .registered store g info) h = retrieveUeInfo store h := by
  have hgh : (g == h) = false := by simp [Ne.symm hne]
  simp [storeUeInfo, retrieveUeInfo, hgh, find?_filter_ne store g h hne]

/-- Inputs for the AMF paging decision. -/
structure AmfPagingInputs where
  dataOrSignallingPending : Bool := false
  mico : Bool := false
  mobilityRestricted : Bool := false
  deriving DecidableEq, Repr

/-- The AMF starts a network triggered Service Request with a Paging Request when the UE
is in CM-IDLE and RM-REGISTERED, it has something to send, and the UE is not prevented
from responding. -/
@[req "REQ-23501-5.3.3.2.2-008" "REQ-23501-5.3.3.2.2-009"]
def amfSendsPaging (rm : RmState) (cm : CmState) (i : AmfPagingInputs) : Bool :=
  rm == .registered && cm == .idle && i.dataOrSignallingPending &&
    !i.mico && !i.mobilityRestricted

/-- MICO mode or mobility restrictions prevent paging. -/
@[req "REQ-23501-5.3.3.2.2-009"]
theorem no_paging_when_prevented (rm : RmState) (cm : CmState) (i : AmfPagingInputs)
    (h : i.mico = true ∨ i.mobilityRestricted = true) : amfSendsPaging rm cm i = false := by
  rcases h with h | h <;> simp [amfSendsPaging, h]

/-- Paging happens in the nominal case. -/
@[req "REQ-23501-5.3.3.2.2-008"]
theorem paging_nominal (i : AmfPagingInputs) (hd : i.dataOrSignallingPending = true)
    (hm : i.mico = false) (hr : i.mobilityRestricted = false) :
    amfSendsPaging .registered .idle i = true := by
  simp [amfSendsPaging, hd, hm, hr]

/-! ## CM-CONNECTED (clause 5.3.3.2.3) -/

/-- What the AMF does with the NAS signalling connection after a NAS procedure. -/
inductive AmfRetentionPolicy where
  | releaseOnCompletion
  | keepUntilDeregistration
  deriving DecidableEq, Repr

/-- Factors for the AMF choice of connection retention. -/
structure RetentionInputs where
  uePreferenceKeep : Bool := false
  subscriptionKeep : Bool := false
  mobilityPatternStationary : Bool := false
  networkConfigKeep : Bool := false
  deriving DecidableEq, Repr

/-- The AMF choice depends on UE preferences, subscription, mobility pattern and network
configuration. -/
@[req "REQ-23501-5.3.3.3.2-004" "REQ-23501-5.3.3.2.3-001"]
def amfRetentionPolicy (i : RetentionInputs) : AmfRetentionPolicy :=
  if i.uePreferenceKeep || i.subscriptionKeep || i.mobilityPatternStationary ||
      i.networkConfigKeep
  then .keepUntilDeregistration else .releaseOnCompletion

/-- The AMF-side CM state after a NAS procedure completes. -/
@[req "REQ-23501-5.3.3.2.3-001" "REQ-23501-5.3.3.2.3-006"]
def amfAfterNasProcedure (p : AmfRetentionPolicy) (s : CmState) : CmState :=
  match p, s with
  | .releaseOnCompletion, .connected => .idle
  | _, s => s

/-- The AMF-side CM state after the UE deregisters: the NAS connection ends. -/
@[req "REQ-23501-5.3.3.2.3-006" "REQ-23501-5.3.3.3.2-004"]
def amfAfterDeregistration : CmState → CmState
  | _ => .idle

/-- A keep policy retains CM-CONNECTED after a NAS procedure. -/
@[req "REQ-23501-5.3.3.2.3-006" "REQ-23501-5.3.3.3.2-004"]
theorem keep_policy_stays_connected :
    amfAfterNasProcedure .keepUntilDeregistration .connected = .connected := rfl

/-- A release policy releases the connection after the procedure. -/
@[req "REQ-23501-5.3.3.2.3-001"]
theorem release_policy_releases :
    amfAfterNasProcedure .releaseOnCompletion .connected = .idle := rfl

/-- Until deregistration, a kept connection stays: any number of completed NAS procedures
leave the AMF in CM-CONNECTED. Deregistration then ends it. -/
@[req "REQ-23501-5.3.3.2.3-006" "REQ-23501-5.3.3.3.2-004"]
theorem keep_policy_until_deregistration (n : Nat) :
    amfAfterDeregistration
      ((List.replicate n ()).foldl (fun s _ => amfAfterNasProcedure .keepUntilDeregistration s)
        .connected) = .idle ∧
    (List.replicate n ()).foldl (fun s _ => amfAfterNasProcedure .keepUntilDeregistration s)
      .connected = .connected := by
  refine ⟨rfl, ?_⟩
  induction n with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, amfAfterNasProcedure] using ih

/-- The UE in CM-CONNECTED enters CM-IDLE whenever the AN signalling connection is
released. -/
@[req "REQ-23501-5.3.3.2.3-002"]
theorem ue_connected_release_to_idle : ueCmStep .connected .anSignallingReleased = .idle := rfl

/-- The AMF enters CM-IDLE when both the logical NGAP signalling connection and the N3
user plane connection are released by the AN Release procedure. -/
@[req "REQ-23501-5.3.3.2.3-004"]
def amfOnAnRelease (ngapReleased n3Released : Bool) (s : CmState) : CmState :=
  match s with
  | .idle => .idle
  | _ => if ngapReleased && n3Released then .idle else s

/-- Completion of the AN Release procedure moves the AMF to CM-IDLE. -/
@[req "REQ-23501-5.3.3.2.3-004"]
theorem amf_connected_release_to_idle : amfOnAnRelease true true .connected = .idle := rfl

/-! ## RRC_INACTIVE (clause 5.3.3.2.5) -/

/-- Reasons for which the AMF does not provide assistance information. -/
structure InactiveAssistanceInputs where
  plmnOrAmfSetSupportsInactive : Bool := true
  keepConnectedNeeded : Bool := false
  deriving DecidableEq, Repr

/-- The AMF provides RRC Inactive assistance information, except when the PLMN (or AMF
set) does not support RRC_INACTIVE or the UE must be kept in CM-CONNECTED (for example for
tracking). -/
@[req "REQ-23501-5.3.3.2.5-002" "REQ-23501-5.3.3.2.5-003"]
def amfProvidesAssistance (i : InactiveAssistanceInputs) : Bool :=
  i.plmnOrAmfSetSupportsInactive && !i.keepConnectedNeeded

/-- No assistance when RRC_INACTIVE is unsupported. -/
@[req "REQ-23501-5.3.3.2.5-002"]
theorem no_assistance_if_unsupported (i : InactiveAssistanceInputs)
    (h : i.plmnOrAmfSetSupportsInactive = false) : amfProvidesAssistance i = false := by
  simp [amfProvidesAssistance, h]

/-- No assistance when the UE is kept in CM-CONNECTED. -/
@[req "REQ-23501-5.3.3.2.5-003"]
theorem no_assistance_if_kept_connected (i : InactiveAssistanceInputs)
    (h : i.keepConnectedNeeded = true) : amfProvidesAssistance i = false := by
  simp [amfProvidesAssistance, h]

/-- Actions initiated by the RAN or the CN in the inactive handling. -/
inductive RanAction where
  | initiateAnRelease (nasNonDelivery : Bool)
  | keepN2Active
  | keepN2AndRequestCnMtHandling
  | nothing
  deriving DecidableEq, Repr

/-- Guard timer of the periodic RAN Notification Area Update in NG-RAN: counts down and
triggers an AN Release when it expires. Returns the new timer value and the action. -/
@[req "REQ-23501-5.3.3.2.5-007"]
def ranGuardTimerTick (remaining : Nat) : Nat × RanAction :=
  match remaining with
  | 0 => (0, .initiateAnRelease false)
  | n + 1 => (n, .nothing)

/-- Expiry of the guard timer makes NG-RAN start the AN Release procedure. -/
@[req "REQ-23501-5.3.3.2.5-007"]
theorem guard_timer_expiry_releases : (ranGuardTimerTick 0).2 = .initiateAnRelease false := rfl

/-- Value of the guard timer after `k` ticks. -/
def ranGuardTimerAfter (start : Nat) : Nat → Nat
  | 0 => start
  | k + 1 => (ranGuardTimerTick (ranGuardTimerAfter start k)).1

theorem ranGuardTimerAfter_eq (n k : Nat) : ranGuardTimerAfter n k = n - k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ranGuardTimerAfter, ih]
    cases h : n - k with
    | zero => simp only [ranGuardTimerTick]; omega
    | succ m => simp only [ranGuardTimerTick]; omega

/-- A guard timer started with `n` releases the UE on the tick after the `n`-th one, and
not before. -/
@[req "REQ-23501-5.3.3.2.5-007"]
theorem guard_timer_expires_after (n k : Nat) :
    (ranGuardTimerTick (ranGuardTimerAfter n k)).2 = .initiateAnRelease false ↔ n ≤ k := by
  rw [ranGuardTimerAfter_eq]
  cases h : n - k with
  | zero => simp only [ranGuardTimerTick, true_iff]; omega
  | succ m => simp only [ranGuardTimerTick, reduceCtorEq, false_iff]; omega

/-- DRX threshold, in milliseconds, between the two RAN paging failure regimes (10.24 s). -/
def drxThresholdMs : Nat := 10240

/-- State of the RAN at an unsuccessful RAN paging. -/
structure RanPagingFailure where
  /-- DRX or eDRX cycle in milliseconds. -/
  drxMs : Nat
  pendingNas : Bool := false
  pendingUserPlane : Bool := false
  /-- For the long eDRX regime: CN based MT communication handling already requested. -/
  cnMtHandlingRequested : Bool := false
  /-- Local configuration: release rather than keep N2 for user plane data only. -/
  releaseForUserPlaneOnly : Bool := false
  deriving DecidableEq, Repr

/-- Handling of an unsuccessful RAN paging with a DRX or eDRX value no longer than 10.24 s. -/
@[req "REQ-23501-5.3.3.2.5-013" "REQ-23501-5.3.3.2.5-014" "REQ-23501-5.3.3.2.5-015"]
def ranPagingShortDrx (f : RanPagingFailure) : RanAction :=
  if f.pendingNas then .initiateAnRelease true
  else if f.pendingUserPlane then
    (if f.releaseForUserPlaneOnly then .initiateAnRelease false else .keepN2Active)
  else .nothing

/-- Handling with an eDRX value longer than 10.24 s that has not requested CN based MT
communication handling. -/
@[req "REQ-23501-5.3.3.2.5-016" "REQ-23501-5.3.3.2.5-017" "REQ-23501-5.3.3.2.5-018"]
def ranPagingLongEdrx (f : RanPagingFailure) : RanAction :=
  if f.cnMtHandlingRequested then .nothing
  else if f.pendingNas then .initiateAnRelease true
  else if f.pendingUserPlane then
    (if f.releaseForUserPlaneOnly then .initiateAnRelease false
     else .keepN2AndRequestCnMtHandling)
  else .nothing

/-- Handling of an unsuccessful RAN paging: the regime follows the DRX cycle. -/
def ranPagingFailureAction (f : RanPagingFailure) : RanAction :=
  if f.drxMs ≤ drxThresholdMs then ranPagingShortDrx f else ranPagingLongEdrx f

/-- With a pending NAS PDU and a DRX cycle of at most 10.24 s the RAN releases and
reports the NAS non-delivery. -/
@[req "REQ-23501-5.3.3.2.5-014"]
theorem short_drx_pending_nas (f : RanPagingFailure) (hd : f.drxMs ≤ drxThresholdMs)
    (hn : f.pendingNas = true) : ranPagingFailureAction f = .initiateAnRelease true := by
  simp [ranPagingFailureAction, ranPagingShortDrx, hd, hn]

/-- With only user plane data and a short DRX cycle the RAN keeps N2 or releases, per
local configuration. -/
@[req "REQ-23501-5.3.3.2.5-015"]
theorem short_drx_user_plane_only (f : RanPagingFailure) (hd : f.drxMs ≤ drxThresholdMs)
    (hn : f.pendingNas = false) (hu : f.pendingUserPlane = true) :
    ranPagingFailureAction f = .keepN2Active ∨ ranPagingFailureAction f = .initiateAnRelease false := by
  cases hr : f.releaseForUserPlaneOnly <;> simp [ranPagingFailureAction, ranPagingShortDrx, hd, hn, hu, hr]

/-- With a pending NAS PDU and a long eDRX cycle not covered by CN based MT handling the
RAN releases and reports the NAS non-delivery. -/
@[req "REQ-23501-5.3.3.2.5-016" "REQ-23501-5.3.3.2.5-017"]
theorem long_edrx_pending_nas (f : RanPagingFailure) (hd : ¬ f.drxMs ≤ drxThresholdMs)
    (hc : f.cnMtHandlingRequested = false) (hn : f.pendingNas = true) :
    ranPagingFailureAction f = .initiateAnRelease true := by
  simp [ranPagingFailureAction, ranPagingLongEdrx, hd, hc, hn]

/-- With only user plane data and a long eDRX cycle the RAN keeps N2 and requests CN based
MT communication handling, or releases per local configuration. -/
@[req "REQ-23501-5.3.3.2.5-018"]
theorem long_edrx_user_plane_only (f : RanPagingFailure) (hd : ¬ f.drxMs ≤ drxThresholdMs)
    (hc : f.cnMtHandlingRequested = false) (hn : f.pendingNas = false)
    (hu : f.pendingUserPlane = true) :
    ranPagingFailureAction f = .keepN2AndRequestCnMtHandling ∨
      ranPagingFailureAction f = .initiateAnRelease false := by
  cases hr : f.releaseForUserPlaneOnly <;> simp [ranPagingFailureAction, ranPagingLongEdrx, hd, hc, hn, hu, hr]

/-- An AN release initiated for a non-delivered NAS PDU moves the AMF to CM-IDLE. -/
@[req "REQ-23501-5.3.3.2.5-014" "REQ-23501-5.3.3.2.5-017"]
theorem ran_release_moves_amf_to_idle (s : CmState) :
    amfOnAnRelease true true s = .idle := by
  cases s <;> rfl

/-- UE in CM-CONNECTED with RRC_INACTIVE performing cell selection to GERAN, UTRAN or
E-UTRAN follows the idle mode procedures of that RAT. -/
@[req "REQ-23501-5.3.3.2.5-019"]
def ueOnInterRatCellSelection : CmState → CmState
  | .connectedInactive => .idle
  | s => s

/-- Inter-RAT cell selection from RRC_INACTIVE leaves the connected states. -/
@[req "REQ-23501-5.3.3.2.5-019"]
theorem inter_rat_selection_from_inactive :
    ueOnInterRatCellSelection .connectedInactive = .idle := rfl

/-- Failure and trigger cases that send the inactive UE to CM-IDLE. -/
inductive InactiveFailure where
  | rrcResumeFails
  | coreNetworkPaging
  | ranaTimerExpiredAndResumeFails
  | otherUnresolvable
  | radioCapabilityChange
  deriving DecidableEq, Repr

/-- Result for the UE: new CM state, whether NAS signalling recovery starts, whether the
UE Radio Capability update procedure starts. -/
@[req "REQ-23501-5.3.3.2.5-020" "REQ-23501-5.3.3.2.5-021"]
def inactiveFailureOutcome : InactiveFailure → CmState × Bool × Bool
  | .radioCapabilityChange => (.idle, false, true)
  | _ => (.idle, true, false)

/-- All failure cases move the UE to CM-IDLE with NAS signalling recovery. -/
@[req "REQ-23501-5.3.3.2.5-020"]
theorem inactive_failures_recover (f : InactiveFailure) (h : f ≠ .radioCapabilityChange) :
    inactiveFailureOutcome f = (.idle, true, false) := by
  cases f <;> simp_all [inactiveFailureOutcome]

/-- A radio capability change moves the UE to CM-IDLE and starts the capability update. -/
@[req "REQ-23501-5.3.3.2.5-021"]
theorem inactive_capability_change :
    inactiveFailureOutcome .radioCapabilityChange = (.idle, false, true) := rfl

/-- Location Reporting Control types received by the RAN from the AMF. -/
inductive LocationReportingType where
  | singleStandAlone
  | continuousPerCellChange
  | areaOfInterest
  | other
  deriving DecidableEq, Repr

/-- UE presence in an area of interest. -/
inductive AoiPresence where
  | inside
  | outside
  | unknown
  deriving DecidableEq, Repr

/-- A Location Report to the AMF. -/
structure LocationReport where
  presence : Option AoiPresence
  lastKnownLocation : Option Nat
  timestamp : Option Nat
  deriving DecidableEq, Repr

/-- What the RAN reports while the UE is CM-CONNECTED with RRC_INACTIVE. -/
inductive RanLocationAction where
  | performLocationReporting
  | sendAoiReport (r : LocationReport)
  | noAction
  deriving DecidableEq, Repr

/-- RAN behavior for location reporting control for an inactive UE. -/
@[req "REQ-23501-5.3.3.2.5-022" "REQ-23501-5.3.3.2.5-024"]
def ranLocationAction (t : LocationReportingType) (presence : AoiPresence)
    (lastLoc timestamp : Nat) : RanLocationAction :=
  match t with
  | .singleStandAlone | .continuousPerCellChange => .performLocationReporting
  | .areaOfInterest => .sendAoiReport ⟨some presence, some lastLoc, some timestamp⟩
  | .other => .noAction

/-- Single or per-cell continuous reporting is performed for an inactive UE. -/
@[req "REQ-23501-5.3.3.2.5-022"]
theorem inactive_reporting_performed (t : LocationReportingType) (p : AoiPresence)
    (l ts : Nat) (h : t = .singleStandAlone ∨ t = .continuousPerCellChange) :
    ranLocationAction t p l ts = .performLocationReporting := by
  rcases h with h | h <;> simp [ranLocationAction, h]

/-- Area of interest reporting carries the presence and the last known location with time
stamp. -/
@[req "REQ-23501-5.3.3.2.5-024"]
theorem inactive_aoi_report (p : AoiPresence) (l ts : Nat) :
    ranLocationAction .areaOfInterest p l ts =
      .sendAoiReport ⟨some p, some l, some ts⟩ := rfl

/-- AMF reaction to the UDM deregistration notification: an AN release for a connected UE
(including a UE in RRC_INACTIVE). -/
@[req "REQ-23501-5.3.3.2.5-023"]
def amfOnUdmDeregistrationNotification : CmState → Option RanAction
  | .idle => none
  | _ => some (.initiateAnRelease false)

/-- An inactive UE gets an AN release when the UDM notifies the deregistration. -/
@[req "REQ-23501-5.3.3.2.5-023"]
theorem udm_notification_releases_inactive :
    amfOnUdmDeregistrationNotification .connectedInactive = some (.initiateAnRelease false) :=
  rfl

/-- Progress of an N2 downlink procedure of an NF toward a UE in RRC_INACTIVE. -/
inductive N2DownlinkProcedure where
  | sentToOldNode
  | awaitingPathSwitch
  | reattempted
  deriving DecidableEq, Repr

/-- Step of the NF: when the response carries the "UE Context Transfer" indication the NF
waits for the path switch, then reattempts the same procedure. -/
@[req "REQ-23501-5.3.3.2.5-025"]
def nfN2Step (contextTransferIndicated pathSwitchComplete : Bool) :
    N2DownlinkProcedure → N2DownlinkProcedure
  | .sentToOldNode => if contextTransferIndicated then .awaitingPathSwitch else .sentToOldNode
  | .awaitingPathSwitch => if pathSwitchComplete then .reattempted else .awaitingPathSwitch
  | .reattempted => .reattempted

/-- Reattempt only after the path switch is complete. -/
@[req "REQ-23501-5.3.3.2.5-025"]
theorem nf_reattempts_after_path_switch (c : Bool) :
    nfN2Step c true (nfN2Step true c .sentToOldNode) = .reattempted := by
  simp [nfN2Step]

/-- Before the path switch completes the NF does not reattempt. -/
@[req "REQ-23501-5.3.3.2.5-025"]
theorem nf_waits_for_path_switch :
    nfN2Step true false .awaitingPathSwitch = .awaitingPathSwitch := rfl

/-! ## Paging assistance and combined access states (clauses 5.3.3.3.2 and 5.3.3.4) -/

/-- Recommended cells, tracking areas and NG-RAN node identifiers for paging. -/
structure RecommendedPaging where
  cells : List Nat
  trackingAreas : List Nat
  ranNodeIds : List Nat
  deriving DecidableEq, Repr

/-- A Paging Request, with the recommended paging list when available. -/
structure PagingRequest where
  recommended : Option RecommendedPaging
  deriving DecidableEq, Repr

/-- The AMF includes the list recommended by NG-RAN in an earlier AN Release. -/
@[req "REQ-23501-5.3.3.3.2-001"]
def amfPagingRequest (fromAnRelease : Option RecommendedPaging) : PagingRequest :=
  ⟨fromAnRelease⟩

/-- A recommended list provided earlier is carried in the Paging Request. -/
@[req "REQ-23501-5.3.3.3.2-001"]
theorem paging_carries_recommended (r : RecommendedPaging) :
    (amfPagingRequest (some r)).recommended = some r := rfl

/-- A UE may be in any combination of CM states over the two accesses. -/
@[req "REQ-23501-5.3.3.4-001"]
theorem dual_cm_any_combination (a b : CmState) :
    ∃ s : DualCmState, s.get .threeGpp = a ∧ s.get .nonThreeGpp = b :=
  ⟨⟨a, b⟩, rfl, rfl⟩

/-- Ways the AMF reaches a UE for downlink data. -/
inductive DownlinkNotification where
  | pagingViaThreeGpp
  | nasNotificationViaNonThreeGpp
  deriving DecidableEq, Repr

/-- When the 3GPP access is CM-IDLE and the non-3GPP access is CM-CONNECTED, the AMF
performs a network triggered Service Request with either a Paging Request over 3GPP
access or a NAS notification over non-3GPP access. `preferNonThreeGpp` is the AMF choice. -/
@[req "REQ-23501-5.3.3.4-002"]
def amfDownlinkNotification (s : DualCmState) (downlinkForThreeGpp : Bool)
    (preferNonThreeGpp : Bool) : Option DownlinkNotification :=
  if downlinkForThreeGpp && s.threeGpp == .idle && s.nonThreeGpp == .connected then
    some (if preferNonThreeGpp then .nasNotificationViaNonThreeGpp else .pagingViaThreeGpp)
  else none

/-- In that CM state combination the AMF notifies the UE by one of the two ways. -/
@[req "REQ-23501-5.3.3.4-002"]
theorem downlink_notification_in_mixed_state (s : DualCmState) (p : Bool)
    (h3 : s.threeGpp = .idle) (hn : s.nonThreeGpp = .connected) :
    ∃ n, amfDownlinkNotification s true p = some n := by
  cases p <;> simp [amfDownlinkNotification, h3, hn]

/-- The per-access CM state update leaves the other access unchanged. -/
@[req "REQ-23501-5.3.3.4-001"]
theorem dualCm_set_preserves_other (s : DualCmState) (a b : Access) (v : CmState)
    (h : a ≠ b) : (s.set a v).get b = s.get b := by
  cases a <;> cases b <;> simp_all [DualCmState.set, DualCmState.get]

/-- Reasons for which a UE in CM-CONNECTED with RRC_INACTIVE may resume the RRC connection. -/
@[req "REQ-23501-5.3.3.2.5-010"]
inductive ResumeTrigger where
  | uplinkDataPending
  | mobileInitiatedNas
  | ranPagingResponse
  | leftRanNotificationArea
  | periodicRanaUpdate
  | other
  deriving DecidableEq, Repr

/-- The listed triggers allow resuming the RRC connection. The last listed one, the expiry
of the periodic RAN Notification Area Update timer, has no requirement ID of its own. -/
@[req "REQ-23501-5.3.3.2.5-009" "REQ-23501-5.3.3.2.5-011" "REQ-23501-5.3.3.2.5-012"]
def mayResumeRrc : ResumeTrigger → Bool
  | .other => false
  | _ => true

/-- The AMF releases an old NAS signalling connection of the UE by an AN Release when the UE
establishes a new one via another NG-RAN node. -/
@[req "REQ-23501-5.3.3.3.2-003"]
def amfOnNewNasConnection (hasOldConnectionViaOtherNode : Bool) : Option RanAction :=
  if hasOldConnectionViaOtherNode then some (.initiateAnRelease false) else none

/-- The AMF stores the recommended paging list that NG-RAN provides during an AN Release. -/
@[req "REQ-23501-5.3.3.3.3-001"]
def storeRecommendedPaging (stored : Option RecommendedPaging)
    (provided : Option RecommendedPaging) : Option RecommendedPaging :=
  provided.orElse fun _ => stored

/-- A list provided at the AN Release replaces the stored one. -/
theorem storeRecommendedPaging_provided (old : Option RecommendedPaging) (r : RecommendedPaging) :
    storeRecommendedPaging old (some r) = some r := rfl

/-- Only the listed resume triggers are allowed. -/
theorem mayResumeRrc_uplink : mayResumeRrc .uplinkDataPending = true := rfl

end FiveGLean.TS23501
