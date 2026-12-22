/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.DataCommon

/-!
# TS 29.514 clauses B.1 and B.2: service information and gate control at the P-CSCF
-/

namespace FiveGLean.TS29514.Ims

open FiveGLean.Spec FiveGLean.TS29514

/-- Values of the `fStatus` attribute. -/
inductive FStatus where
  | enabledUplink
  | enabledDownlink
  | enabled
  | disabled
  | removed
  deriving DecidableEq, Repr

/-- The SDP direction attributes (also the values of the em-param). -/
inductive Direction where
  | sendrecv
  | sendonly
  | recvonly
  | inactive
  deriving DecidableEq, Repr

/-- A SIP message with an SDP payload, as seen by the P-CSCF. -/
structure SdpMessage where
  isAnswer : Bool
  circuitSwitchedOnly : Bool
  mpsSession : Bool

/-- An SDP answer is sent to the PCF (derived from offer and answer), except when it only relates
  to a circuit switched bearer. -/
@[req "REQ-29514-B.1-001" "REQ-29514-B.1-002"]
def sendsOnAnswer (imsSbi : Bool) (m : SdpMessage) : Bool :=
  imsSbi && m.isAnswer && !m.circuitSwitchedOnly
/-- `servInfStatus` for service information derived from a complete offer and answer. -/
@[req "REQ-29514-B.1-003"]
def statusOfAnswer : String := "FINAL"
/-- Whether the offer alone may or shall be sent: it shall for an MPS session, it may for early
  authorisation, pre-authorisation or location retrieval. -/
@[req "REQ-29514-B.1-004" "REQ-29514-B.1-006" "REQ-29514-B.1-007"]
def sendsOnOffer (mpsSession earlyNeed : Bool) : Bool := mpsSession || earlyNeed
/-- Service information derived only from the offer is preliminary. -/
@[req "REQ-29514-B.1-008"]
def statusOfOffer : String := "PRELIMINARY"
/-- The PCF may report the SMF failure to the P-CSCF. -/
@[req "REQ-29514-B.1-005"]
def mayReportSmfFailure (smfFailureDetection smfFailed : Bool) : Bool :=
  smfFailureDetection && smfFailed

/-- An IP address as taken from the SDP, possibly wildcarded. -/
inductive Source where
  | prefix64 (p : String)
  | wildcard
  deriving DecidableEq, Repr

/-- One direction of the flow description. -/
structure FlowEntry where
  source : Source
  destination : String

/-- The source is formed from the 64 bit prefix when the P-CSCF chooses to, else wildcarded. -/
def sourceFrom (use : Bool) (p : String) : Source := if use then .prefix64 p else .wildcard

/-- Uplink entry: destination from the downlink SDP, source from the uplink SDP or wildcarded. -/
@[req "REQ-29514-B.1-009" "REQ-29514-B.1-010" "REQ-29514-B.1-011"]
def uplinkEntry (downlinkSdp uplinkSdpPrefix : String) (use : Bool) : FlowEntry :=
  ⟨sourceFrom use uplinkSdpPrefix, downlinkSdp⟩
/-- Downlink entry: destination from the uplink SDP, source from the downlink SDP or wildcarded. -/
@[req "REQ-29514-B.1-012" "REQ-29514-B.1-013"]
def downlinkEntry (uplinkSdp downlinkSdpPrefix : String) (use : Bool) : FlowEntry :=
  ⟨sourceFrom use downlinkSdpPrefix, uplinkSdp⟩

/-- The bandwidth lines of one media description. -/
structure Bandwidth where
  asKbps : Option Nat
  /-- `a=bw-info` value for the IP version of the UE, when its direction is known. -/
  bwInfoUsed : Option Nat
  /-- `a=bw-info` value for the other IP version, converted to the used version. -/
  bwInfoRecomputed : Option Nat
  bwInfoDirectionKnown : Bool
  tiasKbps : Option Nat

/-- Bandwidth derivation: the `a=bw-info` line for the used IP version, else the recomputed value,
  else `b=AS`. -/
@[req "REQ-29514-B.1-014" "REQ-29514-B.1-015" "REQ-29514-B.1-016" "REQ-29514-B.1-017"]
def bandwidth (b : Bandwidth) : Option Nat :=
  let info := if b.bwInfoDirectionKnown then b.bwInfoUsed.orElse fun _ => b.bwInfoRecomputed
    else none
  info.orElse fun _ => b.asKbps
@[req "REQ-29514-B.1-018"]
theorem unknown_direction_ignores_bwInfo (a r s t : Option Nat) :
    bandwidth ⟨a, r, s, false, t⟩ = a := rfl
/-- With an SDP answer and `b=TIAS` support, the bandwidth may come from `b=TIAS`. -/
@[req "REQ-29514-B.1-021"]
def bandwidthFromTias (tiasSupported : Bool) (b : Bandwidth) : Option Nat :=
  if tiasSupported then b.tiasKbps.orElse fun _ => b.asKbps else b.asKbps
/-- The RTCP bandwidth from `b=RR` and `b=RS`, when present. -/
@[req "REQ-29514-B.1-019"]
def rtcpBandwidth (rr rs : Option Nat) : Nat := rr.getD 0 + rs.getD 0
/-- Multiplexed RTP and RTCP share one flow and its bandwidth includes both. -/
@[req "REQ-29514-B.1-020"]
def muxBandwidth (rtp rtcp : Nat) : Nat := rtp + rtcp

/-- The IMS Communication Service Identifier goes in `afAppId` when available. -/
@[req "REQ-29514-B.1-022" "REQ-29514-B.1-025"]
def afAppId (icsi : Option String) : Option String := icsi
/-- Which SIP message gives the identifier. -/
@[req "REQ-29514-B.1-023" "REQ-29514-B.1-024"]
def icsiSource (originating : Bool) : String := if originating then "response" else "request"
/-- Sharing keys may be included with the ResourceSharing feature. -/
@[req "REQ-29514-B.1-026"]
def maySendSharingKeys (features : List String) : Bool := features.contains "ResourceSharing"
/-- `prioSharingInd` may be included with the PrioritySharing feature. -/
@[req "REQ-29514-B.1-027"]
def maySendPrioSharing (features : List String) : Bool := features.contains "PrioritySharing"
@[req "REQ-29514-B.1-028"]
def nonEmergencyRejection : Reject := rej 403 "UNAUTHORIZED_NON_EMERGENCY_SESSION"
  (All [F "imsEmergencyServices", N (F "servUrnIsEmergency"), F "boundToEmergencyDnn"])
@[req "REQ-29514-B.1-029"]
def nonEmergencyHandling : Duty := cShall (F "UNAUTHORIZED_NON_EMERGENCY_SESSION")
  "apply the TS 24.229 procedures"
@[req "REQ-29514-B.1-030"]
def provideIdentities : Duty :=
  pShall (F "ueIdentitiesRequired") "return ueIds with supi, gpsi and/or pei"
@[req "REQ-29514-B.1-031"]
def refuseService : Duty := pMay T "not authorize the requested service information"
@[req "REQ-29514-B.1-032"]
def notAuthorisedHandling : Duty := cShall (F "REQUESTED_SERVICE_NOT_AUTHORIZED")
  "apply the TS 24.229 procedures"

/-- The flow status that the SDP direction attribute gives (TS 29.513 clause 7.3.3). -/
def fromSdp : Direction → FStatus
  | .sendrecv => .enabled
  | .sendonly => .enabledUplink
  | .recvonly => .enabledDownlink
  | .inactive => .disabled

/-- Before the final answer the P-CSCF may apply operator policy (`override`) instead of the SDP
  derived value. -/
@[req "REQ-29514-B.2.1-001" "REQ-29514-B.2.1-002"]
def earlyStatus (override : Option FStatus) (sdp : Direction) : FStatus :=
  override.getD (fromSdp sdp)
/-- Multiplexed RTP and RTCP are enabled so that RTCP is not blocked. -/
@[req "REQ-29514-B.2.1-003"]
def muxStatus : FStatus := .enabled
/-- The last SDP is stored when the P-CSCF changes the status derived from it. -/
@[req "REQ-29514-B.2.1-004"]
def mustStoreSdp (chosen : FStatus) (sdp : Direction) : Bool := chosen != fromSdp sdp
/-- On the 2xx response every flow follows the last received SDP again. -/
@[req "REQ-29514-B.2.1-005" "REQ-29514-B.2.1-006" "REQ-29514-B.2.1-008"]
def statusAfterFinal (lastSdp : Direction) : FStatus := fromSdp lastSdp
/-- A later SDP answer is applied in the same way. -/
@[req "REQ-29514-B.2.1-007"]
def statusAfterLaterAnswer (lastSdp : Direction) : FStatus := fromSdp lastSdp

theorem final_answer_drops_override (o : Option FStatus) (d : Direction)
    (h : mustStoreSdp (earlyStatus o d) d = false) : earlyStatus o d = statusAfterFinal d := by
  simpa [mustStoreSdp, statusAfterFinal] using h

/-- Whom the SIP message with the P-Early-Media header comes from. -/
inductive Sender where
  | ue
  | trusted
  | other
  deriving DecidableEq, Repr

/-- Status from the em-param and the SDP direction of the UE (`none`: no attribute received). -/
@[req "REQ-29514-B.2.2-001" "REQ-29514-B.2.2-002" "REQ-29514-B.2.2-003" "REQ-29514-B.2.2-004"]
def emFromUe (em : Direction) (sdp : Option Direction) : Option FStatus :=
  match em, sdp with
  | .inactive, _ => some .disabled
  | _, some .inactive => some .disabled
  | .sendrecv, some .sendrecv => some .enabled
  | .sendrecv, none => some .enabled
  | .sendrecv, some .sendonly => some .enabledUplink
  | .sendrecv, some .recvonly => some .enabledDownlink
  | .sendonly, some .recvonly => none
  | .sendonly, _ => some .enabledUplink
  | .recvonly, some .sendonly => none
  | .recvonly, _ => some .enabledDownlink

/-- Mirror image of a direction, for a message from the network side. -/
def swapStatus : FStatus → FStatus
  | .enabledUplink => .enabledDownlink
  | .enabledDownlink => .enabledUplink
  | s => s

/-- The same table for the functional entity in the trust domain: uplink and downlink swap. -/
@[req "REQ-29514-B.2.2-015" "REQ-29514-B.2.2-016" "REQ-29514-B.2.2-017" "REQ-29514-B.2.2-018"]
def emFromNetwork (em : Direction) (sdp : Option Direction) : Option FStatus :=
  (emFromUe em sdp).map swapStatus

@[req "REQ-29514-B.2.2-005" "REQ-29514-B.2.2-006" "REQ-29514-B.2.2-007"]
theorem ue_uplink_rows :
    emFromUe .sendrecv (some .sendonly) = some .enabledUplink ∧
      emFromUe .sendonly none = some .enabledUplink := by decide
@[req "REQ-29514-B.2.2-008" "REQ-29514-B.2.2-009" "REQ-29514-B.2.2-010"]
theorem ue_downlink_rows :
    emFromUe .sendrecv (some .recvonly) = some .enabledDownlink ∧
      emFromUe .recvonly none = some .enabledDownlink := by decide
@[req "REQ-29514-B.2.2-011"]
theorem inactive_disables (s : Option Direction) : emFromUe .inactive s = some .disabled := by
  rfl
/-- Contradicting directions leave the choice to the P-CSCF (disable, or apply clause B.2.2). -/
@[req "REQ-29514-B.2.2-012" "REQ-29514-B.2.2-024"]
def conflicting (em : Direction) (sdp : Direction) : Bool := (emFromUe em (some sdp)).isNone
@[req "REQ-29514-B.2.2-019" "REQ-29514-B.2.2-020" "REQ-29514-B.2.2-021" "REQ-29514-B.2.2-022"]
theorem network_rows :
    emFromNetwork .sendrecv (some .sendonly) = some .enabledDownlink ∧
      emFromNetwork .sendrecv (some .recvonly) = some .enabledUplink ∧
      emFromNetwork .recvonly none = some .enabledUplink ∧
      emFromNetwork .sendonly none = some .enabledDownlink := by decide
@[req "REQ-29514-B.2.2-023"]
theorem network_inactive_disables (s : Option Direction) :
    emFromNetwork .inactive s = some .disabled := rfl
/-- With the "gated" parameter the P-CSCF may skip gate control; without it, it performs it. -/
@[req "REQ-29514-B.2.2-013" "REQ-29514-B.2.2-014"]
def gateControlRequired (gated : Bool) : Bool := !gated
/-- Without the header the P-CSCF may disable the flows or use another rule. -/
@[req "REQ-29514-B.2.2-025"]
def withoutHeader (disable : Bool) (sdp : Direction) : FStatus :=
  if disable then .disabled else fromSdp sdp
/-- The em-param of any other sender is not used. -/
@[req "REQ-29514-B.2.2-026"]
def usesEmParam : Sender → Bool
  | .other => false
  | _ => true

/-- A configured downgrade is applied only if it is one of the allowed ones. -/
@[req "REQ-29514-B.2.3-001" "REQ-29514-B.2.3-002"]
def downgradeAllowed (derived chosen : FStatus) : Bool :=
  chosen == derived ||
    match derived with
    | .enabled => chosen == .disabled || chosen == .enabledUplink || chosen == .enabledDownlink
    | .enabledUplink => chosen == .disabled
    | .enabledDownlink => chosen == .disabled
    | _ => false

@[req "REQ-29514-B.2.3-003"]
theorem enabled_downgrades : downgradeAllowed .enabled .enabledUplink = true ∧
    downgradeAllowed .enabled .disabled = true := by decide
@[req "REQ-29514-B.2.3-004"]
theorem one_way_only_disables : downgradeAllowed .enabledUplink .enabledDownlink = false ∧
    downgradeAllowed .enabledUplink .disabled = true := by decide

/-- All duties of this block. -/
def duties : List Duty :=
  [nonEmergencyHandling, provideIdentities, refuseService, notAuthorisedHandling]
/-- All rejects of this block. -/
def rejects : List Reject :=
  [nonEmergencyRejection]
end FiveGLean.TS29514.Ims

