/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 annex D.1: RRC establishment cause and call type

Computable model of table D.1.1, which maps each NAS procedure to the RRC establishment cause and
the call type that EMM hands to the lower layers, and of the conditions under which EMM indicates
that EAB applies.

Table D.1.1 does not order its rows. Where two rows can hold at once, the functions apply this
precedence: emergency, exception data, paging and call pull, then the started service. Note 1
(access classes 11 to 15), notes 3, 5 and 6 (changes made by the lower layers) and note 7 (more
than one service started) are outside the model. Every `@[req]` declaration cites at most four
requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.RrcCause

open FiveGLean.Spec

/-- RRC establishment causes used by table D.1.1. -/
inductive Cause where
  | moSignalling
  | delayTolerant
  | emergencyCall
  | moExceptionData
  | mtAccess
  | moData
  deriving DecidableEq, Repr

/-- Call types indicated to the lower layers for access control. -/
inductive CallType where
  | originatingSignalling
  | emergencyCalls
  | mmtelVoice
  | mmtelVideo
  | smsOverIp
  | sms
  | terminatingCalls
  | originatingCalls
  | moCsFallback
  deriving DecidableEq, Repr

/-- The pair EMM hands to the lower layers. -/
structure Selection where
  cause : Cause
  callType : CallType
  deriving DecidableEq, Repr

/-- The service that the upper layers started or requested, if any. -/
inductive Media where
  | none
  | moVoice
  | moVideo
  | mtVoice
  | mtVideo
  | moSmsoip
  | mtSmsoip
  | moSms
  deriving DecidableEq, Repr

/-- Call type of a started service; `dflt` applies when no service is started. -/
def Media.callType (dflt : CallType) : Media → CallType
  | .none => dflt
  | .moVoice | .mtVoice => .mmtelVoice
  | .moVideo | .mtVideo => .mmtelVideo
  | .moSmsoip | .mtSmsoip => .smsOverIp
  | .moSms => .sms

/-! ## Attach -/

/-- Conditions of an ATTACH REQUEST. -/
structure Attach where
  /-- EPS attach type is "EPS emergency attach". -/
  emergencyType : Bool := false
  /-- Attach to establish emergency bearer services, on upper layer request or with a PDN
  CONNECTIVITY REQUEST of type "handover of emergency bearer services". -/
  forEmergencyServices : Bool := false
  /-- Low priority indicator "MS is configured for NAS signalling low priority". -/
  lowPriority : Bool := false
  /-- Exception data reporting is allowed and the attach carries an exceptional event. -/
  exceptionData : Bool := false

/-- Selection for the attach procedure. -/
def attach (a : Attach) : Selection :=
  if a.emergencyType || a.forEmergencyServices then ⟨.emergencyCall, .emergencyCalls⟩
  else if a.exceptionData then ⟨.moExceptionData, .originatingSignalling⟩
  else if a.lowPriority then ⟨.delayTolerant, .originatingSignalling⟩
  else ⟨.moSignalling, .originatingSignalling⟩

/-- Rows of the attach procedure: normal, low priority, emergency and exception data. -/
@[req "REQ-24301-D.1-009", req "REQ-24301-D.1-010", req "REQ-24301-D.1-011",
  req "REQ-24301-D.1-012"]
theorem attach_rows :
    (attach {}).cause = .moSignalling ∧ (attach { lowPriority := true }).cause = .delayTolerant ∧
      (∀ a : Attach, a.emergencyType = true ∨ a.forEmergencyServices = true →
        attach a = ⟨.emergencyCall, .emergencyCalls⟩) ∧
      (attach { exceptionData := true }).cause = .moExceptionData := by
  refine ⟨rfl, rfl, fun a h => ?_, rfl⟩
  rcases h with h | h <;> simp [attach, h]

/-! ## EAB -/

/-- Conditions relevant to Extended Access Barring. -/
structure Eab where
  configured : Bool := false
  ac11to15 : Bool := false
  answeringPaging : Bool := false
  overrideAllowed : Bool := false
  upperLayerOverride : Bool := false
  pdnWithOverride : Bool := false

/-- EAB override is in effect: allowed, and asked by the upper layers or already used by a PDN
connection. -/
@[req "REQ-24301-D.1-007", req "REQ-24301-D.1-008"]
def Eab.overridden (e : Eab) : Bool :=
  e.overrideAllowed && (e.upperLayerOverride || e.pdnWithOverride)

/-- EMM indicates to the lower layers that EAB applies to the request with cause `c`. -/
@[req "REQ-24301-D.1-003", req "REQ-24301-D.1-004", req "REQ-24301-D.1-005",
  req "REQ-24301-D.1-006"]
def eabApplies (e : Eab) (c : Cause) : Bool :=
  e.configured && !e.ac11to15 && !e.answeringPaging && c != .emergencyCall && !e.overridden

/-! ## Tracking area update -/

/-- CN domain indicator of a paging message. -/
inductive CnDomain where
  | ps
  | cs
  deriving DecidableEq, Repr

/-- Conditions of a TRACKING AREA UPDATE REQUEST. -/
structure Tau where
  /-- An emergency PDN connection exists or is being requested. -/
  emergencyPdn : Bool := false
  /-- A CS fallback or 1xCS fallback emergency call is pending. -/
  csfbEmergencyPending : Bool := false
  exceptionData : Bool := false
  lowPriority : Bool := false
  /-- CN domain indicator when the update answers paging. -/
  paging : Option CnDomain := .none
  callPull : Bool := false
  media : Media := .none
  /-- Resources are requested for V2X communication over PC5. -/
  v2x : Bool := false
  /-- Resources are requested for ProSe direct discovery or communication. -/
  prose : Bool := false

/-- Selection for the tracking area updating procedure. -/
def tau (t : Tau) : Selection :=
  if t.emergencyPdn || t.csfbEmergencyPending then ⟨.emergencyCall, .emergencyCalls⟩
  else if t.exceptionData then ⟨.moExceptionData, .originatingSignalling⟩
  else if t.paging.isSome || t.callPull then ⟨.mtAccess, .terminatingCalls⟩
  else if t.media = .none then
    ⟨if t.lowPriority then .delayTolerant else .moSignalling, .originatingSignalling⟩
  else ⟨.moSignalling, t.media.callType .originatingSignalling⟩

/-- A TAU with no service started and normal priority uses MO signalling; a started MMTEL voice
or video call keeps MO signalling with the matching call type. -/
@[req "REQ-24301-D.1-013", req "REQ-24301-D.1-014", req "REQ-24301-D.1-015"]
theorem tau_idle_and_moCall :
    tau {} = ⟨.moSignalling, .originatingSignalling⟩ ∧
      tau { media := .moVoice } = ⟨.moSignalling, .mmtelVoice⟩ ∧
      tau { media := .moVideo } = ⟨.moSignalling, .mmtelVideo⟩ := by decide

/-- Mobile terminated MMTEL calls and SMS over IP or NAS. -/
@[req "REQ-24301-D.1-016", req "REQ-24301-D.1-017", req "REQ-24301-D.1-018",
  req "REQ-24301-D.1-019"]
theorem tau_mtCall_and_smsoip :
    tau { media := .mtVoice } = ⟨.moSignalling, .mmtelVoice⟩ ∧
      tau { media := .mtVideo } = ⟨.moSignalling, .mmtelVideo⟩ ∧
      tau { media := .moSmsoip } = ⟨.moSignalling, .smsOverIp⟩ ∧
      tau { media := .mtSmsoip } = ⟨.moSignalling, .smsOverIp⟩ := by decide

/-- SMS over NAS or S102, and the low priority TAU without any service. -/
@[req "REQ-24301-D.1-020", req "REQ-24301-D.1-021"]
theorem tau_sms_and_lowPriority :
    tau { media := .moSms } = ⟨.moSignalling, .sms⟩ ∧
      tau { lowPriority := true } = ⟨.delayTolerant, .originatingSignalling⟩ := by decide

/-- A started MMTEL call overrides the low priority indicator. -/
@[req "REQ-24301-D.1-022", req "REQ-24301-D.1-023", req "REQ-24301-D.1-024",
  req "REQ-24301-D.1-025"]
theorem tau_lowPriority_calls :
    tau { lowPriority := true, media := .moVoice } = ⟨.moSignalling, .mmtelVoice⟩ ∧
      tau { lowPriority := true, media := .moVideo } = ⟨.moSignalling, .mmtelVideo⟩ ∧
      tau { lowPriority := true, media := .mtVoice } = ⟨.moSignalling, .mmtelVoice⟩ ∧
      tau { lowPriority := true, media := .mtVideo } = ⟨.moSignalling, .mmtelVideo⟩ := by decide

/-- A started short message service overrides the low priority indicator. -/
@[req "REQ-24301-D.1-026", req "REQ-24301-D.1-027", req "REQ-24301-D.1-028"]
theorem tau_lowPriority_sms :
    tau { lowPriority := true, media := .moSmsoip } = ⟨.moSignalling, .smsOverIp⟩ ∧
      tau { lowPriority := true, media := .mtSmsoip } = ⟨.moSignalling, .smsOverIp⟩ ∧
      tau { lowPriority := true, media := .moSms } = ⟨.moSignalling, .sms⟩ := by decide

/-- Paging and "call-pull-initiated" give MT access. -/
@[req "REQ-24301-D.1-029", req "REQ-24301-D.1-030"]
theorem tau_terminating (d : CnDomain) :
    tau { paging := some d } = ⟨.mtAccess, .terminatingCalls⟩ ∧
      tau { callPull := true } = ⟨.mtAccess, .terminatingCalls⟩ := ⟨rfl, rfl⟩

/-- Emergency conditions take precedence; exception data is next. -/
@[req "REQ-24301-D.1-031", req "REQ-24301-D.1-032", req "REQ-24301-D.1-033"]
theorem tau_emergency_and_exception (t : Tau) :
    (t.csfbEmergencyPending = true → (tau t).cause = .emergencyCall) ∧
      (t.emergencyPdn = true → (tau t).cause = .emergencyCall) ∧
      (tau { exceptionData := true }).cause = .moExceptionData := by
  refine ⟨fun h => ?_, fun h => ?_, rfl⟩ <;> simp [tau, h]

/-- TAU that requests resources for V2X or ProSe. -/
@[req "REQ-24301-D.1-034", req "REQ-24301-D.1-035", req "REQ-24301-D.1-036",
  req "REQ-24301-D.1-037"]
theorem tau_sidelink :
    (tau { v2x := true }).cause = .moSignalling ∧
      (tau { v2x := true, lowPriority := true }).cause = .delayTolerant ∧
      (tau { prose := true }).cause = .moSignalling ∧
      (tau { prose := true, lowPriority := true }).cause = .delayTolerant := by decide

/-- Selection for the detach procedure. -/
def detach : Selection := ⟨.moSignalling, .originatingSignalling⟩

/-! ## Service request -/

/-- What a SERVICE REQUEST, or an EXTENDED SERVICE REQUEST for packet services, is for. -/
inductive PacketPurpose where
  | userPlane
  | ulSignalling
  | ulSignallingSms
  | prose
  | v2x
  deriving DecidableEq, Repr

/-- Conditions of a packet service request. -/
structure Packet where
  purpose : PacketPurpose := .userPlane
  /-- Emergency bearer services, or triggered by an emergency PDN CONNECTIVITY REQUEST. -/
  emergency : Bool := false
  /-- The UE is configured for NAS signalling low priority. -/
  lowPriority : Bool := false
  /-- A dual priority UE overrides the low priority indicator. -/
  overridden : Bool := false
  pagingPs : Bool := false
  callPull : Bool := false
  media : Media := .none

/-- Selection for a packet service request. -/
def packet (p : Packet) : Selection :=
  let low := p.lowPriority && !p.overridden
  if p.emergency then ⟨.emergencyCall, .emergencyCalls⟩
  else if p.pagingPs || p.callPull then ⟨.mtAccess, .terminatingCalls⟩
  else if p.media = .none then
    ⟨if low && p.purpose != .ulSignallingSms then .delayTolerant else .moData,
      if p.purpose = .ulSignallingSms then .sms else .originatingCalls⟩
  else ⟨.moData, p.media.callType .originatingCalls⟩

/-- SERVICE REQUEST for user plane resources, idle or with a mobile originated call. -/
@[req "REQ-24301-D.1-038", req "REQ-24301-D.1-039", req "REQ-24301-D.1-040"]
theorem packet_idle_and_moCall :
    packet {} = ⟨.moData, .originatingCalls⟩ ∧
      packet { media := .moVoice } = ⟨.moData, .mmtelVoice⟩ ∧
      packet { media := .moVideo } = ⟨.moData, .mmtelVideo⟩ := by decide

/-- Mobile terminated calls and SMS over IP. -/
@[req "REQ-24301-D.1-041", req "REQ-24301-D.1-042", req "REQ-24301-D.1-043",
  req "REQ-24301-D.1-044"]
theorem packet_mtCall_and_smsoip :
    packet { media := .mtVoice } = ⟨.moData, .mmtelVoice⟩ ∧
      packet { media := .mtVideo } = ⟨.moData, .mmtelVideo⟩ ∧
      packet { media := .moSmsoip } = ⟨.moData, .smsOverIp⟩ ∧
      packet { media := .mtSmsoip } = ⟨.moData, .smsOverIp⟩ := by decide

/-- Emergency services and uplink signalling. -/
@[req "REQ-24301-D.1-045", req "REQ-24301-D.1-046", req "REQ-24301-D.1-047"]
theorem packet_emergency_and_signalling :
    packet { emergency := true } = ⟨.emergencyCall, .emergencyCalls⟩ ∧
      packet { purpose := .ulSignalling } = ⟨.moData, .originatingCalls⟩ ∧
      packet { purpose := .ulSignallingSms } = ⟨.moData, .sms⟩ := by decide

/-- A dual priority override restores MO data; an emergency PDN request gives Emergency call; a
low priority UE with no service started is delay tolerant. -/
@[req "REQ-24301-D.1-048", req "REQ-24301-D.1-049", req "REQ-24301-D.1-050"]
theorem packet_priority :
    (∀ q, q = PacketPurpose.userPlane ∨ q = .ulSignalling →
        (packet { purpose := q, lowPriority := true, overridden := true }).cause = .moData) ∧
      (packet { emergency := true, lowPriority := true }).cause = .emergencyCall ∧
      (∀ q, q = PacketPurpose.userPlane ∨ q = .ulSignalling →
        (packet { purpose := q, lowPriority := true }).cause = .delayTolerant) := by
  refine ⟨fun q h => ?_, rfl, fun q h => ?_⟩ <;> rcases h with rfl | rfl <;> rfl

/-- A low priority UE with a started MMTEL call uses MO data. -/
@[req "REQ-24301-D.1-051", req "REQ-24301-D.1-052", req "REQ-24301-D.1-053",
  req "REQ-24301-D.1-054"]
theorem packet_lowPriority_calls :
    packet { lowPriority := true, media := .moVoice } = ⟨.moData, .mmtelVoice⟩ ∧
      packet { lowPriority := true, media := .moVideo } = ⟨.moData, .mmtelVideo⟩ ∧
      packet { lowPriority := true, media := .mtVoice } = ⟨.moData, .mmtelVoice⟩ ∧
      packet { lowPriority := true, media := .mtVideo } = ⟨.moData, .mmtelVideo⟩ := by decide

/-- A low priority UE with a short message service uses MO data. -/
@[req "REQ-24301-D.1-055", req "REQ-24301-D.1-056", req "REQ-24301-D.1-057"]
theorem packet_lowPriority_sms :
    packet { lowPriority := true, media := .moSmsoip } = ⟨.moData, .smsOverIp⟩ ∧
      packet { lowPriority := true, media := .mtSmsoip } = ⟨.moData, .smsOverIp⟩ ∧
      packet { lowPriority := true, purpose := .ulSignallingSms } = ⟨.moData, .sms⟩ := by decide

/-- Paging, "call-pull-initiated" and ProSe. -/
@[req "REQ-24301-D.1-058", req "REQ-24301-D.1-059", req "REQ-24301-D.1-060",
  req "REQ-24301-D.1-061"]
theorem packet_terminating_and_prose :
    packet { pagingPs := true } = ⟨.mtAccess, .terminatingCalls⟩ ∧
      packet { callPull := true } = ⟨.mtAccess, .terminatingCalls⟩ ∧
      packet { purpose := .prose } = ⟨.moData, .originatingCalls⟩ ∧
      packet { purpose := .prose, lowPriority := true } =
        ⟨.delayTolerant, .originatingCalls⟩ := by decide

/-- Requests for V2X communication over PC5. -/
@[req "REQ-24301-D.1-062", req "REQ-24301-D.1-063"]
theorem packet_v2x :
    packet { purpose := .v2x } = ⟨.moData, .originatingCalls⟩ ∧
      packet { purpose := .v2x, lowPriority := true } =
        ⟨.delayTolerant, .originatingCalls⟩ := by decide

/-! ## Extended service request -/

/-- Service type of an EXTENDED SERVICE REQUEST. -/
inductive ExtendedService where
  /-- "packet services via S1". -/
  | packetViaS1 (p : Packet)
  /-- Mobile originating 1xCS fallback, or the answer to 1xCS paging over cdma2000 1xRTT. -/
  | oneXCsFallback
  /-- Mobile originating CS fallback. -/
  | moCsFallback
  /-- Answer to paging for CS fallback. -/
  | mtCsFallback
  | csFallbackEmergency

/-- Selection for an extended service request. -/
def extended : ExtendedService → Selection
  | .packetViaS1 p => packet p
  | .oneXCsFallback => ⟨.moData, .originatingCalls⟩
  | .moCsFallback => ⟨.moData, .moCsFallback⟩
  | .mtCsFallback => ⟨.mtAccess, .terminatingCalls⟩
  | .csFallbackEmergency => ⟨.emergencyCall, .emergencyCalls⟩

/-- Packet services via S1: emergency and paging. -/
@[req "REQ-24301-D.1-064", req "REQ-24301-D.1-065", req "REQ-24301-D.1-066"]
theorem extended_packet (p : Packet) :
    (p.emergency = true → (extended (.packetViaS1 p)).cause = .emergencyCall) ∧
      (p.emergency = false → p.pagingPs = true →
        (extended (.packetViaS1 p)).cause = .mtAccess) := by
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · simp [extended, packet, h]
  · simp [extended, packet, h, h']

/-- CS fallback and 1xCS fallback service types. -/
@[req "REQ-24301-D.1-067", req "REQ-24301-D.1-068", req "REQ-24301-D.1-069",
  req "REQ-24301-D.1-070"]
theorem extended_csFallback :
    extended .oneXCsFallback = ⟨.moData, .originatingCalls⟩ ∧
      extended .moCsFallback = ⟨.moData, .moCsFallback⟩ ∧
      extended .mtCsFallback = ⟨.mtAccess, .terminatingCalls⟩ ∧
      extended .csFallbackEmergency = ⟨.emergencyCall, .emergencyCalls⟩ := by decide

/-- Normal priority extended service request, idle or with a mobile originated call. -/
@[req "REQ-24301-D.1-071", req "REQ-24301-D.1-072", req "REQ-24301-D.1-073"]
theorem extended_idle_and_moCall :
    extended (.packetViaS1 {}) = ⟨.moData, .originatingCalls⟩ ∧
      extended (.packetViaS1 { media := .moVoice }) = ⟨.moData, .mmtelVoice⟩ ∧
      extended (.packetViaS1 { media := .moVideo }) = ⟨.moData, .mmtelVideo⟩ := by decide

/-- Normal priority: mobile terminated calls and SMS over IP. -/
@[req "REQ-24301-D.1-074", req "REQ-24301-D.1-075", req "REQ-24301-D.1-076",
  req "REQ-24301-D.1-077"]
theorem extended_mtCall_and_smsoip :
    extended (.packetViaS1 { media := .mtVoice }) = ⟨.moData, .mmtelVoice⟩ ∧
      extended (.packetViaS1 { media := .mtVideo }) = ⟨.moData, .mmtelVideo⟩ ∧
      extended (.packetViaS1 { media := .moSmsoip }) = ⟨.moData, .smsOverIp⟩ ∧
      extended (.packetViaS1 { media := .mtSmsoip }) = ⟨.moData, .smsOverIp⟩ := by decide

/-- SMS over NAS or S102, and the idle low priority request. -/
@[req "REQ-24301-D.1-078", req "REQ-24301-D.1-079"]
theorem extended_sms_and_lowPriority :
    extended (.packetViaS1 { media := .moSms }) = ⟨.moData, .sms⟩ ∧
      extended (.packetViaS1 { lowPriority := true }) =
        ⟨.delayTolerant, .originatingCalls⟩ := by decide

/-- Low priority with a started MMTEL call. -/
@[req "REQ-24301-D.1-080", req "REQ-24301-D.1-081", req "REQ-24301-D.1-082",
  req "REQ-24301-D.1-083"]
theorem extended_lowPriority_calls :
    extended (.packetViaS1 { lowPriority := true, media := .moVoice }) = ⟨.moData, .mmtelVoice⟩ ∧
      extended (.packetViaS1 { lowPriority := true, media := .moVideo }) =
        ⟨.moData, .mmtelVideo⟩ ∧
      extended (.packetViaS1 { lowPriority := true, media := .mtVoice }) =
        ⟨.moData, .mmtelVoice⟩ ∧
      extended (.packetViaS1 { lowPriority := true, media := .mtVideo }) =
        ⟨.moData, .mmtelVideo⟩ := by decide

/-- Low priority with a short message service. -/
@[req "REQ-24301-D.1-084", req "REQ-24301-D.1-085", req "REQ-24301-D.1-086"]
theorem extended_lowPriority_sms :
    extended (.packetViaS1 { lowPriority := true, media := .moSmsoip }) =
        ⟨.moData, .smsOverIp⟩ ∧
      extended (.packetViaS1 { lowPriority := true, media := .mtSmsoip }) =
        ⟨.moData, .smsOverIp⟩ ∧
      extended (.packetViaS1 { lowPriority := true, media := .moSms }) = ⟨.moData, .sms⟩ := by
  decide

/-- ProSe and V2X through an extended service request. -/
@[req "REQ-24301-D.1-087", req "REQ-24301-D.1-088", req "REQ-24301-D.1-089",
  req "REQ-24301-D.1-090"]
theorem extended_sidelink :
    (extended (.packetViaS1 { purpose := .prose })).cause = .moData ∧
      (extended (.packetViaS1 { purpose := .prose, lowPriority := true })).cause =
        .delayTolerant ∧
      (extended (.packetViaS1 { purpose := .v2x })).cause = .moData ∧
      (extended (.packetViaS1 { purpose := .v2x, lowPriority := true })).cause =
        .delayTolerant := by decide

/-! ## Control plane service request and EMM TRANSPORT -/

/-- Radio access mode of an NB-IoT or WB-S1 UE. -/
inductive Mode where
  | wbS1
  | nbS1
  deriving DecidableEq, Repr

/-- What a CONTROL PLANE SERVICE REQUEST or an EMM TRANSPORT message is for. -/
inductive CpPurpose where
  | mtResponse
  /-- User data, a location services container, or uplink signalling resources. -/
  | data
  /-- MO SMS, or uplink signalling resources for MO SMS. -/
  | moSms
  | exceptionData
  deriving DecidableEq, Repr

/-- Selection for MO SMS: the call type depends on the mode. -/
def smsSelection (m : Mode) (cause : Cause) : Selection :=
  ⟨cause, if m = .wbS1 then .sms else .originatingCalls⟩

/-- Selection for a CONTROL PLANE SERVICE REQUEST. -/
def controlPlane (m : Mode) (p : CpPurpose) (lowPriority : Bool) : Selection :=
  match p with
  | .mtResponse => ⟨.mtAccess, .terminatingCalls⟩
  | .data => ⟨if lowPriority then .delayTolerant else .moData, .originatingCalls⟩
  | .moSms => smsSelection m (if m = .nbS1 && lowPriority then .delayTolerant else .moData)
  | .exceptionData => ⟨.moExceptionData, .originatingCalls⟩

/-- Selection for an EMM TRANSPORT message. Unlike the control plane service request, a low
priority NB-S1 UE keeps MO data for MO SMS, and only NB-S1 data is delay tolerant. -/
def transport (m : Mode) (p : CpPurpose) (lowPriority : Bool) : Selection :=
  match p with
  | .mtResponse => ⟨.mtAccess, .terminatingCalls⟩
  | .data => ⟨if m = .nbS1 && lowPriority then .delayTolerant else .moData, .originatingCalls⟩
  | .moSms => smsSelection m .moData
  | .exceptionData => ⟨.moExceptionData, .originatingCalls⟩

/-- Control plane service request: paging and data. -/
@[req "REQ-24301-D.1-091", req "REQ-24301-D.1-092", req "REQ-24301-D.1-093"]
theorem controlPlane_data (m : Mode) :
    controlPlane m .mtResponse false = ⟨.mtAccess, .terminatingCalls⟩ ∧
      controlPlane m .data false = ⟨.moData, .originatingCalls⟩ ∧
      controlPlane m .data true = ⟨.delayTolerant, .originatingCalls⟩ := ⟨rfl, rfl, rfl⟩

/-- Control plane service request: MO SMS in both modes and exception data. -/
@[req "REQ-24301-D.1-094", req "REQ-24301-D.1-095", req "REQ-24301-D.1-096",
  req "REQ-24301-D.1-097"]
theorem controlPlane_sms_and_exception (m : Mode) (low : Bool) :
    controlPlane .wbS1 .moSms false = ⟨.moData, .sms⟩ ∧
      controlPlane .nbS1 .moSms false = ⟨.moData, .originatingCalls⟩ ∧
      controlPlane .nbS1 .moSms true = ⟨.delayTolerant, .originatingCalls⟩ ∧
      (controlPlane m .exceptionData low).cause = .moExceptionData :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- EMM TRANSPORT: paging, data and MO SMS. -/
@[req "REQ-24301-D.1-098", req "REQ-24301-D.1-099", req "REQ-24301-D.1-100",
  req "REQ-24301-D.1-101"]
theorem transport_basic (m : Mode) :
    (transport m .mtResponse false).cause = .mtAccess ∧
      (transport m .data false).cause = .moData ∧
      transport .wbS1 .moSms false = ⟨.moData, .sms⟩ ∧
      transport .nbS1 .moSms false = ⟨.moData, .originatingCalls⟩ := by
  cases m <;> decide

/-- EMM TRANSPORT of a low priority NB-S1 UE, and exception data. -/
@[req "REQ-24301-D.1-102", req "REQ-24301-D.1-103", req "REQ-24301-D.1-104"]
theorem transport_lowPriority_and_exception (m : Mode) (low : Bool) :
    (transport .nbS1 .data true).cause = .delayTolerant ∧
      (transport .nbS1 .moSms true).cause = .moData ∧
      (transport m .exceptionData low).cause = .moExceptionData := ⟨rfl, rfl, rfl⟩

/-! ## Selection for any NAS procedure -/

/-- A NAS procedure for which EMM requests a NAS signalling connection, or its resumption. -/
inductive Procedure where
  | attach (a : Attach)
  | tau (t : Tau)
  | detach
  | service (p : Packet)
  | extendedService (s : ExtendedService)
  | controlPlane (m : Mode) (p : CpPurpose) (lowPriority : Bool)
  | transport (m : Mode) (p : CpPurpose) (lowPriority : Bool)

/-- The RRC establishment cause and the call type that EMM indicates for a NAS procedure,
according to table D.1.1. -/
@[req "REQ-24301-D.1-001", req "REQ-24301-D.1-002"]
def select : Procedure → Selection
  | .attach a => RrcCause.attach a
  | .tau t => RrcCause.tau t
  | .detach => RrcCause.detach
  | .service p => packet p
  | .extendedService s => extended s
  | .controlPlane m p low => RrcCause.controlPlane m p low
  | .transport m p low => RrcCause.transport m p low

end FiveGLean.TS24301.RrcCause
