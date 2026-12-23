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

/-- Rows of the attach procedure, with an emergency attach giving "Emergency call". -/
@[req "REQ-24301-D.1-011"]
theorem attach_rows :
    (attach {}).cause = .moSignalling ∧ (attach { lowPriority := true }).cause = .delayTolerant ∧
      (∀ a : Attach, a.emergencyType = true ∨ a.forEmergencyServices = true →
        attach a = ⟨.emergencyCall, .emergencyCalls⟩) ∧
      (attach { exceptionData := true }).cause = .moExceptionData := by
  refine ⟨rfl, rfl, fun a h => ?_, rfl⟩
  rcases h with h | h <;> simp [attach, h]

/-- An attach that is not for emergency services nor for exception data uses MO signalling, or
delay tolerant with the low priority indicator. -/
@[req "REQ-24301-D.1-009", req "REQ-24301-D.1-010"]
theorem attach_normal (a : Attach) (h1 : a.emergencyType = false)
    (h2 : a.forEmergencyServices = false) (h3 : a.exceptionData = false) :
    attach a = ⟨if a.lowPriority then .delayTolerant else .moSignalling,
      .originatingSignalling⟩ := by
  cases h : a.lowPriority <;> simp [attach, h1, h2, h3, h]

/-- A non emergency attach for an exceptional event uses MO exception data. -/
@[req "REQ-24301-D.1-012"]
theorem attach_exceptionData (a : Attach) (h1 : a.emergencyType = false)
    (h2 : a.forEmergencyServices = false) (h3 : a.exceptionData = true) :
    (attach a).cause = .moExceptionData := by
  simp [attach, h1, h2, h3]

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

/-- A tracking area update to which no row of higher precedence applies: no emergency, no
exception data, no paging and no call pull. -/
structure Tau.Ordinary (t : Tau) : Prop where
  noEmergencyPdn : t.emergencyPdn = false
  noCsfbEmergency : t.csfbEmergencyPending = false
  noExceptionData : t.exceptionData = false
  notPaging : t.paging = none
  noCallPull : t.callPull = false

/-- With no service started: MO signalling, or delay tolerant with the low priority indicator. -/
@[req "REQ-24301-D.1-013", req "REQ-24301-D.1-021"]
theorem tau_noService (t : Tau) (h : t.Ordinary) (hm : t.media = .none) :
    tau t = ⟨if t.lowPriority then .delayTolerant else .moSignalling,
      .originatingSignalling⟩ := by
  simp [tau, h.noEmergencyPdn, h.noCsfbEmergency, h.noExceptionData, h.notPaging, h.noCallPull, hm]

/-- A started MMTEL voice call, whatever the low priority indicator. -/
@[req "REQ-24301-D.1-014", req "REQ-24301-D.1-016", req "REQ-24301-D.1-022",
  req "REQ-24301-D.1-024"]
theorem tau_voice (t : Tau) (h : t.Ordinary) (hm : t.media = .moVoice ∨ t.media = .mtVoice) :
    tau t = ⟨.moSignalling, .mmtelVoice⟩ := by
  rcases hm with hm | hm <;> simp [tau, Media.callType, h.noEmergencyPdn, h.noCsfbEmergency,
    h.noExceptionData, h.notPaging, h.noCallPull, hm]

/-- A started MMTEL video call, whatever the low priority indicator. -/
@[req "REQ-24301-D.1-015", req "REQ-24301-D.1-017", req "REQ-24301-D.1-023",
  req "REQ-24301-D.1-025"]
theorem tau_video (t : Tau) (h : t.Ordinary) (hm : t.media = .moVideo ∨ t.media = .mtVideo) :
    tau t = ⟨.moSignalling, .mmtelVideo⟩ := by
  rcases hm with hm | hm <;> simp [tau, Media.callType, h.noEmergencyPdn, h.noCsfbEmergency,
    h.noExceptionData, h.notPaging, h.noCallPull, hm]

/-- A started SMS over IP, whatever the low priority indicator. -/
@[req "REQ-24301-D.1-018", req "REQ-24301-D.1-019", req "REQ-24301-D.1-026",
  req "REQ-24301-D.1-027"]
theorem tau_smsOverIp (t : Tau) (h : t.Ordinary)
    (hm : t.media = .moSmsoip ∨ t.media = .mtSmsoip) :
    tau t = ⟨.moSignalling, .smsOverIp⟩ := by
  rcases hm with hm | hm <;> simp [tau, Media.callType, h.noEmergencyPdn, h.noCsfbEmergency,
    h.noExceptionData, h.notPaging, h.noCallPull, hm]

/-- A requested SMS over NAS or S102, whatever the low priority indicator. -/
@[req "REQ-24301-D.1-020", req "REQ-24301-D.1-028"]
theorem tau_sms (t : Tau) (h : t.Ordinary) (hm : t.media = .moSms) :
    tau t = ⟨.moSignalling, .sms⟩ := by
  simp [tau, Media.callType, h.noEmergencyPdn, h.noCsfbEmergency, h.noExceptionData, h.notPaging,
    h.noCallPull, hm]

/-- Paging and "call-pull-initiated" give MT access. -/
@[req "REQ-24301-D.1-029", req "REQ-24301-D.1-030"]
theorem tau_terminating (t : Tau) (h1 : t.emergencyPdn = false)
    (h2 : t.csfbEmergencyPending = false) (h3 : t.exceptionData = false)
    (h : t.paging.isSome = true ∨ t.callPull = true) :
    tau t = ⟨.mtAccess, .terminatingCalls⟩ := by
  rcases h with h | h <;> simp [tau, h1, h2, h3, h]

/-- Emergency conditions take precedence; exception data is next. -/
@[req "REQ-24301-D.1-031", req "REQ-24301-D.1-032"]
theorem tau_emergency_and_exception (t : Tau) :
    (t.csfbEmergencyPending = true → (tau t).cause = .emergencyCall) ∧
      (t.emergencyPdn = true → (tau t).cause = .emergencyCall) ∧
      (tau { exceptionData := true }).cause = .moExceptionData := by
  refine ⟨fun h => ?_, fun h => ?_, rfl⟩ <;> simp [tau, h]

/-- Without emergency, an exceptional event gives MO exception data. -/
@[req "REQ-24301-D.1-033"]
theorem tau_exceptionData (t : Tau) (h1 : t.emergencyPdn = false)
    (h2 : t.csfbEmergencyPending = false) (h : t.exceptionData = true) :
    (tau t).cause = .moExceptionData := by
  simp [tau, h1, h2, h]

/-- An update that requests V2X resources over PC5. -/
@[req "REQ-24301-D.1-034", req "REQ-24301-D.1-035"]
theorem tau_v2x (t : Tau) (h : t.Ordinary) (hm : t.media = .none) (_hv : t.v2x = true) :
    (tau t).cause = if t.lowPriority then .delayTolerant else .moSignalling := by
  simp [tau_noService t h hm]

/-- An update that requests ProSe resources. -/
@[req "REQ-24301-D.1-036", req "REQ-24301-D.1-037"]
theorem tau_prose (t : Tau) (h : t.Ordinary) (hm : t.media = .none) (_hp : t.prose = true) :
    (tau t).cause = if t.lowPriority then .delayTolerant else .moSignalling := by
  simp [tau_noService t h hm]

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

/-- A packet service request to which no row of higher precedence applies: no emergency, no
paging and no call pull. -/
structure Packet.Ordinary (p : Packet) : Prop where
  noEmergency : p.emergency = false
  notPaging : p.pagingPs = false
  noCallPull : p.callPull = false

/-- User plane resources or uplink signalling with no service started: MO data, or delay tolerant
with a low priority indicator that is not overridden. -/
@[req "REQ-24301-D.1-038", req "REQ-24301-D.1-046", req "REQ-24301-D.1-048",
  req "REQ-24301-D.1-050"]
theorem packet_noService (p : Packet) (h : p.Ordinary) (hm : p.media = .none)
    (hp : p.purpose = .userPlane ∨ p.purpose = .ulSignalling) :
    packet p = ⟨if p.lowPriority && !p.overridden then .delayTolerant else .moData,
      .originatingCalls⟩ := by
  rcases hp with hp | hp <;> simp [packet, h.noEmergency, h.notPaging, h.noCallPull, hm, hp]

/-- A started MMTEL voice call, whatever the low priority indicator. -/
@[req "REQ-24301-D.1-039", req "REQ-24301-D.1-041", req "REQ-24301-D.1-051",
  req "REQ-24301-D.1-053"]
theorem packet_voice (p : Packet) (h : p.Ordinary) (hm : p.media = .moVoice ∨ p.media = .mtVoice) :
    packet p = ⟨.moData, .mmtelVoice⟩ := by
  rcases hm with hm | hm <;>
    simp [packet, Media.callType, h.noEmergency, h.notPaging, h.noCallPull, hm]

/-- A started MMTEL video call, whatever the low priority indicator. -/
@[req "REQ-24301-D.1-040", req "REQ-24301-D.1-042", req "REQ-24301-D.1-052",
  req "REQ-24301-D.1-054"]
theorem packet_video (p : Packet) (h : p.Ordinary) (hm : p.media = .moVideo ∨ p.media = .mtVideo) :
    packet p = ⟨.moData, .mmtelVideo⟩ := by
  rcases hm with hm | hm <;>
    simp [packet, Media.callType, h.noEmergency, h.notPaging, h.noCallPull, hm]

/-- A started SMS over IP, whatever the low priority indicator. -/
@[req "REQ-24301-D.1-043", req "REQ-24301-D.1-044", req "REQ-24301-D.1-055",
  req "REQ-24301-D.1-056"]
theorem packet_smsOverIp (p : Packet) (h : p.Ordinary)
    (hm : p.media = .moSmsoip ∨ p.media = .mtSmsoip) : packet p = ⟨.moData, .smsOverIp⟩ := by
  rcases hm with hm | hm <;>
    simp [packet, Media.callType, h.noEmergency, h.notPaging, h.noCallPull, hm]

/-- Uplink signalling for MO SMS over NAS or S102, whatever the low priority indicator. -/
@[req "REQ-24301-D.1-047", req "REQ-24301-D.1-057"]
theorem packet_sms (p : Packet) (h : p.Ordinary) (hm : p.media = .none)
    (hp : p.purpose = .ulSignallingSms) : packet p = ⟨.moData, .sms⟩ := by
  simp [packet, h.noEmergency, h.notPaging, h.noCallPull, hm, hp]

/-- Emergency bearer services and an emergency PDN connectivity request. -/
@[req "REQ-24301-D.1-045", req "REQ-24301-D.1-049"]
theorem packet_emergency (p : Packet) (h : p.emergency = true) :
    packet p = ⟨.emergencyCall, .emergencyCalls⟩ := by
  simp [packet, h]

/-- Paging and "call-pull-initiated" give MT access. -/
@[req "REQ-24301-D.1-058", req "REQ-24301-D.1-059"]
theorem packet_terminating (p : Packet) (h1 : p.emergency = false)
    (h : p.pagingPs = true ∨ p.callPull = true) : packet p = ⟨.mtAccess, .terminatingCalls⟩ := by
  rcases h with h | h <;> simp [packet, h1, h]

/-- Resources for ProSe or for V2X over PC5. -/
@[req "REQ-24301-D.1-060", req "REQ-24301-D.1-061", req "REQ-24301-D.1-062",
  req "REQ-24301-D.1-063"]
theorem packet_sidelink (p : Packet) (h : p.Ordinary) (hm : p.media = .none)
    (hp : p.purpose = .prose ∨ p.purpose = .v2x) :
    packet p = ⟨if p.lowPriority && !p.overridden then .delayTolerant else .moData,
      .originatingCalls⟩ := by
  rcases hp with hp | hp <;> simp [packet, h.noEmergency, h.notPaging, h.noCallPull, hm, hp]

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

/-- Packet services via S1 with no service started. -/
@[req "REQ-24301-D.1-071", req "REQ-24301-D.1-079"]
theorem extended_noService (p : Packet) (h : p.Ordinary) (hm : p.media = .none)
    (hp : p.purpose = .userPlane ∨ p.purpose = .ulSignalling) :
    extended (.packetViaS1 p) =
      ⟨if p.lowPriority && !p.overridden then .delayTolerant else .moData,
        .originatingCalls⟩ :=
  packet_noService p h hm hp

/-- Packet services via S1 with an MMTEL voice call. -/
@[req "REQ-24301-D.1-072", req "REQ-24301-D.1-074", req "REQ-24301-D.1-080",
  req "REQ-24301-D.1-082"]
theorem extended_voice (p : Packet) (h : p.Ordinary)
    (hm : p.media = .moVoice ∨ p.media = .mtVoice) :
    extended (.packetViaS1 p) = ⟨.moData, .mmtelVoice⟩ :=
  packet_voice p h hm

/-- Packet services via S1 with an MMTEL video call. -/
@[req "REQ-24301-D.1-073", req "REQ-24301-D.1-075", req "REQ-24301-D.1-081",
  req "REQ-24301-D.1-083"]
theorem extended_video (p : Packet) (h : p.Ordinary)
    (hm : p.media = .moVideo ∨ p.media = .mtVideo) :
    extended (.packetViaS1 p) = ⟨.moData, .mmtelVideo⟩ :=
  packet_video p h hm

/-- Packet services via S1 with SMS over IP. -/
@[req "REQ-24301-D.1-076", req "REQ-24301-D.1-077", req "REQ-24301-D.1-084",
  req "REQ-24301-D.1-085"]
theorem extended_smsOverIp (p : Packet) (h : p.Ordinary)
    (hm : p.media = .moSmsoip ∨ p.media = .mtSmsoip) :
    extended (.packetViaS1 p) = ⟨.moData, .smsOverIp⟩ :=
  packet_smsOverIp p h hm

/-- Packet services via S1 with SMS over NAS or S102. -/
@[req "REQ-24301-D.1-078", req "REQ-24301-D.1-086"]
theorem extended_sms (p : Packet) (h : p.Ordinary) (hm : p.media = .moSms) :
    extended (.packetViaS1 p) = ⟨.moData, .sms⟩ := by
  simp [extended, packet, Media.callType, h.noEmergency, h.notPaging, h.noCallPull, hm]

/-- Packet services via S1 for ProSe or V2X over PC5. -/
@[req "REQ-24301-D.1-087", req "REQ-24301-D.1-088", req "REQ-24301-D.1-089",
  req "REQ-24301-D.1-090"]
theorem extended_sidelink (p : Packet) (h : p.Ordinary) (hm : p.media = .none)
    (hp : p.purpose = .prose ∨ p.purpose = .v2x) :
    extended (.packetViaS1 p) =
      ⟨if p.lowPriority && !p.overridden then .delayTolerant else .moData,
        .originatingCalls⟩ :=
  packet_sidelink p h hm hp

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
theorem controlPlane_data (m : Mode) (low : Bool) :
    controlPlane m .mtResponse low = ⟨.mtAccess, .terminatingCalls⟩ ∧
      controlPlane m .data low =
        ⟨if low then .delayTolerant else .moData, .originatingCalls⟩ := ⟨rfl, rfl⟩

/-- Control plane service request: MO SMS in both modes and exception data. -/
@[req "REQ-24301-D.1-094", req "REQ-24301-D.1-095", req "REQ-24301-D.1-096",
  req "REQ-24301-D.1-097"]
theorem controlPlane_sms_and_exception (m : Mode) (low : Bool) :
    controlPlane .wbS1 .moSms low = ⟨.moData, .sms⟩ ∧
      controlPlane .nbS1 .moSms low =
        ⟨if low then .delayTolerant else .moData, .originatingCalls⟩ ∧
      (controlPlane m .exceptionData low).cause = .moExceptionData := by
  refine ⟨rfl, ?_, rfl⟩
  cases low <;> rfl

/-- EMM TRANSPORT: paging and data, delay tolerant only for a low priority NB-S1 UE. -/
@[req "REQ-24301-D.1-098", req "REQ-24301-D.1-099", req "REQ-24301-D.1-102"]
theorem transport_data (m : Mode) (low : Bool) :
    transport m .mtResponse low = ⟨.mtAccess, .terminatingCalls⟩ ∧
      transport m .data low =
        ⟨if m = .nbS1 && low then .delayTolerant else .moData, .originatingCalls⟩ := ⟨rfl, rfl⟩

/-- EMM TRANSPORT: MO SMS keeps MO data whatever the low priority indicator, and exception data. -/
@[req "REQ-24301-D.1-100", req "REQ-24301-D.1-101", req "REQ-24301-D.1-103",
  req "REQ-24301-D.1-104"]
theorem transport_sms_and_exception (m : Mode) (low : Bool) :
    transport .wbS1 .moSms low = ⟨.moData, .sms⟩ ∧
      transport .nbS1 .moSms low = ⟨.moData, .originatingCalls⟩ ∧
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
