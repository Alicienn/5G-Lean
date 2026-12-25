/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.FlowDescription
import FiveGLean.TS29244.Ie.Basic

/-!
# TS 29.244 information elements, clauses 8.2.1 to 8.2.20
-/

set_option linter.unusedSimpArgs false

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## 8.2.1 Cause -/

/-- Cause (octet 5). The value 0 is reserved and makes the IE invalid. -/
@[req "REQ-29244-8.2.1-002"]
def cause : IeDef := { type := 19, layout := [uint 1], valid := fun vs => numAt vs 0 != 0 }

theorem cause_zero_invalid : cause.valid [some (.num 0)] = false := rfl

/-- Cause values in `1..63` are acceptances. -/
@[req "REQ-29244-8.2.1-006"]
def isAcceptanceCause (c : Nat) : Bool := decide (1 ≤ c ∧ c ≤ 63)

/-- Cause values from 64 on are rejections. -/
@[req "REQ-29244-8.2.1-037"]
def isRejectionCause (c : Nat) : Bool := decide (64 ≤ c ∧ c ≤ 255)

theorem cause_acceptance_xor_rejection (c : Nat) (h : 1 ≤ c) (h' : c ≤ 255) :
    isAcceptanceCause c != isRejectionCause c := by
  simp only [isAcceptanceCause, isRejectionCause]
  by_cases hc : c ≤ 63
  · simp [h, hc, show ¬64 ≤ c by omega]
  · simp [hc, h', show 64 ≤ c by omega]

/-- Conditions for which clause 8.2.1 prescribes a Cause value. -/
inductive CauseReason where
  /-- The deletion response has more usage reports to send. -/
  | moreUsageReportToSend
  /-- PSUCC: an establishment or modification request is partially accepted. -/
  | partiallyAcceptedSessionRequest
  /-- PAPFD: only a subset of the PFDs is accepted. -/
  | partiallyAcceptedPfds
  /-- Rejected, reason not specified. -/
  | unspecifiedRejection
  /-- The F-SEID of a modification or deletion request is unknown. -/
  | sessionContextNotFound
  /-- A Mandatory IE is missing. -/
  | mandatoryIeMissing
  /-- A Conditional IE is missing. -/
  | conditionalIeMissing
  /-- An IE has an invalid length. -/
  | invalidLength
  /-- A Mandatory IE is incorrect. -/
  | mandatoryIeIncorrect
  /-- The Forwarding Policy Identifier of a FAR is not configured. -/
  | unknownForwardingPolicy
  /-- Incompatible F-TEID allocation option, Restoration Indication not set. -/
  | incompatibleFteidOption
  /-- Message from a peer without an established PFCP association. -/
  | noAssociation
  /-- A received rule could not be stored and applied. -/
  | ruleFailure
  /-- Node level congestion and overload control. -/
  | congestion
  /-- Temporary unavailability of resources. -/
  | noResources
  /-- Partial Failure Information: a rule cannot be applied for lack of resources. -/
  | ruleResourceLimitation
  /-- A requested feature or service is not supported. -/
  | unsupportedService
  /-- System error condition. -/
  | systemError
  /-- The UPF is asked to redirect its request to another SMF. -/
  | redirection
  /-- All dynamic UE IP addresses are occupied. -/
  | ueIpAddressesExhausted
  /-- Partial Failure Information: unknown pre-defined rule. -/
  | unknownPredefinedRule
  /-- Partial Failure Information: unknown Application ID. -/
  | unknownApplicationId
  /-- L2TP tunnel failure other than causes 87 and 89. -/
  | l2tpTunnelFailure
  /-- L2TP session failure other than cause 88. -/
  | l2tpSessionFailure
  /-- The L2TP tunnel is released. -/
  | l2tpTunnelReleased
  /-- The L2TP session is released. -/
  | l2tpSessionReleased
  /-- Session restoration fails, the requested resource is not available. -/
  | restorationResourceUnavailable
  /-- L2TP tunnel authentication failure. -/
  | l2tpTunnelAuthFailure
  /-- L2TP session authentication failure. -/
  | l2tpSessionAuthFailure
  /-- LNS not reachable. -/
  | lnsNotReachable
  /-- Syntax error in PFD Contents. -/
  | pfdSyntaxError
  /-- Semantics error in PFD Contents. -/
  | pfdSemanticsError
  /-- PFDs of an unknown application id cannot be removed. -/
  | pfdUnknownApplication
  deriving DecidableEq, Repr

/-- Cause value to send for a condition. -/
def causeFor : CauseReason → Nat
  | .moreUsageReportToSend => 2
  | .partiallyAcceptedSessionRequest => 3
  | .partiallyAcceptedPfds => 3
  | .unspecifiedRejection => 64
  | .sessionContextNotFound => 65
  | .mandatoryIeMissing => 66
  | .conditionalIeMissing => 67
  | .invalidLength => 68
  | .mandatoryIeIncorrect => 69
  | .unknownForwardingPolicy => 70
  | .incompatibleFteidOption => 71
  | .noAssociation => 72
  | .ruleFailure => 73
  | .congestion => 74
  | .noResources => 75
  | .ruleResourceLimitation => 75
  | .unsupportedService => 76
  | .systemError => 77
  | .redirection => 78
  | .ueIpAddressesExhausted => 79
  | .unknownPredefinedRule => 80
  | .unknownApplicationId => 81
  | .l2tpTunnelFailure => 82
  | .l2tpSessionFailure => 83
  | .l2tpTunnelReleased => 84
  | .l2tpSessionReleased => 85
  | .restorationResourceUnavailable => 86
  | .l2tpTunnelAuthFailure => 87
  | .l2tpSessionAuthFailure => 88
  | .lnsNotReachable => 89
  | .pfdSyntaxError => 90
  | .pfdSemanticsError => 91
  | .pfdUnknownApplication => 92

theorem causeFor_moreUsageReportToSend : causeFor .moreUsageReportToSend = 2 := rfl

theorem causeFor_partiallyAcceptedSessionRequest : causeFor .partiallyAcceptedSessionRequest = 3 := rfl

theorem causeFor_partiallyAcceptedPfds : causeFor .partiallyAcceptedPfds = 3 := rfl

theorem causeFor_unspecifiedRejection : causeFor .unspecifiedRejection = 64 := rfl

theorem causeFor_sessionContextNotFound : causeFor .sessionContextNotFound = 65 := rfl

theorem causeFor_mandatoryIeMissing : causeFor .mandatoryIeMissing = 66 := rfl

theorem causeFor_conditionalIeMissing : causeFor .conditionalIeMissing = 67 := rfl

theorem causeFor_invalidLength : causeFor .invalidLength = 68 := rfl

theorem causeFor_mandatoryIeIncorrect : causeFor .mandatoryIeIncorrect = 69 := rfl

theorem causeFor_unknownForwardingPolicy : causeFor .unknownForwardingPolicy = 70 := rfl

theorem causeFor_incompatibleFteidOption : causeFor .incompatibleFteidOption = 71 := rfl

theorem causeFor_noAssociation : causeFor .noAssociation = 72 := rfl

theorem causeFor_ruleFailure : causeFor .ruleFailure = 73 := rfl

theorem causeFor_congestion : causeFor .congestion = 74 := rfl

theorem causeFor_noResources : causeFor .noResources = 75 := rfl

theorem causeFor_ruleResourceLimitation : causeFor .ruleResourceLimitation = 75 := rfl

theorem causeFor_unsupportedService : causeFor .unsupportedService = 76 := rfl

theorem causeFor_systemError : causeFor .systemError = 77 := rfl

theorem causeFor_redirection : causeFor .redirection = 78 := rfl

theorem causeFor_ueIpAddressesExhausted : causeFor .ueIpAddressesExhausted = 79 := rfl

theorem causeFor_unknownPredefinedRule : causeFor .unknownPredefinedRule = 80 := rfl

theorem causeFor_unknownApplicationId : causeFor .unknownApplicationId = 81 := rfl

theorem causeFor_l2tpTunnelFailure : causeFor .l2tpTunnelFailure = 82 := rfl

theorem causeFor_l2tpSessionFailure : causeFor .l2tpSessionFailure = 83 := rfl

theorem causeFor_l2tpTunnelReleased : causeFor .l2tpTunnelReleased = 84 := rfl

theorem causeFor_l2tpSessionReleased : causeFor .l2tpSessionReleased = 85 := rfl

theorem causeFor_restorationResourceUnavailable : causeFor .restorationResourceUnavailable = 86 := rfl

/-- A request to re-establish a session whose resources are not available is refused with the
restoration cause, by a UP function or an MB-UPF. -/
@[req "REQ-29244-8.2.1-038" "REQ-29244-8.2.1-040"]
def restorationRefusal (restorationIndication resourceAvailable : Bool) : Option Nat :=
  if restorationIndication && !resourceAvailable then
    some (causeFor .restorationResourceUnavailable)
  else none

theorem causeFor_l2tpTunnelAuthFailure : causeFor .l2tpTunnelAuthFailure = 87 := rfl

theorem causeFor_l2tpSessionAuthFailure : causeFor .l2tpSessionAuthFailure = 88 := rfl

theorem causeFor_lnsNotReachable : causeFor .lnsNotReachable = 89 := rfl

theorem causeFor_pfdSyntaxError : causeFor .pfdSyntaxError = 90 := rfl

theorem causeFor_pfdSemanticsError : causeFor .pfdSemanticsError = 91 := rfl

theorem causeFor_pfdUnknownApplication : causeFor .pfdUnknownApplication = 92 := rfl

theorem causeFor_valid (r : CauseReason) : cause.wf [some (.num (causeFor r))] = true := by
  cases r <;> decide

/-! ## 8.2.2 Source Interface -/

/-- Source Interface: a 4-bit Interface value in octet 5. -/
@[req "REQ-29244-8.2.2-001"]
def sourceInterface : IeDef := { type := 20, layout := [flags 0x0F] }

/-- Interface values of the Source Interface IE. -/
inductive SourceInterfaceValue where
  | access | core | sgiLan | cpFunction | vnInternal
  deriving DecidableEq, Repr

/-- The 4-bit binary integers of Table 8.2.2-1. -/
@[req "REQ-29244-8.2.2-002"]
def SourceInterfaceValue.bits : SourceInterfaceValue → BitVec 4
  | .access => 0
  | .core => 1
  | .sgiLan => 2
  | .cpFunction => 3
  | .vnInternal => 4

/-- The value carried on the wire. -/
def SourceInterfaceValue.code (v : SourceInterfaceValue) : Nat := v.bits.toNat

theorem SourceInterfaceValue.code_wf (i : SourceInterfaceValue) : sourceInterface.wf [some (.num i.code)] = true := by
  cases i <;> decide

/-! ## 8.2.3 F-TEID -/

/-- F-TEID. Fields: flags (V4, V6, CH, CHID), TEID, IPv4, IPv6, CHOOSE ID.
The CHOOSE ID may only be requested together with CH, and at least one of V4
and V6 is set. -/
@[req "REQ-29244-8.2.3-001" "REQ-29244-8.2.3-007" "REQ-29244-8.2.3-009" "REQ-29244-8.2.3-010"]
def fTeid : IeDef :=
  { type := 21,
    layout := [flags 0x0F,
      (uint 4).when (fun e => !bitAt e 0 3),
      (octets 4).when (fun e => bitAt e 0 1 && !bitAt e 0 3),
      (octets 16).when (fun e => bitAt e 0 2 && !bitAt e 0 3),
      (uint 1).ifBit 0 4],
    valid := fun vs => (bitAt vs 0 1 || bitAt vs 0 2) && (!bitAt vs 0 4 || bitAt vs 0 3) }

/-- The TEID is present exactly when CH is not set. -/
@[req "REQ-29244-8.2.3-011"]
theorem fTeid_teid {vs : Env} {v : Option Val} (h : fTeid.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = !bitAt vs 0 3 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets]

/-- The IPv4 address is present iff V4 is set and CH is not. -/
@[req "REQ-29244-8.2.3-002"]
theorem fTeid_ipv4 {vs : Env} {v : Option Val} (h : fTeid.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = (bitAt vs 0 1 && !bitAt vs 0 3) := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets]

/-- The IPv6 address is present iff V6 is set and CH is not. -/
@[req "REQ-29244-8.2.3-003"]
theorem fTeid_ipv6 {vs : Env} {v : Option Val} (h : fTeid.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = (bitAt vs 0 2 && !bitAt vs 0 3) := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets]

/-- The CHOOSE ID is present when CHID is set. -/
@[req "REQ-29244-8.2.3-014"]
theorem fTeid_chooseId {vs : Env} {v : Option Val} (h : fTeid.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets]

/-- With CH set, neither TEID nor any address is carried. -/
theorem fTeid_choose_omits_fields {vs : Env} {a b c : Option Val} (h : fTeid.wf vs = true)
    (hch : bitAt vs 0 3 = true) (h1 : vs[1]? = some a) (h2 : vs[2]? = some b)
    (h3 : vs[3]? = some c) : a = none ∧ b = none ∧ c = none := by
  have t := fTeid_teid h h1
  have p4 := fTeid_ipv4 h h2
  have p6 := fTeid_ipv6 h h3
  simp [hch] at t p4 p6
  exact ⟨t, p4, p6⟩

/-- Sender rule: the CH and CHID bits are only set by the CP function. -/
@[req "REQ-29244-8.2.3-005" "REQ-29244-8.2.3-008"]
def fTeidSenderAllowed (fromCp : Bool) (vs : Env) : Bool :=
  fromCp || (!bitAt vs 0 3 && !bitAt vs 0 4)

/-- A dual-stack F-TEID carries one TEID shared by both addresses, and both
flags may be set together, with or without CHOOSE. -/
theorem fTeid_dual_stack :
    fTeid.wf [some (.num 3), some (.num 7), some (.bytes [10, 0, 0, 1]),
      some (.bytes (List.replicate 16 1)), none] = true ∧
    fTeid.wf [some (.num 7), none, none, none, none] = true := by decide

/-- UP side of CH and CHID: PDRs with the same CHOOSE ID get the same F-TEID,
every other CHOOSE PDR gets a freshly allocated one. -/
@[req "REQ-29244-8.2.3-006"]
def assignFteid {T : Type} (alloc : Nat → T) (assigned : List (Nat × T)) (next : Nat) :
    Option Nat → T × List (Nat × T) × Nat
  | none => (alloc next, assigned, next + 1)
  | some cid =>
    match assigned.lookup cid with
    | some t => (t, assigned, next)
    | none => (alloc next, (cid, alloc next) :: assigned, next + 1)

theorem assignFteid_same_chooseId {T : Type} (alloc : Nat → T) (assigned : List (Nat × T))
    (next cid : Nat) :
    (assignFteid alloc (assignFteid alloc assigned next (some cid)).2.1
        (assignFteid alloc assigned next (some cid)).2.2 (some cid)).1 =
      (assignFteid alloc assigned next (some cid)).1 := by
  cases h : assigned.lookup cid <;> simp [assignFteid, h]

/-! ## 8.2.4 Network Instance -/

/-- Network Instance: an OctetString identifying a network instance. -/
@[req "REQ-29244-8.2.4-001"]
def networkInstance : IeDef := octetStringIe 22

/-- The identifier may be written as labels (domain name or APN, TS 23.003):
either the network identifier alone or followed by the operator identifier. -/
@[req "REQ-29244-8.2.4-003" "REQ-29244-8.2.4-004"]
def apnLabels (networkId : List (List UInt8)) (operatorId : Option (List (List UInt8))) :
    List UInt8 :=
  (networkId ++ operatorId.getD []).flatMap (encodeLv 1)

/-! ## 8.2.5 SDF Filter -/

/-- SDF Filter. Fields: flags (FD, TTC, SPI, FL, BID, SMMII), spare octet,
Flow Description, ToS Traffic Class, Security Parameter Index, Flow Label,
SDF Filter ID and the counted (S)RTP identification instances. -/
@[req "REQ-29244-8.2.5-001" "REQ-29244-8.2.5-009" "REQ-29244-8.2.5-022"]
def sdfFilter : IeDef :=
  { type := 23,
    layout := [flags 0x3F, flags 0,
      (sized 2).ifBit 0 1,
      (octets 2).ifBit 0 2,
      (octets 4).ifBit 0 3,
      (flags 0 : Slot).when (fun _ => false),
      (octets 3).ifBit 0 4,
      (uint 4).ifBit 0 5,
      { field := .list 1 2, present := (bitAt · 0 6) }],
    valid := fun vs => !bitAt vs 0 6 || !(itemsAt vs 8).isEmpty }

@[req "REQ-29244-8.2.5-002"]
theorem sdfFilter_flowDescription {vs : Env} {v : Option Val} (h : sdfFilter.wf vs = true)
    (hv : vs[2]? = some v) : v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

@[req "REQ-29244-8.2.5-003"]
theorem sdfFilter_tosTrafficClass {vs : Env} {v : Option Val} (h : sdfFilter.wf vs = true)
    (hv : vs[3]? = some v) : v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

@[req "REQ-29244-8.2.5-004"]
theorem sdfFilter_securityParameterIndex {vs : Env} {v : Option Val} (h : sdfFilter.wf vs = true)
    (hv : vs[4]? = some v) : v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

@[req "REQ-29244-8.2.5-005"]
theorem sdfFilter_flowLabel {vs : Env} {v : Option Val} (h : sdfFilter.wf vs = true)
    (hv : vs[6]? = some v) : v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 6 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

@[req "REQ-29244-8.2.5-006"]
theorem sdfFilter_filterId {vs : Env} {v : Option Val} (h : sdfFilter.wf vs = true)
    (hv : vs[7]? = some v) : v.isSome = bitAt vs 0 5 := by
  rw [IeDef.present _ h 7 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

@[req "REQ-29244-8.2.5-007"]
theorem sdfFilter_rtpInfo {vs : Env} {v : Option Val} (h : sdfFilter.wf vs = true)
    (hv : vs[8]? = some v) : v.isSome = bitAt vs 0 6 := by
  rw [IeDef.present _ h 8 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- At least one (S)RTP instance is counted when SMMII is set. -/
@[req "REQ-29244-8.2.5-026"]
theorem sdfFilter_rtp_count {vs : Env} (h : sdfFilter.wf vs = true) (hb : bitAt vs 0 6 = true) :
    1 ≤ (itemsAt vs 8).length := by
  have := sdfFilter.valid_of_wf h
  simp only [sdfFilter, hb, Bool.not_true, Bool.false_or] at this
  cases hl : itemsAt vs 8 <;> simp [hl] at this ⊢

/-- ToS/Traffic Class octets: value and mask select DSCP and ECN bits. -/
@[req "REQ-29244-8.2.5-010"]
def tosMatches (value mask packet : UInt8) : Bool := packet &&& mask == value &&& mask

theorem tosMatches_dscp_ignores_ecn (value packet : UInt8) :
    tosMatches value 0xFC packet = tosMatches value 0xFC (packet &&& 0xFC) := by
  simp [tosMatches, UInt8.and_assoc]

/-- Octets of the Flow Description field of the SDF Filter and Flow Information IEs: the textual
IPFilterRule of TS 29.212 clause 5.4.2, for a rule that clause admits. -/
@[req "REQ-29244-8.2.5-008" "REQ-29244-8.2.61-004"]
def flowDescriptionOctets (f : TS29212.FlowDescription) : Option (List UInt8) :=
  if f.admissible then some f.print.toUTF8.toList else none

/-- The Security Parameter Index is a 32-bit field on four octets. -/
@[req "REQ-29244-8.2.5-011"]
def spiOctets (spi : BitVec 32) : List UInt8 := Bytes.beEncode 4 spi.toNat

theorem spiOctets_length (spi : BitVec 32) : (spiOctets spi).length = 4 := by simp [spiOctets]

/-- The 20-bit IPv6 flow label on three octets, bits 8 to 5 of the first one spare. -/
@[req "REQ-29244-8.2.5-012" "REQ-29244-8.2.5-013"]
def flowLabelOctets (label : BitVec 20) : List UInt8 := Bytes.beEncode 3 label.toNat

theorem flowLabelOctets_spare (label : BitVec 20) :
    Bytes.beDecode (flowLabelOctets label) < 2 ^ 20 := by
  have h := label.isLt
  rw [flowLabelOctets, Bytes.beDecode_beEncode_of_lt (by omega)]
  exact h

/-- Packet fields an SDF Filter is matched against. -/
structure Packet5Tuple where
  /-- Source address. -/
  src : Nat
  /-- Destination address. -/
  dst : Nat
  /-- Source port. -/
  srcPort : Nat
  /-- Destination port. -/
  dstPort : Nat
  /-- Protocol above IP. -/
  protocol : Nat
  deriving DecidableEq, Repr

/-- An IP address with a prefix mask over `width` bits. -/
structure PrefixPattern where
  /-- Address bits. -/
  address : Nat
  /-- Number of significant leading bits. -/
  prefixLength : Nat
  deriving DecidableEq, Repr

@[req "REQ-29244-8.2.5-017"]
def PrefixPattern.matches (width : Nat) (p : PrefixPattern) (a : Nat) : Bool :=
  a >>> (width - p.prefixLength) == p.address >>> (width - p.prefixLength)

/-- A filter pattern over the IP 5-tuple; `none` leaves a value unspecified. -/
structure FlowPattern where
  /-- Source address or prefix. -/
  src : Option PrefixPattern := none
  /-- Destination address or prefix. -/
  dst : Option PrefixPattern := none
  /-- Source port range. -/
  srcPorts : Option (Nat × Nat) := none
  /-- Destination port range. -/
  dstPorts : Option (Nat × Nat) := none
  /-- Protocol identifier. -/
  protocol : Option Nat := none
  deriving DecidableEq, Repr

private def inRange (r : Option (Nat × Nat)) (n : Nat) : Bool :=
  r.all (fun r => decide (r.1 ≤ n ∧ n ≤ r.2))

/-- Matching of a packet against a pattern over `width`-bit addresses. -/
@[req "REQ-29244-8.2.5-016" "REQ-29244-8.2.5-015" "REQ-29244-8.2.5-018"]
def FlowPattern.matches (width : Nat) (f : FlowPattern) (p : Packet5Tuple) : Bool :=
  f.src.all (·.matches width p.src) && f.dst.all (·.matches width p.dst) &&
    inRange f.srcPorts p.srcPort && inRange f.dstPorts p.dstPort &&
    f.protocol.all (· == p.protocol)

theorem FlowPattern.unspecified_matches_all (width : Nat) (p : Packet5Tuple) :
    FlowPattern.matches width {} p = true := rfl

/-- The pattern extensions of an SDF Filter: ToS with mask, IPsec SPI (with
destination address and protocol) or IPv6 Flow Label (with destination). -/
structure FilterExtension where
  /-- ToS/Traffic Class and mask. -/
  tos : Option (UInt8 × UInt8) := none
  /-- IPsec Security Parameter Index. -/
  spi : Option Nat := none
  /-- IPv6 flow label. -/
  flowLabel : Option Nat := none
  deriving DecidableEq, Repr

/-- Matching of a pattern extended with ToS, SPI and flow label. -/
def extendedMatches (width : Nat) (f : FlowPattern) (x : FilterExtension)
    (p : Packet5Tuple) (tos : UInt8) (spi flowLabel : Option Nat) : Bool :=
  f.matches width p && x.tos.all (fun t => tosMatches t.1 t.2 tos) &&
    x.spi.all (fun s => spi == some s) && x.flowLabel.all (fun l => flowLabel == some l)

/-- An SDF Filter ID identifies one filter among those of a PFCP session. -/
def uniqueFilterIds (ids : List Nat) : Bool := decide ids.Nodup

/-- A bidirectional filter is written for downlink flows; uplink packets are
matched after swapping source and destination (clause 5.2.1A.2A). -/
@[req "REQ-29244-8.2.5-024" "REQ-29244-8.2.5-025"]
def bidirectionalMatches (width : Nat) (f : FlowPattern) (downlink : Bool)
    (p : Packet5Tuple) : Bool :=
  if downlink then f.matches width p
  else f.matches width
    { src := p.dst, dst := p.src, srcPort := p.dstPort, dstPort := p.srcPort,
      protocol := p.protocol }

/-! ### (S)RTP multiplexed media identification information -/

/-- One instance (Figure 8.2.5-2). Fields: flags (SSRCPI, PTPI, MIDPI, RHIDMPI,
RPTPI), SSRC, Payload Type, Media Identification Tag, RTP SDES header
extension ID for MID, RTCP Packet Type. -/
@[req "REQ-29244-8.2.5-027" "REQ-29244-8.2.5-035" "REQ-29244-8.2.5-038"]
def rtpInfo : Layout :=
  [flags 0x1F, (uint 4).ifBit 0 1, (uint 1).ifBit 0 2, (sized 1).ifBit 0 3,
   (uint 1).ifBit 0 4, (uint 1).ifBit 0 5]

@[req "REQ-29244-8.2.5-028"]
theorem rtpInfo_ssrc {vs : Env} {v : Option Val} (h : wfFrom [] rtpInfo vs = true)
    (hv : vs[1]? = some v) : v.isSome = bitAt vs 0 1 := by
  have := wfFrom_isSome rtpInfo [] vs h 1 _ v rfl hv
  simpa [Slot.ifBit, Slot.when, uint, sized] using this

@[req "REQ-29244-8.2.5-029"]
theorem rtpInfo_payloadType {vs : Env} {v : Option Val} (h : wfFrom [] rtpInfo vs = true)
    (hv : vs[2]? = some v) : v.isSome = bitAt vs 0 2 := by
  have := wfFrom_isSome rtpInfo [] vs h 2 _ v rfl hv
  simpa [Slot.ifBit, Slot.when, uint, sized] using this

@[req "REQ-29244-8.2.5-030"]
theorem rtpInfo_midTag {vs : Env} {v : Option Val} (h : wfFrom [] rtpInfo vs = true)
    (hv : vs[3]? = some v) : v.isSome = bitAt vs 0 3 := by
  have := wfFrom_isSome rtpInfo [] vs h 3 _ v rfl hv
  simpa [Slot.ifBit, Slot.when, uint, sized] using this

@[req "REQ-29244-8.2.5-031"]
theorem rtpInfo_midExtensionId {vs : Env} {v : Option Val} (h : wfFrom [] rtpInfo vs = true)
    (hv : vs[4]? = some v) : v.isSome = bitAt vs 0 4 := by
  have := wfFrom_isSome rtpInfo [] vs h 4 _ v rfl hv
  simpa [Slot.ifBit, Slot.when, uint, sized] using this

@[req "REQ-29244-8.2.5-033"]
theorem rtpInfo_rtcpPacketType {vs : Env} {v : Option Val} (h : wfFrom [] rtpInfo vs = true)
    (hv : vs[5]? = some v) : v.isSome = bitAt vs 0 5 := by
  have := wfFrom_isSome rtpInfo [] vs h 5 _ v rfl hv
  simpa [Slot.ifBit, Slot.when, uint, sized] using this

/-- Sender rule: RHIDMPI is set when MIDPI is set and RPTPI is not. -/
def rtpSenderFlagsOk (vs : Env) : Bool := !(bitAt vs 0 3 && !bitAt vs 0 5) || bitAt vs 0 4

/-- Spare bits 6 to 8 of an instance are cleared by the receiver. -/
theorem rtpInfo_spare (r : Nat) (h : r < 256) (tail : List UInt8) :
    (Field.num 1 0x1F).decode (Bytes.beEncode 1 r ++ tail) = some (.num (r &&& 0x1F), tail) :=
  Field.decode_num_ignores_spare 1 0x1F r tail (by simpa using h)

/-- Spare bits 6 to 8 of the flags octet of an instance, its first field: a sender puts them
at zero and a receiver discards whatever they carry. -/
@[req "REQ-29244-8.2.5-034"]
theorem rtpInfo_spare_both (s : Slot) (hs : rtpInfo[0]? = some s)
    (n r : Nat) (tail : List UInt8) (h : s.field.fits (.num n) = true) (hr : r < 256 ^ 1) :
    readNat 1 (s.field.encode (.num n) ++ tail) = some (n &&& 0x1F, tail) ∧
      s.field.decode (Bytes.beEncode 1 r ++ tail) = some (.num (r &&& 0x1F), tail) := by
  obtain rfl : s = flags 0x1F := (Option.some.inj hs).symm
  exact ⟨Field.encode_num_spare_zero 1 0x1F n tail h,
    Field.decode_num_ignores_spare 1 0x1F r tail hr⟩

/-- Value ranges of the Payload Type and MID header extension ID fields. -/
@[req "REQ-29244-8.2.5-036" "REQ-29244-8.2.5-040"]
def rtpRangesOk (vs : Env) : Bool :=
  (!bitAt vs 0 2 || decide (numAt vs 2 ≤ 127)) &&
  (!bitAt vs 0 4 || decide (1 ≤ numAt vs 4)) &&
  decide (numAt vs 5 < 256)

/-- A present RTP SDES Header Extension ID for MID is a value from 1 to 255. -/
def midExtensionIdOk (vs : Env) : Bool :=
  !bitAt vs 0 4 || decide (1 ≤ numAt vs 4 ∧ numAt vs 4 ≤ 255)

/-- Traffic an (S)RTP identification instance applies to. -/
inductive RtpScope where
  | rtpAndRtcp
  | rtcpOnly
  | rtpOnly
  deriving DecidableEq, Repr

/-- Mandatory and optional components of an instance, per scope. -/
def rtpBothOk (scope : RtpScope) (vs : Env) : Bool :=
  scope != .rtpAndRtcp || (bitAt vs 0 1 || (bitAt vs 0 3 && bitAt vs 0 4))

/-- An RTCP-only instance has the packet type and an identification. -/
def rtcpOnlyOk (scope : RtpScope) (vs : Env) : Bool :=
  scope != .rtcpOnly || (bitAt vs 0 5 && (bitAt vs 0 1 || bitAt vs 0 3))

/-- An RTP-only instance has the payload type and no RTCP packet type. -/
def rtpOnlyOk (scope : RtpScope) (vs : Env) : Bool :=
  scope != .rtpOnly || (bitAt vs 0 2 && !bitAt vs 0 5)

/-- An RTP-only instance may add any of the SSRC and the MID tag with its header ID. -/
@[req "REQ-29244-8.2.5-049" "REQ-29244-8.2.5-050" "REQ-29244-8.2.5-051"]
theorem rtpOnly_optional_components (ssrc mid extensionId : Bool) :
    rtpOnlyOk .rtpOnly [some (.num (2 + (if ssrc then 1 else 0) + (if mid then 4 else 0) +
      (if extensionId then 8 else 0)))] = true := by
  cases ssrc <;> cases mid <;> cases extensionId <;> decide

/-- Components of an instance, `none` when not provisioned. -/
structure RtpMatch where
  /-- Synchronization source. -/
  ssrc : Option Nat := none
  /-- Payload type. -/
  payloadType : Option Nat := none
  /-- Media identification tag. -/
  mid : Option (List UInt8) := none
  /-- RTCP packet type. -/
  rtcpType : Option Nat := none
  deriving DecidableEq, Repr

/-- A packet matches an instance when it matches every component present. -/
@[req "REQ-29244-8.2.5-053"]
def RtpMatch.matches (m : RtpMatch) (p : RtpMatch) : Bool :=
  m.ssrc.all (fun x => p.ssrc == some x) &&
  m.payloadType.all (fun x => p.payloadType == some x) &&
  m.mid.all (fun x => p.mid == some x) &&
  m.rtcpType.all (fun x => p.rtcpType == some x)

/-- With instances, one of them must match along with the rest of the filter. -/
@[req "REQ-29244-8.2.5-052" "REQ-29244-8.2.5-059"]
def rtpFilterMatches (restMatches : Bool) (instances : List RtpMatch) (p : RtpMatch) : Bool :=
  restMatches && (instances.isEmpty || instances.any (·.matches p))

/-- Two instances overlap when some packet matches both: an SSRC-only instance
overlaps the same SSRC with an RTCP packet type, which the sender avoids. -/
theorem rtp_overlap_example :
    let rtcp : RtpMatch := { ssrc := some 1, rtcpType := some 200 }
    let ssrcOnly : RtpMatch := { ssrc := some 1 }
    let rtp : RtpMatch := { ssrc := some 1, payloadType := some 96 }
    (ssrcOnly.matches rtcp && rtcp.matches rtcp) = true ∧ rtp.matches rtcp = false := by
  decide

/-- Separating RTCP and RTP of one SSRC with two precedences: the RTCP rule
(higher precedence) takes the RTCP packets, the SSRC-only rule the rest. -/
def classifyRtp (rtcpRule rtpRule p : RtpMatch) : Option Bool :=
  if rtcpRule.matches p then some true else if rtpRule.matches p then some false else none

/-! ## 8.2.6 Application ID -/

/-- Application ID: an OctetString naming an application detection filter. -/
@[req "REQ-29244-8.2.6-001" "REQ-29244-8.2.6-003"]
def applicationId : IeDef := octetStringIe 24

/-! ## 8.2.7 Gate Status -/

/-- Gate Status: UL Gate in bits 3 to 4, DL Gate in bits 1 to 2. -/
@[req "REQ-29244-8.2.7-001"]
def gateStatus : IeDef := { type := 25, layout := [flags 0x0F] }

/-- A received gate value: 0 is open, anything else (including the values that
shall not be sent) is closed. -/
def gateOpen (v : Nat) : Bool := v == 0

/-- The gate values a sender uses: 0 (open) and 1 (closed). -/
@[req "REQ-29244-8.2.7-005" "REQ-29244-8.2.7-006"]
def gateValueSendable (v : Nat) : Bool := v ≤ 1

theorem unsendable_gate_is_closed (v : Nat) (h : gateValueSendable v = false) :
    gateOpen v = false := by
  have : v ≠ 0 := by intro e; subst e; simp [gateValueSendable] at h
  simp [gateOpen, this]

@[req "REQ-29244-8.2.7-003"]
def ulGateOpen (vs : Env) : Bool := gateOpen (numAt vs 0 / 4 % 4)

@[req "REQ-29244-8.2.7-004"]
def dlGateOpen (vs : Env) : Bool := gateOpen (numAt vs 0 % 4)

theorem gate_future_values_closed : ulGateOpen [some (.num 0x08)] = false ∧
    ulGateOpen [some (.num 0x0C)] = false ∧ dlGateOpen [some (.num 0x02)] = false ∧
    dlGateOpen [some (.num 0x03)] = false := by decide

/-! ## 8.2.8 MBR -/

/-- MBR: UL and DL rates on five octets each, in kbps. -/
@[req "REQ-29244-8.2.8-001"]
def mbr : IeDef := { type := 26, layout := [uint 5, uint 5] }

/-- Values received in bits per second are converted to kbps, rounding up. -/
@[req "REQ-29244-8.2.8-003" "REQ-29244-8.2.8-004"]
def mbrOfBps (ulBps dlBps : Nat) : Env :=
  [some (.num (bpsToKbps ulBps)), some (.num (bpsToKbps dlBps))]

/-- The UL and DL MBR fields carry kilobits per second, as binary integers on five octets. -/
@[req "REQ-29244-8.2.8-002"]
theorem mbr_fields_kbps_binary (ulBps dlBps : Nat) :
    encodeVals mbr.layout (mbrOfBps ulBps dlBps) =
      Bytes.beEncode 5 (bpsToKbps ulBps) ++ Bytes.beEncode 5 (bpsToKbps dlBps) := by
  simp [mbr, mbrOfBps, uint, encodeVals, Field.encode]

/-! ## 8.2.9 GBR -/

/-- GBR: UL and DL rates on five octets each, in kbps. -/
@[req "REQ-29244-8.2.9-001"]
def gbr : IeDef := { type := 27, layout := [uint 5, uint 5] }

/-- Values received in bits per second are converted to kbps, rounding up. -/
@[req "REQ-29244-8.2.9-003" "REQ-29244-8.2.9-004"]
def gbrOfBps (ulBps dlBps : Nat) : Env :=
  [some (.num (bpsToKbps ulBps)), some (.num (bpsToKbps dlBps))]

/-- The UL and DL GBR fields carry kilobits per second, as binary integers on five octets. -/
@[req "REQ-29244-8.2.9-002"]
theorem gbr_fields_kbps_binary (ulBps dlBps : Nat) :
    encodeVals gbr.layout (gbrOfBps ulBps dlBps) =
      Bytes.beEncode 5 (bpsToKbps ulBps) ++ Bytes.beEncode 5 (bpsToKbps dlBps) := by
  simp [gbr, gbrOfBps, uint, encodeVals, Field.encode]

/-! ## 8.2.10 QER Correlation ID -/

/-- QER Correlation ID: an Unsigned32 binary integer. -/
@[req "REQ-29244-8.2.10-001" "REQ-29244-8.2.10-003"]
def qerCorrelationId : IeDef := uintIe 28 4

/-- The CP function assigns the same QER Correlation ID to QERs of different
sessions that are to be correlated. -/
def correlatedSessions (assigned : List (Nat × Nat)) (correlationId : Nat) : List Nat :=
  (assigned.filter (·.2 == correlationId)).map (·.1)

/-! ## 8.2.11 Precedence -/

/-- Precedence: an Unsigned32 binary integer. -/
@[req "REQ-29244-8.2.11-001" "REQ-29244-8.2.11-002"]
def precedence : IeDef := uintIe 29 4

/-! ## 8.2.14 Time Threshold -/

/-- Time Threshold: an Unsigned32 binary integer. -/
@[req "REQ-29244-8.2.14-001" "REQ-29244-8.2.14-002"]
def timeThreshold : IeDef := uintIe 32 4

/-! ## 8.2.15 Monitoring Time -/

/-- Monitoring Time: an Unsigned32 binary integer. -/
@[req "REQ-29244-8.2.15-001"]
def monitoringTime : IeDef := uintIe 33 4

/-! ## 8.2.17 Subsequent Time Threshold -/

/-- Subsequent Time Threshold: an Unsigned32 binary integer (seconds). -/
@[req "REQ-29244-8.2.17-001" "REQ-29244-8.2.17-002"]
def subsequentTimeThreshold : IeDef := uintIe 35 4

/-! ## 8.2.18 Inactivity Detection Time -/

/-- Inactivity Detection Time: an Unsigned32 binary integer (seconds). -/
@[req "REQ-29244-8.2.18-001" "REQ-29244-8.2.18-002"]
def inactivityDetectionTime : IeDef := uintIe 36 4

/-! ## 8.2.12 Transport Level Marking -/

/-- Transport Level Marking: ToS/Traffic Class value octet and mask octet. -/
@[req "REQ-29244-8.2.12-001" "REQ-29244-8.2.12-002"]
def transportLevelMarking : IeDef := { type := 30, layout := [octets 2] }

/-- A marking carries the DSCP in the first octet and the mask 0xFC in the second. -/
@[req "REQ-29244-8.2.12-003"]
def dscpMarking (dscp : BitVec 6) : Env :=
  [some (.bytes [Bytes.octet (dscp.toNat * 4), 0xFC])]

theorem dscpMarking_wf (dscp : BitVec 6) : transportLevelMarking.wf (dscpMarking dscp) = true := rfl

/-! ## 8.2.13 Volume Threshold -/

/-- Volume Threshold: flags TOVOL, ULVOL, DLVOL and the Unsigned64 volumes they
announce, in octets. At least one flag is set. -/
@[req "REQ-29244-8.2.13-001" "REQ-29244-8.2.13-005" "REQ-29244-8.2.13-007"]
def volumeThreshold : IeDef :=
  { type := 31,
    layout := [flags 0x07, (uint 8).ifBit 0 1, (uint 8).ifBit 0 2, (uint 8).ifBit 0 3],
    valid := fun vs => numAt vs 0 != 0 }

@[req "REQ-29244-8.2.13-002"]
theorem volumeThreshold_total {vs : Env} {v : Option Val} (h : volumeThreshold.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint]

@[req "REQ-29244-8.2.13-003"]
theorem volumeThreshold_uplink {vs : Env} {v : Option Val} (h : volumeThreshold.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint]

@[req "REQ-29244-8.2.13-004"]
theorem volumeThreshold_downlink {vs : Env} {v : Option Val} (h : volumeThreshold.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint]

@[req "REQ-29244-8.2.13-006"]
theorem volumeThreshold_several_bits :
    volumeThreshold.wf [some (.num 7), some (.num 1), some (.num 2), some (.num 3)] = true := by decide

/-! ## 8.2.16 Subsequent Volume Threshold -/

/-- Subsequent Volume Threshold: flags TOVOL, ULVOL, DLVOL and the Unsigned64 volumes they
announce, in octets. At least one flag is set. -/
@[req "REQ-29244-8.2.16-001" "REQ-29244-8.2.16-005" "REQ-29244-8.2.16-007"]
def subsequentVolumeThreshold : IeDef :=
  { type := 34,
    layout := [flags 0x07, (uint 8).ifBit 0 1, (uint 8).ifBit 0 2, (uint 8).ifBit 0 3],
    valid := fun vs => numAt vs 0 != 0 }

@[req "REQ-29244-8.2.16-002"]
theorem subsequentVolumeThreshold_total {vs : Env} {v : Option Val} (h : subsequentVolumeThreshold.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint]

@[req "REQ-29244-8.2.16-003"]
theorem subsequentVolumeThreshold_uplink {vs : Env} {v : Option Val} (h : subsequentVolumeThreshold.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint]

@[req "REQ-29244-8.2.16-004"]
theorem subsequentVolumeThreshold_downlink {vs : Env} {v : Option Val} (h : subsequentVolumeThreshold.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint]

@[req "REQ-29244-8.2.16-006"]
theorem subsequentVolumeThreshold_several_bits :
    subsequentVolumeThreshold.wf [some (.num 7), some (.num 1), some (.num 2), some (.num 3)] = true := by decide

/-! ## 8.2.19 Reporting Triggers -/

/-- Reporting Triggers: a bitmap of at least two octets with at least one bit set. -/
@[req "REQ-29244-8.2.19-001" "REQ-29244-8.2.19-025"]
def reportingTriggers : IeDef := bitmap 37 2 anyBit

@[req "REQ-29244-8.2.19-026"]
theorem reportingTriggers_several_bits :
    reportingTriggers.wf [some (.bytes [0xFF, 0xFF, 0x03])] = true := by decide

def ReportingTrigger.perio : Flag := ⟨0, 1⟩

def ReportingTrigger.volth : Flag := ⟨0, 2⟩

def ReportingTrigger.timth : Flag := ⟨0, 3⟩

def ReportingTrigger.quhti : Flag := ⟨0, 4⟩

def ReportingTrigger.start : Flag := ⟨0, 5⟩

def ReportingTrigger.stopt : Flag := ⟨0, 6⟩

def ReportingTrigger.droth : Flag := ⟨0, 7⟩

def ReportingTrigger.liusa : Flag := ⟨0, 8⟩

def ReportingTrigger.volqu : Flag := ⟨1, 1⟩

def ReportingTrigger.timqu : Flag := ⟨1, 2⟩

def ReportingTrigger.envcl : Flag := ⟨1, 3⟩

def ReportingTrigger.macar : Flag := ⟨1, 4⟩

def ReportingTrigger.eveth : Flag := ⟨1, 5⟩

def ReportingTrigger.evequ : Flag := ⟨1, 6⟩

def ReportingTrigger.ipmjl : Flag := ⟨1, 7⟩

def ReportingTrigger.quvti : Flag := ⟨1, 8⟩

def ReportingTrigger.reemr : Flag := ⟨2, 1⟩

def ReportingTrigger.upint : Flag := ⟨2, 2⟩

/-! ## 8.2.20 Redirect Information -/

/-- Redirect Address Type values. -/
def redirectHasAddress (t : Nat) : Bool := t != 5
def redirectHasOther (t : Nat) : Bool := t == 4 || t == 8
def redirectHasPort (t : Nat) : Bool := decide (5 ≤ t ∧ t ≤ 8)

/-- Redirect Information: address type, server address, other server address
and port, according to the address type. -/
@[req "REQ-29244-8.2.20-002"]
def redirectInformation : IeDef :=
  { type := 38,
    layout := [flags 0x0F,
      (sized 2).when (fun e => redirectHasAddress (numAt e 0)),
      (sized 2).when (fun e => redirectHasOther (numAt e 0)),
      (uint 2).when (fun e => redirectHasPort (numAt e 0))],
    valid := fun vs => decide (numAt vs 0 ≤ 8) }

theorem redirectInformation_other {vs : Env} {v : Option Val} (h : redirectInformation.wf vs = true)
    (hv : vs[2]? = some v) : v.isSome = redirectHasOther (numAt vs 0) := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, sized]

/-- Redirect Information of the type "IPv4 and IPv6 address" (4): the IPv4 address is the
Redirect Server Address and the IPv6 address the Other Redirect Server Address. -/
@[req "REQ-29244-8.2.20-004"]
def redirectDualStack (ipv4 ipv6 : List UInt8) : Env :=
  [some (.num 4), some (.bytes ipv4), some (.bytes ipv6), none]

/-- With the two IPv4 and IPv6 address types (4, and 8 with a port) both the server address
and the other server address are present. -/
@[req "REQ-29244-8.2.20-008"]
theorem redirectInformation_dual {vs : Env} {a o : Option Val}
    (h : redirectInformation.wf vs = true) (ht : numAt vs 0 = 4 ∨ numAt vs 0 = 8)
    (ha : vs[1]? = some a) (ho : vs[2]? = some o) : a.isSome = true ∧ o.isSome = true := by
  rw [IeDef.present _ h 1 rfl ha, IeDef.present _ h 2 rfl ho]
  have h0 : numAt (vs.take 1) 0 = numAt vs 0 := by
    cases vs <;> rfl
  have h1 : numAt (vs.take 2) 0 = numAt vs 0 := by
    match vs with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => rfl
  rcases ht with ht | ht <;>
    simp [Slot.when, sized, redirectHasAddress, redirectHasOther, h0, h1, ht]

theorem redirectInformation_address {vs : Env} {v : Option Val} (h : redirectInformation.wf vs = true)
    (hv : vs[1]? = some v) : v.isSome = redirectHasAddress (numAt vs 0) := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, sized]

theorem redirectInformation_port {vs : Env} {v : Option Val} (h : redirectInformation.wf vs = true)
    (hv : vs[3]? = some v) : v.isSome = redirectHasPort (numAt vs 0) := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, uint]

/-- With an address and port type (6, 7 or 8) the server address and the port are present. -/
@[req "REQ-29244-8.2.20-007"]
theorem redirectInformation_addressAndPort {vs : Env} {a p : Option Val}
    (h : redirectInformation.wf vs = true)
    (ht : numAt vs 0 = 6 ∨ numAt vs 0 = 7 ∨ numAt vs 0 = 8)
    (ha : vs[1]? = some a) (hp : vs[3]? = some p) : a.isSome = true ∧ p.isSome = true := by
  rw [IeDef.present _ h 1 rfl ha, IeDef.present _ h 3 rfl hp]
  have h0 : numAt (vs.take 1) 0 = numAt vs 0 := by
    cases vs <;> rfl
  have h2 : numAt (vs.take 3) 0 = numAt vs 0 := by
    match vs with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | _ :: _ :: _ :: _ => rfl
  rcases ht with ht | ht | ht <;>
    simp [Slot.when, sized, uint, redirectHasAddress, redirectHasPort, h0, h2, ht]

/-- Port-only redirection keeps the destination address and changes the port. -/
def redirectDestination (dstAddress dstPort newPort : Nat) (addressType : Nat) : Nat × Nat :=
  if addressType == 5 then (dstAddress, newPort) else (dstAddress, dstPort)

/-- Port based address types require the UP function to support RATP. -/
@[req "REQ-29244-8.2.20-005"]
def redirectTypeAllowed (ratpSupported : Bool) (t : Nat) : Bool :=
  !redirectHasPort t || ratpSupported

end FiveGLean.TS29244.Ie
