/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Basic

/-!
# TS 29.244 information elements, clauses 8.2.21 to 8.2.45
-/

set_option linter.unusedSimpArgs false

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## 8.2.21 Report Type -/

/-- Report Type: a bitmap of report kinds, at least one of which is set. -/
@[req "REQ-29244-8.2.21-001" "REQ-29244-8.2.21-002" "REQ-29244-8.2.21-011"]
def reportType : IeDef := bitmap 39 1 anyBit

@[req "REQ-29244-8.2.21-003"]
def ReportType.dldr : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.21-004"]
def ReportType.usar : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.21-005"]
def ReportType.erir : Flag := ⟨0, 3⟩

@[req "REQ-29244-8.2.21-006"]
def ReportType.upir : Flag := ⟨0, 4⟩

@[req "REQ-29244-8.2.21-007"]
def ReportType.tmir : Flag := ⟨0, 5⟩

@[req "REQ-29244-8.2.21-008"]
def ReportType.sesr : Flag := ⟨0, 6⟩

@[req "REQ-29244-8.2.21-009"]
def ReportType.uisr : Flag := ⟨0, 7⟩

@[req "REQ-29244-8.2.21-010"]
def ReportType.spare : Flag := ⟨0, 8⟩

@[req "REQ-29244-8.2.21-012"]
theorem reportType_several_bits : reportType.wf [some (.bytes [0x7F])] = true := by decide

/-! ## 8.2.22 Offending IE -/

/-- Offending IE: the type of the missing or faulty IE. -/
@[req "REQ-29244-8.2.22-001"]
def offendingIe : IeDef := uintIe 40 2

/-- The Offending IE reports the type of the faulty Mandatory or Conditional IE. -/
def offendingIeOf (faulty : IE) : Env := [some (.num faulty.kind)]

/-! ## 8.2.23 Forwarding Policy -/

/-- Forwarding Policy: a one-octet length followed by the identifier of a
pre-configured policy, at most 255 octets. -/
@[req "REQ-29244-8.2.23-001" "REQ-29244-8.2.23-002" "REQ-29244-8.2.23-003"]
def forwardingPolicy : IeDef := { type := 41, layout := [sized 1] }

theorem forwardingPolicy_wf_iff (b : List UInt8) :
    forwardingPolicy.wf [some (.bytes b)] = true ↔ b.length < 256 := by
  simp [IeDef.wf, forwardingPolicy, wfFrom, sized, Field.fits, encodeVals, Field.encode,
    encodeLv]
  omega

/-! ## 8.2.24 Destination Interface -/

/-- Destination Interface: a 4-bit Interface value in octet 5. -/
@[req "REQ-29244-8.2.24-001"]
def destinationInterface : IeDef := { type := 42, layout := [flags 0x0F] }

/-- Interface values of the Destination Interface IE. -/
inductive DestinationInterfaceValue where
  | access | core | sgiLan | cpFunction | liFunction | vnInternal
  deriving DecidableEq, Repr

def DestinationInterfaceValue.code : DestinationInterfaceValue → Nat
  | .access => 0 | .core => 1 | .sgiLan => 2 | .cpFunction => 3 | .liFunction => 4
  | .vnInternal => 5

@[req "REQ-29244-8.2.24-002"]
theorem DestinationInterfaceValue.code_wf (i : DestinationInterfaceValue) :
    destinationInterface.wf [some (.num i.code)] = true := by cases i <;> decide

/-! ## 8.2.25 UP Function Features -/

/-- UP Function Features: successive Supported-Features octet pairs. A sender of an earlier release may send fewer octets. -/
def upFunctionFeatures : IeDef := bitmap 43 2

/-- A feature advertised by a UP Function Features value. Undefined (spare)
bits are never read, and a feature that an older peer does not send reads as not
supported, so a CP function accepts "0" even for features now mandatory. -/
@[req "REQ-29244-8.2.25-001" "REQ-29244-8.2.25-002"]
def upFeatureSupported (vs : Env) (f : Flag) : Bool := f.isSet vs

theorem upFeatureSupported_older_peer (b : List UInt8) (f : Flag) (h : b.length ≤ f.octet) :
    upFeatureSupported [some (.bytes b)] f = false := by
  simp [upFeatureSupported, Flag.isSet, bytesAt, Flag.inBytes_absent_octet f b h]

/-! ## 8.2.26 Apply Action -/

@[req "REQ-29244-8.2.26-001" "REQ-29244-8.2.26-002"]
def ApplyAction.drop : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.26-003"]
def ApplyAction.forw : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.26-004"]
def ApplyAction.buff : Flag := ⟨0, 3⟩

@[req "REQ-29244-8.2.26-005"]
def ApplyAction.nocp : Flag := ⟨0, 4⟩

@[req "REQ-29244-8.2.26-006"]
def ApplyAction.dupl : Flag := ⟨0, 5⟩

@[req "REQ-29244-8.2.26-007"]
def ApplyAction.ipma : Flag := ⟨0, 6⟩

@[req "REQ-29244-8.2.26-008"]
def ApplyAction.ipmd : Flag := ⟨0, 7⟩

@[req "REQ-29244-8.2.26-009"]
def ApplyAction.dfrt : Flag := ⟨0, 8⟩

@[req "REQ-29244-8.2.26-010" "REQ-29244-8.2.26-011"]
def ApplyAction.edrt : Flag := ⟨1, 1⟩

@[req "REQ-29244-8.2.26-012"]
def ApplyAction.bdpn : Flag := ⟨1, 2⟩

@[req "REQ-29244-8.2.26-013" "REQ-29244-8.2.26-014"]
def ApplyAction.ddpn : Flag := ⟨1, 3⟩

@[req "REQ-29244-8.2.26-015"]
def ApplyAction.fssm : Flag := ⟨1, 4⟩

@[req "REQ-29244-8.2.26-016"]
def ApplyAction.mbsu : Flag := ⟨1, 5⟩

@[req "REQ-29244-8.2.26-017"]
def ApplyAction.spare : Flag := ⟨1, 6⟩

/-- Exactly one of DROP, FORW, BUFF, IPMA, IPMD and "FSSM and/or MBSU" is set. -/
@[req "REQ-29244-8.2.26-018" "REQ-29244-8.2.26-019"]
def applyActionExclusive (vs : Env) : Bool :=
  ([ApplyAction.drop.isSet vs, ApplyAction.forw.isSet vs, ApplyAction.buff.isSet vs,
    ApplyAction.ipma.isSet vs, ApplyAction.ipmd.isSet vs,
    ApplyAction.fssm.isSet vs || ApplyAction.mbsu.isSet vs].filter id).length == 1

/-- NOCP and BDPN require BUFF; DFRT requires FORW. -/
@[req "REQ-29244-8.2.26-020" "REQ-29244-8.2.26-022"]
def applyActionDependencies (vs : Env) : Bool :=
  (!ApplyAction.nocp.isSet vs || ApplyAction.buff.isSet vs) &&
  (!ApplyAction.bdpn.isSet vs || ApplyAction.buff.isSet vs) &&
  (!ApplyAction.dfrt.isSet vs || ApplyAction.forw.isSet vs)

/-- Apply Action: the flags of octets 5 and 6 with their combination rules. -/
def applyAction : IeDef :=
  bitmap 44 1 (fun vs => applyActionExclusive vs && applyActionDependencies vs)

/-- Permitted combinations: DUPL with DROP, FORW or BUFF and NOCP; EDRT with
FORW; DDPN with DROP or BUFF. -/
@[req "REQ-29244-8.2.26-021" "REQ-29244-8.2.26-023" "REQ-29244-8.2.26-024"]
theorem applyAction_permitted :
    [[0x11], [0x12], [0x1C], [0x02, 0x01], [0x01, 0x04], [0x04, 0x04]].all
      (fun b => applyAction.wf [some (.bytes b)]) = true := by decide

theorem applyAction_multicast_and_unicast :
    applyAction.wf [some (.bytes [0x00, 0x18])] = true := by decide

/-! ## 8.2.27 Downlink Data Service Information -/

/-- Downlink Data Service Information. Fields: flags (PPI, QFII, DLPSI),
Paging Policy Indication (DSCP, 6 bits), QFI (6 bits), DL Data Packets Size. -/
@[req "REQ-29244-8.2.27-004" "REQ-29244-8.2.27-008" "REQ-29244-8.2.27-012"]
def downlinkDataServiceInformation : IeDef :=
  { type := 45,
    layout := [flags 0x07, (flags 0x3F).ifBit 0 1, (flags 0x3F).ifBit 0 2,
      (uint 2).ifBit 0 3] }

@[req "REQ-29244-8.2.27-001" "REQ-29244-8.2.27-002" "REQ-29244-8.2.27-003"]
theorem downlinkDataServiceInformation_paging {vs : Env} {v : Option Val}
    (h : downlinkDataServiceInformation.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, flags, uint]

@[req "REQ-29244-8.2.27-005" "REQ-29244-8.2.27-006" "REQ-29244-8.2.27-007"]
theorem downlinkDataServiceInformation_qfi {vs : Env} {v : Option Val}
    (h : downlinkDataServiceInformation.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, flags, uint]

@[req "REQ-29244-8.2.27-009" "REQ-29244-8.2.27-010" "REQ-29244-8.2.27-011"]
theorem downlinkDataServiceInformation_packetSize {vs : Env} {v : Option Val}
    (h : downlinkDataServiceInformation.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, flags, uint]

/-! ## 8.2.28 Downlink Data Notification Delay -/

/-- Downlink Data Notification Delay, in multiples of 50 ms. -/
@[req "REQ-29244-8.2.28-001"]
def downlinkDataNotificationDelay : IeDef := uintIe 46 1

def notificationDelayMs (v : Nat) : Nat := v * 50

/-- A zero Delay Value clears a previously set delay. -/
@[req "REQ-29244-8.2.28-002"]
def applyDelayValue (v : Nat) : Option Nat :=
  if v == 0 then none else some (notificationDelayMs v)

/-! ## Timer octet (clauses 8.2.29 and 8.2.35) -/

/-- Meaning of a timer octet: unit in bits 6 to 8, value in bits 1 to 5. -/
inductive TimerValue where
  | stopped
  | infinite
  | seconds (n : Nat)
  deriving DecidableEq, Repr

/-- Decode a timer octet. Units 5 and 6 are read as minutes. -/
@[req "REQ-29244-8.2.29-001" "REQ-29244-8.2.29-002" "REQ-29244-8.2.35-002" "REQ-29244-8.2.35-003"]
def timerOfOctet (o : Nat) : TimerValue :=
  let unit := o / 32 % 8
  let v := o % 32
  if o % 256 == 0 then .stopped
  else if unit == 7 then .infinite
  else
    .seconds (v * (match unit with
      | 0 => 2 | 1 => 60 | 2 => 600 | 3 => 3600 | 4 => 36000 | _ => 60))

theorem timerOfOctet_reserved_units_are_minutes :
    timerOfOctet 0xA2 = .seconds 120 ∧ timerOfOctet 0xC1 = .seconds 60 ∧
      timerOfOctet 0 = .stopped ∧ timerOfOctet 0xE0 = .infinite := by decide

/-! ## 8.2.29 DL Buffering Duration -/

/-- DL Buffering Duration: one timer octet. -/
def dlBufferingDuration : IeDef := uintIe 47 1

/-! ## 8.2.30 DL Buffering Suggested Packet Count -/

/-- DL Buffering Suggested Packet Count: the number of octets is given by the
Length field and is one or two. -/
@[req "REQ-29244-8.2.30-001"]
def dlBufferingSuggestedPacketCount : IeDef :=
  { type := 48, layout := [tailOctets],
    valid := fun vs => (bytesAt vs 0).length == 1 || (bytesAt vs 0).length == 2 }

/-! ## 8.2.31 PFCPSMReq-Flags -/

/-- PFCPSMReq-Flags: SUMPC and RUMUC are mutually exclusive. -/
@[req "REQ-29244-8.2.31-001" "REQ-29244-8.2.31-010"]
def pfcpsmReqFlags : IeDef := bitmap 49 1 (fun vs => !(Flag.isSet ⟨0, 4⟩ vs && Flag.isSet ⟨0, 5⟩ vs))

@[req "REQ-29244-8.2.31-002"]
def PfcpsmReqFlags.drobu : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.31-003"]
def PfcpsmReqFlags.sndem : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.31-004"]
def PfcpsmReqFlags.qaurr : Flag := ⟨0, 3⟩

@[req "REQ-29244-8.2.31-005"]
def PfcpsmReqFlags.sumpc : Flag := ⟨0, 4⟩

@[req "REQ-29244-8.2.31-006"]
def PfcpsmReqFlags.rumuc : Flag := ⟨0, 5⟩

@[req "REQ-29244-8.2.31-007"]
def PfcpsmReqFlags.deteid : Flag := ⟨0, 6⟩

@[req "REQ-29244-8.2.31-008"]
def PfcpsmReqFlags.hrsbom : Flag := ⟨0, 7⟩

@[req "REQ-29244-8.2.31-009"]
def PfcpsmReqFlags.spare : Flag := ⟨0, 8⟩

/-! ## 8.2.32 PFCPSRRsp-Flags -/

/-- PFCPSRRsp-Flags. -/
@[req "REQ-29244-8.2.32-001"]
def pfcpsrRspFlags : IeDef := bitmap 50 1

@[req "REQ-29244-8.2.32-002"]
def PfcpsrRspFlags.drobu : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.32-003"]
def PfcpsrRspFlags.spare : Flag := ⟨0, 2⟩

/-! ## 8.2.33 Sequence Number -/

/-- Sequence Number: an Unsigned binary integer. -/
@[req "REQ-29244-8.2.33-001"]
def sequenceNumber : IeDef := uintIe 52 4

/-! ## 8.2.36 PDR ID -/

/-- PDR ID: an Unsigned binary integer. -/
@[req "REQ-29244-8.2.36-001"]
def pdrId : IeDef := uintIe 56 2

/-! ## 8.2.42 Measurement Period -/

/-- Measurement Period: an Unsigned binary integer. -/
@[req "REQ-29244-8.2.42-001" "REQ-29244-8.2.42-002"]
def measurementPeriod : IeDef := uintIe 64 4

/-! ## 8.2.45 Duration Measurement -/

/-- Duration Measurement: an Unsigned binary integer. -/
@[req "REQ-29244-8.2.45-001" "REQ-29244-8.2.45-002"]
def durationMeasurement : IeDef := uintIe 67 4

/-! ## 8.2.34 Metric -/

/-- Metric: a percentage. -/
@[req "REQ-29244-8.2.34-001" "REQ-29244-8.2.34-002"]
def metric : IeDef := uintIe 53 1

@[req "REQ-29244-8.2.34-003"]
def metricPercent (v : Nat) : Nat := if v ≤ 100 then v else 0

theorem metricPercent_le (v : Nat) : metricPercent v ≤ 100 := by
  unfold metricPercent; split <;> omega

/-! ## 8.2.35 Timer -/

/-- Timer: one timer octet, read by `timerOfOctet`. -/
@[req "REQ-29244-8.2.35-001"]
def timer : IeDef := uintIe 55 1

/-! ## 8.2.37 F-SEID -/

/-- F-SEID. Fields: flags (V6, V4), SEID, IPv4, IPv6. At least one of V4 and
V6 is set. -/
@[req "REQ-29244-8.2.37-003"]
def fSeid : IeDef :=
  { type := 57,
    layout := [flags 0x03, uint 8, (octets 4).ifBit 0 2, (octets 16).ifBit 0 1],
    valid := fun vs => bitAt vs 0 1 || bitAt vs 0 2 }

/-- The IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.37-001"]
theorem fSeid_ipv6 {vs : Env} {v : Option Val} (h : fSeid.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- The IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.37-002"]
theorem fSeid_ipv4 {vs : Env} {v : Option Val} (h : fSeid.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-! ## 8.2.38 Node ID -/

/-- Node ID. Fields: Node ID Type, then the IPv4 address (type 0), the IPv6
address (type 1) or the FQDN (type 2). -/
@[req "REQ-29244-8.2.38-001" "REQ-29244-8.2.38-002" "REQ-29244-8.2.38-003"]
def nodeId : IeDef :=
  { type := 60,
    layout := [flags 0x0F,
      (octets 4).when (fun e => numAt e 0 == 0),
      (octets 16).when (fun e => numAt e 0 == 1),
      tailOctets.when (fun e => numAt e 0 == 2)],
    valid := fun vs => decide (numAt vs 0 ≤ 2) }

/-- A Node ID of type IPv4 carries four octets. -/
@[req "REQ-29244-8.2.38-004"]
theorem nodeId_ipv4 {vs : Env} {v : Option Val} (h : nodeId.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = (numAt vs 0 == 0) := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- A Node ID of type IPv6 carries sixteen octets. -/
@[req "REQ-29244-8.2.38-005"]
theorem nodeId_ipv6 {vs : Env} {v : Option Val} (h : nodeId.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = (numAt vs 0 == 1) := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- An FQDN is encoded as in a DNS message (length-prefixed labels) without
the trailing zero octet. -/
@[req "REQ-29244-8.2.38-006"]
def fqdnOctets (labels : List (List UInt8)) : List UInt8 := labels.flatMap (encodeLv 1)

theorem fqdnOctets_cons (l : List UInt8) (ls : List (List UInt8)) :
    fqdnOctets (l :: ls) = encodeLv 1 l ++ fqdnOctets ls := rfl

/-! ## 8.2.39 PFD Contents -/

/-- PFD Contents. Fields: flags (FD, URL, DN, CP, DNP, AFD, AURL, ADNP), spare
octet, then one length-prefixed string per flag; DNP requires DN. -/
@[req "REQ-29244-8.2.39-001" "REQ-29244-8.2.39-010" "REQ-29244-8.2.39-011" "REQ-29244-8.2.39-012"]
def pfdContents : IeDef :=
  { type := 61,
    layout := [flags 255, flags 0,
      (sized 2).ifBit 0 1, (sized 2).ifBit 0 2, (sized 2).ifBit 0 3, (sized 2).ifBit 0 4,
      (sized 2).ifBit 0 5, (sized 2).ifBit 0 6, (sized 2).ifBit 0 7, (sized 2).ifBit 0 8],
    valid := fun vs => !bitAt vs 0 5 || bitAt vs 0 3 }

/-- Presence follows bit 1 of octet 5. -/
@[req "REQ-29244-8.2.39-002"]
theorem pfdContents_flowDescription {vs : Env} {v : Option Val} (h : pfdContents.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 2 of octet 5. -/
@[req "REQ-29244-8.2.39-003"]
theorem pfdContents_url {vs : Env} {v : Option Val} (h : pfdContents.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 3 of octet 5. -/
@[req "REQ-29244-8.2.39-004"]
theorem pfdContents_domainName {vs : Env} {v : Option Val} (h : pfdContents.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 4 of octet 5. -/
@[req "REQ-29244-8.2.39-005"]
theorem pfdContents_customContent {vs : Env} {v : Option Val} (h : pfdContents.wf vs = true) (hv : vs[5]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 5 of octet 5. -/
@[req "REQ-29244-8.2.39-006" "REQ-29244-8.2.39-013"]
theorem pfdContents_domainNameProtocol {vs : Env} {v : Option Val} (h : pfdContents.wf vs = true) (hv : vs[6]? = some v) :
    v.isSome = bitAt vs 0 5 := by
  rw [IeDef.present _ h 6 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 6 of octet 5. -/
@[req "REQ-29244-8.2.39-007"]
theorem pfdContents_additionalFlowDescription {vs : Env} {v : Option Val} (h : pfdContents.wf vs = true) (hv : vs[7]? = some v) :
    v.isSome = bitAt vs 0 6 := by
  rw [IeDef.present _ h 7 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 7 of octet 5. -/
@[req "REQ-29244-8.2.39-008"]
theorem pfdContents_additionalUrl {vs : Env} {v : Option Val} (h : pfdContents.wf vs = true) (hv : vs[8]? = some v) :
    v.isSome = bitAt vs 0 7 := by
  rw [IeDef.present _ h 8 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 8 of octet 5. -/
@[req "REQ-29244-8.2.39-009"]
theorem pfdContents_additionalDomainName {vs : Env} {v : Option Val} (h : pfdContents.wf vs = true) (hv : vs[9]? = some v) :
    v.isSome = bitAt vs 0 8 := by
  rw [IeDef.present _ h 9 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Additional Flow Descriptions and URLs are sequences of two-octet
length-prefixed strings (Figures 8.2.39-2 and 8.2.39-3). -/
@[req "REQ-29244-8.2.39-014" "REQ-29244-8.2.39-015"]
def additionalStrings (l : List (List UInt8)) : List UInt8 := l.flatMap (encodeLv 2)

/-- Additional Domain Names are pairs of a domain name and an optional protocol,
each length-prefixed (Figure 8.2.39-4). -/
@[req "REQ-29244-8.2.39-016"]
def additionalDomainNames (l : List (List UInt8 × List UInt8)) : List UInt8 :=
  l.flatMap (fun p => encodeLv 2 p.1 ++ encodeLv 2 p.2)

/-! ## 8.2.40 Measurement Method -/

/-- Measurement Method: at least one method bit is set. -/
@[req "REQ-29244-8.2.40-001" "REQ-29244-8.2.40-002" "REQ-29244-8.2.40-007"]
def measurementMethod : IeDef := bitmap 62 1 anyBit

@[req "REQ-29244-8.2.40-003"]
def MeasurementMethod.durat : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.40-004"]
def MeasurementMethod.volum : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.40-005"]
def MeasurementMethod.event : Flag := ⟨0, 3⟩

@[req "REQ-29244-8.2.40-006"]
def MeasurementMethod.spare : Flag := ⟨0, 4⟩

@[req "REQ-29244-8.2.40-008"]
theorem measurementMethod_several_bits :
    measurementMethod.wf [some (.bytes [0x07])] = true := by decide

/-! ## 8.2.41 Usage Report Trigger -/

/-- Usage Report Trigger: a bitmap of octets 5 to 7 with at least one bit set. -/
@[req "REQ-29244-8.2.41-001" "REQ-29244-8.2.41-029"]
def usageReportTrigger : IeDef := bitmap 63 2 anyBit

@[req "REQ-29244-8.2.41-002" "REQ-29244-8.2.41-003"]
def UsageTrigger.perio : Flag := ⟨0, 1⟩

@[req "REQ-29244-8.2.41-004"]
def UsageTrigger.volth : Flag := ⟨0, 2⟩

@[req "REQ-29244-8.2.41-005"]
def UsageTrigger.timth : Flag := ⟨0, 3⟩

@[req "REQ-29244-8.2.41-006"]
def UsageTrigger.quhti : Flag := ⟨0, 4⟩

@[req "REQ-29244-8.2.41-007"]
def UsageTrigger.start : Flag := ⟨0, 5⟩

@[req "REQ-29244-8.2.41-008"]
def UsageTrigger.stopt : Flag := ⟨0, 6⟩

@[req "REQ-29244-8.2.41-009"]
def UsageTrigger.droth : Flag := ⟨0, 7⟩

@[req "REQ-29244-8.2.41-010"]
def UsageTrigger.immer : Flag := ⟨0, 8⟩

@[req "REQ-29244-8.2.41-011" "REQ-29244-8.2.41-012"]
def UsageTrigger.volqu : Flag := ⟨1, 1⟩

@[req "REQ-29244-8.2.41-013"]
def UsageTrigger.timqu : Flag := ⟨1, 2⟩

@[req "REQ-29244-8.2.41-014"]
def UsageTrigger.liusa : Flag := ⟨1, 3⟩

@[req "REQ-29244-8.2.41-015"]
def UsageTrigger.termr : Flag := ⟨1, 4⟩

@[req "REQ-29244-8.2.41-016"]
def UsageTrigger.monit : Flag := ⟨1, 5⟩

@[req "REQ-29244-8.2.41-017"]
def UsageTrigger.envcl : Flag := ⟨1, 6⟩

@[req "REQ-29244-8.2.41-018"]
def UsageTrigger.macar : Flag := ⟨1, 7⟩

@[req "REQ-29244-8.2.41-019"]
def UsageTrigger.eveth : Flag := ⟨1, 8⟩

@[req "REQ-29244-8.2.41-020" "REQ-29244-8.2.41-021"]
def UsageTrigger.evequ : Flag := ⟨2, 1⟩

@[req "REQ-29244-8.2.41-022"]
def UsageTrigger.tebur : Flag := ⟨2, 2⟩

@[req "REQ-29244-8.2.41-023"]
def UsageTrigger.ipmjl : Flag := ⟨2, 3⟩

@[req "REQ-29244-8.2.41-024"]
def UsageTrigger.quvti : Flag := ⟨2, 4⟩

@[req "REQ-29244-8.2.41-025" "REQ-29244-8.2.41-026"]
def UsageTrigger.emrre : Flag := ⟨2, 5⟩

@[req "REQ-29244-8.2.41-027"]
def UsageTrigger.upint : Flag := ⟨2, 6⟩

@[req "REQ-29244-8.2.41-028"]
def UsageTrigger.spare : Flag := ⟨2, 7⟩

@[req "REQ-29244-8.2.41-030"]
theorem usageReportTrigger_several_bits :
    usageReportTrigger.wf [some (.bytes [0xFF, 0xFF, 0x3F])] = true := by decide

/-! ## 8.2.43 FQ-CSID -/

/-- FQ-CSID. Fields: Node-ID Type and Number of CSIDs (octet 5), the
Node-Address (IPv4, IPv6 or the 4-octet MCC/MNC form), up to 15 CSIDs, the Node
Type. -/
def fqCsid : IeDef :=
  { type := 65,
    layout := [flags 255,
      (octets 4).when (fun e => numAt e 0 / 16 == 0),
      (octets 16).when (fun e => numAt e 0 / 16 == 1),
      (octets 4).when (fun e => numAt e 0 / 16 == 2)] ++
      (List.range 15).map (fun i => (uint 2).when (fun e => decide (i < numAt e 0 % 16))) ++
      [flags 0x0F],
    valid := fun vs => decide (numAt vs 0 / 16 ≤ 2) }

/-- More than one CSID is only sent in a PFCP Session Deletion Request. -/
@[req "REQ-29244-8.2.43-001"]
def fqCsidCountAllowed (inDeletionRequest : Bool) (count : Nat) : Bool :=
  inDeletionRequest || decide (count ≤ 1)

/-- A Modification Request with no CSID and an all-zero node identity removes
the FQ-CSID of the indicated node type. -/
@[req "REQ-29244-8.2.43-002"]
def fqCsidIsRemoval (octet5 : Nat) (address : List UInt8) : Bool :=
  octet5 == 0 && address.all (· == 0)

/-- Node Type values of the FQ-CSID. -/
inductive FqCsidNodeType where
  | mme | sgwC | pgwCSmf | epdg | twan | upf
  deriving DecidableEq, Repr

@[req "REQ-29244-8.2.43-003"]
def FqCsidNodeType.code : FqCsidNodeType → Nat
  | .mme => 0 | .sgwC => 1 | .pgwCSmf => 2 | .epdg => 3 | .twan => 4 | .upf => 5

/-- Bits 5 to 8 of the Node Type octet are cleared by the receiver. -/
@[req "REQ-29244-8.2.43-004"]
theorem fqCsid_nodeType_spare (r : Nat) (h : r < 256) (tail : List UInt8) :
    (Field.num 1 0x0F).decode (Bytes.beEncode 1 r ++ tail) = some (.num (r &&& 0x0F), tail) :=
  Field.decode_num_ignores_spare 1 0x0F r tail (by simpa using h)

/-! ## 8.2.44 Volume Measurement -/

/-- Volume Measurement: octet and packet counters announced by the flags
TOVOL, ULVOL, DLVOL, TONOP, ULNOP and DLNOP, at least one of which is set. -/
@[req "REQ-29244-8.2.44-001" "REQ-29244-8.2.44-008" "REQ-29244-8.2.44-010" "REQ-29244-8.2.44-011"]
def volumeMeasurement : IeDef :=
  { type := 66,
    layout := [flags 0x3F, (uint 8).ifBit 0 1, (uint 8).ifBit 0 2, (uint 8).ifBit 0 3,
      (uint 8).ifBit 0 4, (uint 8).ifBit 0 5, (uint 8).ifBit 0 6],
    valid := fun vs => numAt vs 0 != 0 }

/-- Presence follows bit 1 of octet 5. -/
@[req "REQ-29244-8.2.44-002"]
theorem volumeMeasurement_total {vs : Env} {v : Option Val} (h : volumeMeasurement.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 2 of octet 5. -/
@[req "REQ-29244-8.2.44-003"]
theorem volumeMeasurement_uplink {vs : Env} {v : Option Val} (h : volumeMeasurement.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 3 of octet 5. -/
@[req "REQ-29244-8.2.44-004"]
theorem volumeMeasurement_downlink {vs : Env} {v : Option Val} (h : volumeMeasurement.wf vs = true) (hv : vs[3]? = some v) :
    v.isSome = bitAt vs 0 3 := by
  rw [IeDef.present _ h 3 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 4 of octet 5. -/
@[req "REQ-29244-8.2.44-005"]
theorem volumeMeasurement_totalPackets {vs : Env} {v : Option Val} (h : volumeMeasurement.wf vs = true) (hv : vs[4]? = some v) :
    v.isSome = bitAt vs 0 4 := by
  rw [IeDef.present _ h 4 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 5 of octet 5. -/
@[req "REQ-29244-8.2.44-006"]
theorem volumeMeasurement_uplinkPackets {vs : Env} {v : Option Val} (h : volumeMeasurement.wf vs = true) (hv : vs[5]? = some v) :
    v.isSome = bitAt vs 0 5 := by
  rw [IeDef.present _ h 5 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

/-- Presence follows bit 6 of octet 5. -/
@[req "REQ-29244-8.2.44-007"]
theorem volumeMeasurement_downlinkPackets {vs : Env} {v : Option Val} (h : volumeMeasurement.wf vs = true) (hv : vs[6]? = some v) :
    v.isSome = bitAt vs 0 6 := by
  rw [IeDef.present _ h 6 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized]

@[req "REQ-29244-8.2.44-009"]
theorem volumeMeasurement_several_bits : volumeMeasurement.wf
    [some (.num 0x09), some (.num 1), none, none, some (.num 2), none, none] = true := by decide

end FiveGLean.TS29244.Ie
