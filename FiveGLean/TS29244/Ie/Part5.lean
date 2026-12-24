/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.Ie.Basic
import FiveGLean.TS29244.SmfSet

/-!
# TS 29.244 information elements, clauses 8.2.106 to 8.2.135
-/

set_option linter.unusedSimpArgs false

namespace FiveGLean.TS29244.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## 8.2.106 Subsequent Event Quota -/

/-- Subsequent Event Quota: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.106-001" "REQ-29244-8.2.106-002"]
def subsequentEventQuota : IeDef := uintIe 150 4

/-! ## 8.2.107 Subsequent Event Threshold -/

/-- Subsequent Event Threshold: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.107-001" "REQ-29244-8.2.107-002"]
def subsequentEventThreshold : IeDef := uintIe 151 4

/-! ## 8.2.108 Trace Information -/

/-- Trace Information: MCC and MNC digits (3 octets), Trace ID, triggering
events, session trace depth, list of interfaces and the collection entity address
(4 or 16 octets). -/
@[req "REQ-29244-8.2.108-001" "REQ-29244-8.2.108-002"]
def traceInformation : IeDef :=
  { type := 152, layout := [octets 3, octets 3, sized 1, uint 1, sized 1, sized 1],
    valid := fun vs => (bytesAt vs 5).length == 4 || (bytesAt vs 5).length == 16 }

/-! ## 8.2.109 Framed-Route -/

/-- Framed-Route: an OctetString. -/
@[req "REQ-29244-8.2.109-001" "REQ-29244-8.2.109-002"]
def framedRoute : IeDef := octetStringIe 153

/-! ## 8.2.110 Framed-Routing -/

/-- Framed-Routing: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.110-001" "REQ-29244-8.2.110-002"]
def framedRouting : IeDef := uintIe 154 4

/-! ## 8.2.111 Framed-IPv6-Route -/

/-- Framed-IPv6-Route: an OctetString. -/
@[req "REQ-29244-8.2.111-001" "REQ-29244-8.2.111-002"]
def framedIpv6Route : IeDef := octetStringIe 155

/-! ## 8.2.112 Event Quota -/

/-- Event Quota: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.112-001" "REQ-29244-8.2.112-002"]
def eventQuota : IeDef := uintIe 148 4

/-! ## 8.2.113 Event Threshold -/

/-- Event Threshold: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.113-001" "REQ-29244-8.2.113-002"]
def eventThreshold : IeDef := uintIe 149 4

/-! ## 8.2.114 Time Stamp -/

/-- Time Stamp: a UTC time, the seconds half of an RFC 5905 timestamp. -/
@[req "REQ-29244-8.2.114-001"]
def timeStamp : IeDef := uintIe 156 4

/-! ## 8.2.115 Averaging Window -/

/-- Averaging Window: the duration in milliseconds over which bit rates are computed. -/
@[req "REQ-29244-8.2.115-002" "REQ-29244-8.2.115-003"]
def averagingWindow : IeDef := uintIe 157 4

/-! ## 8.2.116 Paging Policy Indicator -/

/-- Paging Policy Indicator: a value from 0 to 7. -/
@[req "REQ-29244-8.2.116-001" "REQ-29244-8.2.116-002"]
def pagingPolicyIndicator : IeDef := { type := 158, layout := [flags 0x07] }

/-! ## 8.2.117 APN/DNN -/

/-- APN/DNN: the full name, Network Identifier and Operator Identifier. -/
def apnDnn : IeDef := octetStringIe 159

/-! ## 8.2.118 3GPP Interface Type -/

/-- 3GPP Interface Type: a 6-bit value. -/
@[req "REQ-29244-8.2.118-001"]
def interfaceType3gpp : IeDef := { type := 160, layout := [flags 0x3F] }

/-! ## 8.2.119 PFCPSRReq-Flags -/

/-- PFCPSRReq-Flags: a flag bitmap. -/
def pfcpsrReqFlags : IeDef := bitmap 161 1

def PfcpsrReqFlags.psdbu : Flag := ⟨0, 1⟩

def PfcpsrReqFlags.pppcp : Flag := ⟨0, 2⟩

def PfcpsrReqFlags.spare : Flag := ⟨0, 3⟩

/-! ## 8.2.120 PFCPAUReq-Flags -/

/-- PFCPAUReq-Flags: a flag bitmap. -/
def pfcpauReqFlags : IeDef := bitmap 162 1

def PfcpauReqFlags.parps : Flag := ⟨0, 1⟩

def PfcpauReqFlags.spare : Flag := ⟨0, 2⟩

/-! ## 8.2.121 Activation Time -/

/-- Activation Time: a UTC time, the seconds half of an RFC 5905 timestamp. -/
@[req "REQ-29244-8.2.121-002"]
def activationTime : IeDef := uintIe 163 4

/-! ## 8.2.122 Deactivation Time -/

/-- Deactivation Time: a UTC time, the seconds half of an RFC 5905 timestamp. -/
@[req "REQ-29244-8.2.122-002"]
def deactivationTime : IeDef := uintIe 164 4

/-- A PDR is active from its Activation Time until its Deactivation Time. -/
@[req "REQ-29244-8.2.121-001" "REQ-29244-8.2.122-001"]
def pdrActiveAt (activation deactivation : Option Nat) (now : Nat) : Bool :=
  activation.all (fun a => decide (a ≤ now)) && deactivation.all (fun t => decide (now < t))

/-! ## 8.2.123 MAR ID -/

/-- MAR ID: an Unsigned binary integer on 2 octets. -/
@[req "REQ-29244-8.2.123-001" "REQ-29244-8.2.123-003"]
def marId : IeDef := uintIe 170 2

/-! ## 8.2.124 Steering Functionality -/

/-- Steering Functionality: a 4-bit value. -/
@[req "REQ-29244-8.2.124-001"]
def steeringFunctionality : IeDef := { type := 171, layout := [flags 0x0F] }

/-- Steering Functionality values. -/
inductive SteeringFunctionalityValue where
  | atsssLl | mptcp | mpquicUdp | mpquicIp | mpquicE
  deriving DecidableEq, Repr

/-- The 4-bit binary integers of Table 8.2.124-1. -/
@[req "REQ-29244-8.2.124-002"]
def SteeringFunctionalityValue.bits : SteeringFunctionalityValue → BitVec 4
  | .atsssLl => 0
  | .mptcp => 1
  | .mpquicUdp => 2
  | .mpquicIp => 3
  | .mpquicE => 4

/-- The value carried on the wire. -/
def SteeringFunctionalityValue.code (v : SteeringFunctionalityValue) : Nat := v.bits.toNat

theorem SteeringFunctionalityValue.code_wf (x : SteeringFunctionalityValue) : steeringFunctionality.wf [some (.num x.code)] = true := by
  cases x <;> decide

/-! ## 8.2.125 Steering Mode -/

/-- Steering Mode: a 4-bit value. -/
@[req "REQ-29244-8.2.125-001"]
def steeringMode : IeDef := { type := 172, layout := [flags 0x0F] }

/-- Steering Mode values. -/
inductive SteeringModeValue where
  | activeStandby | smallestDelay | loadBalancing | priorityBased | redundant
  deriving DecidableEq, Repr

/-- The 4-bit binary integers of Table 8.2.125-1. -/
@[req "REQ-29244-8.2.125-002"]
def SteeringModeValue.bits : SteeringModeValue → BitVec 4
  | .activeStandby => 0
  | .smallestDelay => 1
  | .loadBalancing => 2
  | .priorityBased => 3
  | .redundant => 4

/-- The value carried on the wire. -/
def SteeringModeValue.code (v : SteeringModeValue) : Nat := v.bits.toNat

theorem SteeringModeValue.code_wf (x : SteeringModeValue) : steeringMode.wf [some (.num x.code)] = true := by
  cases x <;> decide

/-! ## 8.2.126 Weight -/

/-- Weight: a percentage. -/
@[req "REQ-29244-8.2.126-001"]
def weight : IeDef := uintIe 173 1

/-- Values above 100 are considered as 0. -/
@[req "REQ-29244-8.2.126-003" "REQ-29244-8.2.126-002"]
def weightValue (v : Nat) : Nat := if v ≤ 100 then v else 0

/-! ## 8.2.127 Priority -/

/-- Priority: a 4-bit value. -/
@[req "REQ-29244-8.2.127-001"]
def priority : IeDef := { type := 174, layout := [flags 0x0F] }

/-- Priority values. -/
inductive PriorityValue where
  | active | standby | noStandby | high | low | primary | secondary
  deriving DecidableEq, Repr

/-- The 4-bit binary integers of Table 8.2.127-1. -/
@[req "REQ-29244-8.2.127-002"]
def PriorityValue.bits : PriorityValue → BitVec 4
  | .active => 0
  | .standby => 1
  | .noStandby => 2
  | .high => 3
  | .low => 4
  | .primary => 5
  | .secondary => 6

/-- The value carried on the wire. -/
def PriorityValue.code (v : PriorityValue) : Nat := v.bits.toNat

theorem PriorityValue.code_wf (x : PriorityValue) : priority.wf [some (.num x.code)] = true := by
  cases x <;> decide

/-- "No Standby" may be used when the network defines no standby access. -/
theorem priority_noStandby_allowed : priority.wf [some (.num PriorityValue.noStandby.code)] = true := by decide

/-! ## 8.2.128 UE IP address Pool Identity -/

/-- UE IP address Pool Identity: a two-octet length and the pool name, as Framed-Pool or Framed-Ipv6-Pool. -/
@[req "REQ-29244-8.2.128-001"]
def ueIpAddressPoolIdentity : IeDef := { type := 177, layout := [sized 2] }

/-! ## 8.2.129 Alternative SMF IP Address -/

/-- Alternative SMF IP Address: flags V6 and V4 and PPE, then the addresses they announce. -/
@[req "REQ-29244-8.2.129-001" "REQ-29244-8.2.129-002"]
def alternativeSmfIpAddress : IeDef :=
  { type := 178, layout := [flags 0x07, (octets 4).ifBit 0 2, (octets 16).ifBit 0 1],
    valid := fun vs => bitAt vs 0 1 || bitAt vs 0 2 }

/-- The IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.129-003"]
theorem alternativeSmfIpAddress_ipv6 {vs : Env} {v : Option Val} (h : alternativeSmfIpAddress.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.129-004"]
theorem alternativeSmfIpAddress_ipv4 {vs : Env} {v : Option Val} (h : alternativeSmfIpAddress.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The entity an Alternative SMF IP Address IE offers to the UPF for reselection:
`address` stands for the address the IE carries, and PPE marks it as preferred. -/
def reselectionEntity (smf address : Nat) (vs : Env) : SmfSet.Entity :=
  { smf, address, preferred := bitAt vs 0 3 }

/-- When the UPF reselects a PFCP entity among those offered, and some address was
sent with PPE set, the entity it picks is one sent with PPE set. -/
@[req "REQ-29244-8.2.129-005"]
theorem reselection_prefers_ppe (ies : List (Nat × Nat × Env)) (e : SmfSet.Entity)
    (h : ∃ x ∈ ies, bitAt x.2.2 0 3 = true)
    (hs : SmfSet.selectAlternative (ies.map fun x => reselectionEntity x.1 x.2.1 x.2.2)
      = some e) :
    e.preferred = true := by
  obtain ⟨x, hx, hp⟩ := h
  exact SmfSet.selectAlternative_preferred _ e
    ⟨reselectionEntity x.1 x.2.1 x.2.2, List.mem_map.2 ⟨x, hx, rfl⟩, hp, rfl⟩ hs

/-! ## 8.2.135 CP PFCP Entity IP Address -/

/-- CP PFCP Entity IP Address: flags V6 and V4, then the addresses they announce. -/
@[req "REQ-29244-8.2.135-001" "REQ-29244-8.2.135-002"]
def cpPfcpEntityIpAddress : IeDef :=
  { type := 185, layout := [flags 0x03, (octets 4).ifBit 0 2, (octets 16).ifBit 0 1],
    valid := fun vs => bitAt vs 0 1 || bitAt vs 0 2 }

/-- The IPv6 address is present iff V6 is set. -/
@[req "REQ-29244-8.2.135-003"]
theorem cpPfcpEntityIpAddress_ipv6 {vs : Env} {v : Option Val} (h : cpPfcpEntityIpAddress.wf vs = true) (hv : vs[2]? = some v) :
    v.isSome = bitAt vs 0 1 := by
  rw [IeDef.present _ h 2 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-- The IPv4 address is present iff V4 is set. -/
@[req "REQ-29244-8.2.135-004"]
theorem cpPfcpEntityIpAddress_ipv4 {vs : Env} {v : Option Val} (h : cpPfcpEntityIpAddress.wf vs = true) (hv : vs[1]? = some v) :
    v.isSome = bitAt vs 0 2 := by
  rw [IeDef.present _ h 1 rfl hv]
  simp [Slot.when, Slot.ifBit, uint, octets, sized, flags]

/-! ## 8.2.130 Packet Replication and Detection Carry-On Information -/

/-- Packet Replication and Detection Carry-On Information: flags PRIUEAI, PRIN19I, PRIN6I, DCARONI. -/
@[req "REQ-29244-8.2.130-001"]
def packetReplicationCarryOn : IeDef := bitmap 179 1

def ReplicationFlags.priueai : Flag := ⟨0, 1⟩

def ReplicationFlags.prin19i : Flag := ⟨0, 2⟩

def ReplicationFlags.prin6i : Flag := ⟨0, 3⟩

def ReplicationFlags.dcaroni : Flag := ⟨0, 4⟩

/-- Origin of a received packet, as seen by the replication rules. -/
structure PacketOrigin where
  /-- Received from the UE's PDU session. -/
  fromUe : Bool := false
  /-- Carries the N19 Indication internal flag. -/
  fromN19 : Bool := false
  /-- Carries the N6 Indication internal flag. -/
  fromN6 : Bool := false
  deriving DecidableEq, Repr

/-- Whether the UP function copies the packet and applies FAR, QER and URR to the copy. -/
@[req "REQ-29244-8.2.130-002" "REQ-29244-8.2.130-004" "REQ-29244-8.2.130-006"]
def replicatePacket (vs : Env) (o : PacketOrigin) : Bool :=
  !(ReplicationFlags.priueai.isSet vs && o.fromUe) &&
  !(ReplicationFlags.prin19i.isSet vs && o.fromN19) &&
  !(ReplicationFlags.prin6i.isSet vs && o.fromN6)

/-- A packet that none of the set flags covers is copied. -/
theorem replicatePacket_otherwise (vs : Env) (o : PacketOrigin)
    (hUe : ¬(ReplicationFlags.priueai.isSet vs = true ∧ o.fromUe = true))
    (hN19 : ¬(ReplicationFlags.prin19i.isSet vs = true ∧ o.fromN19 = true))
    (hN6 : ¬(ReplicationFlags.prin6i.isSet vs = true ∧ o.fromN6 = true)) :
    replicatePacket vs o = true := by
  simp only [Bool.not_eq_true, not_and] at hUe hN19 hN6
  cases h1 : ReplicationFlags.priueai.isSet vs <;>
    cases h2 : ReplicationFlags.prin19i.isSet vs <;>
    cases h3 : ReplicationFlags.prin6i.isSet vs <;> simp_all [replicatePacket]

/-- The rules that process a replicated packet. -/
structure ReplicationRules where
  farId : Nat
  qerIds : List Nat
  urrIds : List Nat
  deriving DecidableEq, Repr

/-- A copy of a packet with the FAR, QER and URR applied to it. -/
structure ReplicatedCopy where
  payload : List UInt8
  rules : ReplicationRules
  deriving DecidableEq, Repr

/-- Unless one of the set flags excludes it, the UPF copies the packet and applies the
corresponding FAR, QER and URR to the copy. -/
@[req "REQ-29244-8.2.130-003" "REQ-29244-8.2.130-005" "REQ-29244-8.2.130-007"]
def replicatedCopy (vs : Env) (o : PacketOrigin) (payload : List UInt8)
    (rules : ReplicationRules) : Option ReplicatedCopy :=
  if replicatePacket vs o then some ⟨payload, rules⟩ else none

/-- Without a flag, a copy is made. -/
theorem replicatePacket_of_no_flag (o : PacketOrigin) :
    replicatePacket [some (.bytes [0])] o = true := by
  simp [replicatePacket, Flag.isSet, Flag.inBytes, bytesAt, ReplicationFlags.priueai,
    ReplicationFlags.prin19i, ReplicationFlags.prin6i]

/-! ## 8.2.131 SMF Set ID -/

/-- SMF Set ID: a spare octet and the FQDN of the SMF Set. -/
@[req "REQ-29244-8.2.131-002"]
def smfSetId : IeDef := { type := 180, layout := [flags 0, tailOctets] }

/-- The FQDN is encoded as in DNS messages without the trailing zero byte. -/
@[req "REQ-29244-8.2.131-003"]
def smfSetFqdn (labels : List (List UInt8)) : List UInt8 := labels.flatMap (encodeLv 1)

/-! ## 8.2.132 Quota Validity Time -/

/-- Quota Validity Time: an Unsigned binary integer on 4 octets. -/
@[req "REQ-29244-8.2.132-001" "REQ-29244-8.2.132-002"]
def quotaValidityTime : IeDef := uintIe 181 4

/-! ## 8.2.133 Number of Reports -/

/-- Number of Reports on two octets. -/
@[req "REQ-29244-8.2.133-001"]
def numberOfReports : IeDef := uintIe 182 2

/-! ## 8.2.134 PFCPASRsp-Flags -/

/-- PFCPASRsp-Flags: a flag bitmap. -/
def pfcpasRspFlags : IeDef := bitmap 184 1

def PfcpasRspFlags.psrei : Flag := ⟨0, 1⟩

def PfcpasRspFlags.uupsi : Flag := ⟨0, 2⟩

def PfcpasRspFlags.spare : Flag := ⟨0, 3⟩

end FiveGLean.TS29244.Ie
