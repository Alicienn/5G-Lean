/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Ie.Part1

/-!
# TS 29.274 information elements, clauses 8.40 to 8.82

The MM Context variants of clause 8.38 and the grouped IEs (Bearer Context,
PDN Connection, whose members are the clause 7 tables) are not here.
-/

namespace FiveGLean.TS29274.Ie

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29274

/-- PDU Numbers (clause 8.40): NSAPI and four sequence numbers. -/
def pduNumbers : IeDef := { type := 110, layout := [flags 0x0F, uint 2, uint 2, uint 2, uint 2] }

/-- P-TMSI (clause 8.41). -/
def pTmsi : IeDef := { type := 111, layout := [tailOctets] }

/-- P-TMSI Signature (clause 8.42), TS 24.008 value. -/
def pTmsiSignature : IeDef := { type := 112, layout := [tailOctets] }

/-- Hop Counter (clause 8.43). -/
def hopCounter : IeDef := { type := 113, layout := [uint 1] }

/-- UE Time Zone (clause 8.44): time zone octet and daylight saving adjustment. -/
@[req "REQ-29274-8.44-001"]
def ueTimeZone : IeDef :=
  { type := 114, layout := [uint 1, flags 0x03], valid := fun v => decide (numAt v 1 < 3) }

/-- Trace Reference (clause 8.45): PLMN and trace identifier. -/
@[req "REQ-29274-8.45-001"]
def traceReference : IeDef := { type := 115, layout := [octets 3, octets 3] }

/-- Complete Request Message (clause 8.46): Attach or TAU request. -/
def completeRequestMessage : IeDef :=
  { type := 116, layout := [uint 1, tailOctets], valid := fun v => decide (numAt v 0 < 2) }

/-- GUTI (clause 8.47): PLMN, MME Group ID, MME Code, M-TMSI. -/
def guti : IeDef := { type := 117, layout := [octets 3, uint 2, uint 1, uint 4] }

/-- F-Container (clause 8.48): container type and the container copied from the
RAN protocol. -/
def fContainer : IeDef :=
  { type := 118, layout := [flags 0x0F, tailOctets],
    valid := fun v => decide (0 < numAt v 0) && decide (numAt v 0 ≤ 6) }

/-- Kinds of container of Table 8.48-2; each is a transparent copy. -/
inductive ContainerType where
  | utran | bss | eUtran | nbifom | enDc | interSystemSon
  deriving DecidableEq, Repr

/-- Wire value of a container type. -/
@[req "REQ-29274-7.3.1-044" "REQ-29274-7.3.1-046" "REQ-29274-7.3.1-042" "REQ-29274-7.3.2-025"]
def ContainerType.code : ContainerType → Nat
  | .utran => 1 | .bss => 2 | .eUtran => 3 | .nbifom => 4 | .enDc => 5 | .interSystemSon => 6

/-- Container Type of the NBIFOM Container IE. -/
@[req "REQ-29274-7.2.2-080" "REQ-29274-7.2.15-058" "REQ-29274-7.2.1-253" "REQ-29274-7.2.3-037"]
def nbifomContainerType : Nat := ContainerType.nbifom.code

/-- BSS Container of Figure 8.48-3: PFI, RP, SAPI and PHX flags, then the
parameters they announce. -/
@[req "REQ-29274-8.48-010" "REQ-29274-8.48-011" "REQ-29274-8.48-012" "REQ-29274-8.48-013"]
def bssContainerLayout : Layout :=
  [flags 0x0F,
   (uint 1).ifBit 0 1,
   (uint 1).when (fun v => bitAt v 0 2 || bitAt v 0 3),
   (sized 1).ifBit 0 4]

/-- The presence of each BSS container parameter follows its flag. -/
@[req "REQ-29274-8.48-014"]
theorem bssContainer_presence (vs : Env) (h : wfFrom [] bssContainerLayout vs = true) :
    (vs[1]?).map Option.isSome = some (bitAt (vs.take 1) 0 1) := by
  match vs, h with
  | [a, b, c, d], h =>
    have := FiveGLean.TS29244.Ie.wfFrom_isSome bssContainerLayout [] [a, b, c, d] h 1
      ((uint 1).ifBit 0 1) b (by rfl) (by rfl)
    simp [this, Slot.ifBit, Slot.when]
  | [], h => simp [bssContainerLayout, wfFrom] at h
  | [_], h => simp [bssContainerLayout, wfFrom] at h
  | [_, _], h => simp [bssContainerLayout, wfFrom] at h
  | [_, _, _], h => simp [bssContainerLayout, wfFrom] at h
  | _ :: _ :: _ :: _ :: _ :: _, h => simp [bssContainerLayout, wfFrom] at h

/-- Octet `b` (Radio Priority and SAPI) is present exactly when the RP or SAPI
flag is set. -/
@[req "REQ-29274-8.48-015" "REQ-29274-8.48-016"]
theorem bssContainer_secondOctet (vs : Env) (h : wfFrom [] bssContainerLayout vs = true) :
    (vs[2]?).map Option.isSome = some (bitAt (vs.take 1) 0 2 || bitAt (vs.take 1) 0 3) := by
  match vs, h with
  | [a, b, c, d], h =>
    have := FiveGLean.TS29244.Ie.wfFrom_isSome bssContainerLayout [] [a, b, c, d] h 2
      ((uint 1).when (fun v => bitAt v 0 2 || bitAt v 0 3)) c (by rfl) (by rfl)
    simp [this, Slot.when, bitAt, numAt]
  | [], h => simp [bssContainerLayout, wfFrom] at h
  | [_], h => simp [bssContainerLayout, wfFrom] at h
  | [_, _], h => simp [bssContainerLayout, wfFrom] at h
  | [_, _, _], h => simp [bssContainerLayout, wfFrom] at h
  | _ :: _ :: _ :: _ :: _ :: _, h => simp [bssContainerLayout, wfFrom] at h

/-- F-Cause (clause 8.49): the cause type, then the RANAP (two octets), BSSGP or
S1-AP cause value. The instance says which protocol the cause comes from. -/
@[req "REQ-29274-8.49-002"]
def fCause : IeDef := { type := 119, layout := [flags 0x0F, tailOctets] }

/-- Protocol of an F-Cause field. -/
inductive FCauseKind where
  | ranap | bssgp | s1ap
  deriving DecidableEq, Repr

/-- Cause value of a field: RANAP uses two octets (1 to 512), BSSGP and S1-AP
one. -/
@[req "REQ-29274-8.49-003" "REQ-29274-8.49-005" "REQ-29274-8.49-007"]
def fCauseValue? : FCauseKind → List UInt8 → Option Nat
  | .ranap, [a, b] => some (a.toNat * 256 + b.toNat)
  | .bssgp, [a] => some a.toNat
  | .s1ap, [a] => some a.toNat
  | _, _ => none

/-- The Cause Type is meaningful for S1-AP only. -/
@[req "REQ-29274-8.49-004" "REQ-29274-8.49-006"]
def fCauseType? (k : FCauseKind) (typeNibble : Nat) : Option Nat :=
  match k with
  | .s1ap => some typeNibble
  | _ => none

/-- PLMN ID (clause 8.50), in the S1-AP digit order. -/
@[req "REQ-29274-8.50-001"]
def plmnId : IeDef := { type := 120, layout := [octets 3] }

/-- Target Identification (clause 8.51): the target type selects the layout of
the target identity (RNC, macro or home eNodeB, cell, gNodeB, ng-eNodeB,
en-gNB). -/
@[req "REQ-29274-8.51.2-001" "REQ-29274-8.51.2-003" "REQ-29274-8.51.2-006" "REQ-29274-8.51.3-002"]
def targetIdentification : IeDef :=
  let t (v : Env) := numAt v 0
  let isPlmnType (v : Env) := t v != 2 && decide (t v < 9)
  { type := 121,
    layout :=
      [uint 1,
       -- PLMN of every type but Cell Identifier
       (octets 3).when isPlmnType,
       -- RNC ID: LAC, RAC, RNC-ID and optional Extended RNC-ID
       (uint 2).when (fun v => t v == 0), (uint 1).when (fun v => t v == 0),
       (uint 2).when (fun v => t v == 0),
       -- eNodeB and ng-eNodeB identities on 3 or 4 octets
       (uint 3).when (fun v => [1, 4, 6, 7].contains (t v)),
       (uint 4).when (fun v => t v == 3),
       (uint 2).when (fun v => [1, 3, 4].contains (t v)),
       (uint 3).when (fun v => [6, 7].contains (t v)),
       -- gNodeB and en-gNB: identity length (with TAC flags), identity, TACs
       (uint 1).when (fun v => t v == 5 || t v == 8),
       (uint 4).when (fun v => t v == 5 || t v == 8),
       (uint 3).when (fun v => t v == 5),
       (uint 2).when (fun v => t v == 8 && bitAt v 9 7),
       (uint 3).when (fun v => t v == 8 && bitAt v 9 8),
       -- Cell Identifier and Extended RNC-ID
       tailOctets],
    valid := fun v => decide (t v < 9) }

/-- Number of bits of a gNodeB or en-gNB identity (bits 1 to 6 of octet 9). -/
def gnbIdLength (octet9 : Nat) : Nat := octet9 % 64

/-- A gNodeB identity has 22 to 32 bits. -/
def gnbIdValid (octet9 id : Nat) : Bool :=
  decide (22 ≤ gnbIdLength octet9) && decide (gnbIdLength octet9 ≤ 32) &&
    decide (id < 2 ^ gnbIdLength octet9)

/-- Packet Flow ID (clause 8.53). -/
@[req "REQ-29274-8.53-001"]
def packetFlowId : IeDef := { type := 123, layout := [flags 0x0F, tailOctets] }

/-- RAB Context (clause 8.54): indication flags and NSAPI, then GTP-U and PDCP
sequence numbers. -/
@[req "REQ-29274-8.54-001" "REQ-29274-8.54-003"]
def rabContext : IeDef := { type := 124, layout := [flags, uint 2, uint 2, uint 2, uint 2] }

/-- Sequence numbers not received from the source RNC are flagged and set to
zero. -/
def rabSequenceOk (flagOctet field bit : Nat) : Bool := !flagOctet.testBit (bit - 1) || field == 0

/-- Source RNC PDCP context info (clause 8.55): an RRC container. -/
def sourceRncPdcpContextInfo : IeDef := { type := 125, layout := [tailOctets] }

/-- Port Number (clause 8.56). -/
def portNumber : IeDef := { type := 126, layout := [uint 2] }

/-- APN Restriction (clause 8.57). -/
def apnRestriction : IeDef := { type := 127, layout := [uint 1] }

/-- Selection Mode (clause 8.58); the value 3 is read as 2. -/
def selectionMode : IeDef := { type := 128, layout := [flags 0x03] }

/-- Selection mode after the "shall not be sent" value is mapped. -/
@[req "REQ-29274-8.58-001"]
def selectionModeValue (v : Nat) : Nat := if v % 4 = 3 then 2 else v % 4

/-- Source Identification (clause 8.59): target cell identity, source type and
source identity. The value 2 is no longer used. -/
def sourceIdentification : IeDef :=
  { type := 129, layout := [octets 8, uint 1, tailOctets],
    valid := fun v => decide (numAt v 1 < 2) }

/-- Change Reporting Action (clause 8.61). -/
def changeReportingAction : IeDef :=
  { type := 131, layout := [uint 1], valid := fun v => decide (numAt v 0 ≤ 8) }

/-- FQ-CSID (clause 8.62): Node-ID type and number of CSIDs, the node id (4 or
16 octets), then the CSIDs. -/
def fqCsid : IeDef :=
  { type := 132,
    layout := [flags, (octets 4).when (fun v => numAt v 0 / 16 != 1),
               (octets 16).when (fun v => numAt v 0 / 16 == 1), tailOctets],
    valid := fun v => decide (numAt v 0 / 16 < 3) &&
      (bytesAt v 3).length == 2 * (numAt v 0 % 16) }

/-- Channel needed (clause 8.63), TS 44.018 value. -/
@[req "REQ-29274-8.63-001"]
def channelNeeded : IeDef := { type := 133, layout := [tailOctets] }

/-- eMLPP Priority (clause 8.64), TS 48.008 value. -/
@[req "REQ-29274-8.64-001"]
def emlppPriority : IeDef := { type := 134, layout := [tailOctets] }

/-- Node Type (clause 8.65): MME or SGSN. -/
def nodeType : IeDef :=
  { type := 135, layout := [uint 1], valid := fun v => decide (numAt v 0 < 2) }

/-- FQDN (clause 8.66), DNS label encoding without the trailing zero octet. -/
def fqdn : IeDef := { type := 136, layout := [tailOctets] }

/-- Private Extension (clause 8.67): enterprise number and proprietary value. -/
def privateExtension : IeDef := { type := 255, layout := [uint 2, tailOctets] }

/-- Transaction Identifier (clause 8.68). -/
def transactionIdentifier : IeDef := { type := 137, layout := [tailOctets] }

/-- MBMS Session Duration (clause 8.69). -/
def mbmsSessionDuration : IeDef := { type := 138, layout := [octets 3] }

/-- MBMS Service Area (clause 8.70). -/
def mbmsServiceArea : IeDef := { type := 139, layout := [tailOctets] }

/-- MBMS Session Identifier (clause 8.71). -/
def mbmsSessionIdentifier : IeDef := { type := 140, layout := [uint 1] }

/-- MBMS Flow Identifier (clause 8.72). -/
def mbmsFlowIdentifier : IeDef := { type := 141, layout := [uint 2] }

/-- MBMS IP Multicast Distribution (clause 8.73): C-TEID, then distribution and
source addresses each preceded by an address type and length octet (0x04 for
IPv4, 0x50 for IPv6), then the header compression indicator. -/
def mbmsIpMulticastDistribution : IeDef :=
  let ok (o : Nat) := o == 0x04 || o == 0x50
  { type := 142,
    layout :=
      [uint 4,
       uint 1, (octets 4).when (fun v => numAt v 1 == 0x04),
       (octets 16).when (fun v => numAt v 1 == 0x50),
       uint 1, (octets 4).when (fun v => numAt v 4 == 0x04),
       (octets 16).when (fun v => numAt v 4 == 0x50),
       uint 1],
    valid := fun v => ok (numAt v 1) && ok (numAt v 4) && decide (numAt v 7 < 2) }

/-- MBMS Distribution Acknowledge (clause 8.74). -/
def mbmsDistributionAcknowledge : IeDef := { type := 143, layout := [flags 0x03] }

/-- RFSP Index (clause 8.77), 1 to 256. -/
def rfspIndex : IeDef :=
  { type := 144, layout := [uint 2],
    valid := fun v => decide (0 < numAt v 0) && decide (numAt v 0 ≤ 256) }

/-- User CSG Information (clause 8.75): PLMN, CSG identity, access mode and
membership flags. -/
@[req "REQ-29274-8.75-001"]
def userCsgInformation : IeDef := { type := 145, layout := [octets 3, uint 4, flags 0xC3] }

/-- CSG Information Reporting Action (clause 8.76). -/
def csgInformationReportingAction : IeDef := { type := 146, layout := [flags 0x07] }

/-- CSG ID (clause 8.78), 27 bits. -/
@[req "REQ-29274-8.78-001"]
def csgId : IeDef :=
  { type := 147, layout := [uint 4], valid := fun v => decide (numAt v 0 < 2 ^ 27) }

/-- CSG Membership Indication (clause 8.79). -/
def csgMembershipIndication : IeDef := { type := 148, layout := [flags 0x01] }

/-- Service indicator (clause 8.80): CS call or SMS. -/
def serviceIndicator : IeDef :=
  { type := 149, layout := [uint 1], valid := fun v => numAt v 0 == 1 || numAt v 0 == 2 }

/-- Detach Type (clause 8.81): PS or combined. -/
def detachType : IeDef :=
  { type := 150, layout := [uint 1], valid := fun v => numAt v 0 == 1 || numAt v 0 == 2 }

/-- Local Distinguished Name (clause 8.82): 1 to 400 ASCII characters. -/
def localDistinguishedName : IeDef :=
  { type := 151, layout := [tailOctets],
    valid := fun v => decide (0 < (bytesAt v 0).length) && decide ((bytesAt v 0).length ≤ 400)
      && (bytesAt v 0).all (·.toNat < 128) }

#guard targetIdentification.wf
  [some (.num 5), some (.bytes [1, 2, 3]), none, none, none, none, none, none, none,
   some (.num 24), some (.num 7), some (.num 9), none, none, some (.bytes [])]
#guard fqCsid.wf [some (.num 0x02), some (.bytes [10, 0, 0, 1]), none, some (.bytes [0, 1, 0, 2])]

end FiveGLean.TS29274.Ie
