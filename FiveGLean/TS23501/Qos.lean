/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS23501.Session

/-!
# TS 23.501: 5G QoS model and parameters (clauses 5.7.1 and 5.7.2)

Computable model of the 5G QoS architecture and parameters from TS 23.501
clauses 5.7.1 and 5.7.2 (packet J8-w):

* Clause 5.7.1: QoS Flows, QFI, QoS Profile, Alternative QoS Profiles,
  control options (1a/1b/2), QoS rules, packet filters, UL/DL classification
  by precedence, reflective QoS indication, AMBR/MFBR and UE-Slice-MBR
  enforcement, and home-routed roaming QoS constraints.
* Clause 5.7.2: 5QI, ARP (priority, pre-emption capability/vulnerability),
  RQA, notification control (with and without Alternative QoS Profiles,
  including handover and establishment/modification), flow bit rates,
  aggregate bit rates, default values, and maximum packet loss rate.

Proved properties include:

* each packet maps to at most one QoS flow (and matches the first winning rule
  in increasing precedence order);
* a default QoS rule that allows all packets matches every packet and guarantees
  UL classification succeeds;
* every well-formed GBR QoS profile satisfies `GFBR <= MFBR` in both UL and DL;
* rate shaping, UE-AMBR, UE-Slice-MBR, ARP pre-emption, control option, and
  notification direction invariants.

Waivers: `FiveGLean/TS23501/WaiversQos.md`.
-/

namespace FiveGLean.TS23501.QosModel

open FiveGLean.Spec FiveGLean.TS23501

/-! ## Basic QoS types and identifiers (5.7.1.1, 5.7.2.1, 5.7.2.5) -/

/-- Resource type of a 5G QoS Flow. -/
inductive QosResourceType where
  | nonGbr
  | gbr
  | delayCriticalGbr
  deriving DecidableEq, Repr

/-- Direction of a user-plane flow or QoS measurement. -/
inductive QosDirection where
  | ul
  | dl
  deriving DecidableEq, Repr

/-- Origin of a 5QI value. -/
inductive QosFiveQiKind where
  | standardized
  | preConfigured
  | dynamicallyAssigned
  deriving DecidableEq, Repr

/-- Standardized Non-GBR 5QI values from Table 5.7.4-1 (Release 19). -/
def qosStandardizedNonGbr5Qis : List Nat := [5, 6, 7, 8, 9, 10, 69, 70, 79, 80]

/-- A 5G QoS Identifier (5QI) with its kind and resource class. -/
@[req "REQ-23501-5.7.1.3-005"]
structure QosFiveQi where
  /-- Scalar 5QI value. -/
  value : Nat
  /-- Whether the 5QI is standardized, pre-configured, or dynamically assigned. -/
  kind : QosFiveQiKind
  /-- Whether the 5QI corresponds to a Non-GBR resource type. -/
  isNonGbr : Bool
  /-- Whether the 5QI corresponds to the Delay-critical GBR resource type. -/
  isDelayCritical : Bool := false
  deriving DecidableEq, Repr

/-- Whether a 5QI is a standardized Non-GBR 5QI. -/
def QosFiveQi.isStandardizedNonGbr (q : QosFiveQi) : Bool :=
  q.kind == .standardized && q.isNonGbr && qosStandardizedNonGbr5Qis.contains q.value

/-- Explicit 5G QoS characteristics (clause 5.7.3). -/
structure QosCharacteristics where
  /-- Resource type. -/
  resourceType : QosResourceType
  /-- 5QI priority level. -/
  priorityLevel : Nat
  /-- Packet Delay Budget (ms). -/
  pdb : Nat
  /-- Packet Error Rate (abstract scale). -/
  per : Nat
  /-- Averaging window (ms). -/
  averagingWindow : Nat
  /-- Optional Maximum Data Burst Volume (bytes, for Delay-critical GBR). -/
  mdbv : Option Nat := none
  deriving DecidableEq, Repr

/-- Flow bit rates (GFBR and MFBR) in UL and DL for a GBR QoS Flow. -/
structure QosFlowBitRates where
  /-- Guaranteed Flow Bit Rate in UL. -/
  gfbrUl : Nat
  /-- Guaranteed Flow Bit Rate in DL. -/
  gfbrDl : Nat
  /-- Maximum Flow Bit Rate in UL. -/
  mfbrUl : Nat
  /-- Maximum Flow Bit Rate in DL. -/
  mfbrDl : Nat
  deriving DecidableEq, Repr

/-- Well-formedness of GBR flow bit rates: GFBR does not exceed MFBR in either direction. -/
def QosFlowBitRates.wf (br : QosFlowBitRates) : Bool :=
  br.gfbrUl ≤ br.mfbrUl && br.gfbrDl ≤ br.mfbrDl

/-- Maximum Packet Loss Rate in UL and DL (clause 5.7.2.8). -/
structure QosMaxPacketLossRate where
  /-- Optional UL maximum packet loss rate. -/
  ul : Option Nat := none
  /-- Optional DL maximum packet loss rate. -/
  dl : Option Nat := none
  deriving DecidableEq, Repr

/-- PDU Set QoS parameters PSDB and PSER in UL and DL (clause 5.7.7). -/
structure QosPduSetParams where
  /-- Optional UL PDU Set Delay Budget. -/
  psdbUl : Option Nat := none
  /-- Optional DL PDU Set Delay Budget. -/
  psdbDl : Option Nat := none
  /-- Optional UL PDU Set Error Rate. -/
  pserUl : Option Nat := none
  /-- Optional DL PDU Set Error Rate. -/
  pserDl : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether UL PSDB/PSER are present. -/
def QosPduSetParams.hasUl (ps : QosPduSetParams) : Bool :=
  ps.psdbUl.isSome && ps.pserUl.isSome

/-- Whether DL PSDB/PSER are present. -/
def QosPduSetParams.hasDl (ps : QosPduSetParams) : Bool :=
  ps.psdbDl.isSome && ps.pserDl.isSome

/-- Whether two optional PDU Set QoS parameter sets carry PSDB/PSER in the same directions. -/
def qosPduSetPresenceMatches (base alt : Option QosPduSetParams) : Bool :=
  match base, alt with
  | none, none => true
  | some b, some a => b.hasUl == a.hasUl && b.hasDl == a.hasDl
  | none, some a => !a.hasUl && !a.hasDl
  | some b, none => !b.hasUl && !b.hasDl

/-! ## Allocation and Retention Priority (clause 5.7.2.2) -/

/-- Binary flag for ARP pre-emption capability and vulnerability. -/
@[req "REQ-23501-5.7.2.2-007"]
inductive QosArpFlag where
  | enabled
  | disabled
  deriving DecidableEq, Repr

/-- Allocation and Retention Priority (ARP) parameter. -/
@[req "REQ-23501-5.7.2.2-001" "REQ-23501-5.7.2.2-002" "REQ-23501-5.7.2.2-007"]
structure QosArp where
  /-- Priority level in 1..15 (1 is highest priority). -/
  priorityLevel : Nat
  /-- Whether this QoS Flow can pre-empt lower-priority flows. -/
  preEmptionCapability : QosArpFlag
  /-- Whether this QoS Flow can be pre-empted by higher-priority flows. -/
  preEmptionVulnerability : QosArpFlag
  deriving DecidableEq, Repr

/-- Well-formedness of an ARP priority level (range 1 to 15). -/
def QosArp.wf (a : QosArp) : Bool :=
  1 ≤ a.priorityLevel && a.priorityLevel ≤ 15

/-- Priority levels 1–8 are reserved for services authorized by the serving network. -/
@[req "REQ-23501-5.7.2.2-003"]
def QosArp.isServingNetworkAuthorized (a : QosArp) : Bool :=
  1 ≤ a.priorityLevel && a.priorityLevel ≤ 8

/-- Priority levels 9–15 may be assigned to services authorized by the home network. -/
@[req "REQ-23501-5.7.2.2-004"]
def QosArp.isHomeNetworkAuthorized (a : QosArp) : Bool :=
  9 ≤ a.priorityLevel && a.priorityLevel ≤ 15

/-- Whether an incoming QoS Flow with ARP `incoming` may pre-empt an existing flow
with ARP `existing` during resource limitations. -/
@[req "REQ-23501-5.7.2.2-002" "REQ-23501-5.7.2.2-005" "REQ-23501-5.7.2.2-006"]
def QosArp.canPreEmpt (incoming existing : QosArp) : Bool :=
  incoming.preEmptionCapability == .enabled &&
  existing.preEmptionVulnerability == .enabled &&
  incoming.priorityLevel < existing.priorityLevel

/-- Admission check under resource limitations: accept when resources suffice or
when the incoming flow can pre-empt an existing flow. -/
@[req "REQ-23501-5.7.2.2-001"]
def qosArpAdmit (resourcesAvailable : Bool) (incoming : QosArp) (existing : List QosArp) : Bool :=
  resourcesAvailable || existing.any (fun e => incoming.canPreEmpt e)

/-- Recommended pre-emption vulnerability setting for the default QoS rule's flow. -/
@[req "REQ-23501-5.7.2.2-008"]
def QosArp.defaultFlowSafe (a : QosArp) : Bool :=
  a.preEmptionVulnerability == .disabled

/-! ## Reflective QoS Attribute (clause 5.7.2.3) -/

/-- Reflective QoS Attribute (RQA) signalled optionally on N2. -/
@[req "REQ-23501-5.7.2.3-001"]
structure QosRqa where
  /-- Whether RQA is signalled to NG-RAN on N2 for this QoS Flow. -/
  signalled : Bool
  /-- Context event at which RQA may be signalled (context setup, flow est./mod.). -/
  contextOrFlowEvent : Bool := true
  deriving DecidableEq, Repr

/-! ## QFI and QoS Flow Control Options (clauses 5.7.1.1 and 5.7.1.3) -/

/-- QoS Flow Identifier (QFI) with its assignment mode. -/
@[req "REQ-23501-5.7.1.1-001" "REQ-23501-5.7.1.1-003"]
structure QosQfi where
  /-- 6-bit QFI value (0..63). -/
  val : Nat
  /-- True if dynamically assigned; false if derived from the 5QI value. -/
  isDynamic : Bool
  deriving DecidableEq, Repr

/-- Well-formedness of a QFI (value strictly less than 64). -/
def QosQfi.wf (q : QosQfi) : Bool :=
  q.val < 64

/-- QFI is required for every PDU Session Type. -/
@[req "REQ-23501-5.7.1.1-001"]
def qosQfiRequiredForPduType (_pduType : PduType) (q : Option QosQfi) : Bool :=
  match q with
  | some qfi => qfi.wf
  | none => false

/-- All QFIs within a PDU Session are pairwise distinct. -/
@[req "REQ-23501-5.7.1.1-002"]
def qosQfisUniqueInSession (qfis : List Nat) : Bool :=
  qfis.Nodup

/-- How a QoS Flow may be created/configured in the 5GS. -/
@[req "REQ-23501-5.7.1.1-004"]
inductive QosFlowSource where
  | preconfigured
  | pduSessionEstablishment
  | pduSessionModification
  deriving DecidableEq, Repr

/-- The three control options for QoS Flows in clause 5.7.1.3. -/
inductive QosFlowControlOption where
  /-- Option 1a: 5QI used as QFI, default ARP pre-configured in AN. -/
  | opt1a
  /-- Option 1b: 5QI used as QFI, ARP and QFI sent over N2. -/
  | opt1b
  /-- Option 2: dynamically assigned QFI, QoS profile and QFI sent over N2. -/
  | opt2
  deriving DecidableEq, Repr

/-- Eligibility for Option 1 (5QI value reused as QFI). -/
@[req "REQ-23501-5.7.1.1-003" "REQ-23501-5.7.1.3-001" "REQ-23501-5.7.1.3-004"]
def qosCanUseFiveQiAsQfi (fiveQi : QosFiveQi) : Bool :=
  fiveQi.isNonGbr &&
  (fiveQi.kind == .standardized || fiveQi.kind == .preConfigured) &&
  fiveQi.value < 64

/-- Whether a QFI assignment satisfies clauses 5.7.1.1 and 5.7.1.3. -/
@[req "REQ-23501-5.7.1.3-001" "REQ-23501-5.7.1.3-004"]
def qosQfiAssignmentValid (fiveQi : QosFiveQi) (q : QosQfi) : Bool :=
  q.wf && (if q.isDynamic then true else qosCanUseFiveQiAsQfi fiveQi && q.val == fiveQi.value)

/-- Which control options are allowed for a given access type. -/
@[req "REQ-23501-5.7.1.3-007" "REQ-23501-5.7.1.3-008"]
def qosControlOptionAllowed (access : AccessType) (opt : QosFlowControlOption) : Bool :=
  match access, opt with
  | .threeGpp, .opt1a => false
  | .threeGpp, .opt1b => true
  | .threeGpp, .opt2 => true
  | .nonThreeGpp, _ => true

/-- N2 signalling check for a QoS Flow control option. -/
@[req "REQ-23501-5.7.1.3-002" "REQ-23501-5.7.1.3-003" "REQ-23501-5.7.1.3-006"]
structure QosN2ControlInfo where
  /-- Whether a default ARP is pre-configured in the AN. -/
  defaultArpPreconfigured : Bool
  /-- Whether ARP is sent over N2. -/
  arpSentN2 : Bool
  /-- Whether QFI is sent over N2. -/
  qfiSentN2 : Bool
  /-- Whether the QoS profile is sent over N2. -/
  profileSentN2 : Bool
  deriving DecidableEq, Repr

/-- Whether N2 signalling satisfies the selected control option (clause 5.7.1.3). -/
@[req "REQ-23501-5.7.1.3-002" "REQ-23501-5.7.1.3-003" "REQ-23501-5.7.1.3-006"]
def qosN2ControlValid (opt : QosFlowControlOption) (info : QosN2ControlInfo) : Bool :=
  match opt with
  | .opt1a => info.defaultArpPreconfigured
  | .opt1b => info.arpSentN2 && info.qfiSentN2
  | .opt2 => info.profileSentN2 && info.qfiSentN2

/-! ## QoS Profile and Alternative QoS Profiles (clause 5.7.1.2) -/

/-- QoS Profile sent to (R)AN for a QoS Flow. -/
@[req "REQ-23501-5.7.1.2-002" "REQ-23501-5.7.1.2-003" "REQ-23501-5.7.1.2-004"]
structure QosProfile where
  /-- Mandatory 5G QoS Identifier (5QI). -/
  fiveQi : QosFiveQi
  /-- Mandatory Allocation and Retention Priority (ARP). -/
  arp : QosArp
  /-- Optional PDU Set QoS parameters (clause 5.7.7). -/
  pduSetParams : Option QosPduSetParams := none
  /-- Optional Reflective QoS Attribute (Non-GBR QoS Flows only). -/
  rqa : Option QosRqa := none
  /-- Mandatory UL/DL GFBR and MFBR for GBR QoS Flows only. -/
  flowBitRates : Option QosFlowBitRates := none
  /-- Optional Notification control flag (GBR QoS Flows only). -/
  notificationControl : Bool := false
  /-- Optional UL/DL Maximum Packet Loss Rate (GBR QoS Flows only). -/
  maxPacketLossRate : Option QosMaxPacketLossRate := none
  /-- Optional signalled 5G QoS characteristics. -/
  signalledCharacteristics : Option QosCharacteristics := none
  deriving DecidableEq, Repr

/-- Whether a QoS Profile represents a GBR QoS Flow. -/
@[req "REQ-23501-5.7.1.2-001"]
def QosProfile.isGbr (p : QosProfile) : Bool :=
  !p.fiveQi.isNonGbr

/-- Optional PDU Set QoS parameters included in a QoS Profile. -/
@[req "REQ-23501-5.7.1.2-005" "REQ-23501-5.7.1.2-006"]
def QosProfile.pduSetInfo (p : QosProfile) : Option QosPduSetParams :=
  p.pduSetParams

/-- RQA may only be included in a Non-GBR QoS Profile. -/
@[req "REQ-23501-5.7.1.2-007" "REQ-23501-5.7.1.2-008"]
def QosProfile.nonGbrRqaOk (p : QosProfile) : Bool :=
  !p.isGbr || p.rqa.isNone

/-- UL/DL GFBR and MFBR are mandatory for GBR profiles and absent for Non-GBR profiles. -/
@[req "REQ-23501-5.7.1.2-009" "REQ-23501-5.7.1.2-010" "REQ-23501-5.7.1.2-011"]
def QosProfile.gbrRatesOk (p : QosProfile) : Bool :=
  if p.isGbr then
    match p.flowBitRates with
    | some br => br.wf
    | none => false
  else
    p.flowBitRates.isNone

/-- Notification control and MPLR are permitted only for GBR QoS Profiles. -/
@[req "REQ-23501-5.7.1.2-012" "REQ-23501-5.7.1.2-013" "REQ-23501-5.7.1.2-014"]
def QosProfile.gbrOptionalParamsOk (p : QosProfile) : Bool :=
  p.isGbr || (!p.notificationControl && p.maxPacketLossRate.isNone)

/-- Whether signalled 5G QoS characteristics accompany the QoS Profile. -/
@[req "REQ-23501-5.7.1.2-015"]
def QosProfile.hasSignalledChars (p : QosProfile) : Bool :=
  p.signalledCharacteristics.isSome

/-- Structural well-formedness of a QoS Profile per clause 5.7.1.2. -/
@[req "REQ-23501-5.7.1.2-001"]
def QosProfile.wf (p : QosProfile) : Bool :=
  p.arp.wf && p.nonGbrRqaOk && p.gbrRatesOk && p.gbrOptionalParamsOk

/-- An Alternative QoS Profile for a GBR QoS Flow with Notification control enabled. -/
@[req "REQ-23501-5.7.1.2-019"]
structure QosAltProfile where
  /-- Identifier referenced in notifications to the SMF. -/
  ref : Nat
  /-- Alternative Packet Delay Budget (ms). -/
  pdb : Nat
  /-- Alternative Packet Error Rate. -/
  per : Nat
  /-- Alternative Averaging Window (ms). -/
  averagingWindow : Nat
  /-- Alternative UL GFBR. -/
  gfbrUl : Nat
  /-- Alternative DL GFBR. -/
  gfbrDl : Nat
  /-- Optional MDBV override (for Delay-critical GBR flows). -/
  mdbv : Option Nat := none
  /-- Optional PDU Set QoS parameters matching the primary profile's directions. -/
  pduSetParams : Option QosPduSetParams := none
  deriving DecidableEq, Repr

/-- Whether an Alternative QoS Profile satisfies the PSDB/PSER presence rule of 5.7.1.2a. -/
@[req "REQ-23501-5.7.1.2-018"]
def QosAltProfile.consistentWith (p : QosProfile) (alt : QosAltProfile) : Bool :=
  qosPduSetPresenceMatches p.pduSetParams alt.pduSetParams &&
  (alt.mdbv.isNone || p.fiveQi.isDelayCritical)

/-- SMF provides a prioritized list of Alternative QoS Profile(s) when the PCC rule carries it. -/
@[req "REQ-23501-5.7.1.2-016"]
def qosProvideAltProfiles (pccHasAlt : Bool) (alts : List QosAltProfile) :
    Option (List QosAltProfile) :=
  if pccHasAlt then some alts else none

/-- NG-RAN replaces any previously stored list when a new list is provided by the SMF. -/
@[req "REQ-23501-5.7.1.2-017"]
def qosUpdateAltProfiles (stored : List QosAltProfile) (incoming : Option (List QosAltProfile)) :
    List QosAltProfile :=
  match incoming with
  | some newList => newList
  | none => stored

/-- Metrics currently fulfilled (or achievable) by the NG-RAN for a GBR QoS Flow. -/
structure QosFulfilledMetrics where
  /-- Fulfilled UL GFBR. -/
  gfbrUl : Nat
  /-- Fulfilled DL GFBR. -/
  gfbrDl : Nat
  /-- Fulfilled UL PDB. -/
  pdbUl : Nat
  /-- Fulfilled DL PDB. -/
  pdbDl : Nat
  /-- Fulfilled UL PER. -/
  perUl : Nat
  /-- Fulfilled DL PER. -/
  perDl : Nat
  /-- Whether UL PDU Set based QoS handling (PSDB/PSER) is active. -/
  pduSetAppliedUl : Bool := false
  /-- Whether DL PDU Set based QoS handling (PSDB/PSER) is active. -/
  pduSetAppliedDl : Bool := false
  /-- Optional fulfilled UL PSDB. -/
  psdbUl : Option Nat := none
  /-- Optional fulfilled DL PSDB. -/
  psdbDl : Option Nat := none
  /-- Optional fulfilled UL PSER. -/
  pserUl : Option Nat := none
  /-- Optional fulfilled DL PSER. -/
  pserDl : Option Nat := none
  /-- Optional fulfilled MDBV. -/
  mdbv : Option Nat := none
  deriving DecidableEq, Repr

/-- Whether fulfilled metrics satisfy a target PDB/PER (or PSDB/PSER when PDU Set QoS applies). -/
def qosDirDelayErrorOk (pdb per : Nat) (psdbOpt pserOpt : Option Nat) (usePduSet : Bool)
    (actualPdb actualPer : Nat) (actualPsdbOpt actualPserOpt : Option Nat) : Bool :=
  if usePduSet then
    match psdbOpt, pserOpt, actualPsdbOpt, actualPserOpt with
    | some tPsdb, some tPser, some aPsdb, some aPser => aPsdb ≤ tPsdb && aPser ≤ tPser
    | _, _, _, _ => false
  else
    actualPdb ≤ pdb && actualPer ≤ per

/-- Whether fulfilled metrics satisfy an Alternative QoS Profile, applying any optional
parameter (such as MDBV) present in the alternative profile instead of the primary profile. -/
@[req "REQ-23501-5.7.1.2-020"]
def qosAltMatches (alt : QosAltProfile) (base : QosCharacteristics)
    (m : QosFulfilledMetrics) : Bool :=
  let ulOk := m.gfbrUl ≥ alt.gfbrUl &&
    qosDirDelayErrorOk alt.pdb alt.per
      (alt.pduSetParams.bind (·.psdbUl)) (alt.pduSetParams.bind (·.pserUl))
      m.pduSetAppliedUl m.pdbUl m.perUl m.psdbUl m.pserUl
  let dlOk := m.gfbrDl ≥ alt.gfbrDl &&
    qosDirDelayErrorOk alt.pdb alt.per
      (alt.pduSetParams.bind (·.psdbDl)) (alt.pduSetParams.bind (·.pserDl))
      m.pduSetAppliedDl m.pdbDl m.perDl m.psdbDl m.pserDl
  let effMdbv := alt.mdbv.orElse (fun _ => base.mdbv)
  let mdbvOk :=
    match effMdbv, m.mdbv with
    | some target, some actual => actual ≥ target
    | some _, none => false
    | none, _ => true
  ulOk && dlOk && mdbvOk

/-- Return the reference of the highest-priority matching Alternative QoS Profile, if any. -/
@[req "REQ-23501-5.7.1.2-021" "REQ-23501-5.7.2.4.1-017" "REQ-23501-5.7.2.4.1-018"]
def qosFindBestAlt (alts : List QosAltProfile) (base : QosCharacteristics)
    (m : QosFulfilledMetrics) : Option Nat :=
  match alts.find? (fun a => qosAltMatches a base m) with
  | some a => some a.ref
  | none => none

/-- A QoS Flow within a PDU Session. -/
structure QosFlow where
  /-- Unique QFI within the PDU Session. -/
  qfi : QosQfi
  /-- QoS Profile of the flow. -/
  profile : QosProfile
  /-- Prioritized list of Alternative QoS Profiles. -/
  altProfiles : List QosAltProfile := []
  /-- How the flow was created. -/
  source : QosFlowSource := .pduSessionEstablishment
  /-- Whether this flow is associated with the default QoS rule. -/
  isDefault : Bool := false
  deriving DecidableEq, Repr

/-- Recommendation that the default QoS rule's QoS Flow should be Non-GBR. -/
@[req "REQ-23501-5.7.1.1-005"]
def QosFlow.defaultShouldBeNonGbr (f : QosFlow) : Bool :=
  !f.isDefault || !f.profile.isGbr

/-! ## QoS Rules, PDRs, Classification and Binding (5.7.1.4–5.7.1.7, 5.7.1.9) -/

/-- Abstract user-plane packet fields used for QoS rule and PDR classification. -/
structure QosPacket where
  /-- Protocol number (e.g. TCP=6, UDP=17). -/
  proto : Nat
  /-- Source port. -/
  srcPort : Nat
  /-- Destination port. -/
  dstPort : Nat
  /-- VLAN tag (0 if untagged). -/
  vlanTag : Nat := 0
  deriving DecidableEq, Repr

/-- A single packet filter inside a Packet Filter Set. -/
structure QosPacketFilter where
  /-- Filter identifier. -/
  id : Nat
  /-- Wildcard flag: matches every packet. -/
  matchAll : Bool := false
  /-- Optional protocol match. -/
  proto : Option Nat := none
  /-- Optional source port match. -/
  srcPort : Option Nat := none
  /-- Optional destination port match. -/
  dstPort : Option Nat := none
  /-- Optional VLAN tag match. -/
  vlanTag : Option Nat := none
  deriving DecidableEq, Repr

/-- Computable packet filter matching predicate. -/
def QosPacketFilter.matches (f : QosPacketFilter) (pkt : QosPacket) : Bool :=
  if f.matchAll then true
  else
    (f.proto.all (· == pkt.proto)) &&
    (f.srcPort.all (· == pkt.srcPort)) &&
    (f.dstPort.all (· == pkt.dstPort)) &&
    (f.vlanTag.all (· == pkt.vlanTag))

/-- Origin of a QoS rule held by the UE. -/
@[req "REQ-23501-5.7.1.4-001"]
inductive QosRuleOrigin where
  | signalled
  | preconfigured
  | reflective
  deriving DecidableEq, Repr

/-- A QoS rule associating UL packets to a QFI. -/
@[req "REQ-23501-5.7.1.4-001"]
structure QosRule where
  /-- Rule identifier (unique within PDU Session for signalled rules). -/
  ruleId : Nat
  /-- Associated QoS Flow Identifier (QFI). -/
  qfi : Nat
  /-- Precedence value (smaller values are evaluated first). -/
  precedence : Nat
  /-- Packet Filter Set. -/
  filters : List QosPacketFilter
  /-- Whether this is the default QoS rule of the PDU Session. -/
  isDefault : Bool := false
  /-- How the UE obtained this rule. -/
  origin : QosRuleOrigin := .signalled
  deriving DecidableEq, Repr

/-- Whether a QoS rule allows all UL packets for the given PDU Session type. -/
def QosRule.allowsAll (pduType : PduType) (r : QosRule) : Bool :=
  match pduType with
  | .unstructured => r.isDefault && r.filters.isEmpty
  | _ => r.filters.any (·.matchAll)

/-- Whether a QoS rule matches a UL packet under the given PDU Session type. -/
def QosRule.matches (pduType : PduType) (r : QosRule) (pkt : QosPacket) : Bool :=
  match pduType with
  | .unstructured => r.isDefault
  | _ => r.filters.any (fun f => f.matches pkt)

/-- Insert a value into a list sorted by a numeric precedence key (increasing order). -/
def qosInsertByPrec {α : Type} (key : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: qosInsertByPrec key x ys

/-- Sort a list in increasing order of precedence value. -/
@[req "REQ-23501-5.7.1.9-001"]
def qosSortByPrec {α : Type} (key : α → Nat) : List α → List α
  | [] => []
  | x :: xs => qosInsertByPrec key x (qosSortByPrec key xs)

/-- Classify an UL packet against the UE QoS rules in increasing precedence order.
Returns `none` when no rule matches (the UE discards the packet). -/
@[req "REQ-23501-5.7.1.5-004" "REQ-23501-5.7.1.9-001"]
def qosClassifyUl (pduType : PduType) (rules : List QosRule) (pkt : QosPacket) : Option Nat :=
  let sorted := qosSortByPrec (·.precedence) rules
  (sorted.find? (fun r => r.matches pduType pkt)).map (·.qfi)

/-- A DL Packet Detection Rule (PDR) installed at the UPF. -/
@[req "REQ-23501-5.7.1.6-001"]
structure QosDlPdr where
  /-- PDR identifier. -/
  pdrId : Nat
  /-- Associated QoS Flow Identifier (QFI). -/
  qfi : Nat
  /-- Precedence value (smaller values are evaluated first). -/
  precedence : Nat
  /-- DL Packet Filter Set. -/
  filters : List QosPacketFilter
  /-- Optional Reflective QoS Indication included in the N3 encapsulation header. -/
  rqi : Bool := false
  deriving DecidableEq, Repr

/-- Whether a DL PDR matches a packet. -/
def QosDlPdr.matches (p : QosDlPdr) (pkt : QosPacket) : Bool :=
  p.filters.any (fun f => f.matches pkt)

/-- Classify a DL packet against UPF DL PDRs in increasing precedence order.
Returns `some (qfi, rqi)` on a match, or `none` (the UPF discards the packet). -/
@[req "REQ-23501-5.7.1.5-003" "REQ-23501-5.7.1.6-001" "REQ-23501-5.7.1.9-001"]
def qosClassifyDl (pdrs : List QosDlPdr) (pkt : QosPacket) : Option (Nat × Bool) :=
  let sorted := qosSortByPrec (·.precedence) pdrs
  (sorted.find? (fun p => p.matches pkt)).map (fun p => (p.qfi, p.rqi))

/-- Total number of packet filters across all explicitly signalled QoS rules. -/
def qosSignalledFilterCount (rules : List QosRule) : Nat :=
  (rules.filter (fun r => r.origin == .signalled)).foldl (fun acc r => acc + r.filters.length) 0

/-- SMF ensures signalled packet filters do not exceed the UE-indicated limit. -/
@[req "REQ-23501-5.7.1.4-002"]
def qosSignalledFilterLimitOk (ueLimit : Option Nat) (rules : List QosRule) : Bool :=
  match ueLimit with
  | none => true
  | some maxFilters => qosSignalledFilterCount rules ≤ maxFilters

/-- For IP or Ethernet sessions, only the default QoS rule may allow all UL packets,
and when it does it carries the highest (numerically largest) precedence value. -/
@[req "REQ-23501-5.7.1.4-003"]
def qosRulesDefaultValid (pduType : PduType) (rules : List QosRule) : Bool :=
  if pduType == .unstructured then true
  else
    rules.all (fun r =>
      if r.allowsAll pduType then
        r.isDefault && rules.all (fun other => other.precedence ≤ r.precedence)
      else true)

/-- Reflective QoS and RQA recommendation for the default QoS rule's flow. -/
@[req "REQ-23501-5.7.1.4-004"]
def qosDefaultReflectiveRecommended (pduType : PduType) (defaultRule : QosRule)
    (reflectiveEnabled rqaSent : Bool) : Bool :=
  if defaultRule.filters.isEmpty || defaultRule.allowsAll pduType then
    !reflectiveEnabled && !rqaSent
  else true

/-- Update the flow-level bit rates of an existing QoS Flow from PCC/notification updates. -/
@[req "REQ-23501-5.7.1.5-001"]
def qosUpdateFlowBitRates (f : QosFlow) (newRates : QosFlowBitRates)
    (pcfAllowsUpdate : Bool) : QosFlow :=
  if pcfAllowsUpdate && f.profile.isGbr && newRates.wf then
    { f with profile := { f.profile with flowBitRates := some newRates } }
  else f

/-- Notification from AN to SMF when AN resources carrying a QoS Flow are released. -/
@[req "REQ-23501-5.7.1.5-002"]
structure QosAnResourceRelease where
  /-- QFI of the affected QoS Flow. -/
  qfi : Nat
  /-- Whether SMF has been notified. -/
  notifiedSmf : Bool
  deriving DecidableEq, Repr

/-! ## Notification Control and Alternative QoS Profiles (clause 5.7.2.4) -/

/-- Event state of Notification control for a GBR QoS Flow. -/
inductive QosNotifState where
  /-- Primary QoS profile is fulfilled. -/
  | fulfilled
  /-- Primary QoS profile cannot be fulfilled; optionally matches an Alternative QoS Profile. -/
  | degraded (altRef : Option Nat) (lowestUnmet : Bool)
  /-- Flow resources were released due to RLF or RAN internal congestion. -/
  | released
  deriving DecidableEq, Repr

/-- Notification message emitted by NG-RAN towards SMF. -/
@[req "REQ-23501-5.7.1.2-022"]
inductive QosNotifMessage where
  /-- "GFBR can no longer be guaranteed", with optional Alt profile ref, lowest-unmet flag,
  and optional single impacted direction. -/
  | cannotGuarantee (altRef : Option Nat) (lowestUnmet : Bool) (dir : Option QosDirection)
  /-- "GFBR can again be guaranteed". -/
  | canAgainGuarantee
  deriving DecidableEq, Repr

/-- SMF only enables Notification control when the bound PCC rule sets QNC. -/
@[req "REQ-23501-5.7.2.4.1-003"]
def qosSmfEnableNotifControl (pccQncSet : Bool) : Bool := pccQncSet

/-- Notification control applies to adaptable GBR QoS Flows. -/
@[req "REQ-23501-5.7.2.4.1-001" "REQ-23501-5.7.2.4.1-002"]
def qosNotifControlApplicable (p : QosProfile) (appAdaptable : Bool) : Bool :=
  p.isGbr && p.notificationControl && appAdaptable

/-- Compute the impacted direction field for a "cannot guarantee" notification:
present only when exactly one direction fails. -/
@[req "REQ-23501-5.7.2.4.1-013" "REQ-23501-5.7.2.4.1-014"]
def qosImpactedDir (ulOk dlOk : Bool) : Option QosDirection :=
  match ulOk, dlOk with
  | false, true => some .ul
  | true, false => some .dl
  | _, _ => none

/-- Fulfilled-state branch without Alternative QoS Profiles: notify degradation while keeping flow. -/
@[req "REQ-23501-5.7.2.4.1-004" "REQ-23501-5.7.2.4.1-005"]
def qosNotifNoAltFulfilled (ulOk dlOk : Bool) : QosNotifState × Option QosNotifMessage :=
  if ulOk && dlOk then (.fulfilled, none)
  else (.degraded none false, some (.cannotGuarantee none false (qosImpactedDir ulOk dlOk)))

/-- Degraded-state branch without Alternative QoS Profiles: notify recovery or stay degraded. -/
@[req "REQ-23501-5.7.2.4.1-006" "REQ-23501-5.7.2.4.1-008" "REQ-23501-5.7.2.4.1-009"]
def qosNotifNoAltDegraded (ulOk dlOk : Bool) : QosNotifState × Option QosNotifMessage :=
  if ulOk && dlOk then (.fulfilled, some .canAgainGuarantee)
  else (.degraded none false, none)

/-- NG-RAN notification step without Alternative QoS Profiles (clause 5.7.2.4.1a). -/
@[req "REQ-23501-5.7.2.4.1-004"]
def qosNotifStepNoAlt (notifEnabled : Bool) (state : QosNotifState)
    (ulOk dlOk forceRelease : Bool) : QosNotifState × Option QosNotifMessage :=
  if forceRelease then (.released, none)
  else if !notifEnabled then (state, none)
  else
    match state with
    | .released => (.released, none)
    | .fulfilled => qosNotifNoAltFulfilled ulOk dlOk
    | .degraded _ _ => qosNotifNoAltDegraded ulOk dlOk

/-- Select the highest-priority matching Alternative QoS Profile or report lowest unmet. -/
@[req "REQ-23501-5.7.2.4.1-016" "REQ-23501-5.7.2.4.1-017" "REQ-23501-5.7.2.4.1-018"
  "REQ-23501-5.7.2.4.1-019"]
def qosNotifWithAltSelect (alts : List QosAltProfile) (base : QosCharacteristics)
    (m : QosFulfilledMetrics) : QosNotifState × QosNotifMessage :=
  match qosFindBestAlt alts base m with
  | some ref => (.degraded (some ref) false, .cannotGuarantee (some ref) false none)
  | none => (.degraded none true, .cannotGuarantee none true none)

/-- Emit a notification only when the fulfilled Alternative QoS state changes. -/
@[req "REQ-23501-5.7.2.4.1-020" "REQ-23501-5.7.2.4.1-021"]
def qosNotifWithAltChanged (prev : QosNotifState) (candidate : QosNotifState × QosNotifMessage) :
    QosNotifState × Option QosNotifMessage :=
  if candidate.1 == prev then (prev, none) else (candidate.1, some candidate.2)

/-- NG-RAN notification step with Alternative QoS Profiles (clause 5.7.2.4.1b). -/
@[req "REQ-23501-5.7.1.2-021" "REQ-23501-5.7.1.2-022" "REQ-23501-5.7.2.4.1-015"]
def qosNotifStepWithAlt (notifEnabled : Bool) (alts : List QosAltProfile)
    (base : QosCharacteristics) (m : QosFulfilledMetrics)
    (primaryOk forceRelease : Bool) (state : QosNotifState) :
    QosNotifState × Option QosNotifMessage :=
  if forceRelease then (.released, none)
  else if !notifEnabled then (state, none)
  else if state == .released then (.released, none)
  else if primaryOk then
    match state with
    | .fulfilled => (.fulfilled, none)
    | _ => (.fulfilled, some .canAgainGuarantee)
  else
    qosNotifWithAltChanged state (qosNotifWithAltSelect alts base m)

/-- SMF forwarding decision towards PCF upon receiving an NG-RAN notification. -/
@[req "REQ-23501-5.7.2.4.1-007" "REQ-23501-5.7.2.4.1-022" "REQ-23501-5.7.2.4.1-023"]
def qosSmfForwardNotif (forwardToPcf : Bool) (msg : QosNotifMessage) :
    Option QosNotifMessage :=
  if forwardToPcf then some msg else none

/-- Outcome of SMF handling a transferred QoS Flow after handover (clauses 5.7.2.4.1a, 5.7.2.4.2). -/
structure QosHandoverSmfResult where
  /-- Updated notification state tracked by SMF. -/
  newState : QosNotifState
  /-- Notification to send to PCF, if any. -/
  notifyPcf : Option QosNotifMessage
  /-- Whether SMF must inform the UE via NAS signalling about updated QoS parameters. -/
  notifyUeNas : Bool
  deriving DecidableEq, Repr

/-- SMF handling when a handed-over flow is accepted under an Alternative QoS Profile. -/
@[req "REQ-23501-5.7.2.4.2-003" "REQ-23501-5.7.2.4.2-004"]
def qosSmfOnHandoverAlt (prevState : QosNotifState) (ref : Nat) (pcfSuppressNas : Bool) :
    QosHandoverSmfResult :=
  let newState := QosNotifState.degraded (some ref) false
  let changed := newState != prevState
  { newState := newState
    notifyPcf := if changed then some (.cannotGuarantee (some ref) false none) else none
    notifyUeNas := !pcfSuppressNas }

/-- SMF handling when a handed-over flow is listed without an Alternative QoS Profile. -/
@[req "REQ-23501-5.7.2.4.1-010" "REQ-23501-5.7.2.4.1-012"
  "REQ-23501-5.7.2.4.2-005" "REQ-23501-5.7.2.4.2-006"]
def qosSmfOnHandoverPrimary (prevState : QosNotifState) (ueHasAltParams : Bool)
    (explicitDegradeWithinTimer : Bool) : QosHandoverSmfResult :=
  let notifyPcf :=
    match prevState with
    | .degraded _ _ => if explicitDegradeWithinTimer then none else some .canAgainGuarantee
    | _ => none
  { newState := if explicitDegradeWithinTimer then prevState else .fulfilled
    notifyPcf := notifyPcf
    notifyUeNas := ueHasAltParams }

/-- SMF interpretation of a transferred QoS Flow after handover. -/
@[req "REQ-23501-5.7.2.4.2-007"]
def qosSmfOnHandover (prevState : QosNotifState) (transferred : Bool)
    (altRefFromTarget : Option Nat) (ueHasAltParams : Bool) (pcfSuppressNas : Bool)
    (explicitDegradeWithinTimer : Bool) : QosHandoverSmfResult :=
  if !transferred then { newState := prevState, notifyPcf := none, notifyUeNas := false }
  else
    match altRefFromTarget with
    | some ref => qosSmfOnHandoverAlt prevState ref pcfSuppressNas
    | none => qosSmfOnHandoverPrimary prevState ueHasAltParams explicitDegradeWithinTimer

/-- Result of NG-RAN admission control with Alternative QoS Profiles (handover, est., mod.). -/
inductive QosAltAdmissionResult where
  /-- Primary QoS profile accepted. -/
  | acceptPrimary
  /-- Accepted under the referenced Alternative QoS Profile; NG-RAN treats it as notified degraded. -/
  | acceptAlt (ref : Nat) (treatedAsNotified : Bool)
  /-- Rejected because neither the primary profile nor any alternative can be fulfilled. -/
  | reject
  deriving DecidableEq, Repr

/-- NG-RAN admission decision for establishment/modification with Alternative QoS Profiles. -/
@[req "REQ-23501-5.7.2.4.3-001" "REQ-23501-5.7.2.4.3-002" "REQ-23501-5.7.2.4.3-003"
  "REQ-23501-5.7.2.4.3-004"]
def qosRanEstModAlt (primaryOk ranSupportsAlt : Bool)
    (alts : List QosAltProfile) (base : QosCharacteristics) (m : QosFulfilledMetrics) :
    QosAltAdmissionResult :=
  if primaryOk then .acceptPrimary
  else if !ranSupportsAlt || alts.isEmpty then .reject
  else
    match qosFindBestAlt alts base m with
    | some ref => .acceptAlt ref true
    | none => .reject

/-- Target NG-RAN handover admission using Alternative QoS Profiles. -/
@[req "REQ-23501-5.7.2.4.1-011" "REQ-23501-5.7.2.4.2-001" "REQ-23501-5.7.2.4.2-002"]
def qosRanHandoverAlt (primaryOk ranSupportsAlt : Bool)
    (alts : List QosAltProfile) (base : QosCharacteristics) (m : QosFulfilledMetrics) :
    QosAltAdmissionResult :=
  qosRanEstModAlt primaryOk ranSupportsAlt alts base m

/-- NG-RAN admission control check with Alternative QoS Profiles (clauses 5.7.2.4.2, 5.7.2.4.3). -/
def qosRanAdmissionWithAlt (primaryOk : Bool) (ranSupportsAlt : Bool)
    (alts : List QosAltProfile) (base : QosCharacteristics) (m : QosFulfilledMetrics) :
    QosAltAdmissionResult :=
  qosRanEstModAlt primaryOk ranSupportsAlt alts base m

/-- SMF actions after receiving an Alternative QoS Profile reference during flow est./mod. -/
@[req "REQ-23501-5.7.2.4.3-005" "REQ-23501-5.7.2.4.3-006"]
def qosSmfOnEstModAlt (altRef : Option Nat) (informPcf : Bool) (pcfSuppressNas : Bool) :
    Option Nat × Bool :=
  match altRef with
  | some ref => (if informPcf then some ref else none, !pcfSuppressNas)
  | none => (none, false)

/-! ## Flow Bit Rates, Aggregate Bit Rates and Enforcement (5.7.1.8, 5.7.1.10, 5.7.2.5, 5.7.2.6) -/

/-- Rate shaping/policing to the MFBR ceiling for a GBR QoS Flow. -/
@[req "REQ-23501-5.7.2.5-001"]
def qosShapeRate (rate mfbr : Nat) : Nat := Nat.min rate mfbr

/-- Excess bit rate above GFBR and up to MFBR receives relative priority from Priority Level. -/
@[req "REQ-23501-5.7.2.5-002"]
def qosExcessBitRatePriority (gfbr mfbr priorityLevel rate : Nat) : Option Nat :=
  if gfbr < rate && rate ≤ mfbr then some priorityLevel else none

/-- Session topology governing where Session-AMBR is enforced. -/
inductive QosSessionTopology where
  | standard
  | ulClassifier
  | multiHomed
  deriving DecidableEq, Repr

/-- Session-AMBR values in UL and DL. -/
structure QosAmbr where
  /-- UL AMBR. -/
  ul : Nat
  /-- DL AMBR. -/
  dl : Nat
  deriving DecidableEq, Repr

/-- Role of a UPF entity in a PDU Session. -/
inductive QosUpfRole where
  | anchor
  | ulClassifier
  | branchingPoint
  | n6Terminating
  deriving DecidableEq, Repr

/-- Session-AMBR enforcement for UL Classifier topology: UL/DL at UL CL, DL at each N6 UPF. -/
@[req "REQ-23501-5.7.1.8-002" "REQ-23501-5.7.1.8-003"]
def qosUpfEnforcesUlClassifier (role : QosUpfRole) (dir : QosDirection) : Bool :=
  match role, dir with
  | .ulClassifier, _ => true
  | .n6Terminating, .dl => true
  | _, _ => false

/-- Session-AMBR enforcement for multi-homed topology: UL/DL at BP, DL at each N6 UPF. -/
@[req "REQ-23501-5.7.1.8-004" "REQ-23501-5.7.1.8-005"]
def qosUpfEnforcesMultiHomed (role : QosUpfRole) (dir : QosDirection) : Bool :=
  match role, dir with
  | .branchingPoint, _ => true
  | .n6Terminating, .dl => true
  | _, _ => false

/-- Whether a UPF enforces UL and/or DL Session-AMBR (clause 5.7.1.8). -/
@[req "REQ-23501-5.7.1.8-001"]
def qosUpfEnforcesSessionAmbr (topology : QosSessionTopology) (role : QosUpfRole)
    (hasSessionAmbr : Bool) (dir : QosDirection) : Bool :=
  if !hasSessionAmbr then false
  else
    match topology with
    | .standard => role == .anchor
    | .ulClassifier => qosUpfEnforcesUlClassifier role dir
    | .multiHomed => qosUpfEnforcesMultiHomed role dir

/-- (R)AN enforces UE-AMBR in UL and DL for Non-GBR QoS Flows. -/
@[req "REQ-23501-5.7.1.8-006"]
def qosRanEnforcesUeAmbr (isNonGbr : Bool) : Bool := isNonGbr

/-- UE performs UL rate limitation for Non-GBR traffic using Session-AMBR if received. -/
@[req "REQ-23501-5.7.1.8-007"]
def qosUeEnforcesSessionAmbr (hasSessionAmbr isNonGbr : Bool) (dir : QosDirection) : Bool :=
  hasSessionAmbr && isNonGbr && dir == .ul

/-- For non-3GPP access, UE should enforce UL MFBR for GBR QoS Flows. -/
@[req "REQ-23501-5.7.1.8-008"]
def qosUeEnforcesMfbr (access : AccessType) (isGbr : Bool) (dir : QosDirection) : Bool :=
  access == .nonThreeGpp && isGbr && dir == .ul

/-- Sum of a list of natural numbers. -/
def qosSum (xs : List Nat) : Nat := xs.foldl (· + ·) 0

/-- (R)AN effective UE-AMBR: sum of Session-AMBRs of active PDU Sessions capped at AMF UE-AMBR. -/
@[req "REQ-23501-5.7.2.6-001"]
def qosComputeUeAmbr (amfUeAmbr : Nat) (activeSessionAmbrs : List Nat) : Nat :=
  Nat.min amfUeAmbr (qosSum activeSessionAmbrs)

/-- Per-UE per-slice aggregate rate parameter (UE-Slice-MBR, optional). -/
@[req "REQ-23501-5.7.2.6-002" "REQ-23501-5.7.2.6-003"]
structure QosUeSliceMbr where
  /-- S-NSSAI identifier (abstract natural number). -/
  snssai : Nat
  /-- UL/DL maximum bit rate across all flows of the slice for this UE. -/
  mbr : QosAmbr
  deriving DecidableEq, Repr

/-- NG-RAN effective UE-Slice-MBR: sum of Session-AMBRs and GBR MFBRs for active PDU Sessions
of the slice, capped at the UE-Slice-MBR received from AMF. -/
@[req "REQ-23501-5.7.2.6-004"]
def qosComputeUeSliceMbr (amfSliceMbr : Nat) (activeSessionAmbrs gbrMfbrs : List Nat) : Nat :=
  Nat.min amfSliceMbr (qosSum activeSessionAmbrs + qosSum gbrMfbrs)

/-- NG-RAN GBR admission control against UE-Slice-MBR (clause 5.7.1.10 item 1). -/
@[req "REQ-23501-5.7.1.10-001" "REQ-23501-5.7.1.10-002" "REQ-23501-5.7.1.10-003"]
def qosSliceAdmitGbr (sliceMbr : Option Nat) (admittedGfbrs : List Nat) (newGfbr : Nat) : Bool :=
  match sliceMbr with
  | none => true
  | some limit => qosSum admittedGfbrs + newGfbr ≤ limit

/-- NG-RAN aggregate rate enforcement invariant against UE-Slice-MBR (clause 5.7.1.10 item 2). -/
@[req "REQ-23501-5.7.1.10-004"]
def qosSliceAggregateOk (sliceMbr : Nat) (gbrActualRates nonGbrActualRates gbrGfbrs : List Nat) :
    Bool :=
  qosSum gbrActualRates + qosSum nonGbrActualRates ≤ sliceMbr &&
  (gbrActualRates.zip gbrGfbrs).all (fun p => p.2 ≤ p.1)

/-! ## Default Values and Home-Routed Roaming (clauses 5.7.1.11 and 5.7.2.7) -/

/-- Subscribed default 5QI must be a standardized Non-GBR 5QI. -/
@[req "REQ-23501-5.7.2.7-001"]
def qosSubscribedDefault5QiValid (q : QosFiveQi) : Bool :=
  q.isStandardizedNonGbr

/-- Effective default QoS parameters selected by SMF from subscription, PCF, or local config. -/
@[req "REQ-23501-5.7.2.7-002"]
structure QosDefaultParams where
  /-- Selected 5QI. -/
  fiveQi : QosFiveQi
  /-- Selected ARP. -/
  arp : QosArp
  /-- Optional 5QI Priority Level override. -/
  priorityLevel : Option Nat := none
  deriving DecidableEq, Repr

/-- SMF resolves default QoS parameters from UDM subscription, optional PCF override,
or local config when dynamic PCC is absent. -/
@[req "REQ-23501-5.7.2.7-002"]
def qosResolveDefaultParams (subParams : QosDefaultParams) (dynamicPcc : Bool)
    (pcfOverride localOverride : Option QosDefaultParams) : QosDefaultParams :=
  if dynamicPcc then pcfOverride.getD subParams
  else localOverride.getD subParams

/-- SMF sets ARP for non-default QoS Flows from the bound PCC rule, or local configuration
when dynamic PCC is not deployed. -/
@[req "REQ-23501-5.7.2.7-003" "REQ-23501-5.7.2.7-004"]
def qosResolveNonDefaultArp (dynamicPcc : Bool) (pccArp localArp : QosArp) : QosArp :=
  if dynamicPcc then pccArp else localArp

/-- SMF resolves Session-AMBR from subscription, PCF override, or local config. -/
@[req "REQ-23501-5.7.2.7-005"]
def qosResolveSessionAmbr (subAmbr : QosAmbr) (dynamicPcc : Bool)
    (pcfOverride localOverride : Option QosAmbr) : QosAmbr :=
  if dynamicPcc then pcfOverride.getD subAmbr
  else localOverride.getD subAmbr

/-- VPLMN QoS constraints for home-routed roaming (clause 5.7.1.11). -/
@[req "REQ-23501-5.7.1.11-003"]
structure QosRoamingConstraints where
  /-- Allowed 5QI values for the default QoS Flow. -/
  allowed5Qis : List Nat
  /-- Optional maximum 5QI priority level. -/
  maxPriorityLevel : Option Nat := none
  /-- Optional maximum ARP priority level. -/
  maxArpPriority : Option Nat := none
  /-- Optional highest Session-AMBR accepted by the VPLMN. -/
  maxSessionAmbr : Option QosAmbr := none
  deriving DecidableEq, Repr

/-- Possible V-SMF policy actions for home-routed roaming QoS constraints. -/
@[req "REQ-23501-5.7.1.11-001" "REQ-23501-5.7.1.11-002"]
inductive QosRoamingAction where
  | accept
  | acceptTemporarily
  | downgrade
  | overrideImsArp (localArp : QosArp)
  | rejectFlow
  | rejectSession
  | releaseSession
  deriving DecidableEq, Repr

/-- Validate default QoS parameters and Session-AMBR against VPLMN roaming constraints. -/
@[req "REQ-23501-5.7.1.11-001" "REQ-23501-5.7.1.11-005"]
def qosCheckRoamingConstraints (c : QosRoamingConstraints) (d : QosDefaultParams)
    (ambr : QosAmbr) : Bool :=
  c.allowed5Qis.contains d.fiveQi.value &&
  (match c.maxPriorityLevel, d.priorityLevel with
   | some maxP, some p => p ≤ maxP
   | _, _ => true) &&
  (c.maxArpPriority.all (fun maxA => d.arp.priorityLevel ≤ maxA)) &&
  (c.maxSessionAmbr.all (fun maxB => ambr.ul ≤ maxB.ul && ambr.dl ≤ maxB.dl))

/-- Mobility action when current QoS exceeds VPLMN constraints after V-SMF change/insertion. -/
@[req "REQ-23501-5.7.1.11-006" "REQ-23501-5.7.1.11-007" "REQ-23501-5.7.1.11-008"]
def qosVsmfMobilityAction (hplmnUpdated temporaryAccept localDowngrade : Bool) :
    QosRoamingAction :=
  if hplmnUpdated then .releaseSession
  else if temporaryAccept then .acceptTemporarily
  else if localDowngrade then .downgrade
  else .releaseSession

/-- V-SMF IMS voice ARP override according to local VPLMN policy. -/
@[req "REQ-23501-5.7.1.11-009"]
def qosVsmfImsOverride (imsLocalArp : Option QosArp) (constraintsOk : Bool) : QosRoamingAction :=
  match imsLocalArp with
  | some a => .overrideImsArp a
  | none => if constraintsOk then .accept else .acceptTemporarily

/-- Select a V-SMF policy action for home-routed roaming (establishment or mobility). -/
@[req "REQ-23501-5.7.1.11-002" "REQ-23501-5.7.1.11-004"]
def qosVsmfRoamingDecision (isImsVoice : Bool) (imsLocalArp : Option QosArp)
    (constraintsOk isMobility hplmnUpdated temporaryAccept localDowngrade : Bool)
    (isSessionCritical : Bool) : QosRoamingAction :=
  if isImsVoice then qosVsmfImsOverride imsLocalArp constraintsOk
  else if constraintsOk then .accept
  else if isMobility then qosVsmfMobilityAction hplmnUpdated temporaryAccept localDowngrade
  else if isSessionCritical then .rejectSession else .rejectFlow

/-! ## Proved Properties -/

/-- Helper lemma: `qosInsertByPrec` preserves membership. -/
theorem mem_qosInsertByPrec {α : Type} (key : α → Nat) (x y : α) :
    ∀ xs : List α, y ∈ qosInsertByPrec key x xs ↔ y = x ∨ y ∈ xs
  | [] => by simp [qosInsertByPrec]
  | z :: zs => by
    simp only [qosInsertByPrec]
    split
    · simp
    · simp only [List.mem_cons, mem_qosInsertByPrec key x y zs]
      constructor
      · intro h; rcases h with rfl | rfl | h <;> simp_all
      · intro h; rcases h with rfl | rfl | h <;> simp_all

/-- Sorting by precedence preserves membership. -/
theorem mem_qosSortByPrec {α : Type} (key : α → Nat) (y : α) :
    ∀ xs : List α, y ∈ qosSortByPrec key xs ↔ y ∈ xs
  | [] => by simp [qosSortByPrec]
  | x :: xs => by
    simp [qosSortByPrec, mem_qosInsertByPrec, mem_qosSortByPrec key y xs]

/-- Every element in `qosInsertByPrec key x xs` is either `x` or in `xs`, and the result is
sorted if `xs` is sorted. -/
theorem qosInsertByPrec_pairwise {α : Type} (key : α → Nat) (x : α) :
    ∀ {xs : List α}, xs.Pairwise (fun a b => key a ≤ key b) →
      (qosInsertByPrec key x xs).Pairwise (fun a b => key a ≤ key b)
  | [], _ => List.Pairwise.cons (by simp) .nil
  | y :: ys, h => by
    simp only [qosInsertByPrec]
    split
    · rename_i hle
      refine List.Pairwise.cons ?_ h
      intro z hz
      cases hz with
      | head => exact hle
      | tail _ hz' =>
        have hyz := (List.pairwise_cons.mp h).1 z hz'
        exact Nat.le_trans hle hyz
    · rename_i hnle
      have hgt : key y ≤ key x := Nat.le_of_not_le hnle
      have ih := qosInsertByPrec_pairwise key x (List.pairwise_cons.mp h).2
      refine List.Pairwise.cons ?_ ih
      intro z hz
      rw [mem_qosInsertByPrec] at hz
      rcases hz with rfl | hz'
      · exact hgt
      · exact (List.pairwise_cons.mp h).1 z hz'

/-- `qosSortByPrec` always produces a list sorted in increasing precedence order. -/
@[req "REQ-23501-5.7.1.9-001"]
theorem qosSortByPrec_pairwise {α : Type} (key : α → Nat) :
    ∀ xs : List α, (qosSortByPrec key xs).Pairwise (fun a b => key a ≤ key b)
  | [] => List.Pairwise.nil
  | x :: xs => qosInsertByPrec_pairwise key x (qosSortByPrec_pairwise key xs)

/-- Each UL packet maps to at most one QoS flow (uniqueness of `qosClassifyUl`). -/
theorem qosClassifyUl_unique (pduType : PduType) (rules : List QosRule) (pkt : QosPacket)
    {q1 q2 : Nat}
    (h1 : qosClassifyUl pduType rules pkt = some q1)
    (h2 : qosClassifyUl pduType rules pkt = some q2) : q1 = q2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- Each DL packet maps to at most one `(qfi, rqi)` pair (uniqueness of `qosClassifyDl`). -/
@[req "REQ-23501-5.7.1.6-001"]
theorem qosClassifyDl_unique (pdrs : List QosDlPdr) (pkt : QosPacket)
    {r1 r2 : Nat × Bool}
    (h1 : qosClassifyDl pdrs pkt = some r1)
    (h2 : qosClassifyDl pdrs pkt = some r2) : r1 = r2 := by
  rw [h1] at h2
  exact Option.some.inj h2

/-- Helper: `List.find?` on a sorted list returns an element whose key is minimal among
all matching elements. -/
private theorem find?_min_key {α : Type} (key : α → Nat) (p : α → Bool) :
    ∀ {xs : List α} {a : α},
      xs.Pairwise (fun x y => key x ≤ key y) →
      xs.find? p = some a →
      a ∈ xs ∧ p a = true ∧ ∀ b ∈ xs, p b = true → key a ≤ key b
  | [], _, _, h => by simp at h
  | x :: xs, a, hpw, h => by
    simp only [List.find?] at h
    split at h
    · rename_i hx
      cases h
      refine ⟨List.mem_cons_self, hx, ?_⟩
      intro b hb hpb
      cases hb with
      | head => exact Nat.le_refl _
      | tail _ hb' => exact (List.pairwise_cons.mp hpw).1 b hb'
    · rename_i hnx
      have ih := find?_min_key key p (List.pairwise_cons.mp hpw).2 h
      refine ⟨List.mem_cons_of_mem x ih.1, ih.2.1, ?_⟩
      intro b hb hpb
      cases hb with
      | head => rw [hpb] at hnx; contradiction
      | tail _ hb' => exact ih.2.2 b hb' hpb

/-- Soundness and precedence optimality of UL classification: whenever `qosClassifyUl`
returns `some q`, there exists a matching rule in `rules` with QFI `q` whose precedence
is less than or equal to every other matching rule's precedence. -/
@[req "REQ-23501-5.7.1.5-004"]
theorem qosClassifyUl_sound_min_prec (pduType : PduType) (rules : List QosRule)
    (pkt : QosPacket) {q : Nat} (hq : qosClassifyUl pduType rules pkt = some q) :
    ∃ r ∈ rules, r.qfi = q ∧ r.matches pduType pkt = true ∧
      ∀ r' ∈ rules, r'.matches pduType pkt = true → r.precedence ≤ r'.precedence := by
  unfold qosClassifyUl at hq
  dsimp only at hq
  cases hf : (qosSortByPrec (·.precedence) rules).find? (fun r => r.matches pduType pkt) with
  | none => rw [hf] at hq; simp at hq
  | some r =>
    rw [hf] at hq
    simp only [Option.map_some, Option.some.injEq] at hq
    have ⟨hmemS, hmatch, hmin⟩ :=
      find?_min_key QosRule.precedence (fun x : QosRule => x.matches pduType pkt)
        (qosSortByPrec_pairwise QosRule.precedence rules) hf
    refine ⟨r, (mem_qosSortByPrec (·.precedence) r rules).mp hmemS, hq, hmatch, ?_⟩
    intro r' hr' hm'
    exact hmin r' ((mem_qosSortByPrec (·.precedence) r' rules).mpr hr') hm'

/-- A matching QoS rule guarantees `find?` returns some rule. -/
private theorem find?_isSome_of_mem {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (hmem : x ∈ xs) (hp : p x = true) : (xs.find? p).isSome = true := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [List.find?]
    split
    · rfl
    · rename_i hny
      cases hmem with
      | head => rw [hp] at hny; contradiction
      | tail _ hmem' => exact ih hmem'

/-- A default QoS rule that allows all packets matches every packet. -/
theorem qosDefaultRule_matches_all (pduType : PduType) (r : QosRule) (pkt : QosPacket)
    (hdef : r.isDefault = true) (hall : r.allowsAll pduType = true) :
    r.matches pduType pkt = true := by
  unfold QosRule.matches QosRule.allowsAll at *
  cases pduType with
  | unstructured => simpa using hdef
  | ipv4 | ipv6 | ipv4v6 | ethernet =>
    simp only [List.any_eq_true] at hall ⊢
    rcases hall with ⟨f, hf, hma⟩
    exact ⟨f, hf, by simp [QosPacketFilter.matches, hma]⟩

/-- If the UE holds a default QoS rule that allows all packets, every UL packet is mapped
to some QoS Flow (never discarded). -/
@[req "REQ-23501-5.7.1.4-003"]
theorem qosClassifyUl_with_default_isSome (pduType : PduType) (rules : List QosRule)
    (pkt : QosPacket) (r : QosRule)
    (hmem : r ∈ rules) (hdef : r.isDefault = true) (hall : r.allowsAll pduType = true) :
    (qosClassifyUl pduType rules pkt).isSome = true := by
  unfold qosClassifyUl
  have hmemSorted : r ∈ qosSortByPrec (·.precedence) rules :=
    (mem_qosSortByPrec (·.precedence) r rules).mpr hmem
  have hmatch : r.matches pduType pkt = true :=
    qosDefaultRule_matches_all pduType r pkt hdef hall
  have hfind := find?_isSome_of_mem (p := fun x => x.matches pduType pkt) hmemSorted hmatch
  simpa [Option.isSome_map] using hfind

/-- Every well-formed GBR QoS Profile carries UL and DL bit rates with `GFBR <= MFBR`. -/
@[req "REQ-23501-5.7.1.2-010" "REQ-23501-5.7.1.2-011"]
theorem qosProfile_gbr_gfbr_le_mfbr (p : QosProfile)
    (hgbr : p.isGbr = true) (hwf : p.wf = true) :
    ∃ br, p.flowBitRates = some br ∧ br.gfbrUl ≤ br.mfbrUl ∧ br.gfbrDl ≤ br.mfbrDl := by
  unfold QosProfile.wf QosProfile.gbrRatesOk at hwf
  rw [hgbr] at hwf
  simp only [Bool.and_eq_true, ↓reduceIte] at hwf
  cases hbr : p.flowBitRates with
  | none => rw [hbr] at hwf; simp at hwf
  | some br =>
    rw [hbr] at hwf
    simp only [QosFlowBitRates.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
    exact ⟨br, rfl, hwf.1.2.1, hwf.1.2.2⟩

/-- Well-formed GBR QoS Profiles never include RQA. -/
@[req "REQ-23501-5.7.1.2-008"]
theorem qosProfile_gbr_no_rqa (p : QosProfile)
    (hgbr : p.isGbr = true) (hwf : p.wf = true) : p.rqa = none := by
  unfold QosProfile.wf QosProfile.nonGbrRqaOk at hwf
  rw [hgbr] at hwf
  simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, Option.isNone_iff_eq_none] at hwf
  exact hwf.1.1.2

/-- Well-formed Non-GBR QoS Profiles carry no flow bit rates, notification control, or MPLR. -/
@[req "REQ-23501-5.7.1.2-012" "REQ-23501-5.7.1.2-013" "REQ-23501-5.7.1.2-014"]
theorem qosProfile_nonGbr_no_gbr_params (p : QosProfile)
    (hnonGbr : p.isGbr = false) (hwf : p.wf = true) :
    p.flowBitRates = none ∧ p.notificationControl = false ∧ p.maxPacketLossRate = none := by
  unfold QosProfile.wf QosProfile.gbrRatesOk QosProfile.gbrOptionalParamsOk at hwf
  rw [hnonGbr] at hwf
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hwf
  exact ⟨hwf.1.2, hwf.2.1, hwf.2.2⟩

/-- Rate shaping never exceeds MFBR. -/
@[req "REQ-23501-5.7.2.5-001"]
theorem qosShapeRate_le_mfbr (rate mfbr : Nat) : qosShapeRate rate mfbr ≤ mfbr :=
  Nat.min_le_right rate mfbr

/-- Effective UE-AMBR never exceeds the value received from AMF. -/
@[req "REQ-23501-5.7.2.6-001"]
theorem qosComputeUeAmbr_le_amf (amfUeAmbr : Nat) (xs : List Nat) :
    qosComputeUeAmbr amfUeAmbr xs ≤ amfUeAmbr :=
  Nat.min_le_left amfUeAmbr (qosSum xs)

/-- Effective UE-Slice-MBR never exceeds the value received from AMF. -/
@[req "REQ-23501-5.7.2.6-004"]
theorem qosComputeUeSliceMbr_le_amf (amfSliceMbr : Nat) (sessAmbrs gbrMfbrs : List Nat) :
    qosComputeUeSliceMbr amfSliceMbr sessAmbrs gbrMfbrs ≤ amfSliceMbr :=
  Nat.min_le_left amfSliceMbr (qosSum sessAmbrs + qosSum gbrMfbrs)

/-- Option 1a is disallowed for 3GPP access. -/
@[req "REQ-23501-5.7.1.3-007" "REQ-23501-5.7.1.3-008"]
theorem qosControlOption_opt1a_disallowed_3gpp :
    qosControlOptionAllowed .threeGpp .opt1a = false := rfl

/-- Pre-emption only succeeds when the incoming flow has strictly higher priority (lower number). -/
@[req "REQ-23501-5.7.2.2-005"]
theorem qosArp_canPreEmpt_strict (incoming existing : QosArp)
    (h : incoming.canPreEmpt existing = true) :
    incoming.priorityLevel < existing.priorityLevel := by
  unfold QosArp.canPreEmpt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Impacted direction is omitted when both directions fail. -/
@[req "REQ-23501-5.7.2.4.1-014"]
theorem qosImpactedDir_both_fail : qosImpactedDir false false = none := rfl

/-- Impacted direction is omitted when both directions succeed. -/
theorem qosImpactedDir_both_ok : qosImpactedDir true true = none := rfl

/-- Impacted direction is `some` if and only if exactly one direction fails. -/
@[req "REQ-23501-5.7.2.4.1-013" "REQ-23501-5.7.2.4.1-014"]
theorem qosImpactedDir_isSome_iff (ulOk dlOk : Bool) :
    (qosImpactedDir ulOk dlOk).isSome = true ↔ ulOk ≠ dlOk := by
  cases ulOk <;> cases dlOk <;> simp [qosImpactedDir]

/-- No QFI fails the PDU-session requirement check for every PDU session type. -/
@[req "REQ-23501-5.7.1.1-001"]
theorem qosQfiRequired_none_false (t : PduType) : qosQfiRequiredForPduType t none = false := rfl

/-- (R)AN enforces UE-AMBR exactly for Non-GBR QoS Flows. -/
@[req "REQ-23501-5.7.1.8-006"]
theorem qosRanEnforcesUeAmbr_iff (b : Bool) : qosRanEnforcesUeAmbr b = true ↔ b = true := by
  simp [qosRanEnforcesUeAmbr]

/-- Without a UE-Slice-MBR cap, GBR admission is unrestricted by slice MBR. -/
@[req "REQ-23501-5.7.1.10-001"]
theorem qosSliceAdmitGbr_none (admitted : List Nat) (newGfbr : Nat) :
    qosSliceAdmitGbr none admitted newGfbr = true := rfl

/-- For IMS voice with a local VPLMN ARP override policy, V-SMF overrides the ARP. -/
@[req "REQ-23501-5.7.1.11-009"]
theorem qosVsmfRoamingDecision_ims_override (a : QosArp) (c m u t d k : Bool) :
    qosVsmfRoamingDecision true (some a) c m u t d k = .overrideImsArp a := rfl

/-- An RQA created with `signalled := true` defaults to a context or flow event. -/
@[req "REQ-23501-5.7.2.3-001"]
theorem qosRqa_signalled_default :
    ({ signalled := true } : QosRqa).contextOrFlowEvent = true := rfl

/-- A degraded flow transferred on handover without an alternative profile recovers once the timer elapses. -/
@[req "REQ-23501-5.7.2.4.2-005" "REQ-23501-5.7.2.4.2-006"]
theorem qosSmfOnHandover_recovers_after_timer (ref : Option Nat) (lowest ueAlt suppress : Bool) :
    (qosSmfOnHandover (.degraded ref lowest) true none ueAlt suppress false).notifyPcf =
      some .canAgainGuarantee := rfl

/-- Without NG-RAN support for Alternative QoS Profiles, an unfulfilled primary profile is rejected. -/
@[req "REQ-23501-5.7.2.4.3-003"]
theorem qosRanAdmissionWithAlt_reject_when_unsupported (alts : List QosAltProfile)
    (base : QosCharacteristics) (m : QosFulfilledMetrics) :
    qosRanAdmissionWithAlt false false alts base m = .reject := rfl

/-- Under dynamic PCC, a PCF Session-AMBR override replaces the subscribed value. -/
@[req "REQ-23501-5.7.2.7-005"]
theorem qosResolveSessionAmbr_dynamic (sub pcf : QosAmbr) (loc : Option QosAmbr) :
    qosResolveSessionAmbr sub true (some pcf) loc = pcf := rfl

end FiveGLean.TS23501.QosModel
