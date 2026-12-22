/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Urllc

/-!
# TS 23.501: XR and media, multi-modal, L4S, PDU Sets (clause 5.37)
-/

namespace FiveGLean.TS23501.Operations

open FiveGLean.Spec

/-! ## Clauses 5.37.1 and 5.37.2 -/

/-- The XR and media features of clause 5.37. -/
@[req "REQ-23501-5.37.1-001" "REQ-23501-5.37.1-002" "REQ-23501-5.37.1-003"
  "REQ-23501-5.37.1-004"]
inductive MediaFeature where
  | multiModal
  | l4sExposure
  | pduSet
  | roundTrip
  | delayVariation
  | cdrxAssistance
  | dynamicTraffic
  | multiplexedMedia
  | importanceMarking
  | multiModalId
  | ulBitrate
  deriving DecidableEq, Repr

@[req "REQ-23501-5.37.1-005" "REQ-23501-5.37.1-006" "REQ-23501-5.37.1-007"
  "REQ-23501-5.37.1-008"]
def supports (features : List MediaFeature) (f : MediaFeature) : Bool := features.contains f

@[req "REQ-23501-5.37.1-009" "REQ-23501-5.37.1-010" "REQ-23501-5.37.1-011"]
def toRanFeatures : List MediaFeature := [.importanceMarking, .multiModalId, .ulBitrate]

/-- Multi-modal flows of different types and sources share a service ID that the
PCF may put in PCC rules and the SMF forwards; the UEs select the same
DNN/S-NSSAI and the AF uses one ID with all PCFs. -/
@[req "REQ-23501-5.37.2-001" "REQ-23501-5.37.2-002" "REQ-23501-5.37.2-003"
  "REQ-23501-5.37.2-004"]
structure MultiModal where
  serviceId : Nat
  flows : List (Nat × Nat)
  dnnSnssai : Nat × Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-5.37.2-005"]
def consistentId (requests : List MultiModal) : Bool :=
  requests.all fun a => requests.all fun b => a.serviceId != b.serviceId || a.dnnSnssai == b.dnnSnssai

/-! ## Clause 5.37.3: ECN marking for L4S -/

/-- Where L4S marking runs for a flow. -/
inductive L4sNode where
  | ngRan
  | psaUpf
  | nonThreeGpp
  deriving DecidableEq, Repr

/-- Marking is per QoS Flow and direction, GBR or not; by NG-RAN or by the UPF
with congestion information from NG-RAN. -/
@[req "REQ-23501-5.37.3.1-001" "REQ-23501-5.37.3.1-002" "REQ-23501-5.37.3.1-003"
  "REQ-23501-5.37.3.2-001"]
structure L4sFlow where
  qfi : Nat
  uplink : Bool
  downlink : Bool
  marker : Option L4sNode
  deriving DecidableEq, Repr

/-- Targets after mobility: capability of the target NG-RAN to mark or report,
and of the target UPF to mark. -/
structure L4sTargets where
  ranMarks : Bool
  ranReports : Bool
  upfMarks : Bool
  deriving DecidableEq, Repr

/-- Who marks after a change: the previous marker if the target still can, else
the other side when possible; a UPF marker needs congestion reports from
NG-RAN. -/
@[req "REQ-23501-5.37.3.1-004" "REQ-23501-5.37.3.2-003" "REQ-23501-5.37.3.3-006"
  "REQ-23501-5.37.3.3-008"]
def afterMobility (previous : L4sNode) (t : L4sTargets) : Option L4sNode :=
  let ran := if t.ranMarks then some L4sNode.ngRan else none
  let upf := if t.upfMarks && t.ranReports then some L4sNode.psaUpf else none
  match previous with
  | .psaUpf => upf <|> ran
  | _ => ran <|> upf

/-- A UPF marker needs a reporting NG-RAN. -/
@[req "REQ-23501-5.37.3.3-007" "REQ-23501-5.37.3.3-009"]
theorem upf_needs_reports (p t) (h : afterMobility p t = some .psaUpf) :
    t.ranReports = true := by
  unfold afterMobility at h
  cases p <;> cases hm : t.ranMarks <;> cases hu : t.upfMarks <;> cases hr : t.ranReports <;>
    simp_all

/-- The AF that asked for marking is told when it stops and when it resumes. -/
@[req "REQ-23501-5.37.3.1-005" "REQ-23501-5.37.3.1-006"]
def notifyAf (afRequested before after : Bool) : Option Bool :=
  if afRequested && before != after then some after else none

/-- SMF instructions: indication to NG-RAN, N4 indicator to the UPF with
reporting by NG-RAN (which may send a dummy uplink packet), following PCC
rules; a relocated UPF should support marking. -/
@[req "REQ-23501-5.37.3.2-002" "REQ-23501-5.37.3.3-001" "REQ-23501-5.37.3.3-002"
  "REQ-23501-5.37.3.3-004"]
def instructions (atUpf : Bool) : List String :=
  if atUpf then ["N4 ECN indicator", "NG-RAN congestion reporting"]
  else ["NG-RAN ECN indication"]

@[req "REQ-23501-5.37.3.3-003" "REQ-23501-5.37.3.3-005"]
def dummyUplinkNeeded (reportDue ulPacket : Bool) : Bool := reportDue && !ulPacket

/-- N3IWF and TNGF may mark too, under SMF indication. -/
@[req "REQ-23501-5.37.3.4-001" "REQ-23501-5.37.3.4-002"]
def nonThreeGppMarker (supported : Bool) : Option L4sNode :=
  if supported then some .nonThreeGpp else none

/-! ## Clause 5.37.4: exposure -/

/-- Network information goes to the AF directly or through SMF, PCF and NEF;
the AF may give alternative QoS parameters and an averaging window, and learn
data rate limitations. -/
@[req "REQ-23501-5.37.4-001" "REQ-23501-5.37.4-002" "REQ-23501-5.37.4-003"]
structure AfQosExposure where
  alternativeSets : List (Nat × Nat)
  averagingWindow : Option Nat
  rateLimit : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-! ## Clause 5.37.5: PDU Set based handling -/

/-- The PDU Set information of an AF or PCC rule. -/
structure PduSetRule where
  psihi : Bool
  psdb : Bool
  pser : Bool
  dlProtocol : Bool
  importanceForUnmarked : Option Nat := none
  deriving DecidableEq, Repr

/-- The rule enables PDU Set QoS handling with PSIHI or with both PSDB and
PSER. -/
@[req "REQ-23501-5.37.5.1-007"]
def enablesHandling (r : PduSetRule) : Bool := r.psihi || (r.psdb && r.pser)

theorem psdb_alone_insufficient (d i) : enablesHandling ⟨false, true, false, d, i⟩ = false := rfl

/-- The AF gives assistance information (protocol description, possibly
different per direction, header extension types and payload formats) that the
PCF turns into the rule; the SMF may act without PCF. -/
@[req "REQ-23501-5.37.5.1-001" "REQ-23501-5.37.5.1-002" "REQ-23501-5.37.5.1-003"
  "REQ-23501-5.37.5.1-004"]
structure ProtocolDescription where
  headerExtensionType : Option Nat
  payloadFormat : Option Nat
  uplink : Bool
  deriving DecidableEq, Repr

@[req "REQ-23501-5.37.5.1-005" "REQ-23501-5.37.5.1-006" "REQ-23501-5.37.5.1-008"]
def ruleSource (pcf smfConfig : Option PduSetRule) : Option PduSetRule := pcf <|> smfConfig

/-- With only a protocol description and a marking UPF the SMF may indicate
marking support to NG-RAN; uplink identification is the UE's matter and the SMF
may give it the UL protocol description. -/
@[req "REQ-23501-5.37.5.1-009" "REQ-23501-5.37.5.1-010" "REQ-23501-5.37.5.1-011"]
def markingSupportIndication (r : PduSetRule) (upfSupports operator : Bool) : Bool :=
  !enablesHandling r && r.dlProtocol && upfSupports && operator

/-- The SMF instructs marking once the 5G-AN supports PDU Set handling, the rule
enables it and there is a DL protocol description. -/
@[req "REQ-23501-5.37.5.2-002" "REQ-23501-5.37.5.2-003" "REQ-23501-5.37.5.2-004"]
def instructMarking (ranSupports : Bool) (r : PduSetRule) : Bool :=
  ranSupports && r.dlProtocol && enablesHandling r

theorem no_marking_without_ran (r) : instructMarking false r = false := rfl

/-- In congestion the 5G-AN discards by Priority Level across flows and PDU Set
Importance within a flow (larger values are less important). -/
@[req "REQ-23501-5.37.5.2-001"]
def discardFirst (queue : List (Nat × Nat)) : List (Nat × Nat) :=
  queue.mergeSort fun a b => b.1 < a.1 || (a.1 == b.1 && b.2 ≤ a.2)

theorem discardFirst_perm (q) : (discardFirst q).Perm q := List.mergeSort_perm _ _

/-- At mobility the SMF re-provisions to the target or deactivates marking; the
UPF starts marking only at a complete PDU Set. -/
@[req "REQ-23501-5.37.5.3-001" "REQ-23501-5.37.5.3-002" "REQ-23501-5.37.5.3-003"
  "REQ-23501-5.37.5.3-004"]
def upfMarking (targetSupports active : Bool) : Bool := targetSupports && active || targetSupports

/-! ## Clauses 5.37.6 and 5.37.7: round trip and delay variation -/

/-- Uplink and downlink delay budgets derived from a round trip requirement. -/
structure RttSplit where
  ulPdb : Nat
  dlPdb : Nat
  deriving DecidableEq, Repr

/-- The budgets may differ but their sum never exceeds the requirement; the PCF
makes two PCC rules, one per direction, with their 5QIs. -/
@[req "REQ-23501-5.37.6-001" "REQ-23501-5.37.6-002" "REQ-23501-5.37.6-003"
  "REQ-23501-5.37.6-004"]
def split (rtLatency ulShare : Nat) : RttSplit :=
  ⟨min ulShare rtLatency, rtLatency - min ulShare rtLatency⟩

theorem split_within (r u) : (split r u).ulPdb + (split r u).dlPdb = r := by
  unfold split
  dsimp only
  omega

/-- Each direction is monitored separately and the PCF may readjust the split
within the requirement. -/
@[req "REQ-23501-5.37.6-005" "REQ-23501-5.37.6-006" "REQ-23501-5.37.6-007"]
def readjust (rtLatency : Nat) (s : RttSplit) (measuredUl : Nat) : RttSplit :=
  if s.ulPdb < measuredUl then split rtLatency measuredUl else s

theorem readjust_within (r u m) : (readjust r (split r u) m).ulPdb +
    (readjust r (split r u) m).dlPdb = r := by
  unfold readjust
  split
  · exact split_within r m
  · exact split_within r u

/-- PDV monitoring is requested together with packet delay measurement. -/
@[req "REQ-23501-5.37.7.1-001"]
def pdv (delays : List Nat) : Nat := delays.foldr max 0 - delays.foldr min (delays.foldr max 0)

/-! ## Clause 5.37.8 and 5.37.10: traffic assistance -/

/-- The assistance NG-RAN uses for connected mode DRX. -/
@[req "REQ-23501-5.37.8.1-001" "REQ-23501-5.37.8.1-002" "REQ-23501-5.37.8.1-003"
  "REQ-23501-5.37.8.1-004"]
structure TrafficAssistance where
  ulPeriodicity : Option Nat
  dlPeriodicity : Option Nat
  n6Jitter : Option (Nat × Nat)
  endOfBurst : Bool
  deriving DecidableEq, Repr

/-- The AF may give periodicity; otherwise the PCF may ask for N6 parameter
measurement, which the SMF requests from the UPF. -/
@[req "REQ-23501-5.37.8.2-001" "REQ-23501-5.37.8.2-002" "REQ-23501-5.37.8.2-003"]
def measureN6 (operatorIndication : Bool) (afPeriodicity : Option Nat) : List String :=
  if !operatorIndication then []
  else if afPeriodicity.isSome then ["jitter"] else ["jitter", "periodicity"]

/-- The UPF marks the last PDU of a data burst when asked, from PCC rule or
policy with the protocol description. -/
@[req "REQ-23501-5.37.8.3-001" "REQ-23501-5.37.8.3-002" "REQ-23501-5.37.8.3-003"
  "REQ-23501-5.37.8.3-004"]
def markEnd (burst : List Nat) : List (Nat × Bool) :=
  burst.zipIdx.map fun (p, i) => (p, i + 1 == burst.length)

/-- Data Burst Size and Time to Next Burst go in the downlink GTP-U header when
the PCC rule asks, using the protocol description. -/
@[req "REQ-23501-5.37.10.1-001" "REQ-23501-5.37.10.1-002" "REQ-23501-5.37.10.1-003"
  "REQ-23501-5.37.10.2-001"]
structure BurstHeader where
  burstSize : Option Nat
  timeToNext : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23501-5.37.10.2-002" "REQ-23501-5.37.10.2-003"]
def header (sizeIndication nextIndication : Bool) (size next : Nat) : BurstHeader :=
  ⟨if sizeIndication then some size else none, if nextIndication then some next else none⟩

/-- Expedited transfer is detected in RTP header extensions or for encrypted
traffic, processing the packet with one of two PDRs. -/
@[req "REQ-23501-5.37.10.3-001" "REQ-23501-5.37.10.3-002"]
def choosePdr (expedited : Bool) (normalPdr expeditedPdr : Nat) : Nat :=
  if expedited then expeditedPdr else normalPdr

/-! ## Clauses 5.37.9, 5.37.11 and 5.37.12 -/

/-- MoQ relay addresses come from the UPF; with encrypted UDP the UPF may use
connect-UDP to an HTTP/3 proxy signalled by the AF, sharing QUIC connections or
forwarded mode. -/
@[req "REQ-23501-5.37.9.2-001" "REQ-23501-5.37.9.3-001" "REQ-23501-5.37.9.3-002"
  "REQ-23501-5.37.9.3-003"]
structure ProxyInfo where
  moqRelay : Option Nat
  connectUdpProxy : Option Nat
  forwardedMode : Bool := false
  deriving DecidableEq, Repr

@[req "REQ-23501-5.37.9.3-004" "REQ-23501-5.37.9.4-001" "REQ-23501-5.37.9.4-002"]
def stripUdpOption (packet : List Nat × List UInt8) : List UInt8 := packet.2

/-- Per media flow QoS for multiplexed RTP: the UE's capability reaches the PCF,
without it the SMF leaves the identification out of QoS rules, and reflective
QoS is not applied to such flows. -/
@[req "REQ-23501-5.37.11-001" "REQ-23501-5.37.11-002" "REQ-23501-5.37.11-003"
  "REQ-23501-5.37.11-004"]
def ruleForUe (ueSupports : Bool) (mediaId : Nat) : Option Nat × Bool :=
  (if ueSupports then some mediaId else none, !ueSupports)

/-- Uplink bitrate recommendation by NG-RAN, asked by the AF for adaptable media,
through PCC rule and N2. -/
@[req "REQ-23501-5.37.12-001" "REQ-23501-5.37.12-002"]
def ulRecommendation (afAdaptable operator : Bool) : Bool := afAdaptable && operator

end FiveGLean.TS23501.Operations
