/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Verticals

/-!
# TS 38.300 clauses 16.9 and 16.10: NR sidelink and multicast/broadcast services
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## Sidelink (16.9) -/

/-- NR sidelink may serve services other than V2X. -/
@[req "REQ-38300-16.9.1-001"]
def slServices (v2x : Bool) : List String := if v2x then ["V2X"] else ["other"]

/-- A UE may have several PC5-RRC connections, one per pair of source and destination Layer-2
IDs. -/
@[req "REQ-38300-16.9.2.6-001"]
def addPc5Connection (conns : List (Nat × Nat)) (pair : Nat × Nat) : List (Nat × Nat) :=
  if conns.contains pair then conns else pair :: conns

theorem pc5_pairs_unique (c : List (Nat × Nat)) (p : Nat × Nat) (h : c.Nodup) :
    (addPc5Connection c p).Nodup := by
  unfold addPc5Connection
  split
  · exact h
  · next hp => exact List.nodup_cons.mpr ⟨by simpa using hp, h⟩

/-- A UE needs authorisation for NR or V2X sidelink communication in NG-RAN. -/
@[req "REQ-38300-16.9.4.1-001"]
def mayUseSidelink (supported authorised : Bool) : Bool := supported && authorised

/-- SL DRB and resource configuration in `RRCReconfiguration` or system information; a UE keeps
the SIB configuration until `RRCReconfiguration` gives a new one. -/
@[req "REQ-38300-16.9.4.2-001" "REQ-38300-16.9.4.2-002"]
def slConfigInUse (sib dedicated : Option Nat) : Option Nat := dedicated.or sib

theorem dedicated_overrides_sib (s d : Nat) : slConfigInUse (some s) (some d) = some d := rfl

/-- NG-RAN may configure CBR measurement and location reporting, and provide common sidelink
configuration in system information to IDLE and INACTIVE UEs. -/
@[req "REQ-38300-16.9.4.2-003" "REQ-38300-16.9.4.3-001"]
def slMeasurementConfig (cbr location : Bool) : List String :=
  (if cbr then ["CBR"] else []) ++ (if location then ["location"] else [])

/-- A carrier frequency with the sidelink configurations it broadcasts. -/
structure SlFrequency where
  freq : Nat
  nrSl : Bool
  v2xSl : Bool
  anchorOnly : Bool := false
  deriving DecidableEq, Repr

/-- The frequency to take as highest priority, by what the UE is configured to do. -/
@[req "REQ-38300-16.9.4.3-002" "REQ-38300-16.9.4.3-003" "REQ-38300-16.9.4.3-004"
  "REQ-38300-16.9.4.3-005"]
def highestPrioritySlFreq (wantNr wantV2x : Bool) (l : List SlFrequency) : Option Nat :=
  (l.find? fun f => !f.anchorOnly && (!wantNr || f.nrSl) && (!wantV2x || f.v2xSl)
    && (wantNr || wantV2x)).map (·.freq)

theorem priority_never_anchor_only (nr v2x : Bool) (l : List SlFrequency) (f : Nat)
    (h : highestPrioritySlFreq nr v2x l = some f) :
    ∃ x ∈ l, x.freq = f ∧ x.anchorOnly = false := by
  simp [highestPrioritySlFreq] at h
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨x, List.mem_of_find?_eq_some hx, rfl, ?_⟩
  have := List.find?_some hx
  simp at this
  exact this.1.1.1

@[req "REQ-38300-16.9.4.3-006" "REQ-38300-16.9.5-001" "REQ-38300-16.9.6.1-001"]
def slDiscoveryAllowed (_inCoverage : Bool) (inactiveTime : Bool) : Bool × Bool :=
  (true, !inactiveTime)

/-- SL DRX negotiation in the AS layer: the RX UE may send its desired on-duration, offsets and
cycle; a TX UE in mode 2 may use them; the RX UE accepts or rejects; a connected mode 1 TX UE
reports to the gNB and sends what the gNB configured. -/
structure SlDrxProposal where
  onDuration : Nat
  startOffset : Nat
  slotOffset : Nat
  cycle : Nat
  deriving DecidableEq, Repr

@[req "REQ-38300-16.9.6.2-001" "REQ-38300-16.9.6.2-002" "REQ-38300-16.9.6.2-003"
  "REQ-38300-16.9.6.2-004"]
def slDrxOffer (mode1Connected : Bool) (assistance fromGnb : Option SlDrxProposal) :
    Option SlDrxProposal :=
  if mode1Connected then fromGnb else assistance

def slDrxAnswer (accept : Bool) (p : SlDrxProposal) : Option SlDrxProposal :=
  if accept then some p else none

/-- All TX and RX UEs of a destination should have the same TX profiles. -/
@[req "REQ-38300-16.9.6.3-001"]
def txProfilesAligned (profiles : List (List Nat)) : Bool := profiles.eraseDups.length ≤ 1

/-- Uu DRX and SL DRX alignment is a full or partial overlap of their on-times. -/
@[req "REQ-38300-16.9.6.4-001"]
def drxAlignment (uu sl : List Nat) : String :=
  if sl.all uu.contains then "full" else if sl.any uu.contains then "partial" else "none"

/-! ### Sidelink on shared spectrum (16.9.9) and carrier selection (16.9.10) -/

/-- A QoS flow uses the SL-CAPC of its PQI; a non-standardised PQI takes that of the standardised
PQI with the closest PDB. -/
@[req "REQ-38300-16.9.9.2-001" "REQ-38300-16.9.9.2-002"]
def slCapcOfPqi (table : List (Nat × Nat × Nat)) (pqi pdb : Nat) : Option Nat :=
  match table.find? (·.1 == pqi) with
  | some e => some e.2.2
  | none =>
    (table.mergeSort fun a b => (a.2.1 - pdb) + (pdb - a.2.1) ≤ (b.2.1 - pdb) + (pdb - b.2.1)).head?
      |>.map (·.2.2)

/-- SL-CAPC selection of a sidelink transport block: the MAC CE, SCCH and STCH rules mirror the
uplink ones, the lowest priority of the multiplexed logical channels otherwise. -/
@[req "REQ-38300-16.9.9.2-003" "REQ-38300-16.9.9.2-004"]
def slTbCapc (tb : List TbItem) : Option Nat := ulCapc tb

/-- A shared COT: the responder's destination/source must match the initiator's (unicast swaps
them, groupcast and broadcast keep the destination); the initiator may add one pair. -/
@[req "REQ-38300-16.9.9.4-001" "REQ-38300-16.9.9.4-002" "REQ-38300-16.9.9.4-003"]
def cotIdsMatch (unicast : Bool) (initSrc initDst respSrc respDst : Nat) : Bool :=
  if unicast then respDst == initSrc && respSrc == initDst else respDst == initDst

theorem unicast_ids_swapped (s d : Nat) : cotIdsMatch true s d d s = true := by
  simp [cotIdsMatch]

/-- In a shared COT the SL-CAPC used is not larger than the indicated one; a responder may run an
enhanced logical channel prioritisation to meet this. -/
@[req "REQ-38300-16.9.9.4-004" "REQ-38300-16.9.9.4-005"]
def cotCapcAllowed (indicated used : Nat) : Bool := used ≤ indicated

/-- Mode 2 resource selection that avoids LBT blocking: prefer slots that can share a COT, and
leave some resources free around a reserved one. -/
@[req "REQ-38300-16.9.9.5-001" "REQ-38300-16.9.9.5-002" "REQ-38300-16.9.9.5-003"
  "REQ-38300-16.9.9.5-004"]
def candidateSlots (slots reserved : List Nat) (before after : Nat) : List Nat :=
  slots.filter fun s => reserved.all fun r =>
    !(s < r && r ≤ s + before) && !(r < s && s ≤ r + after)

theorem guard_before_respected (s r : Nat) (b : Nat) (h : s < r) (h' : r ≤ s + b) :
    s ∉ candidateSlots [s] [r] b 0 := by
  simp [candidateSlots, h, h']

/-- A mode 2 UE selects one or more carriers and may keep a chosen one while its CBR is below the
threshold. -/
@[req "REQ-38300-16.9.10-001" "REQ-38300-16.9.10-002"]
def keepCarrier (cbr threshold : Nat) : Bool := cbr < threshold

/-! ## Multicast and broadcast (16.10) -/

/-- Delivery modes of multicast data by the gNB. -/
inductive Delivery where
  /-- One copy per UE, scheduled with C-RNTI. -/
  | ptp
  /-- One copy for a group, scheduled with a group-common RNTI. -/
  | ptm
  deriving DecidableEq, Repr

/-- RNTI used by the PDCCH and PDSCH of a delivery mode. -/
@[req "REQ-38300-16.10.5.4-001" "REQ-38300-16.10.5.4-002" "REQ-38300-16.10.5.4-003"
  "REQ-38300-16.10.6.5A-001"]
def mbsRnti (d : Delivery) (cRnti gRnti : Nat) : Nat :=
  match d with
  | .ptp => cRnti
  | .ptm => gRnti

/-- Broadcast delivery uses PTM transmission. -/
@[req "REQ-38300-16.10.6.5A-002"]
def broadcastDelivery : Delivery := .ptm

/-- MRB type change by RRC in CONNECTED, and a multicast MRB reconfigured with its RLC entities,
with a PDCP status report to limit losses. -/
@[req "REQ-38300-16.10.3-001" "REQ-38300-16.10.5.3.4-001" "REQ-38300-16.10.5.3.4-002"]
def mrbReconfiguration (newType : String) (statusReportConfigured : Bool) : String × List String :=
  (newType, "RRCReconfiguration" :: (if statusReportConfigured then ["PDCP status report"] else []))

/-- Shared delivery: the MBS session context is set up in the gNB at the first join. -/
@[req "REQ-38300-16.10.5.1-001"]
def joinSession (joined : List Nat) (ue : Nat) : List Nat × Bool := (ue :: joined, joined.isEmpty)

theorem context_on_first_join (u : Nat) : (joinSession [] u).2 = true := rfl

/-- After a shared NG-U path failure the 5GC may notify and the gNB may allocate new resources. -/
@[req "REQ-38300-16.10.5.1-002" "REQ-38300-16.10.6.1-001"]
def replaceSharedPath (failed : Bool) (old new : Nat) : Nat := if failed then new else old

/-- MRB synchronisation among gNBs of the QoS flow mapping and PDCP SN size, by implementation:
a single mapped flow gives its DL MBS QFI SN as PDCP COUNT; several flows give their sum. -/
@[req "REQ-38300-16.10.5.1-003" "REQ-38300-16.10.5.1-004" "REQ-38300-16.10.5.1-005"]
def pdcpCountFromQfiSn (flowSns : List Nat) : Nat := flowSns.sum

theorem single_flow_count (s : Nat) : pdcpCountFromQfiSn [s] = s := by
  simp [pdcpCountFromQfiSn]

/-- MBS assistance information from the 5GC helps configure the UE and choose its RRC state. -/
@[req "REQ-38300-16.10.5.1-006" "REQ-38300-16.10.5.1-007"]
def mbsRrcState (assistance : Option UeRrc) : UeRrc := assistance.getD .connected

/-- UE handling at activation and deactivation: a connected UE gets an MBS configuration; an
INACTIVE reception uses PTM configuration in `RRCRelease`; without data the UE may go to
INACTIVE, and on deactivation to IDLE or INACTIVE. -/
@[req "REQ-38300-16.10.5.2-001" "REQ-38300-16.10.5.2-002" "REQ-38300-16.10.5.2-003"
  "REQ-38300-16.10.5.2-004"]
def mbsTransition (active hasData : Bool) (receivesInInactive : Bool) : String :=
  if !active then "RRCRelease to IDLE or INACTIVE"
  else if receivesInInactive then "RRCRelease with PTM configuration"
  else if !hasData then "move to INACTIVE" else "RRCReconfiguration with MBS"

/-- A joined UE on a gNB without MBS is notified by individual paging: by the CN in IDLE, by the
RAN in INACTIVE. -/
@[req "REQ-38300-16.10.5.2-005" "REQ-38300-16.10.5.2-006"]
def mbsUnsupportedNotify (s : UeRrc) : Option String :=
  match s with
  | .idle => some "CN paging"
  | .inactive => some "RAN paging"
  | .connected => none

/-- Mobility of multicast: local services give area information per Area Session ID; the source
proposes forwarding and exchanges MRB PDCP SNs; lossless handover needs PTP RLC AM in the
target and synchronised COUNT. -/
@[req "REQ-38300-16.10.5.3.2-001" "REQ-38300-16.10.5.3.2-002" "REQ-38300-16.10.5.3.2-003"
  "REQ-38300-16.10.5.3.2-004"]
def losslessMulticastHo (targetPtpAm countSynchronised : Bool) : Bool :=
  targetPtpAm && countSynchronised

/-- Forwarding or a PDCP status report may be used in lossless handover, and after success the
source may release MBS user plane resources when no joined UE remains. -/
@[req "REQ-38300-16.10.5.3.2-005" "REQ-38300-16.10.5.3.2-006"]
def releaseMbsUserPlane (remaining : List Nat) : Option String :=
  if remaining.isEmpty then some "NGAP Distribution Release" else none

/-- A source may know in advance that the target has no MBS; identical QFI SNs on the shared and
unicast tunnels allow avoiding loss and duplication. -/
@[req "REQ-38300-16.10.5.3.3-001" "REQ-38300-16.10.5.3.3-002"]
def dedupByQfiSn (received forwarded : List Nat) : List Nat :=
  received ++ forwarded.filter (!received.contains ·)

theorem no_duplicate_after_dedup (r f : List Nat) (x : Nat) (h : x ∈ r) :
    x ∉ f.filter (!r.contains ·) := by
  simp [h]

/-- INACTIVE multicast: the MCCH lists neighbours with the same service, `RRCRelease` may indicate
COUNT synchronisation (then all RNA cells are synchronised with consistent MRB order) and give
frequency priorities used while receiving. -/
@[req "REQ-38300-16.10.5.3.5-001" "REQ-38300-16.10.5.3.5-002" "REQ-38300-16.10.5.3.5-003"
  "REQ-38300-16.10.5.3.5-004"]
def mrbOrderConsistent (countSynchronised : Bool) (serving reselected : List Nat) : Bool :=
  !countSynchronised || serving == reselected

/-- A multicast or broadcast common frequency region: contiguous PRBs with the numerology of the
reference; broadcast needs a bandwidth at least that of CORESET0, multicast lies within the DL
BWP. -/
structure Cfr where
  start : Nat
  prbs : Nat
  scs : Nat
  deriving DecidableEq, Repr

@[req "REQ-38300-16.10.5.7-001"]
def multicastCfrValid (c : Cfr) (bwpStart bwpSize bwpScs : Nat) : Bool :=
  bwpStart ≤ c.start && c.start + c.prbs ≤ bwpStart + bwpSize && c.scs == bwpScs

@[req "REQ-38300-16.10.6.6-001"]
def broadcastCfrValid (c : Cfr) (coresetPrbs coresetScs : Nat) : Bool :=
  coresetPrbs ≤ c.prbs && c.scs == coresetScs

/-- An extra RedCap CFR may be configured when the default one is wider than the capability. -/
@[req "REQ-38300-16.10.6.6-002"]
def needsRedCapCfr (defaultPrbs redCapMax : Nat) : Bool := redCapMax < defaultPrbs

/-- The 5GC may say which UE kinds are meant to receive a broadcast; the RAN may use it for
resources. -/
@[req "REQ-38300-16.10.6.1-002" "REQ-38300-16.10.6.1-003"]
def broadcastAudience (intended : Option String) : String := intended.getD "any UE"

/-- Frequency layer prioritisation: nodes are configured with MBS FSA IDs per cell and exchange
them; MCCH lists neighbours providing the same broadcast. -/
@[req "REQ-38300-16.10.6.5.0-001" "REQ-38300-16.10.6.5.0-002" "REQ-38300-16.10.6.5.1-001"]
def neighboursProviding (cells : List (Nat × List Nat)) (service : Nat) : List Nat :=
  (cells.filter fun c => c.2.contains service).map (·.1)

/-- The MBS Interest Indication of a connected UE. -/
structure MbsInterest where
  frequencies : List Nat
  mbsOverUnicast : Bool
  services : List Nat
  deriving DecidableEq, Repr

/-- Frequencies are sorted by decreasing interest; services are listed only if SIB20 is provided;
the gNB may use it for configuration and bearer addition. -/
@[req "REQ-38300-16.10.6.5.2-001" "REQ-38300-16.10.6.5.2-002" "REQ-38300-16.10.6.5.2-003"
  "REQ-38300-16.10.6.5.2-004"]
def mbsInterestOf (byInterest : List (Nat × Nat)) (priority : Bool) (services : List Nat)
    (sib20 : Bool) : MbsInterest :=
  ⟨(byInterest.mergeSort fun a b => b.2 ≤ a.2).map (·.1), priority,
    if sib20 then services else []⟩

@[req "REQ-38300-16.10.6.5.2-005"]
def configureForInterest (i : MbsInterest) (ueBandCombos : List (List Nat)) : Option (List Nat) :=
  ueBandCombos.find? fun c => i.frequencies.all c.contains

/-- Non-serving cell broadcast reception: the UE informs the serving gNB when SIB1 enables it,
may indicate the capability and update the indication when parameters become available. -/
@[req "REQ-38300-16.10.6.7-001" "REQ-38300-16.10.6.7-002" "REQ-38300-16.10.6.7-003"
  "REQ-38300-16.10.6.7-004"]
def nonServingIndication (enabled : Bool) (freq : Nat) (params : Option Nat) :
    Option (Nat × Option Nat) := if enabled then some (freq, params) else none

/-- Broadcast sessions with identical content may be identified by implementation; the NG-RAN may
choose which 5GCs get NG-U resources and may trigger Broadcast Session Transport. -/
@[req "REQ-38300-16.10.6.8-001" "REQ-38300-16.10.6.8-002" "REQ-38300-16.10.6.8-003"]
def sharingTransport (involved : List Nat) (choose : Nat → Bool) : List Nat := involved.filter choose

theorem transport_only_involved (i : List Nat) (c : Nat → Bool) : sharingTransport i c ⊆ i :=
  List.filter_sublist.subset

end FiveGLean.TS38300
