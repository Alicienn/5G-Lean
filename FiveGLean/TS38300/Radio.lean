/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38300.Architecture

/-!
# TS 38.300 clauses 5 and 6: physical layer overview, carrier aggregation, shared spectrum and BAP

The overview rules are expressed as configuration validity predicates and selection functions
that the detailed layers (TS 38.211/213/214, MAC, BAP) refine.
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## Bandwidth parts, precoding and reference signals (5.1, 5.2) -/

/-- Bandwidth parts of one component carrier and the active one. -/
structure CarrierBwps where
  configured : List Nat
  active : Option Nat
  deriving DecidableEq, Repr

/-- One or more BWPs may be configured, of which at most one is active. -/
@[req "REQ-38300-5.1-001"]
def CarrierBwps.valid (c : CarrierBwps) : Bool :=
  !c.configured.isEmpty && c.active.all c.configured.contains

/-- Switching activates one configured BWP and so deactivates the previous one. -/
def CarrierBwps.switchTo (c : CarrierBwps) (b : Nat) : CarrierBwps :=
  if c.configured.contains b then { c with active := some b } else c

theorem switchTo_valid (c : CarrierBwps) (b : Nat) (h : c.valid = true) :
    (c.switchTo b).valid = true := by
  unfold CarrierBwps.switchTo
  split
  · rename_i hb; simp [CarrierBwps.valid] at h ⊢; exact ⟨h.1, by simpa using hb⟩
  · exact h

/-- The precoder of a resource block when precoding is applied per precoding resource block
group (PRG) of `prg` blocks: frequency selective across groups, constant inside one. -/
@[req "REQ-38300-5.2.1-001" "REQ-38300-5.2.1-002"]
def prgPrecoder (prg : Nat) (precoder : Nat → Nat) (rb : Nat) : Nat := precoder (rb / prg)

theorem same_precoder_in_prg (prg : Nat) (w : Nat → Nat) (i j : Nat) (h : i / prg = j / prg) :
    prgPrecoder prg w i = prgPrecoder prg w j := by
  simp [prgPrecoder, h]

/-- DM-RS symbols of a PDSCH layer: one front-loaded symbol plus up to three additional ones. -/
@[req "REQ-38300-5.2.2-001"]
def dmrsSymbolsValid (symbols additional : Nat) : Bool :=
  additional ≤ 3 && symbols == 1 + additional

theorem dmrs_at_least_one (s a : Nat) (h : dmrsSymbolsValid s a = true) : 1 ≤ s ∧ s ≤ 4 := by
  simp [dmrsSymbolsValid] at h; omega

/-- PT-RS may add symbols on top of DM-RS, on the downlink and on the uplink. -/
@[req "REQ-38300-5.2.2-002" "REQ-38300-5.3.2-001"]
def referenceSymbols (dmrs : List Nat) (ptrs : Option (List Nat)) : List Nat :=
  dmrs ++ (ptrs.getD []).filter (!dmrs.contains ·)

theorem ptrs_keeps_dmrs (d : List Nat) (p : Option (List Nat)) (s : Nat) (h : s ∈ d) :
    s ∈ referenceSymbols d p := by
  simp [referenceSymbols, h]

/-- A pre-emption indication: resources (PRB, OFDM symbol) where the UE may assume that no
transmission is intended for it. -/
@[req "REQ-38300-5.2.3-001"]
def interrupted (indication : List (Nat × Nat)) (resource : Nat × Nat) : Bool :=
  indication.contains resource

/-! ## SSB, CSI-RS and PBCH (5.2.4, 5.2.5) -/

/-- An SS/PBCH block index and the beam it is transmitted on within a half frame. -/
structure SsbTx where
  index : Nat
  beam : Nat
  deriving DecidableEq, Repr

/-- Different SSBs of a half frame may use different beams; an index is sent once. -/
@[req "REQ-38300-5.2.4-001"]
def halfFrameSsbValid (l : List SsbTx) : Bool := (l.map (·.index)).Nodup

example : halfFrameSsbValid [⟨0, 0⟩, ⟨1, 3⟩] = true := by decide

/-- Kind of SSB configured in a BWP. -/
inductive SsbKind where
  | cellDefining
  | nonCellDefining
  deriving DecidableEq, Repr

/-- A UE may have several SSBs, but each BWP has at most one (CD-SSB or NCD-SSB). -/
@[req "REQ-38300-5.2.4-002"]
def bwpSsbValid (cfg : List (Nat × SsbKind)) : Bool := (cfg.map (·.1)).Nodup

/-- The UE assumes the band's default SSB subcarrier spacing unless configured otherwise. -/
@[req "REQ-38300-5.2.4-003"]
def ssbScs (bandDefault : Nat) (configured : Option Nat) : Nat := configured.getD bandDefault

/-- Purpose for which the UE is configured with downlink reference signals. -/
inductive CsiUse where
  | channelStateEstimation
  | uplinkSounding
  deriving DecidableEq, Repr

/-- For channel state estimation the UE measures CSI-RS in the downlink and transmits SRS in the
uplink, which the gNB may use for link adaptation. -/
@[req "REQ-38300-5.2.5.1-001" "REQ-38300-5.3.5.1-001"]
def soundingSignal (downlink : Bool) : String := if downlink then "CSI-RS" else "SRS"

/-- Code block groups (re)transmitted: a retransmission may carry a subset of the code blocks of a
transport block; the initial one carries all of them. -/
@[req "REQ-38300-5.2.5.4-001" "REQ-38300-5.3.5.4-001"]
def cbgCarried (all : List Nat) (retx : Option (List Nat)) : List Nat :=
  match retx with
  | none => all
  | some failed => all.filter failed.contains

theorem cbg_subset (all : List Nat) (r : Option (List Nat)) : cbgCarried all r ⊆ all := by
  cases r with
  | none => exact List.Subset.refl _
  | some f => exact List.filter_sublist.subset

/-- What the PBCH tells about SIB1. -/
inductive PbchSib1 where
  /-- SIB1 is associated with this SSB. -/
  | present
  /-- No SIB1 for this SSB: search another frequency; no SSB with SIB1 in a range. -/
  | absent (nextFreq : Nat) (emptyRange : Nat × Nat)
  /-- SIB1 is not broadcast and can be requested on demand. -/
  | onDemand
  deriving DecidableEq, Repr

/-- What the UE does next after reading the PBCH. -/
inductive PbchNext where
  | readSib1
  | searchAt (freq : Nat) (skip : Nat × Nat)
  | requestOdSib1
  | stop
  deriving DecidableEq, Repr

/-- PBCH indications about SIB1; on-demand SIB1 is requested only with a valid configuration. -/
@[req "REQ-38300-5.2.5.5-001" "REQ-38300-5.2.5.5-002"]
def afterPbch (p : PbchSib1) (hasOdSib1Config : Bool) : PbchNext :=
  match p with
  | .present => .readSib1
  | .absent f r => .searchAt f r
  | .onDemand => if hasOdSib1Config then .requestOdSib1 else .stop

/-! ## Uplink transmission (5.3, 5.4) -/

/-- How a PUSCH is triggered. -/
inductive PuschTrigger where
  /-- Dynamic grant on PDCCH. -/
  | dci
  /-- Type 1 configured grant: all from RRC, triggered by data. -/
  | configuredType1
  /-- Type 2 configured grant: first on DCI, then RRC and the DCI configuration. -/
  | configuredType2
  deriving DecidableEq, Repr

/-- Whether transmission number `n` (from 0) of a PUSCH needs a DCI. -/
@[req "REQ-38300-5.3.1-001" "REQ-38300-5.3.1-002" "REQ-38300-5.3.1-003"]
def puschNeedsDci (t : PuschTrigger) (n : Nat) : Bool :=
  match t with
  | .dci => true
  | .configuredType1 => false
  | .configuredType2 => n == 0

/-- IAB-MT uplink timing modes. -/
inductive IabUlTiming where
  /-- Ordinary timing advance. -/
  | legacy
  /-- TA plus an additional offset (multiplexing at the parent). -/
  | offset (extra : Int)
  /-- Aligned with the collocated IAB-DU downlink. -/
  | alignedToDu (duDl : Int)
  deriving DecidableEq, Repr

/-- IAB-MT uplink transmission time, as an advance with respect to the downlink reception. -/
@[req "REQ-38300-5.3.5.3-001" "REQ-38300-5.3.5.3-002" "REQ-38300-5.3.5.3-003"]
def iabMtUlAdvance (ta dlReception : Int) : IabUlTiming → Int
  | .legacy => ta
  | .offset e => ta + e
  | .alignedToDu duDl => dlReception - duDl

/-- A serving cell of a UE and its timing advance group. -/
structure ServingCell where
  id : Nat
  tag : Nat
  deriving DecidableEq, Repr

/-- Timing-advance capability of a UE. -/
structure CaCapability where
  ca : Bool
  multipleTa : Bool
  deriving DecidableEq, Repr

/-- Admissible serving cell sets: a non-CA UE has one cell; a single-TA UE has one TAG; a
multi-TA UE may have several. -/
@[req "REQ-38300-5.4.1-001" "REQ-38300-5.4.1-002" "REQ-38300-5.4.1-003"
  "REQ-38300-5.4.1-005"]
def servingCellsValid (cap : CaCapability) (cells : List ServingCell) : Bool :=
  if !cap.ca then cells.length == 1
  else if !cap.multipleTa then ((cells.map (·.tag)).eraseDups.length ≤ 1)
  else true

example : servingCellsValid ⟨false, false⟩ [⟨0, 0⟩, ⟨1, 0⟩] = false := by decide
example : servingCellsValid ⟨true, false⟩ [⟨0, 0⟩, ⟨1, 0⟩] = true := by decide
example : servingCellsValid ⟨true, false⟩ [⟨0, 0⟩, ⟨1, 1⟩] = false := by decide

/-- Every TAG of the configuration contains a serving cell (TAGs are those of the cells). -/
@[req "REQ-38300-5.4.1-004"]
def tagsOf (cells : List ServingCell) : List Nat := (cells.map (·.tag)).eraseDups

theorem every_tag_has_cell (cells : List ServingCell) (t : Nat) (h : t ∈ tagsOf cells) :
    ∃ c ∈ cells, c.tag = t := by
  simpa [tagsOf, List.mem_eraseDups] using h

/-- Uplink carriers of one cell with SUL. -/
inductive UlCarrier where
  | normal
  | supplementary
  deriving DecidableEq, Repr

/-- With SUL the UE transmits on one of the two uplinks at a time, never both. -/
@[req "REQ-38300-5.4.2-001" "REQ-38300-5.4.2-002"]
def sulSchedulingValid (scheduled : List UlCarrier) : Bool :=
  !(scheduled.contains .normal && scheduled.contains .supplementary)

/-- CBRA over SUL: only if the band combination with the serving cells is supported; then it is up
to the UE. -/
@[req "REQ-38300-5.4.2-003"]
def cbraOnSulAllowed (bandCombinationSupported ueChooses : Bool) : Bool :=
  bandCombinationSupported && ueChooses

theorem cbra_needs_band_support (u : Bool) : cbraOnSulAllowed false u = false := by
  simp [cbraOnSulAllowed]

/-- Duplex switching pattern: an FDD-carrier transmit occasion excludes SDL reception. -/
@[req "REQ-38300-5.4.4-001"]
def switchingPatternValid (pattern : List (Bool × Bool)) : Bool :=
  pattern.all (fun slot => !(slot.1 && slot.2))

/-! ## Logical and transport channels, shared spectrum, sidelink (5.5 - 5.7) -/

/-- The two classifications kept separate: what is carried (logical channels, MAC) and how it is
carried (transport channels, PHY). -/
inductive ChannelLayer where
  | logical
  | transport
  deriving DecidableEq, Repr

@[req "REQ-38300-5.5-001"]
def classificationQuestion : ChannelLayer → String
  | .logical => "what is transported"
  | .transport => "how it is transported"

theorem classification_separate :
    classificationQuestion .logical ≠ classificationQuestion .transport := by decide

/-- A shared-spectrum serving cell group: which cells use shared spectrum and whether each SCell
has an uplink. -/
structure SharedSpectrumCell where
  role : String
  shared : Bool
  hasUplink : Bool
  deriving DecidableEq, Repr

/-- PCell, PSCell or SCells may be in shared spectrum and only an SCell may lack an uplink. -/
@[req "REQ-38300-5.6.1-001"]
def sharedSpectrumCellValid (c : SharedSpectrumCell) : Bool :=
  c.hasUplink || c.role == "SCell"

/-- LBT gate: a transmission on shared spectrum may be subject to listen-before-talk. -/
@[req "REQ-38300-5.6.1-002"]
def mayTransmit (shared lbtApplied channelIdle : Bool) : Bool :=
  !(shared && lbtApplied) || channelIdle

/-- Channel access priority class, 1 (highest priority) to 4. -/
abbrev Capc := Fin 4

/-- Standardised 5QIs and their CAPC (Table 5.6.2-1); CAPC 4 has none. -/
def capcOf5qi (q : Nat) : Option Nat :=
  if [1, 3, 5, 65, 66, 67, 69, 70, 79, 80, 82, 83, 84, 85].contains q then some 1
  else if [2, 7, 71].contains q then some 2
  else if [4, 6, 8, 9, 72, 73, 74, 76].contains q then some 3
  else none

/-- A QoS flow should use the CAPC of its 5QI in the table. -/
@[req "REQ-38300-5.6.2-001"]
def capcForFlow (fiveQi : Nat) (operatorBestMatch : Nat) : Option Nat :=
  (capcOf5qi fiveQi).or (capcOf5qi operatorBestMatch)

example : capcForFlow 1 1 = some 1 ∧ capcForFlow 128 9 = some 3 := by decide

/-- One item multiplexed in an uplink transport block, with its CAPC (lower value is higher
priority). -/
inductive TbItem where
  | macCe (capc : Nat)
  | ccchSdu
  | dcchSdu (capc : Nat)
  | dtchSdu (capc : Nat)
  deriving DecidableEq, Repr

def TbItem.capc : TbItem → Nat
  | .macCe c | .dcchSdu c | .dtchSdu c => c
  | .ccchSdu => 1

/-- UE CAPC selection for a Type 1 LBT uplink TB when the DCI gives none. -/
@[req "REQ-38300-5.6.2-002" "REQ-38300-5.6.2-003"]
def ulCapc (tb : List TbItem) : Option Nat :=
  if tb.all (fun i => i matches .macCe _) then (tb.map TbItem.capc).min?
  else if tb.contains .ccchSdu then some 1
  else if tb.any (fun i => i matches .dcchSdu _) then
    ((tb.filter (fun i => i matches .dcchSdu _)).map TbItem.capc).min?
  else ((tb.filter (fun i => i matches .dtchSdu _)).map TbItem.capc).max?

example : ulCapc [.macCe 4, .macCe 1] = some 1 := by decide
example : ulCapc [.macCe 4, .ccchSdu, .dtchSdu 3] = some 1 := by decide
example : ulCapc [.dcchSdu 2, .dtchSdu 4] = some 2 := by decide
example : ulCapc [.macCe 1, .dtchSdu 2, .dtchSdu 3] = some 3 := by decide

/-- Sidelink PSSCH always has a DM-RS and may have a PT-RS. -/
@[req "REQ-38300-5.7.3-001"]
def psschReferenceSignals (ptrs : Bool) : List String := "DM-RS" :: (if ptrs then ["PT-RS"] else [])

/-! ## BAP and backhaul (6.11, 6.12) -/

/-- Backhaul RLC channels of an IAB-MT in NR-DC: two BH RLC channels go to different parents. -/
@[req "REQ-38300-6.11.2-001"]
def bhMappingValid (saMode dc : Bool) (channels : List (Nat × Nat)) : Bool :=
  match channels with
  | [(_, p), (_, q)] => saMode && dc && p != q
  | [_] => true
  | _ => false

/-- Default BH configuration given at integration, and updatable on topology adaptation. -/
structure BhDefaults where
  channel : Nat
  routing : TS38340.RoutingId
  deriving DecidableEq

@[req "REQ-38300-6.11.2-002" "REQ-38300-6.11.2-003"]
def bhDefaultFor (isF1u : Bool) (d : BhDefaults) (update : Option BhDefaults) : Option BhDefaults :=
  if isF1u then none else some (update.getD d)

/-- State of a BH link as seen by the BAP layer. -/
structure BhLink where
  id : Nat
  rlf : Bool := false
  /-- A BH RLF detection indication has been received and no later recovery indication. -/
  rlfIndicated : Bool := false
  /-- Routing IDs under flow-control congestion on this link. -/
  congested : List TS38340.RoutingId := []
  deriving DecidableEq

/-- Availability of an egress link for a packet: not failed, not reported failed by the parent,
not congested for that routing ID. -/
@[req "REQ-38300-6.11.3-003" "REQ-38300-6.11.3-004" "REQ-38300-6.11.3-005"]
def bhAvailable (l : BhLink) (rid : TS38340.RoutingId) : Bool :=
  !l.rlf && !l.rlfIndicated && !l.congested.contains rid

/-- A parent link is marked unavailable by a BH RLF detection indication and restored by the
recovery indication. -/
def BhLink.indicate (l : BhLink) (recovered : Bool) : BhLink := { l with rlfIndicated := !recovered }

theorem detection_then_recovery (l : BhLink) (r : TS38340.RoutingId) (h : l.rlf = false)
    (hc : l.congested.contains r = false) :
    bhAvailable (l.indicate false) r = false ∧ bhAvailable (l.indicate true) r = true := by
  simp [bhAvailable, BhLink.indicate, h]; simpa using hc

/-- Routing entries of one routing ID may name the same or different egress links; the first
available one is used. -/
@[req "REQ-38300-6.11.3-001"]
def egressFor (entries : List (TS38340.RoutingId × BhLink)) (rid : TS38340.RoutingId) :
    Option BhLink :=
  (entries.filter (fun e => e.1 == rid && bhAvailable e.2 rid)).head?.map (·.2)

/-- Local rerouting when the routed link is unavailable: another link for the same BAP address. -/
@[req "REQ-38300-6.11.3-002"]
def localReroute (entries : List (TS38340.RoutingId × BhLink)) (rid : TS38340.RoutingId) :
    Option BhLink :=
  (egressFor entries rid).or
    ((entries.filter (fun e => e.1.addr == rid.addr && bhAvailable e.2 rid)).head?.map (·.2))

theorem reroute_available (es : List (TS38340.RoutingId × BhLink)) (r : TS38340.RoutingId)
    (l : BhLink) (h : egressFor es r = some l) : localReroute es r = some l := by
  simp [localReroute, h]

/-- Why a boundary or upstream IAB-node rewrites the BAP header. -/
inductive RewriteCause where
  /-- Routing between two IAB topologies through a boundary node. -/
  | interTopology
  /-- Upstream local rerouting to another IAB-donor-DU. -/
  | otherDonorDu
  deriving DecidableEq, Repr

/-- BAP header rewriting: across topologies the ingress routing ID (allocated by the ingress donor
CU) is replaced by the egress one; upstream inter-donor-DU rerouting rewrites address and path
to reach the alternative donor DU, only when nothing else resolves to an available link. -/
@[req "REQ-38300-6.11.3-007" "REQ-38300-6.11.3-008" "REQ-38300-6.11.3-009"
  "REQ-38300-6.11.3-010"]
def rewriteRouting (cause : RewriteCause) (ingress egressAlternative : TS38340.RoutingId)
    (otherResolves : Bool) : TS38340.RoutingId :=
  match cause with
  | .interTopology => egressAlternative
  | .otherDonorDu => if otherResolves then ingress else egressAlternative

/-- Upstream inter-donor-DU rewriting is applied only if no other routing resolves, and then the
header carries the alternative donor DU's BAP address and path. -/
@[req "REQ-38300-6.11.3-011" "REQ-38300-6.11.3-012"]
theorem rewrite_only_without_alternative (i a : TS38340.RoutingId) :
    rewriteRouting .otherDonorDu i a true = i ∧ rewriteRouting .otherDonorDu i a false = a :=
  ⟨rfl, rfl⟩

/-- Routing and mapping entries of a boundary node may be tagged with the IAB topology. -/
structure TopologyTag where
  routingTopology : Option Nat := none
  ingressTopology : Option Nat := none
  egressTopology : Option Nat := none
  deriving DecidableEq, Repr

@[req "REQ-38300-6.11.3-006" "REQ-38300-6.11.3-013"]
def topologyMatches (t : TopologyTag) (ingress egress : Nat) : Bool :=
  t.ingressTopology.all (· == ingress) && t.egressTopology.all (· == egress)

/-- In asymmetric DL single-TRP / UL multi-TRP operation a UL-only TRP may transmit less or
nothing in the downlink. -/
@[req "REQ-38300-6.12.1-001"]
def trpDlPower (ulOnly : Bool) (power reduction : Nat) : Nat :=
  if ulOnly then power - reduction else power

end FiveGLean.TS38300
