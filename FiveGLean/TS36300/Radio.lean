/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37213.Access

/-!
# TS 36.300 clauses 5 and 6.2: physical layer overview, carrier aggregation and LAA

Timing advance groups, the multiplexing rule of a downlink LAA burst and the channel access
priority classes of TS 37.213 are modelled as computable functions; the other sentences are
small configuration rules.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec FiveGLean.TS37213

/-! ## Frame structure, signals and measurements (5.0 to 5.1.9) -/

/-- A slot split into three subslots, which need not have the same size. -/
@[req "REQ-36300-5.0-001"]
def subslots (slotSymbols a b : Nat) : List Nat := [a, b, slotSymbols - a - b]

theorem subslots_sum (n a b : Nat) (h : a + b ≤ n) : (subslots n a b).sum = n := by
  simp [subslots]
  omega

theorem subslots_three (n a b : Nat) : (subslots n a b).length = 3 := rfl

/-- The signals a UE may assume in discovery signals. -/
inductive DiscoveryComponent where | crs | pss | sss | rss | csiRs
  deriving DecidableEq, Repr

@[req "REQ-36300-5.1.4-001"]
def discoveryAssumed (rssConfigured csiRsConfigured : Bool) : List DiscoveryComponent :=
  [.crs, .pss, .sss] ++ (if rssConfigured then [.rss] else []) ++
    (if csiRsConfigured then [.csiRs] else [])

/-- NB-IoT demodulation from LTE CRS: only when the signalled cell identity is the same and the
antenna port numbers match. `sameId` is what is indicated to the UE, if anything. -/
@[req "REQ-36300-5.1.4-002" "REQ-36300-5.1.4-003"]
def mayUseCrs (sameId : Option Bool) (nbPorts crsPorts : Nat) : Bool :=
  sameId == some true && nbPorts == crsPorts

theorem crs_needs_same_id (n c : Nat) : mayUseCrs (some false) n c = false ∧
    mayUseCrs none n c = false := by
  constructor <;> rfl

inductive UeMeasQuantity where | rsrp | rsrq | rssi | rsSinr
  deriving DecidableEq, Repr

/-- RSRP and RSRQ are the basic quantities every UE supports; RSSI and RS-SINR may be
supported. -/
@[req "REQ-36300-5.1.8-001" "REQ-36300-5.1.8-002" "REQ-36300-5.1.8-003"]
def basicQuantities : List UeMeasQuantity := [.rsrp, .rsrq]

@[req "REQ-36300-5.1.8-004" "REQ-36300-5.1.8-005" "REQ-36300-5.1.8-006"]
def optionalQuantities : List UeMeasQuantity := [.rssi, .rsSinr]

/-- A UE measurement capability is valid when it includes the basic quantities and nothing
outside the basic and optional ones. -/
def validMeasCapability (c : List UeMeasQuantity) : Bool :=
  basicQuantities.all c.contains && c.all fun q => basicQuantities.contains q ||
    optionalQuantities.contains q

theorem basic_is_valid : validMeasCapability basicQuantities = true := by decide

/-- CoMP measurement configuration: CSI-RS resource set, interference measurements and
CSI processes. -/
structure CompConfig where
  csiRsSet : List Nat := []
  interferenceMeas : List Nat := []
  csiProcesses : List (Nat × Nat) := []
  deriving Repr

/-- A CSI process refers to a resource of the set and to a configured interference
measurement; the UE may have several of each. -/
@[req "REQ-36300-5.1.9-001" "REQ-36300-5.1.9-002" "REQ-36300-5.1.9-003"]
def CompConfig.valid (c : CompConfig) : Bool :=
  c.csiProcesses.all fun p => c.csiRsSet.contains p.1 && c.interferenceMeas.contains p.2

/-! ## Uplink control and power control (5.2) -/

inductive ControlChannel where | pucch | spucch | npusch
  deriving DecidableEq, Repr

/-- PUCCH and SPUCCH are mapped to a control channel resource of the uplink. -/
structure UlResource where
  channel : ControlChannel
  uplinkResource : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-5.2.3-001"]
def mapPucch (resource : Nat) (short : Bool) : UlResource :=
  ⟨if short then .spucch else .pucch, resource⟩

/-- Short transmissions use the same duration for the control and the shared channel. -/
inductive TtiLength where | subframe | slot | subslot
  deriving DecidableEq, Repr

@[req "REQ-36300-5.2.3-003"]
def shortPairOk (spucch pusch : TtiLength) : Bool := spucch == pusch

theorem short_pair_same (a b : TtiLength) (h : shortPairOk a b = true) : a = b := by
  simpa [shortPairOk] using h

/-- A UE that gets uplink synchronisation by random access need not have a dedicated SR
channel or resource, also for NB-IoT. -/
@[req "REQ-36300-5.2.3-002" "REQ-36300-5.2.3-005"]
def srResource (synchronisedByRach : Bool) (configured : Option Nat) : Option Nat :=
  if synchronisedByRach then configured else none

/-- SR may go with or without the HARQ-ACK of an NPDSCH. -/
structure SrMessage where
  sr : Bool
  harqAck : Option Bool
  deriving DecidableEq, Repr

@[req "REQ-36300-5.2.3-004"]
def nbSr (ack : Option Bool) : SrMessage := ⟨true, ack⟩

theorem sr_alone_or_with_ack (ack : Option Bool) : (nbSr ack).harqAck = ack := rfl

/-- A UE capable of dual connectivity supports power control mode 1 and may also support
mode 2. -/
@[req "REQ-36300-5.2.7.2-001"]
def dcPowerModes (supportsMode2 : Bool) : List Nat := if supportsMode2 then [1, 2] else [1]

theorem mode1_always (b : Bool) : 1 ∈ dcPowerModes b := by
  cases b <;> simp [dcPowerModes]

/-- UE-specific uplink parameters for coordinated reception. -/
structure UlCompParameters where
  dmrsSequence : Nat
  dmrsCyclicShiftHopping : Bool
  pucchSequence : Nat
  pucchRegion : Nat
  deriving DecidableEq, Repr

/-- A UE without UE-specific parameters uses the cell-specific ones. -/
@[req "REQ-36300-5.2.8-001"]
def ulParameters (cellSpecific : UlCompParameters) (ueSpecific : Option UlCompParameters) :
    UlCompParameters := ueSpecific.getD cellSpecific

/-! ## Carrier aggregation (5.5) -/

/-- A serving cell with its component carrier. -/
structure Cc where
  cell : Nat
  tag : Nat
  band : Nat
  frequencyKhz : Nat
  tddConfig : Option Nat := none
  deriving DecidableEq, Repr

structure CaCapability where
  ca : Bool
  multipleTa : Bool
  deriving DecidableEq, Repr

/-- The timing advance groups used by a set of serving cells. -/
def tags (l : List Cc) : List Nat := (l.map (·.tag)).eraseDups

/-- A UE with a single timing advance uses one TAG, one with multiple timing advance may use
several; a UE without CA uses a single cell. -/
@[req "REQ-36300-5.5.0-001" "REQ-36300-5.5.0-002" "REQ-36300-5.5.0-003" "REQ-36300-5.5.0-005"]
def caAllowed (c : CaCapability) (l : List Cc) : Bool :=
  if c.ca then c.multipleTa || decide ((tags l).length ≤ 1) else decide (l.length ≤ 1)

theorem non_ca_one_cell (m : Bool) (l : List Cc) (h : caAllowed ⟨false, m⟩ l = true) :
    l.length ≤ 1 := by
  simpa [caAllowed] using h

/-- Every timing advance group configured contains a serving cell. -/
@[req "REQ-36300-5.5.0-004"]
def configuredTags (l : List Cc) : List (Nat × List Cc) :=
  (tags l).map fun t => (t, l.filter (·.tag = t))

theorem every_tag_nonempty (l : List Cc) (g : Nat × List Cc) (h : g ∈ configuredTags l) :
    g.2 ≠ [] := by
  simp only [configuredTags, List.mem_map] at h
  obtain ⟨t, ht, rfl⟩ := h
  rw [tags, List.mem_eraseDups, List.mem_map] at ht
  obtain ⟨c, hc, he⟩ := ht
  intro hf
  have : c ∈ l.filter (·.tag = t) := by simp [List.mem_filter, hc, he]
  simp only at hf
  rw [hf] at this
  exact absurd this List.not_mem_nil

/-- A component carrier stays usable by Rel-8/9 UEs; barring keeps them from camping when the
network wants that. -/
@[req "REQ-36300-5.5.0-006" "REQ-36300-5.5.0-007"]
def legacyMayCamp (rel89Compatible barred : Bool) : Bool := rel89Compatible && !barred

theorem barred_no_camping (b : Bool) : legacyMayCamp b true = false := by
  cases b <;> rfl

/-- Contiguous carriers have centre frequencies a multiple of 300 kHz apart, which fits both
the 100 kHz raster and the 15 kHz subcarrier spacing. -/
@[req "REQ-36300-5.5.0-008"]
def contiguousSpacingOk (f g : Nat) : Bool := (f - g + (g - f)) % 300 == 0

theorem spacing_on_raster_and_grid (f g : Nat) (h : contiguousSpacingOk f g = true) :
    (f - g + (g - f)) % 100 = 0 ∧ (f - g + (g - f)) % 15 = 0 := by
  simp only [contiguousSpacingOk, beq_iff_eq] at h
  omega

/-- TDD CA: the same UL/DL configuration within a band; different bands may differ. -/
@[req "REQ-36300-5.5.0-009"]
def tddConfigsOk (l : List Cc) : Bool :=
  l.all fun a => l.all fun b => a.band != b.band || a.tddConfig == b.tddConfig

/-- Carriers of one eNB may have different coverage, so each has its own area. -/
@[req "REQ-36300-5.5.0-010"]
def coveredBy (coverage : Nat → Nat → Bool) (l : List Cc) (position : Nat) : List Cc :=
  l.filter fun c => coverage c.cell position

/-! ## SRS switching (5.5.1) -/

/-- A TDD carrier of a UE that has no PUCCH and PUSCH on it, because the UE aggregates more
downlink than uplink carriers. -/
structure SrsCarrier where
  ulConfigured : Bool
  srsSwitching : Bool
  priority : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-5.5.1-001" "REQ-36300-5.5.1-002"]
def srsPossible (c : SrsCarrier) : Bool := !c.ulConfigured && c.srsSwitching

/-- The UE sends the SRS or skips it, depending on the priority of what it would interrupt. -/
@[req "REQ-36300-5.5.1-003"]
def srsDecision (c : SrsCarrier) (conflictPriority : Option Nat) : Bool :=
  srsPossible c && match conflictPriority with
    | none => true
    | some p => decide (p < c.priority)

theorem srs_skipped_for_higher (c : SrsCarrier) (p : Nat) (h : c.priority ≤ p) :
    srsDecision c (some p) = false := by
  have : ¬ p < c.priority := Nat.not_lt.mpr h
  simp [srsDecision, this]

/-! ## Listen before talk in LAA (5.7) -/

/-- The transmitter sends only if the channel is found free. -/
@[req "REQ-36300-5.7.0-001"]
def lbtDecision (channelFree : Bool) (pending : List Nat) : List Nat :=
  if channelFree then pending else []

theorem busy_no_transmission (p : List Nat) : lbtDecision false p = [] := rfl

/-- Channel access signals of other technologies still obey the LAA maximum energy detection
threshold. -/
@[req "REQ-36300-5.7.0-002"]
def channelAccessSignalOk (energyDetectionThreshold laaMaximum : Int) : Bool :=
  decide (energyDetectionThreshold ≤ laaMaximum)

/-- Total duration, in microseconds, of the short control transmissions of an eNB that start in
the second beginning at `from_`. -/
def shortControlWithin (from_ : Nat) (tx : List (Nat × Nat)) : Nat :=
  ((tx.filter fun t => from_ ≤ t.1 ∧ t.1 < from_ + 1000000).map Prod.snd).sum

/-- The short control transmissions of the type 2A procedure total at most 50 ms in any second;
it is enough to check the windows that start at a transmission. -/
@[req "REQ-36300-5.7.0-003"]
def shortControlOk (tx : List (Nat × Nat)) : Bool :=
  tx.all fun t => decide (shortControlWithin t.1 tx ≤ 50000)

/-- Table 5.7.1-1: the channel access priority class of a standardised QCI. -/
def standardQciCapc (qci : Nat) : Option Capc :=
  if [1, 3, 5, 65, 66, 67, 69, 70, 79, 80, 82, 83, 84, 85].contains qci then some .p1
  else if [2, 7, 71].contains qci then some .p2
  else if [4, 6, 8, 9, 72, 73, 74, 76].contains qci then some .p3
  else none

/-- A non-standardised QCI takes the class of the standardised QCI that best matches its
traffic. -/
@[req "REQ-36300-5.7.1-001" "REQ-36300-5.7.1-002"]
def qciCapc (bestMatch : Nat → Nat) (qci : Nat) : Capc :=
  (standardQciCapc qci).getD ((standardQciCapc (bestMatch qci)).getD .p3)

theorem standard_qci_unaffected (m : Nat → Nat) (q : Nat) (c : Capc)
    (h : standardQciCapc q = some c) : qciCapc m q = c := by
  simp [qciCapc, h]

theorem qci_one_first : qciCapc id 1 = .p1 := by decide

/-- On autonomous uplink with type 1 access the UE takes the class with the largest number
among the logical channels whose data it multiplexes. -/
@[req "REQ-36300-5.7.0-004"]
def aulType1Class (muxed : List Capc) : Capc :=
  muxed.foldl (fun a b => if a.val < b.val then b else a) .p1

private theorem le_foldl_max (l : List Capc) (a : Capc) :
    a.val ≤ (l.foldl (fun a b => if a.val < b.val then b else a) a).val ∧
    ∀ c ∈ l, c.val ≤ (l.foldl (fun a b => if a.val < b.val then b else a) a).val := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    obtain ⟨h1, h2⟩ := ih (if a.val < x.val then x else a)
    have ha : a.val ≤ (if a.val < x.val then x else a).val := by
      split <;> omega
    have hx : x.val ≤ (if a.val < x.val then x else a).val := by
      split <;> omega
    refine ⟨Nat.le_trans ha h1, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Nat.le_trans hx h1
    · exact h2 c hc

/-- No multiplexed channel has a lower priority than the class chosen. -/
theorem aulType1_lowest_priority (l : List Capc) (c : Capc) (h : c ∈ l) :
    c.val ≤ (aulType1Class l).val :=
  (le_foldl_max l .p1).2 c h

/-- With type 2 access in the subframes E-UTRAN signals, the UE may take data of any class. -/
@[req "REQ-36300-5.7.0-005"]
def aulType2Eligible (signalledSubframe : Bool) (_c : Capc) : Bool := signalledSubframe

/-- The data the eNB may schedule in the uplink: that of the class used or of a lower number. -/
def trafficUpTo (p : Capc) (queue : List (Capc × Nat)) : Nat :=
  ((queue.filter fun q => q.1.val ≤ p.val).map Prod.snd).sum

/-- The eNB schedules no more subframes than needed for the traffic of the chosen class or
higher priority. -/
@[req "REQ-36300-5.7.0-006"]
def maxUlSubframes (p : Capc) (queue : List (Capc × Nat)) (perSubframe : Nat) : Nat :=
  (trafficUpTo p queue + perSubframe - 1) / perSubframe

theorem maxUl_covers (p : Capc) (queue : List (Capc × Nat)) (b : Nat) (hb : 0 < b) :
    trafficUpTo p queue ≤ maxUlSubframes p queue b * b := by
  unfold maxUlSubframes
  have := Nat.div_add_mod (trafficUpTo p queue + b - 1) b
  have := Nat.mod_lt (trafficUpTo p queue + b - 1) hb
  have := Nat.mul_comm b ((trafficUpTo p queue + b - 1) / b)
  omega

/-- The class that bounds the uplink scheduling: the one signalled in the grant for type 1
access (from the latest BSR and the received traffic), or the one the eNB used itself (from the
downlink traffic too) for type 2. -/
inductive UlAccessType where
  | type1 (signalled : Capc)
  | type2 (usedByEnb : Capc)
  deriving DecidableEq, Repr

@[req "REQ-36300-5.7.0-007" "REQ-36300-5.7.0-008"]
def schedulingClass : UlAccessType → Capc
  | .type1 c => c
  | .type2 c => c

/-! ## Multiplexing in a downlink burst (5.7.2) -/

/-- Data buffered for one class. -/
structure Backlog where
  capc : Capc
  octets : Nat
  deriving DecidableEq, Repr

/-- The octets of classes up to `p`. -/
def backlogUpTo (p : Capc) (l : List Backlog) : Nat :=
  ((l.filter fun b => b.capc.val ≤ p.val).map (·.octets)).sum

def backlogAbove (p : Capc) (l : List Backlog) : Nat :=
  ((l.filter fun b => p.val < b.capc.val).map (·.octets)).sum

/-- The content of a burst won with class `p`, of capacity `cap` octets: first the data of
classes up to `p`, then higher class numbers in the space left. -/
structure Burst where
  upTo : Nat
  above : Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-5.7.2-001" "REQ-36300-5.7.2-004" "REQ-36300-5.7.2-005"]
def fillBurst (p : Capc) (cap : Nat) (l : List Backlog) : Burst :=
  let first := min cap (backlogUpTo p l)
  ⟨first, min (cap - first) (backlogAbove p l)⟩

/-- The burst fits its capacity. -/
theorem fillBurst_le (p : Capc) (cap : Nat) (l : List Backlog) :
    (fillBurst p cap l).upTo + (fillBurst p cap l).above ≤ cap := by
  simp only [fillBurst]
  omega

/-- Traffic of higher class numbers goes only once all data up to `p` is in the burst. -/
theorem above_only_when_done (p : Capc) (cap : Nat) (l : List Backlog)
    (h : 0 < (fillBurst p cap l).above) : (fillBurst p cap l).upTo = backlogUpTo p l := by
  simp only [fillBurst] at h ⊢
  omega

/-- The remaining resources are filled as far as there is data: the occupancy is maximal. -/
theorem fillBurst_maximal (p : Capc) (cap : Nat) (l : List Backlog) :
    (fillBurst p cap l).upTo + (fillBurst p cap l).above =
      min cap (backlogUpTo p l + backlogAbove p l) := by
  simp only [fillBurst]
  omega

/-- A burst lasts no longer than needed to send the data of classes up to `p` and at most the
maximum channel occupancy time of that class. -/
@[req "REQ-36300-5.7.2-002" "REQ-36300-5.7.2-003"]
def burstDurationMs (p : Capc) (noOtherTech : Bool) (l : List Backlog) (octetsPerMs : Nat) : Nat :=
  min ((backlogUpTo p l + octetsPerMs - 1) / octetsPerMs) (dlMcotMs p noOtherTech)

theorem burst_within_mcot (p : Capc) (n : Bool) (l : List Backlog) (r : Nat) :
    burstDurationMs p n l r ≤ dlMcotMs p n := by
  unfold burstDurationMs
  omega

/-! ## RLC (6.2.0) -/

inductive RlcMode where | am | um
  deriving DecidableEq, Repr

/-- A radio bearer that tolerates rare losses may use the unacknowledged mode. -/
@[req "REQ-36300-6.2.0-001"]
def rlcModeFor (toleratesLoss : Bool) : RlcMode := if toleratesLoss then .um else .am

end FiveGLean.TS36300
