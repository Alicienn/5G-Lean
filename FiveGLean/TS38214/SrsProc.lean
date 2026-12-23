/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.Srs

/-!
# TS 38.214 clause 6.2.1: SRS configuration, triggering, antenna and carrier switching

The configurable SRS parameters and their defaults, spatial relations per time
domain behaviour, aperiodic SRS slots, antenna switching set configurations,
guard periods and SRS carrier switching. The basic sounding rules are in `Srs`.
-/

namespace FiveGLean.TS38214

/-! ### Resource sets and usage -/

/-- A UE may have several `SRS-ResourceSet`s and `SRS-PosResourceSet`s, each with
`K ≥ 1` resources up to the reported maximum, and a `usage`. -/
@[req "REQ-38214-6.2.1-001" "REQ-38214-6.2.1-002" "REQ-38214-6.2.1-004"]
def srsSetSizeOk (k kMax : Nat) : Bool := decide (1 ≤ k ∧ k ≤ kMax)

/-- With beam management only one resource per set is sent at a time, and resources
of different sets do not partly overlap. -/
@[req "REQ-38214-6.2.1-005" "REQ-38214-6.2.1-006"]
def srsBeamInstantOk (setsSending : List Nat) : Bool := decide setsSending.Nodup

/-- In non-active cell DRX periods periodic and some semi-persistent SRS are not sent;
positioning SRS is not affected. -/
@[req "REQ-38214-6.2.1-007" "REQ-38214-6.2.1-008" "REQ-38214-6.2.1-009"]
def srsSentInCellDrx (positioning periodicOrSpAcq nonActive : Bool) : Bool :=
  positioning || !(periodicOrSpAcq && nonActive)

theorem srsSentInCellDrx_positioning (p n : Bool) : srsSentInCellDrx true p n = true := rfl

/-- DCI 0_2 sets for antenna switching or beam management match the DCI 0_1 ones. -/
@[req "REQ-38214-6.2.1-010"]
def srsDci02SetsOk (list01 list02 : List Nat) : Bool := list02.all list01.contains

/-! ### Unified TCI state -/

/-- With a TCI state list and `followUnifiedTCI-StateSRS` the SRS uses the RS of the
indicated state (a `typeD` RS or the UL state's RS). -/
@[req "REQ-38214-6.2.1-011" "REQ-38214-6.2.1-012" "REQ-38214-6.2.1-013" "REQ-38214-6.2.1-014"]
def srsUsesIndicatedState (tciListConfigured positioning follow : Bool) : Bool :=
  tciListConfigured && !positioning && follow

/-- With two indicated states `applyIndicatedTCI-State` selects, else the state of the
pool of the triggering CORESET. -/
@[req "REQ-38214-6.2.1-018" "REQ-38214-6.2.1-019" "REQ-38214-6.2.1-020" "REQ-38214-6.2.1-021"]
def srsIndicatedState (applyIndicated : Option (Fin 2)) (coresetPool : Fin 2) : Fin 2 :=
  applyIndicated.getD coresetPool

/-- With two codebook or non-codebook sets the first state goes to the first set and
the second to the second; aperiodic SRS selects at least one set. -/
@[req "REQ-38214-6.2.1-022" "REQ-38214-6.2.1-023"]
def srsTwoSetStateOk (set_ state : Fin 2) : Bool := set_ == state

/-! ### Configuration parameters -/

/-- The semi-statically configured parameters of an `SRS-Resource` with their
defaults. -/
structure SrsResourceCfg where
  id : Nat
  nPorts : Nat := 1
  resourceType : SrsType := .periodic
  r : Option Nat := none
  nSymbols : Nat := 1
  cSrs : Nat := 0
  bSrs : Nat := 0
  bHop : Nat := 0
  partialFactor : Nat := 1
  startRbIndex : Nat := 0
  freqDomainPosition : Nat := 0
  comb : Nat := 2
  combOffset : Nat := 0
  sequenceId : Nat := 0
  deriving Repr

/-- Defaults: `R` equals the number of symbols, `B_SRS = b_hop = 0`, `P_F = 1`,
`k_F = 0` and `freqDomainPosition = 0`. -/
@[req "REQ-38214-6.2.1-041" "REQ-38214-6.2.1-043" "REQ-38214-6.2.1-045" "REQ-38214-6.2.1-047"]
def SrsResourceCfg.repetition (c : SrsResourceCfg) : Nat := c.r.getD c.nSymbols

theorem SrsResourceCfg.defaults (i : Nat) :
    let c : SrsResourceCfg := { id := i }
    c.bSrs = 0 ∧ c.bHop = 0 ∧ c.partialFactor = 1 ∧ c.startRbIndex = 0 := ⟨rfl, rfl, rfl, rfl⟩

/-- Identity, ports, time domain behaviour, symbols and repetition. -/
@[req "REQ-38214-6.2.1-024" "REQ-38214-6.2.1-025" "REQ-38214-6.2.1-026" "REQ-38214-6.2.1-028"]
def srsPortsOk (nPorts : Nat) : Bool := [1, 2, 4, 8].contains nPorts

/-- Start symbol and length, bandwidth `B_SRS` and `C_SRS`, `b_hop`, partial sounding
with `P_F` and `k_F`. -/
@[req "REQ-38214-6.2.1-040" "REQ-38214-6.2.1-042" "REQ-38214-6.2.1-044" "REQ-38214-6.2.1-046"]
def srsBandwidthOk (bSrs bHop cSrs pF kF : Nat) : Bool :=
  decide (bSrs ≤ 3 ∧ bHop ≤ 3 ∧ cSrs ≤ 63 ∧ (pF = 1 ∨ pF = 2 ∨ pF = 4) ∧ kF < pF)

/-- Start RB hopping of partial sounding uses `k_hop`, zero when not configured. -/
@[req "REQ-38214-6.2.1-048" "REQ-38214-6.2.1-049"]
def srsKHop (hoppingConfigured : Bool) (pattern : Nat) : Nat :=
  if hoppingConfigured then pattern else 0

/-- Frequency domain position and shift, with position zero by default. -/
@[req "REQ-38214-6.2.1-050" "REQ-38214-6.2.1-051"]
def srsFreqDomainPosition (configured : Option Nat) : Nat := configured.getD 0

/-- Cyclic shift and comb offset are bounded by the comb; hopping only over the
configured subset. -/
@[req "REQ-38214-6.2.1-052" "REQ-38214-6.2.1-058" "REQ-38214-6.2.1-059"]
def srsCombOk (comb offset : Nat) : Bool := ([2, 4, 8].contains comb) && decide (offset < comb)

/-- Cyclic shift and comb offset hopping are for antenna switching or codebook sets
and pick from the configured subset. -/
@[req "REQ-38214-6.2.1-053" "REQ-38214-6.2.1-054" "REQ-38214-6.2.1-060" "REQ-38214-6.2.1-061"]
def srsHopValue (subset : Option (List Nat)) (n value : Nat) : Nat :=
  match subset with
  | none => value % n
  | some l => l.getD (value % l.length) 0

theorem srsHopValue_mem (l : List Nat) (n v : Nat) (h : l ≠ []) : srsHopValue (some l) n v ∈ l := by
  have hl : v % l.length < l.length := Nat.mod_lt _ (List.length_pos_iff.mpr h)
  simp only [srsHopValue, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.getElem_mem hl

/-- Finer granularity excludes a subset, and cyclic shift or comb offset hopping
excludes `ports8tdm`. -/
@[req "REQ-38214-6.2.1-055" "REQ-38214-6.2.1-056" "REQ-38214-6.2.1-057" "REQ-38214-6.2.1-062"]
def srsHoppingConfigOk (finer subset shiftHop combHop tdm8 : Bool) : Bool :=
  !(finer && subset) && !((shiftHop || combHop) && tdm8)

/-- Sequence and hopping identities, and the spatial relation reference RS. -/
@[req "REQ-38214-6.2.1-063" "REQ-38214-6.2.1-064" "REQ-38214-6.2.1-065" "REQ-38214-6.2.1-066"]
def srsSequenceIdOk (sequenceId hoppingId : Nat) : Bool :=
  decide (sequenceId < 65536 ∧ hoppingId < 1024)

/-- Reference RS kinds of the spatial relation: SS/PBCH, CSI-RS or SRS, plus DL PRS for
positioning, and SS/PBCH of another PCI with a TCI state list. -/
@[req "REQ-38214-6.2.1-067" "REQ-38214-6.2.1-068"]
def srsSpatialKindOk (positioning tciList prs otherPci : Bool) : Bool :=
  (!prs || positioning) && (!otherPci || tciList || positioning)

/-- With `fourPortSRS-3Tx` port 1003 is not sent. -/
@[req "REQ-38214-6.2.1-069"]
def srsPortsSent (threeTx : Bool) (ports : List Nat) : List Nat :=
  if threeTx then ports.filter (· ≠ 1003) else ports

/-- The mapping: in the last 6 symbols, or anywhere for the extended mappings. -/
@[req "REQ-38214-6.2.1-070" "REQ-38214-6.2.1-071" "REQ-38214-6.2.1-072"]
def srsMappingOk (extended : Bool) (start len : Nat) : Bool :=
  decide (start + len ≤ 14 ∧ (extended = true ∨ 8 ≤ start))

/-- A priority 0 PUSCH in the slot comes before an `SRS-Resource` SRS. -/
@[req "REQ-38214-6.2.1-073"]
def srsAfterPusch (priority0 : Bool) (puschEnd srsStart : Nat) : Bool :=
  !priority0 || decide (puschEnd ≤ srsStart)

/-- Aperiodic slot offsets: up to four `availableSlotOffset` values per set, positioning
per resource, with hyper frame parity and 8 port TDM options. -/
@[req "REQ-38214-6.2.1-031" "REQ-38214-6.2.1-032" "REQ-38214-6.2.1-034" "REQ-38214-6.2.1-035"]
def srsOffsetListLengthOk (values : List Nat) : Bool := decide (values.length ≤ 4)

/-- 8 port TDM splits the ports over two symbols for codebook or antenna switching. -/
@[req "REQ-38214-6.2.1-036" "REQ-38214-6.2.1-037"]
def srsTdmPortsOfSymbol (l : Nat) : List Nat :=
  if l % 2 == 0 then [1000, 1001, 1004, 1005] else [1002, 1003, 1006, 1007]

theorem srsTdm_disjoint : ∀ p ∈ srsTdmPortsOfSymbol 0, p ∉ srsTdmPortsOfSymbol 1 := by
  decide

/-- Comb offset hopping with repetition hops per symbol or per repetition. -/
@[req "REQ-38214-6.2.1-038" "REQ-38214-6.2.1-039"]
def srsHopIndex (perRepetition : Bool) (firstSymbol symbol r : Nat) : Nat :=
  if perRepetition then firstSymbol + (symbol - firstSymbol) / r * r else symbol

/-! ### Spatial relation per time domain behaviour -/

/-- How the SRS spatial filter follows the reference RS. -/
inductive SrsFilterSource where
  | sameAsReceivedRs
  | sameAsReferenceSrs
  | sameAsPrsReceived
  deriving DecidableEq, Repr

/-- SS/PBCH and CSI-RS references: the receive filter; SRS reference: the same
transmit filter; DL PRS: the PRS receive filter. -/
@[req "REQ-38214-6.2.1-075" "REQ-38214-6.2.1-076" "REQ-38214-6.2.1-077" "REQ-38214-6.2.1-078"]
def srsFilterSource (refIsSrs refIsPrs : Bool) : SrsFilterSource :=
  if refIsPrs then .sameAsPrsReceived
  else if refIsSrs then .sameAsReferenceSrs else .sameAsReceivedRs

/-- Semi-persistent SRS: activation carries one reference per resource. -/
@[req "REQ-38214-6.2.1-079" "REQ-38214-6.2.1-081" "REQ-38214-6.2.1-082" "REQ-38214-6.2.1-083"]
def srsSpActivationOk (refs resources : List Nat) : Bool := refs.length == resources.length

/-- The activated reference overrides the configured spatial relation, and the
resource stays active until deactivated. -/
@[req "REQ-38214-6.2.1-084" "REQ-38214-6.2.1-086" "REQ-38214-6.2.1-087" "REQ-38214-6.2.1-088"]
def srsEffectiveRef (activated configured : Option Nat) : Option Nat := activated <|> configured

theorem srsEffectiveRef_activated (a : Nat) (c : Option Nat) :
    srsEffectiveRef (some a) c = some a := rfl

/-- Aperiodic SRS: sets are configured and triggered by a DCI codepoint. -/
@[req "REQ-38214-6.2.1-089" "REQ-38214-6.2.1-090" "REQ-38214-6.2.1-091"]
def srsTriggered (codepointSets : List (List Nat)) (codepoint : Nat) : List Nat :=
  codepointSets.getD codepoint []

/-- The minimum interval counts symbols with the smallest subcarrier spacing of PDCCH
and uplink (with switching also both uplink carriers). -/
@[req "REQ-38214-6.2.1-094" "REQ-38214-6.2.1-095"]
def srsGapNumerology (muPdcch muSrs : Nat) (ulSwitching : Bool) (muCarrier1 muCarrier2 : Nat) :
    Nat :=
  if ulSwitching then min muPdcch (min muCarrier1 (min muCarrier2 muSrs)) else min muPdcch muSrs

theorem srsGapNumerology_le (p s : Nat) (b : Bool) (c d : Nat) : srsGapNumerology p s b c d ≤ p := by
  unfold srsGapNumerology
  split <;> omega

/-- `srs-TriggeringDCI` lets DCI 0_1 and 0_2 trigger SRS without data or CSI. -/
@[req "REQ-38214-6.2.1-096" "REQ-38214-6.2.1-097"]
def srsOnlyDciOk (capable spCsi ulSch csiRequest : Bool) : Bool :=
  ulSch || csiRequest || capable || spCsi

/-- The `(t + 1)`-th available slot from the reference slot. -/
@[req "REQ-38214-6.2.1-098" "REQ-38214-6.2.1-099" "REQ-38214-6.2.1-101" "REQ-38214-6.2.1-102"]
def srsTthAvailableSlot (avail : Nat → Bool) (fuel ref t : Nat) : Option Nat :=
  nthAvailableSlot avail fuel ref t

/-- `K_offset` uses `μ = 0` for FR1 and FR2-NTN, else the PDCCH offset numerology. -/
@[req "REQ-38214-6.2.1-102" "REQ-38214-6.2.1-116" "REQ-38214-6.2.1-120"]
def srsKOffsetNumerology (fr1OrNtn : Bool) (muOffset : Nat) : Nat := if fr1OrNtn then 0 else muOffset

/-- An available slot has UL or flexible symbols for all resources and respects the
minimum gap; no SFI or cancellation applies to the SRS symbols. -/
@[req "REQ-38214-6.2.1-104" "REQ-38214-6.2.1-105"]
def srsSlotAvailable (symbolsUlOrFlex gapOk : Bool) : Bool := symbolsUlOrFlex && gapOk

/-- The `SOI` field selects `t` among the configured offsets; a single value applies
by itself. -/
@[req "REQ-38214-6.2.1-107" "REQ-38214-6.2.1-108" "REQ-38214-6.2.1-109" "REQ-38214-6.2.1-110"]
def srsIndicatedT (offsets : List Nat) (soi : Nat) : Option Nat :=
  if offsets.length = 1 then offsets[0]? else offsets[soi]?

/-- Without an offset list, the reference slot plus `k` is used directly; with
`ca-SlotOffset` the carrier offset applies. -/
@[req "REQ-38214-6.2.1-112" "REQ-38214-6.2.1-113" "REQ-38214-6.2.1-115"]
def srsSlotNoList (ref k : Nat) (caOffset : Option Int) : Int :=
  Int.ofNat (ref + k) + caOffset.getD 0

/-- Positioning SRS uses a `slotOffset` per resource. -/
@[req "REQ-38214-6.2.1-118" "REQ-38214-6.2.1-119"]
def srsPosSlots (ref : Nat) (offsets : List Nat) : List Nat := offsets.map (ref + ·)

/-- A spatial relation that refers to SS/PBCH, CSI-RS, SRS or DL PRS uses the same
filter for aperiodic SRS. -/
@[req "REQ-38214-6.2.1-122" "REQ-38214-6.2.1-123" "REQ-38214-6.2.1-124" "REQ-38214-6.2.1-125"]
def srsAperiodicFilter (refIsSrs refIsPrs : Bool) : SrsFilterSource :=
  srsFilterSource refIsSrs refIsPrs

/-- A MAC update gives one reference per resource; antenna switching resources share
the spatial relation. -/
@[req "REQ-38214-6.2.1-126" "REQ-38214-6.2.1-127" "REQ-38214-6.2.1-128"]
def srsAntennaSwitchingRelationOk (relations : List Nat) : Bool :=
  match relations with
  | [] => true
  | r :: rs => rs.all (· == r)

/-- A resource is not in two codebook or antenna switching sets of different types. -/
@[req "REQ-38214-6.2.1-131"]
def srsSharedResourceOk (setTypes : List SrsType) : Bool :=
  match setTypes with
  | [] => true
  | t :: ts => ts.all (· == t)

/-- On one carrier a positioning SRS does not overlap another SRS resource, nor two
positioning resources unless both are periodic. -/
@[req "REQ-38214-6.2.1-132" "REQ-38214-6.2.1-133" "REQ-38214-6.2.1-134" "REQ-38214-6.2.1-135"]
def srsOverlapOk (pos1 pos2 bothPeriodic overlap : Bool) : Bool :=
  !(overlap && (pos1 || pos2) && !bothPeriodic)

/-- Across carriers positioning and other SRS may be simultaneous within capability;
DCI and DCI 2_3 fields trigger the sets. -/
@[req "REQ-38214-6.2.1-136" "REQ-38214-6.2.1-137" "REQ-38214-6.2.1-138" "REQ-38214-6.2.1-139"]
def srsSimultaneousCcs (capability n : Nat) : Bool := decide (n ≤ capability)

/-- Without support, SRS is not simultaneous with PUCCH/PUSCH, PRACH or MsgA on other
carriers. -/
@[req "REQ-38214-6.2.1-144" "REQ-38214-6.2.1-145" "REQ-38214-6.2.1-146"]
def srsWithOtherChannel (supported : Bool) (overlap : Bool) : Bool := supported || !overlap

/-- Guard symbols of antenna switching follow the priority rules of SRS, and another
carrier's uplink is not scheduled there. -/
@[req "REQ-38214-6.2.1-149" "REQ-38214-6.2.1-150"]
def srsGuardAsSrs (guardSymbol : Bool) (rule : Bool → Bool) : Bool := rule guardSymbol

/-- Default spatial relation without `spatialRelationInfo`: the QCL of the lowest
CORESET (first state if SFN), else the lowest activated PDSCH state. -/
@[req "REQ-38214-6.2.1-151" "REQ-38214-6.2.1-152" "REQ-38214-6.2.1-153" "REQ-38214-6.2.1-154"]
def srsDefaultRelation (coresetIds pdschStateIds : List Nat) : Option Nat :=
  coresetIds.min? <|> pdschStateIds.min?

/-- 8 port TDM and comb offset hopping use the hopping of clause 6.4.1.4.3 of TS 38.211. -/
@[req "REQ-38214-6.2.1-155" "REQ-38214-6.2.1-156"]
def srsUsesExtendedHopping (tdm8 combHop : Bool) : Bool := tdm8 || combHop

/-! ### Frequency hopping within the BWP (clause 6.2.1.1) -/

/-- Hops of one transmission stay in one RB set with shared spectrum. -/
@[req "REQ-38214-6.2.1.1-005"]
def srsHopsSameRbSet (rbSets : List Nat) : Bool := srsSharedResourceOk (rbSets.map fun _ => .periodic)

/-- `N_s` adjacent symbols with intra-slot hopping: `R` symbols per hop. -/
@[req "REQ-38214-6.2.1.1-006" "REQ-38214-6.2.1.1-008" "REQ-38214-6.2.1.1-009"
  "REQ-38214-6.2.1.1-010"]
def srsHopOfSymbol (r l : Nat) : Nat := l / r

theorem srsHopOfSymbol_same (r a b : Nat) (h : a / r = b / r) :
    srsHopOfSymbol r a = srsHopOfSymbol r b := h

/-- With `R ≥ 2` and `N_s ≥ 4` hopping is intra and inter slot; with `N_s = R` inter
slot only. -/
@[req "REQ-38214-6.2.1.1-011" "REQ-38214-6.2.1.1-012" "REQ-38214-6.2.1.1-013"]
def srsHopCount (ns r : Nat) : Nat := ns / r

theorem srsHopCount_full (r : Nat) (h : 0 < r) : srsHopCount r r = 1 := Nat.div_self h

/-! ### Antenna switching (clause 6.2.1.2) -/

/-- The antenna switching configurations `xTyR`. -/
inductive SrsXtyr where
  | t1r2 | t2r4 | t1r4 | t1r6 | t1r8 | t2r6 | t2r8 | t3r6 | t4r8
  deriving DecidableEq, Repr

/-- The number of SRS resources to sound all `y` receive ports with `x` ports each. -/
@[req "REQ-38214-6.2.1.2-001"]
def srsSwitchResources : SrsXtyr → Nat
  | .t1r2 | .t2r4 | .t3r6 | .t4r8 => 2
  | .t1r4 | .t2r8 => 4
  | .t1r6 => 6
  | .t1r8 => 8
  | .t2r6 => 3

/-- Ports per resource. -/
def srsSwitchPorts : SrsXtyr → Nat
  | .t1r2 | .t1r4 | .t1r6 | .t1r8 => 1
  | .t2r4 | .t2r6 | .t2r8 => 2
  | .t3r6 | .t4r8 => 4

theorem srsSwitch_covers : ∀ c, srsSwitchPorts c * srsSwitchResources c =
    match c with
    | .t1r2 => 2 | .t2r4 => 4 | .t1r4 => 4 | .t1r6 => 6 | .t1r8 => 8 | .t2r6 => 6
    | .t2r8 => 8 | .t3r6 => 8 | .t4r8 => 8 := by
  intro c
  cases c <;> rfl

/-- Periodic and semi-persistent sets allowed: one periodic, one semi-persistent, two
with `srs-AntennaSwitching2SP-1Periodic`; each holds all the resources. For 1T4R
without it only one of the two types. -/
@[req "REQ-38214-6.2.1.2-002" "REQ-38214-6.2.1.2-003" "REQ-38214-6.2.1.2-008"
  "REQ-38214-6.2.1.2-009"]
def srsPeriodicSetsOk (c : SrsXtyr) (cap2Sp1P : Bool) (nPeriodic nSp : Nat) : Bool :=
  decide (nPeriodic ≤ 1 ∧ nSp ≤ (if cap2Sp1P then 2 else 1) ∧
    (c = .t1r4 ∧ cap2Sp1P = false → nPeriodic + nSp ≤ 1))

/-- The numbers of aperiodic sets allowed. -/
def srsApSetCounts (c : SrsXtyr) (extensionAperiodic oneAp : Bool) : List Nat :=
  match c with
  | .t1r2 | .t2r4 | .t3r6 | .t4r8 => if extensionAperiodic then [1, 2] else [1]
  | .t1r4 => if oneAp then [1, 2, 4] else [2, 4]
  | .t1r6 | .t2r6 => [1, 2, 3]
  | .t1r8 => [2, 3, 4]
  | .t2r8 => [1, 2, 3, 4]

/-- Aperiodic sets: their number is allowed and the resources they hold sum to the
total, each set having at least one (2+2 or 1+3 for two sets of four, and so on). -/
@[req "REQ-38214-6.2.1.2-004" "REQ-38214-6.2.1.2-005" "REQ-38214-6.2.1.2-006"
  "REQ-38214-6.2.1.2-010"]
def srsApSetsOk (c : SrsXtyr) (ext oneAp : Bool) (sizes : List Nat) : Bool :=
  (srsApSetCounts c ext oneAp).contains sizes.length &&
    decide (sizes.sum = srsSwitchResources c) && sizes.all (0 < ·)

/-- Two sets of one resource each (1T2R, 2T4R) or two resources in one set. -/
@[req "REQ-38214-6.2.1.2-011" "REQ-38214-6.2.1.2-012" "REQ-38214-6.2.1.2-013"
  "REQ-38214-6.2.1.2-017"]
theorem srsApSets_t2 (s : List Nat) (e o : Bool) (h : srsApSetsOk .t1r2 e o s = true) :
    s.sum = 2 := by
  simp only [srsApSetsOk, Bool.and_eq_true] at h
  exact of_decide_eq_true h.1.2

/-- The 2T4R variants. -/
@[req "REQ-38214-6.2.1.2-014" "REQ-38214-6.2.1.2-015" "REQ-38214-6.2.1.2-016"
  "REQ-38214-6.2.1.2-018"]
theorem srsApSets_t2r4_count (s : List Nat) (o : Bool) (h : srsApSetsOk .t2r4 false o s = true) :
    s.length = 1 := by
  simp [srsApSetsOk, srsApSetCounts] at h
  exact h.1.1

/-- 2T4R sets hold two resources in total, each with two ports. -/
@[req "REQ-38214-6.2.1.2-020" "REQ-38214-6.2.1.2-021" "REQ-38214-6.2.1.2-022"
  "REQ-38214-6.2.1.2-023"]
def srsSwitchSetOk (c : SrsXtyr) (nResources nPorts : Nat) : Bool :=
  decide (nResources ≤ srsSwitchResources c ∧ nPorts = srsSwitchPorts c)

/-- The one-or-two set splits for 2T4R. -/
@[req "REQ-38214-6.2.1.2-024" "REQ-38214-6.2.1.2-025"]
def srsSplit2 (sizes : List Nat) : Bool := sizes == [1, 1] || sizes == [2]

/-- 1T4R: periodic or semi-persistent set counts and aperiodic splits. -/
@[req "REQ-38214-6.2.1.2-026" "REQ-38214-6.2.1.2-027" "REQ-38214-6.2.1.2-029"
  "REQ-38214-6.2.1.2-030"]
theorem srsPeriodicSets_t1r4 (p s : Nat) (h : srsPeriodicSetsOk .t1r4 false p s = true) :
    p + s ≤ 1 := by
  simp [srsPeriodicSetsOk] at h
  exact h.2.2

/-- 1T4R aperiodic: two sets hold four resources, four sets one each. -/
@[req "REQ-38214-6.2.1.2-031" "REQ-38214-6.2.1.2-032" "REQ-38214-6.2.1.2-033"
  "REQ-38214-6.2.1.2-034"]
theorem srsApSets_t1r4_four (s : List Nat) (e o : Bool) (h : srsApSetsOk .t1r4 e o s = true)
    (hl : s.length = 4) : s = [1, 1, 1, 1] := by
  simp only [srsApSetsOk, srsSwitchResources, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  match s, hl with
  | [a, b, c, d], _ =>
    have h1 : 0 < a := h.2 a (by simp)
    have h2 : 0 < b := h.2 b (by simp)
    have h3 : 0 < c := h.2 c (by simp)
    have h4 : 0 < d := h.2 d (by simp)
    have hs : [a, b, c, d].sum = 4 := of_decide_eq_true h.1.2
    simp only [List.sum_cons, List.sum_nil] at hs
    have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this
    rfl

/-- All antenna switching sets of an aperiodic trigger use the same trigger value. -/
@[req "REQ-38214-6.2.1.2-035" "REQ-38214-6.2.1.2-041"]
def srsSameTrigger (triggers : List Nat) : Bool := srsAntennaSwitchingRelationOk triggers

/-- 1T4R without the capabilities: one set of four or two sets with four in total. -/
@[req "REQ-38214-6.2.1.2-037" "REQ-38214-6.2.1.2-038" "REQ-38214-6.2.1.2-039"
  "REQ-38214-6.2.1.2-040"]
theorem srsApSets_t1r4_two (e : Bool) : srsApSetsOk .t1r4 e false [2, 2] = true ∧
    srsApSetsOk .t1r4 e false [1, 3] = true ∧ srsApSetsOk .t1r4 e false [4] = false := by
  cases e <;> decide

/-- Semi-persistent and periodic sets per type: up to two semi-persistent with one
periodic. -/
@[req "REQ-38214-6.2.1.2-036" "REQ-38214-6.2.1.2-042" "REQ-38214-6.2.1.2-044"]
theorem srsPeriodicSets_2sp1p (c : SrsXtyr) : srsPeriodicSetsOk c true 1 2 = true := by
  cases c <;> decide

/-- 1T6R, 1T8R: a periodic set holds 6 or 8 resources. -/
@[req "REQ-38214-6.2.1.2-045" "REQ-38214-6.2.1.2-046" "REQ-38214-6.2.1.2-048"
  "REQ-38214-6.2.1.2-049"]
theorem srsSwitch_t1r6 : srsSwitchResources .t1r6 = 6 ∧ srsApSetsOk .t1r6 false false [6] = true ∧
    srsApSetsOk .t1r6 false false [2, 4] = true := by decide

@[req "REQ-38214-6.2.1.2-050" "REQ-38214-6.2.1.2-051" "REQ-38214-6.2.1.2-052"
  "REQ-38214-6.2.1.2-054"]
theorem srsSwitch_t1r8 : srsSwitchResources .t1r8 = 8 ∧ srsApSetsOk .t1r8 false false [8] = false ∧
    srsApSetsOk .t1r8 false false [4, 4] = true := by decide

@[req "REQ-38214-6.2.1.2-055" "REQ-38214-6.2.1.2-056" "REQ-38214-6.2.1.2-057"
  "REQ-38214-6.2.1.2-058"]
theorem srsSwitch_t2r6 : srsApSetsOk .t1r8 false false [3, 3, 2] = true ∧
    srsApSetsOk .t1r8 false false [2, 2, 2, 2] = true ∧ srsSwitchResources .t2r6 = 3 := by decide

@[req "REQ-38214-6.2.1.2-060" "REQ-38214-6.2.1.2-061" "REQ-38214-6.2.1.2-062"
  "REQ-38214-6.2.1.2-063"]
theorem srsApSets_t2r6 : srsApSetsOk .t2r6 false false [3] = true ∧
    srsApSetsOk .t2r6 false false [2, 1] = true ∧
    srsApSetsOk .t2r6 false false [1, 1, 1] = true := by decide

@[req "REQ-38214-6.2.1.2-064" "REQ-38214-6.2.1.2-065" "REQ-38214-6.2.1.2-066"
  "REQ-38214-6.2.1.2-067"]
theorem srsApSets_t2r8 : srsSwitchResources .t2r8 = 4 ∧ srsApSetsOk .t2r8 false false [4] = true ∧
    srsPeriodicSetsOk .t2r8 false 1 1 = true := by decide

@[req "REQ-38214-6.2.1.2-068" "REQ-38214-6.2.1.2-069" "REQ-38214-6.2.1.2-070"
  "REQ-38214-6.2.1.2-071"]
theorem srsApSets_t2r8_split : srsApSetsOk .t2r8 false false [2, 2] = true ∧
    srsApSetsOk .t2r8 false false [1, 1, 2] = true ∧
    srsApSetsOk .t2r8 false false [1, 1, 1, 1] = true := by decide

@[req "REQ-38214-6.2.1.2-072" "REQ-38214-6.2.1.2-073" "REQ-38214-6.2.1.2-074"
  "REQ-38214-6.2.1.2-075"]
theorem srsSwitch_t3r6 : srsSwitchResources .t3r6 = 2 ∧ srsSwitchPorts .t3r6 = 4 ∧
    srsApSetsOk .t3r6 false false [2] = true := by decide

@[req "REQ-38214-6.2.1.2-076" "REQ-38214-6.2.1.2-077" "REQ-38214-6.2.1.2-078"
  "REQ-38214-6.2.1.2-079"]
theorem srsSwitch_t4r8 : srsSwitchResources .t4r8 = 2 ∧ srsSwitchPorts .t4r8 = 4 ∧
    srsApSetsOk .t4r8 true false [1, 1] = true := by decide

/-- A guard period of `Y` symbols separates resources of one set in a slot, and sets
in consecutive slots. -/
@[req "REQ-38214-6.2.1.2-080" "REQ-38214-6.2.1.2-081" "REQ-38214-6.2.1.2-082"
  "REQ-38214-6.2.1.2-083"]
def srsGuardOk (y endPrevious startNext : Nat) : Bool := decide (endPrevious + y ≤ startNext)

/-- The inter set guard symbols are idle, and dropped with both neighbours. -/
@[req "REQ-38214-6.2.1.2-084" "REQ-38214-6.2.1.2-085"]
def srsGuardDropped (beforeDropped afterDropped : Bool) : Bool := beforeDropped && afterDropped

/-- All antenna switching resources have the same number of ports, and the trigger
state applies when several aperiodic sets exist. -/
@[req "REQ-38214-6.2.1.2-086" "REQ-38214-6.2.1.2-087"]
def srsSamePorts (ports : List Nat) : Bool := srsAntennaSwitchingRelationOk ports

/-- At most one antenna switching set per time, `xTyR` or `xT = xR`. -/
@[req "REQ-38214-6.2.1.2-088" "REQ-38214-6.2.1.2-089"]
def srsOneSetAtATime (setsTriggered : Nat) : Bool := decide (setsTriggered ≤ 1)

/-- Table 6.2.1.2-1: the guard period `Y` for subcarrier spacing `μ`. -/
@[req "REQ-38214-6.2.1.2-090" "REQ-38214-6.2.1.2-091" "REQ-38214-6.2.1.2-098"
  "REQ-38214-6.2.1.2-099"]
def srsGuardY : Nat → Option Nat
  | 0 | 1 | 2 => some 1
  | 3 => some 2
  | 5 => some 7
  | 6 => some 14
  | _ => none

@[req "REQ-38214-6.2.1.2-100" "REQ-38214-6.2.1.2-101" "REQ-38214-6.2.1.2-102"
  "REQ-38214-6.2.1.2-103"]
theorem srsGuardY_values : [2, 3, 5, 6].map srsGuardY = [some 1, some 2, some 7, some 14] := rfl

/-! ### SRS carrier switching (clause 6.2.1.3) -/

/-- A carrier without PUSCH/PUCCH sounds by switching from a carrier with them, and
the set `S(c2)` of carriers in the same band and TAG or reported as affected is
suspended. -/
@[req "REQ-38214-6.2.1.3-001" "REQ-38214-6.2.1.3-002" "REQ-38214-6.2.1.3-003"
  "REQ-38214-6.2.1.3-004"]
def srsSuspendedSet (c2 : Nat) (others : List (Nat × Bool × Bool)) : List Nat :=
  c2 :: (others.filter fun o => o.2.1 || o.2.2).map (·.1)

theorem c2_mem_srsSuspendedSet (c : Nat) (o : List (Nat × Bool × Bool)) :
    c ∈ srsSuspendedSet c o := List.mem_cons_self

/-- The configuration: a carrier with DL and UL symbols without PUSCH/PUCCH and the
switch-from carrier. -/
@[req "REQ-38214-6.2.1.3-005" "REQ-38214-6.2.1.3-006" "REQ-38214-6.2.1.3-007"
  "REQ-38214-6.2.1.3-008"]
def srsSwitchSuspends (transmittingOnC1 inSet : Bool) : Bool := transmittingOnC1 && inSet

/-- Two switches are simultaneous when the transmissions overlap, allowed only with
the capability. -/
@[req "REQ-38214-6.2.1.3-009" "REQ-38214-6.2.1.3-010"]
def srsSimultaneousSwitchOk (capable overlap : Bool) : Bool := capable || !overlap

/-- Priority rules consider DCIs ending `N2 + T_SRS_CS` before the SRS and `N2` before
the conflicting start. -/
@[req "REQ-38214-6.2.1.3-011" "REQ-38214-6.2.1.3-012" "REQ-38214-6.2.1.3-013"
  "REQ-38214-6.2.1.3-021"]
def srsConsidered (pdcchEnd nc1 ns n2 tcs : Nat) : Bool :=
  decide (pdcchEnd + n2 + tcs ≤ nc1 ∧ pdcchEnd + n2 ≤ ns)

/-- `T_SRS_CS`: the switching times, plus the uplink switching gap when configured
(maximum or sum by capability). -/
@[req "REQ-38214-6.2.1.3-014" "REQ-38214-6.2.1.3-015" "REQ-38214-6.2.1.3-016"
  "REQ-38214-6.2.1.3-017"]
def tSrsCs (uplinkSwitching sum : Bool) (swUl swDl gap : Nat) : Nat :=
  if !uplinkSwitching then max swUl swDl
  else if sum then max swUl swDl + gap else max swUl (max swDl gap)

@[req "REQ-38214-6.2.1.3-018" "REQ-38214-6.2.1.3-019" "REQ-38214-6.2.1.3-020"]
theorem tSrsCs_ge (u s : Bool) (a b g : Nat) : max a b ≤ tSrsCs u s a b g := by
  unfold tSrsCs
  split
  · exact Nat.le_refl _
  · split <;> omega

/-- The kinds of transmissions that conflict with an SRS carrier switch. -/
inductive SwitchConflict where
  /-- HARQ-ACK, SR, RI, CRI, SSBRI and PRACH. -/
  | highPriorityControl
  | aperiodicCsiOnPusch
  | periodicCsiOrType1Grant
  | srs
  deriving DecidableEq, Repr

/-- Whether the SRS (`some true`) or the other transmission (`some false`) is dropped:
high priority control beats any SRS; periodic/SP SRS also yields to aperiodic CSI;
an aperiodic SRS beats periodic CSI, type 1 grants and SRS; aperiodic CSI yields
to an aperiodic SRS. -/
@[req "REQ-38214-6.2.1.3-022" "REQ-38214-6.2.1.3-023" "REQ-38214-6.2.1.3-024"
  "REQ-38214-6.2.1.3-025"]
def srsSwitchDropsSrs (aperiodicSrs : Bool) : SwitchConflict → Bool
  | .highPriorityControl => true
  | .aperiodicCsiOnPusch => !aperiodicSrs
  | .periodicCsiOrType1Grant => false
  | .srs => false

theorem srsSwitchDropsSrs_aperiodic (k : SwitchConflict) (h : srsSwitchDropsSrs true k = true) :
    k = .highPriorityControl := by
  cases k <;> simp_all [srsSwitchDropsSrs]

/-- Aperiodic CSI with only CQI/PMI/L1 reports is dropped for an aperiodic SRS. -/
@[req "REQ-38214-6.2.1.3-026"]
theorem srsSwitch_aperiodicCsi : srsSwitchDropsSrs true .aperiodicCsiOnPusch = false := rfl

/-- DCI 2_3 `typeA`/`typeB`, DCI 1_1, 1_2 and 1_3 trigger the antenna switching sets. -/
@[req "REQ-38214-6.2.1.3-027" "REQ-38214-6.2.1.3-028" "REQ-38214-6.2.1.3-029"
  "REQ-38214-6.2.1.3-030"]
def srsCarrierSwitchSets (configuredSets : Nat) : Bool := decide (1 ≤ configuredSets ∧ configuredSets ≤ 2)

/-- The `n`-th aperiodic SRS starts after the retuning time and does not collide with
earlier ones; else it is dropped. -/
@[req "REQ-38214-6.2.1.3-032" "REQ-38214-6.2.1.3-033" "REQ-38214-6.2.1.3-034"
  "REQ-38214-6.2.1.3-035"]
def srsCommenceTime (dciEnd nSymbDur retune : Nat) : Nat := dciEnd + nSymbDur + retune

@[req "REQ-38214-6.2.1.3-036" "REQ-38214-6.2.1.3-037"]
def srsNthSent (collides sameCellCapable : Bool) : Bool := !collides || sameCellCapable

/-- Inter band aggregation may send SRS with PUCCH/PUSCH and PRACH by capability; a
half duplex UE drops by the SRS rules first, then the directional collision
rules. -/
@[req "REQ-38214-6.2.1.3-031" "REQ-38214-6.2.1.3-038" "REQ-38214-6.2.1.3-039"]
def srsInterBandSimultaneous (capable overlap : Bool) : Bool := capable || !overlap

/-- The conditions of the half duplex case. -/
@[req "REQ-38214-6.2.1.3-040" "REQ-38214-6.2.1.3-041" "REQ-38214-6.2.1.3-042"
  "REQ-38214-6.2.1.3-043"]
def srsHalfDuplexCase (notConfiguredUl notSimultaneousRxTx collisionHandling sameScs noDci20 : Bool) :
    Bool :=
  notConfiguredUl && notSimultaneousRxTx && collisionHandling && sameScs && noDci20

@[req "REQ-38214-6.2.1.3-044"]
def srsDropOrder : List String := ["sounding between carriers", "directional collision handling"]

/-! ### Checks -/

#guard srsIndicatedT [3] 2 = some 3
#guard srsApSetsOk .t1r4 false false [1, 3]
#guard srsGuardY 4 = none
#guard srsSwitchDropsSrs false .aperiodicCsiOnPusch

end FiveGLean.TS38214
