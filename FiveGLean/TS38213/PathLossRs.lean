/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clause 7: path loss reference signals

The rules around the path loss reference signal (RS) of PUSCH, PUCCH, SRS and PRACH that the
selection of `PowerControlExt.lean` does not cover: the limit of four estimates, activation
times of MAC CE updates, the path loss offset of a TCI state, configured grants, the default
indexes of PUSCH, and the PUCCH, SRS, positioning SRS and PRACH sources.
-/

namespace FiveGLean.TS38213.Pl

/-! ### Rules common to the uplink channels -/

/-- A UE does not expect to maintain more than four path loss estimates per serving cell for
PUSCH, PUCCH and SRS (positioning SRS excluded). -/
@[req "REQ-38213-7-002"]
def estimatesWithinLimit (maintained : List Nat) : Bool := decide (maintained.length ≤ 4)

/-- With more than four RS configured, the UE keeps at most four of them. -/
@[req "REQ-38213-7-003"]
def maintainedRs (configured chosen : List Nat) : Bool :=
  if configured.length ≤ 4 then chosen == configured
  else decide (chosen.length ≤ 4) && chosen.all (configured.contains ·)

theorem maintainedRs_within (configured chosen : List Nat)
    (h : maintainedRs configured chosen = true) : estimatesWithinLimit chosen = true := by
  unfold maintainedRs at h
  unfold estimatesWithinLimit
  split at h
  · simp only [beq_iff_eq] at h
    subst h
    simp; omega
  · simp only [Bool.and_eq_true] at h
    exact h.1

/-- First slot in which a MAC CE update of a maintained RS applies: after
`k + 3 N_slot^{subframe,μ} + 2^μ k_mac`, `k` being the HARQ-ACK slot. -/
@[req "REQ-38213-7-004"]
def rsUpdateSlot (k mu nSlotSubframe : Nat) (kMac : Option Nat) : Nat :=
  k + 3 * nSlotSubframe + 2 ^ mu * kMac.getD 0 + 1

theorem rsUpdateSlot_gt (k mu n : Nat) (km : Option Nat) : k < rsUpdateSlot k mu n km := by
  unfold rsUpdateSlot; omega

/-- First slot of an activation command for a PUCCH spatial relation or power control sets. -/
@[req "REQ-38213-7.2.1-020" "REQ-38213-7.2.1-022" "REQ-38213-7.2.1-033"]
def activationSlot (k nSlotSubframe : Nat) : Nat := k + 3 * nSlotSubframe + 1

/-- With unified TCI states the RS is `pathlossReferenceRS-Id` of the indicated (or LTM
candidate) state. -/
@[req "REQ-38213-7-008"]
def rsFromTci (tciRs legacyRs : Option Nat) : Option Nat := tciRs.or legacyRs

/-- An SRS resource set without `followUnifiedTCI-StateSRS` uses the TCI state of its resource
with the lowest `SRS-ResourceId`. -/
@[req "REQ-38213-7-013"]
def lowestSrsResource (ids : List Nat) : Option Nat := ids.min?

/-- A TCI state with `pathlossOffset` lowers the path loss estimate by the offset. -/
@[req "REQ-38213-7-015"]
def applyOffset (pl : Int) (offset : Option Int) : Int := pl - offset.getD 0

/-- The PRACH of a contention-free random access ordered by PDCCH applies the offset only when
the order's pathloss offset indicator says so. -/
@[req "REQ-38213-7.4-009"]
def prachOffset (indicator : Bool) (pl offset : Int) : Int :=
  if indicator then applyOffset pl (some offset) else pl

theorem applyOffset_none (pl : Int) : applyOffset pl none = pl := by simp [applyOffset]

/-- With the second SS/PBCH blocks, `od-SSB-PBCH-BlockPower` replaces `ss-PBCH-BlockPower`. -/
@[req "REQ-38213-7-016"]
def blockPower (ssb : Int) (odSsb : Option Int) (secondSsb : Bool) : Int :=
  if secondSsb then odSsb.getD ssb else ssb

/-- Two PDCCH candidates of linked search space sets end when the later one ends. -/
@[req "REQ-38213-7-019"]
def pdcchEnd (end1 end2 : Nat) : Nat := max end1 end2

/-! ### PUSCH -/

/-- A handover without RACH takes the SS/PBCH block of the CORESET 0 QCL of the target cell,
or the RS of the configured TCI state. -/
@[req "REQ-38213-7.1.1-104" "REQ-38213-7.1.1-105"]
def rachLessRs (coreset0Ssb tciRs : Option Nat) : Option Nat := tciRs.or coreset0Ssb

/-- The configured RS indexes: each identifies an SS/PBCH block or a CSI-RS resource. -/
inductive RsKind | ssb (idx : Nat) | csiRs (idx : Nat)
  deriving Repr, DecidableEq

/-- The RS of a `pusch-PathlossReferenceRS-Id`. -/
@[req "REQ-38213-7.1.1-106" "REQ-38213-7.1.1-107"]
def rsOfId (cfg : List (Nat × RsKind)) (id : Nat) : Option RsKind :=
  (cfg.find? fun e => e.1 == id).map (·.2)

/-- With `pathlossReferenceLinking` the RS is measured on the indicated serving cell, otherwise
on the cell itself. -/
@[req "REQ-38213-7.1.1-110" "REQ-38213-7.1.1-119" "REQ-38213-7.1.1-141"]
def rsCell (cell : Nat) (linking : Option Nat) : Nat := linking.getD cell

/-- A CORESET with two activated TCI states gives the RS of the first. -/
@[req "REQ-38213-7.1.1-125" "REQ-38213-7.1.1-131"]
def firstTciRs (states : List Nat) : Option Nat := states.head?

/-- Configuration of a configured grant PUSCH for the path loss RS. -/
structure CgCtx where
  /-- `rrc-ConfiguredUplinkGrant` present (configured grant Type 1) -/
  rrcGrant : Bool := false
  /-- `enablePL-RS-UpdateForType1CG-PUSCH` -/
  update : Bool := false
  /-- RS id mapped to the `sri-PUSCH-PowerControlId` of `srs-ResourceIndicator` -/
  fromSrsIndicator : Nat := 0
  /-- `pathlossReferenceIndex` -/
  index : Nat := 0
  /-- RS id mapped to the SRI field of the activating DCI format, if it has one -/
  fromActivation : Option Nat := none
  deriving Repr

/-- The RS id of a configured grant PUSCH: from `rrc-ConfiguredUplinkGrant` for Type 1, from
the activating DCI format for Type 2, 0 when that DCI format has no SRI field. -/
@[req "REQ-38213-7.1.1-133" "REQ-38213-7.1.1-134" "REQ-38213-7.1.1-136"
  "REQ-38213-7.1.1-140"]
def cgRs (c : CgCtx) : Nat :=
  if c.rrcGrant then (if c.update then c.fromSrsIndicator else c.index)
  else c.fromActivation.getD 0

/-- Type 1 with two SRS resource sets: `pathlossReferenceIndex` and `pathlossReferenceIndex2`. -/
@[req "REQ-38213-7.1.1-135"]
def cgType1TwoSets (index index2 : Nat) : Nat × Nat := (index, index2)

/-- Activation with two SRI fields: the RS ids mapped to the two values. -/
@[req "REQ-38213-7.1.1-137" "REQ-38213-7.1.1-138"]
def cgActivationTwoSets (mapping : Nat → Nat) (sri1 sri2 : Nat) : Nat × Nat :=
  (mapping sri1, mapping sri2)

/-- Activation without an SRI field and two SRS resource sets: RS ids 0 and 1. -/
@[req "REQ-38213-7.1.1-139"]
def cgActivationDefault : Nat × Nat := (0, 1)

/-- A MAC CE may remap `sri-PUSCH-PowerControlId` to another RS id when
`enablePL-RS-UpdateForPUSCH-SRS` is provided. -/
@[req "REQ-38213-7.1.1-142"]
def macCeUpdate (enabled : Bool) (mapping : List (Nat × Nat)) (sriPcId rsId : Nat) :
    List (Nat × Nat) :=
  if enabled then (sriPcId, rsId) :: mapping.filter (fun e => e.1 != sriPcId) else mapping

/-- The RS id mapped to a `sri-PUSCH-PowerControlId`, 0 if none. -/
def mappedRs (mapping : List (Nat × Nat)) (sriPcId : Nat) : Nat :=
  ((mapping.find? fun e => e.1 == sriPcId).map (·.2)).getD 0

/-- After an update the new mapping is the one used; without the parameter the mapping is
unchanged. -/
theorem mappedRs_macCeUpdate (m : List (Nat × Nat)) (i r : Nat) :
    mappedRs (macCeUpdate true m i r) i = r := by
  simp [mappedRs, macCeUpdate]

/-- No SRI field with the update enabled: the RS of `sri-PUSCH-PowerControlId` 0. -/
@[req "REQ-38213-7.1.1-143"]
def noSriRs (mapping : List (Nat × Nat)) : Nat := mappedRs mapping 0

/-- The two-set variant reads id 0 of both mappings. -/
@[req "REQ-38213-7.1.1-144"]
def noSriRsTwoSets (m1 m2 : List (Nat × Nat)) : Nat × Nat := (mappedRs m1 0, mappedRs m2 0)

/-- Without the update parameter and two SRS resource sets: RS ids 0 and 1. -/
@[req "REQ-38213-7.1.1-146"]
def noUpdateTwoSets : Nat × Nat := (0, 1)

/-- The SRI field(s) select the RS index(es). -/
@[req "REQ-38213-7.1.1-109"]
def sriRs (mapping : Nat → Nat) (sri1 : Nat) (sri2 : Option Nat) : Nat × Option Nat :=
  (mapping sri1, sri2.map mapping)

/-! ### PUCCH -/

/-- What determines the path loss RS of a PUCCH. -/
structure PucchCtx where
  rsProvided : Bool := false
  defaultBeam : Bool := false
  dedicated : Bool := true
  spatialRelation : Bool := false
  multiSets : Bool := false
  /-- `coresetPoolIndex` 1 is used by some but not all CORESETs while a TCI codepoint maps to
  two states -/
  mixedPools : Bool := false
  deriving Repr

inductive PucchRs
  /-- the SS/PBCH block used to obtain the MIB -/
  | mibSsb
  /-- index `q_d` of `pathlossReferenceRSs` mapped through the spatial relation -/
  | spatial
  /-- the values of the activated sets of power control parameters -/
  | activatedSets
  /-- `pucch-PathlossReferenceRS-Id` 0 -/
  | id0
  /-- the `typeD` RS of the lowest CORESET -/
  | coresetTypeD
  deriving Repr, DecidableEq

/-- The MIB SS/PBCH block before dedicated parameters or without `pathlossReferenceRSs` and
`enableDefaultBeamPL-ForPUCCH`. -/
@[req "REQ-38213-7.2.1-026"]
def pucchUsesMib (c : PucchCtx) : Bool := (!c.rsProvided && !c.defaultBeam) || !c.dedicated

/-- `enableDefaultBeamPL-ForPUCCH` without RS list or spatial relation: a periodic `typeD` RS
of the lowest CORESET of the primary cell. -/
@[req "REQ-38213-7.2.1-038" "REQ-38213-7.2.1-039" "REQ-38213-7.2.1-040"
  "REQ-38213-7.2.1-042"]
def pucchUsesCoreset (c : PucchCtx) : Bool :=
  !c.rsProvided && !c.spatialRelation && c.defaultBeam && !c.mixedPools

/-- Selection of the PUCCH path loss RS. -/
@[req "REQ-38213-7.2.1-031" "REQ-38213-7.2.1-035" "REQ-38213-7.2.1-036"]
def pucchRs (c : PucchCtx) : PucchRs :=
  if pucchUsesMib c then .mibSsb
  else if pucchUsesCoreset c then .coresetTypeD
  else if c.spatialRelation then .spatial
  else if c.multiSets then .activatedSets
  else .id0

theorem pucchRs_before_dedicated (c : PucchCtx) (h : c.dedicated = false) :
    pucchRs c = .mibSsb := by
  simp [pucchRs, pucchUsesMib, h]

/-- The RS index of a resource is one of the configured indexes. -/
@[req "REQ-38213-7.2.1-027"]
def pucchRsIndexValid (qd maxRs : Nat) : Bool := decide (qd < maxRs)

/-- A spatial relation maps its identifier to a `referenceSignal` of
`PUCCH-PathlossReferenceRS` through `pucch-PathlossReferenceRS-Id`. -/
@[req "REQ-38213-7.2.1-030" "REQ-38213-7.2.1-032"]
def pucchRsOfRelation (relationToId : List (Nat × Nat)) (refs : List (Nat × RsKind))
    (relation : Nat) : Option RsKind :=
  ((relationToId.find? fun e => e.1 == relation).map (·.2)).bind (rsOfId refs)

/-- The RS set may hold SS/PBCH block and CSI-RS indexes. -/
@[req "REQ-38213-7.2.1-029"]
def rsKindIndex : RsKind → Nat
  | .ssb i => i
  | .csiRs i => i

/-- `servingCellId` of the spatial relation: the RS is received on that cell. -/
@[req "REQ-38213-7.2.1-034"]
def pucchRsCell (cell : Nat) (servingCellId : Option Nat) : Nat := servingCellId.getD cell

/-- A PUCCH over several slots keeps the same `q_d`. -/
@[req "REQ-38213-7.2.1-044"]
def pucchSlotRs (qd slots : Nat) : List Nat := List.replicate slots qd

theorem pucchSlotRs_same (qd n x : Nat) (h : x ∈ pucchSlotRs qd n) : x = qd := by
  unfold pucchSlotRs at h
  exact (List.mem_replicate.1 h).2

/-! ### SRS -/

/-- The SRS RS is `pathlossReferenceRS` of the resource set, updated by a MAC CE for an aperiodic
or semi-persistent set when `enablePL-RS-UpdateForPUSCH-SRS` is provided. -/
@[req "REQ-38213-7.3.1-012" "REQ-38213-7.3.1-013"]
def srsRs (configured macCe : Option RsKind) (updateEnabled periodic : Bool) : Option RsKind :=
  if updateEnabled && !periodic then macCe.or configured else configured

/-- The MIB SS/PBCH block without a configured RS nor `enableDefaultBeamPL-ForSRS`, or before
dedicated parameters. -/
@[req "REQ-38213-7.3.1-014"]
def srsUsesMib (rsProvided defaultBeam dedicated : Bool) : Bool :=
  (!rsProvided && !defaultBeam) || !dedicated

/-- Default beam of SRS: lowest CORESET `typeD` RS, or the active PDSCH TCI state with the
lowest identifier when the cell has no CORESET. -/
@[req "REQ-38213-7.3.1-021" "REQ-38213-7.3.1-022" "REQ-38213-7.3.1-023"
  "REQ-38213-7.3.1-024"]
def srsDefaultRs (coresets : List (Nat × List Nat)) (pdschTcis : List Nat) : Option Nat :=
  if coresets.isEmpty then pdschTcis.min?
  else
    let lowest := coresets.foldl (fun best c => if c.1 < best.1 then c else best)
      (coresets.head?.getD (0, []))
    lowest.2.head?

/-- Positioning SRS: `referenceSignalPower` follows the configured kind of RS. -/
@[req "REQ-38213-7.3.1-060" "REQ-38213-7.3.1-061" "REQ-38213-7.3.1-062"]
def posRefPower (kind : Nat) (ssbServing ssbNeighbour dlPrs : Int) : Int :=
  if kind = 0 then ssbServing else if kind = 1 then ssbNeighbour else dlPrs

/-- Positioning SRS whose RS cannot be measured: the MIB SS/PBCH block in connected mode, no
transmission in inactive mode without a validity area. -/
inductive PosFallback | useRs | mibSsb | drop
  deriving Repr, DecidableEq

@[req "REQ-38213-7.3.1-063" "REQ-38213-7.3.1-064"]
def posFallback (inactive validityArea measurable rsProvided : Bool) : PosFallback :=
  if measurable && rsProvided then .useRs
  else if inactive && !validityArea && !measurable then .drop
  else .mibSsb

/-- All positioning resources of an aggregated bandwidth use the same `P_O`, `α` and `PL`. -/
@[req "REQ-38213-7.3.1-067"]
def aggregated (p0 alpha pl : Int) (resources : Nat) : List (Int × Int × Int) :=
  List.replicate resources (p0, alpha, pl)

/-! ### PRACH -/

/-- The SS/PBCH block associated with the PRACH on the initial BWP with multiplexing pattern 2
or 3, and on a non-serving cell. -/
@[req "REQ-38213-7.4-007"]
def prachUsesSsb (initialBwp pattern23 nonServing : Bool) : Bool :=
  (initialBwp && pattern23) || nonServing

/-- `referenceSignalPower` of the PRACH: with a periodic CSI-RS (configured, or `q_new` of a
link recovery) the SSB power plus `powerControlOffsetSS` (0 dB if absent). -/
@[req "REQ-38213-7.4-008" "REQ-38213-7.4-021" "REQ-38213-7.4-022"]
def prachRefPower (ssbPower : Int) (csiRs : Bool) (offset : Option Int) : Int :=
  if csiRs then ssbPower + offset.getD 0 else ssbPower

/-- The power of another cell's SS/PBCH block is used for a PDCCH order to a non-serving cell
or to another physical cell. -/
@[req "REQ-38213-7.4-016" "REQ-38213-7.4-018" "REQ-38213-7.4-019"]
def prachOrderPower (own other : Int) (nonServing otherPci : Bool) : Int :=
  if nonServing || otherPci then other else own

/-- With two RS in the active TCI state, the `typeD` one carries `powerControlOffsetSS`. -/
@[req "REQ-38213-7.4-023"]
def offsetRs (rss : List (Bool × Nat)) : Option Nat := (rss.find? (·.1)).map (·.2)

end FiveGLean.TS38213.Pl
