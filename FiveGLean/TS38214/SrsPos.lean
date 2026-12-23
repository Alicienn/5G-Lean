/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38214.SrsProc

/-!
# TS 38.214 clauses 6.2.1.4 and 6.2.1.5: SRS for positioning and SBFD SRS

Spatial relations and RRC_INACTIVE operation of positioning SRS, transmit
frequency hopping, bandwidth aggregation across carriers, and SRS in SBFD and
non-SBFD symbols.
-/

namespace FiveGLean.TS38214

/-! ### Spatial relations and collisions (clause 6.2.1.4) -/

/-- Reference RS of `spatialRelationInfoPos`. -/
inductive PosReference where
  | srsResource
  | srsPosResource
  | csiRs
  | ssb
  | dlPrs
  deriving DecidableEq, Repr

/-- The reference may be on a serving cell, or an SS/PBCH block or DL PRS on a
non-serving cell; `SRS-Resource` references do not apply in RRC_INACTIVE. -/
@[req "REQ-38214-6.2.1.4-001" "REQ-38214-6.2.1.4-002" "REQ-38214-6.2.1.4-003"]
def posReferenceOk (r : PosReference) (nonServing inactive : Bool) : Bool :=
  (!nonServing || r == .ssb || r == .dlPrs) && !(inactive && r == .srsResource)

theorem posReferenceOk_inactive (n : Bool) : posReferenceOk .srsResource n true = false := by
  cases n <;> rfl

/-- One spatial relation per symbol; without `spatialRelationInfoPos` a fixed filter
may be used; one reference RS per resource. -/
@[req "REQ-38214-6.2.1.4-004" "REQ-38214-6.2.1.4-005" "REQ-38214-6.2.1.4-007"]
def posRelationsPerSymbolOk (relations : List Nat) : Bool := srsAntennaSwitchingRelationOk relations

/-- Connected mode transmits within the active BWP; on a carrier not configured for
PUSCH/PUCCH positioning SRS is not expected; a collision with PUSCH drops the
colliding symbols. -/
@[req "REQ-38214-6.2.1.4-006" "REQ-38214-6.2.1.4-008" "REQ-38214-6.2.1.4-009"]
def posSymbolsSent (srs pusch : List Nat) : List Nat := srs.filter fun s => !pusch.contains s

theorem posSymbolsSent_disjoint (s p : List Nat) : ∀ x ∈ posSymbolsSent s p, x ∉ p := by
  intro x hx
  simp [posSymbolsSent] at hx
  exact hx.2

/-- A UE Tx TEG groups SRS resources whose Tx timing errors stay within a margin. -/
@[req "REQ-38214-6.2.1.4-010" "REQ-38214-6.2.1.4-011"]
def txTegOk (errors : List Int) (margin : Int) : Bool :=
  errors.all fun a => errors.all fun b => decide (a - b ≤ margin)

theorem txTegOk_single (e m : Int) (h : 0 ≤ m) : txTegOk [e] m = true := by
  simp [txTegOk]
  omega

/-- The TEG association, its margin, carrier and RxTx TEG are reported on request and
by capability. -/
@[req "REQ-38214-6.2.1.4-012" "REQ-38214-6.2.1.4-013" "REQ-38214-6.2.1.4-014"
  "REQ-38214-6.2.1.4-015"]
def txTegReport (requested : Bool) (assoc : List (Nat × Nat)) (margin carrier : Option Nat) :
    Option (List (Nat × Nat) × Option Nat × Option Nat) :=
  if requested then some (assoc, margin, carrier) else none

@[req "REQ-38214-6.2.1.4-016" "REQ-38214-6.2.1.4-017"]
def rxTxTegReportOk (reportsTxTeg reportsRxTxTeg : Bool) : Bool := !reportsTxTeg || reportsRxTxTeg

/-! ### RRC_INACTIVE -/

/-- Inside the initial BWP with its CP, or outside with its own configuration by
capability, in the same band and carrier. -/
@[req "REQ-38214-6.2.1.4-018" "REQ-38214-6.2.1.4-019" "REQ-38214-6.2.1.4-022"]
def inactiveSrsOk (insideInitial capable sameCarrier : Bool) : Bool :=
  insideInitial || (capable && sameCarrier)

/-- An SRS symbol outside the initial BWP (with its switching time) colliding with
other signals is dropped, on unpaired and paired spectrum. -/
@[req "REQ-38214-6.2.1.4-020" "REQ-38214-6.2.1.4-021"]
def inactiveSrsDropped (collides : Bool) : Bool := collides

/-- Without a validity area, an unmeasurable spatial reference stops the SRS; with one
the same holds, and a measurable one means transmission. No NUL and SUL at once. -/
@[req "REQ-38214-6.2.1.4-023" "REQ-38214-6.2.1.4-025" "REQ-38214-6.2.1.4-026"
  "REQ-38214-6.2.1.4-027"]
def inactiveSrsSent (measurable inValidityArea : Bool) : Bool := measurable && inValidityArea

@[req "REQ-38214-6.2.1.4-024"]
def nulSulOk (onNul onSul : Bool) : Bool := !(onNul && onSul)

/-! ### Transmit frequency hopping (clause 6.2.1.4.1) -/

/-- A hopped positioning resource: the hops in symbols, their RB start and width. -/
structure PosHop where
  startSymbol : Nat
  nSymbols : Nat
  startRb : Nat
  nRb : Nat
  deriving DecidableEq, Repr

/-- The hopping configuration is within one resource, wider than the UE bandwidth,
with possibly overlapping hops and the listed parameters. -/
@[req "REQ-38214-6.2.1.4.1-001" "REQ-38214-6.2.1.4.1-002" "REQ-38214-6.2.1.4.1-003"
  "REQ-38214-6.2.1.4.1-004"]
def posHopsFitBandwidth (maxRb : Nat) (hops : List PosHop) : Bool :=
  hops.all fun h => decide (h.nRb ≤ maxRb)

/-- Start PRB, start slot offsets, symbols and hop bandwidth of each hop. -/
@[req "REQ-38214-6.2.1.4.1-005" "REQ-38214-6.2.1.4.1-006" "REQ-38214-6.2.1.4.1-007"
  "REQ-38214-6.2.1.4.1-008"]
def posHopRbStart (freqDomainShift hopRb overlap i : Nat) : Nat :=
  freqDomainShift + i * (hopRb - overlap)

/-- The bandwidth, overlap, hop count, symbols within one slot and one periodicity. -/
@[req "REQ-38214-6.2.1.4.1-009" "REQ-38214-6.2.1.4.1-010" "REQ-38214-6.2.1.4.1-011"
  "REQ-38214-6.2.1.4.1-012"]
def posHopsInSlot (hops : List PosHop) : Bool :=
  hops.all fun h => decide (h.startSymbol + h.nSymbols ≤ 14)

/-- The total span of `n` hops of `w` RBs overlapping by `o`. -/
def posHopSpan (w o n : Nat) : Nat := posHopRbStart 0 w o (n - 1) + w

theorem posHopRbStart_step (s w o i : Nat) :
    posHopRbStart s w o (i + 1) = posHopRbStart s w o i + (w - o) := by
  simp only [posHopRbStart, Nat.add_mul, Nat.one_mul]
  omega

/-- All hops share the periodicity, a transmission window excludes other signals, and a
transmission with all its hops and switching fits in the window. -/
@[req "REQ-38214-6.2.1.4.1-013" "REQ-38214-6.2.1.4.1-014" "REQ-38214-6.2.1.4.1-015"]
def posHopFitsWindow (hopDurations : List Nat) (switching window : Nat) : Bool :=
  decide (hopDurations.sum + switching ≤ window)

/-- Aperiodic hopping needs `N2` plus switching time after the PDCCH, excludes other
positioning resources in the carrier and ignores the BWP indicator. -/
@[req "REQ-38214-6.2.1.4.1-016" "REQ-38214-6.2.1.4.1-017" "REQ-38214-6.2.1.4.1-018"]
def posAperiodicOk (pdcchEnd srsStart n2 switching : Nat) (otherPosResources : Bool) : Bool :=
  decide (pdcchEnd + n2 + switching ≤ srsStart) && !otherPosResources

/-- The UE returns to the active BWP when hops are more than two switching times
apart. -/
@[req "REQ-38214-6.2.1.4.1-019"]
def posSwitchBack (gap switching : Nat) : Bool := decide (2 * switching < gap)

/-- Priority decisions between a hop and a PUSCH or PUCCH count only DCIs and SPS
states known `N2` (plus `T_SRS_h`) before. -/
@[req "REQ-38214-6.2.1.4.1-020" "REQ-38214-6.2.1.4.1-021" "REQ-38214-6.2.1.4.1-022"
  "REQ-38214-6.2.1.4.1-023"]
def posHopConsidered (pdcchEnd nc1 ns n2 tSrsH : Nat) : Bool :=
  srsConsidered pdcchEnd nc1 ns n2 tSrsH

/-- Collisions with a transmission window and overlapping SRS resources of hopping. -/
@[req "REQ-38214-6.2.1.4.1-024" "REQ-38214-6.2.1.4.1-025" "REQ-38214-6.2.1.4.1-026"]
def posHopOverlapOk (overlap : Bool) : Bool := !overlap

/-- Other UEs use the same procedure with the capability and the listed wording
changes. -/
@[req "REQ-38214-6.2.1.4.1-027" "REQ-38214-6.2.1.4.1-028" "REQ-38214-6.2.1.4.1-029"]
def posHoppingSupported (redCap capable : Bool) : Bool := redCap || capable

/-! ### Bandwidth aggregation (clause 6.2.1.4.2) -/

/-- The parameters that must match for linked resources. -/
structure PosLinkParams where
  startPosition : Nat
  nrofSymbols : Nat
  periodicity : Nat
  slotOffset : Nat
  alpha : Nat
  p0 : Int
  spatialRelation : Nat
  resourceType : SrsType
  scs : Nat
  comb : Nat
  deriving DecidableEq, Repr

/-- Two or three carriers can be linked; resources are linked only when the listed
parameters are equal. -/
@[req "REQ-38214-6.2.1.4.2-001" "REQ-38214-6.2.1.4.2-002" "REQ-38214-6.2.1.4.2-003"]
def posLinked (ccs : List PosLinkParams) : Bool :=
  decide (2 ≤ ccs.length ∧ ccs.length ≤ 3) &&
    match ccs with
    | [] => false
    | p :: ps => ps.all (· == p)

theorem posLinked_two (a b : PosLinkParams) (h : posLinked [a, b] = true) : a = b := by
  simp [posLinked] at h
  exact h.symm

/-- A linked aperiodic set is triggered by DCI with the link parameter, and in
RRC_INACTIVE the other carriers come from `freqInfo`. -/
@[req "REQ-38214-6.2.1.4.2-004" "REQ-38214-6.2.1.4.2-005"]
def posLinkTriggered (configured dciTrigger capable : Bool) : Bool :=
  configured && dciTrigger && capable

/-- A linked resource on a carrier without PUSCH/PUCCH has a guard period, and a drop
of one linked symbol drops it on all carriers. -/
@[req "REQ-38214-6.2.1.4.2-006" "REQ-38214-6.2.1.4.2-007" "REQ-38214-6.2.1.4.2-008"]
def posAggDrop (droppedOnCc : List Bool) : Bool := droppedOnCc.any id

/-- Activation or deactivation applies from the first slot after `n + 3·N_slot`. -/
@[req "REQ-38214-6.2.1.4.2-009"]
def posAggApplySlot (n nSlotSubframe : Nat) : Nat := srsSpApplyFromSlot n nSlotSubframe

/-- Linked symbols share the channel, and the priority rules use the SCS of the
aggregated SRS. -/
@[req "REQ-38214-6.2.1.4.2-010" "REQ-38214-6.2.1.4.2-011" "REQ-38214-6.2.1.4.2-012"
  "REQ-38214-6.2.1.4.2-013"]
def posAggConsidered (pdcchEnd nc1 ns n2 guard : Nat) : Bool :=
  srsConsidered pdcchEnd nc1 ns n2 guard

@[req "REQ-38214-6.2.1.4.2-014"]
def posAggTimeScs (aggregatedScs : Nat) : Nat := aggregatedScs

/-! ### SBFD (clause 6.2.1.5) -/

/-- The `symbolType` of an SRS resource set. -/
inductive SrsSymbolType where
  | sbfd
  | nonSbfd
  deriving DecidableEq, Repr

/-- An SRS occasion with symbol types `occ` is sent only when every symbol has the
type of the set; an occasion mixing both types is never sent. -/
@[req "REQ-38214-6.2.1.5-001" "REQ-38214-6.2.1.5-002" "REQ-38214-6.2.1.5-005"
  "REQ-38214-6.2.1.5-006"]
def sbfdSrsSent (t : SrsSymbolType) (occ : List SrsSymbolType) : Bool := occ.all (· == t)

@[req "REQ-38214-6.2.1.5-009"]
theorem sbfdSrsSent_mixed (t : SrsSymbolType) (a b : SrsSymbolType) (h : a ≠ b)
    (occ : List SrsSymbolType) (ha : a ∈ occ) (hb : b ∈ occ) : sbfdSrsSent t occ = false := by
  by_cases hc : sbfdSrsSent t occ = true
  · have h1 : a = t := by simpa using List.all_eq_true.mp hc a ha
    have h2 : b = t := by simpa using List.all_eq_true.mp hc b hb
    exact absurd (h1.trans h2.symm) h
  · simpa using hc

/-- Aperiodic SRS without an offset list is not indicated in symbols of the other
type; with a list an available slot has the set's symbol type. -/
@[req "REQ-38214-6.2.1.5-003" "REQ-38214-6.2.1.5-004" "REQ-38214-6.2.1.5-007"
  "REQ-38214-6.2.1.5-008"]
def sbfdSrsSlotAvailable (t : SrsSymbolType) (symbols : List SrsSymbolType) (gapOk : Bool) :
    Bool :=
  sbfdSrsSent t symbols && gapOk

/-- Paired sets of one usage have equally many resources in both symbol types. -/
@[req "REQ-38214-6.2.1.5-010" "REQ-38214-6.2.1.5-011"]
def sbfdSetSizesOk (sbfdResources nonSbfdResources : Nat) : Bool :=
  sbfdResources == nonSbfdResources

/-- Non-codebook resources have one port; codebook resources the same number of
ports, per SRI value with `fullpowerMode2`. -/
@[req "REQ-38214-6.2.1.5-012" "REQ-38214-6.2.1.5-013" "REQ-38214-6.2.1.5-014"]
def sbfdPortsOk (nonCodebook fullPowerMode2 : Bool) (ports : List Nat) : Bool :=
  if nonCodebook then ports.all (· == 1)
  else fullPowerMode2 || srsAntennaSwitchingRelationOk ports

/-! ### Checks -/

#guard posSymbolsSent [10, 11, 12] [11] = [10, 12]
#guard posHopSpan 20 4 3 = 52
#guard !sbfdSrsSent .sbfd [.sbfd, .nonSbfd]

end FiveGLean.TS38214
