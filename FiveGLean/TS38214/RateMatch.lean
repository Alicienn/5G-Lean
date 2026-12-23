/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clauses 5.1.4, 5.1.4.1 and 5.1.4.2: PDSCH resource mapping and rate matching

Resource elements (REs) that are not available for the PDSCH:

* SS/PBCH block rules per RNTI (clause 5.1.4);
* `RateMatchPattern` bitmap pairs (RB level and symbol level bitmaps, `periodicityAndPattern`),
  the groups `rateMatchPatternGroup1` and `rateMatchPatternGroup2`, and the effect of DCI format
  1_0, DCI format 1_1 (`Rate matching indicator`) and SPS (clause 5.1.4.1);
* the PDCCH that scheduled the PDSCH, its DM-RS, and the aggregation level 16 candidate that shares
  the CCE of an aggregation level 8 candidate (clause 5.1.4.1);
* LTE CRS patterns (`lte-CRS-ToMatchAround`, `lte-CRS-PatternList1..4`, per `coresetPoolIndex`)
  and ZP CSI-RS (periodic, semi-persistent, aperiodic with the `ZP CSI-RS trigger` field)
  (clause 5.1.4.2).

The mapping of a slot and a frame number to the unit of `periodicityAndPattern` is not an equation
of the converted text; it is derived from the sentences of clause 5.1.4.1 (AMB-3830). The slot of
an activated semi-persistent ZP CSI-RS reuses `spApplyFromSlot` of the CSI timing module only
through the explicit parameter `startSlot` (the equation of the converted text is missing, AMB-3831).
-/

namespace FiveGLean.TS38214

/-! ### SS/PBCH block (clause 5.1.4) -/

/-- The kind of PDSCH reception for the SS/PBCH block rules of clause 5.1.4. -/
inductive RmSsbCase where
  /-- SI-RNTI with the system information indicator set to 0 -/
  | siRntiIndicator0
  /-- SI-RNTI with the system information indicator set to 1, RA-RNTI, MSGB-RNTI, P-RNTI or
  TC-RNTI -/
  | commonRnti
  /-- C-RNTI, MCS-C-RNTI, CS-RNTI, G-RNTI, G-CS-RNTI, MCCH-RNTI, Multicast MCCH-RNTI or PDSCH with
  SPS -/
  | dedicatedRnti
  deriving DecidableEq, Repr

/-- Whether the PRBs of a PDSCH are not available in an OFDM symbol because of an SS/PBCH block:
`prbHasSsb` says that the PRB contains SS/PBCH block transmission resources according to
`ssb-PositionsInBurst`, `ssbInSymbol` that an SS/PBCH block is transmitted in the symbol, and
`samePci` that the SS/PBCH block is associated with the same PCI. For SI-RNTI with indicator 0
the UE assumes that no SS/PBCH block is transmitted in the REs of the PDSCH. -/
@[req "REQ-38214-5.1.4-001" "REQ-38214-5.1.4-002" "REQ-38214-5.1.4-005"]
def rmSsbUnavailable (c : RmSsbCase) (prbHasSsb ssbInSymbol samePci : Bool) : Bool :=
  match c with
  | .siRntiIndicator0 => false
  | .commonRnti => prbHasSsb && ssbInSymbol
  | .dedicatedRnti => prbHasSsb && ssbInSymbol && samePci

/-- With SI-RNTI and indicator 0 an SS/PBCH block never makes REs unavailable. -/
theorem rmSsb_indicator0 (a b c : Bool) : rmSsbUnavailable .siRntiIndicator0 a b c = false := rfl

/-! ### RateMatchPattern (clause 5.1.4.1) -/

/-- Number of `RateMatchPattern`s configured per BWP and per serving cell: at most 4 each. -/
@[req "REQ-38214-5.1.4.1-006"]
def rmPatternCountOk (perBwp perServingCell : Nat) : Bool := perBwp ≤ 4 && perServingCell ≤ 4

/-- A `RateMatchPattern` containing a pair of reserved resources: the RB level bitmap
(`resourceBlocks`, 1 RB granularity), the symbol level bitmap (`symbolsInResourceBlock`, 14 or
28 bits for one or two slots) and the optional time domain pattern `periodicityAndPattern`. -/
structure RmPattern where
  rbBitmap : List Bool
  symBitmap : List Bool
  periodicityAndPattern : Option (List Bool)
  deriving DecidableEq, Repr

/-- The symbol level bitmap spans one or two slots (14 or 28 bits). -/
def RmPattern.wellFormed (p : RmPattern) : Bool :=
  p.symBitmap.length == 14 || p.symBitmap.length == 28

/-- Number of slots spanned by the symbol level bitmap (the duration of one unit of
`periodicityAndPattern`). -/
def RmPattern.unitSlots (p : RmPattern) : Nat := p.symBitmap.length / 14

/-- Allowed lengths of `periodicityAndPattern`, in units. -/
@[req "REQ-38214-5.1.4.1-014"]
def rmPeriodicityLengthOk (n : Nat) : Bool := [1, 2, 4, 5, 8, 10, 20, 40].contains n

/-- Unit count allowed and total duration (`n` units of `unitUs` microseconds each) at most 40 ms. -/
@[req "REQ-38214-5.1.4.1-014"]
def rmPeriodicityDurationOk (n unitUs : Nat) : Bool :=
  rmPeriodicityLengthOk n && n * unitUs ≤ 40000

/-- The slot index within the unit and the presence bit of the pair for a slot.

`slotInFrame` is the slot number in the radio frame, `slotsPerFrame` the number of slots of a
frame and `sfn` the system frame number. Without `periodicityAndPattern` the pair applies to every
slot of a radio frame and a two slot bitmap uses its first bit group in even and its second in odd
slots. With `periodicityAndPattern` the pattern restarts at every frame with `sfn mod 4 = 0`, one
bit per unit, a bit value 1 meaning that the pair is present in the unit. Returns the slot of the
symbol level bitmap to use, or `none` when the pair is not present. -/
@[req "REQ-38214-5.1.4.1-013" "REQ-38214-5.1.4.1-015" "REQ-38214-5.1.4.1-016"]
def RmPattern.slotInBitmap (p : RmPattern) (sfn slotsPerFrame slotInFrame : Nat) : Option Nat :=
  match p.periodicityAndPattern with
  | none => some (slotInFrame % p.unitSlots)
  | some bits =>
    let w := (sfn % 4) * slotsPerFrame + slotInFrame
    let patSlots := bits.length * p.unitSlots
    let r := w % patSlots
    if bits.getD (r / p.unitSlots) false then some (r % p.unitSlots) else none

/-- A resource (RB `rb`, symbol `sym` of the slot) is reserved by the pair: a bit value equal to 1
in both bitmaps, in a slot where the pair is present. -/
@[req "REQ-38214-5.1.4.1-012" "REQ-38214-5.1.4.1-011"]
def RmPattern.reserved (p : RmPattern) (sfn slotsPerFrame slotInFrame rb sym : Nat) : Bool :=
  match p.slotInBitmap sfn slotsPerFrame slotInFrame with
  | none => false
  | some s => p.rbBitmap.getD rb false && p.symBitmap.getD (14 * s + sym) false

/-- A pair without `periodicityAndPattern` and with a one slot bitmap reserves its resources in
every slot of every frame. -/
theorem rmReserved_every_slot (rbm sym : List Bool) (h : sym.length = 14)
    (sfn spf slot rb s : Nat) :
    ({ rbBitmap := rbm, symBitmap := sym, periodicityAndPattern := none } : RmPattern).reserved
      sfn spf slot rb s = (rbm.getD rb false && sym.getD s false) := by
  simp [RmPattern.reserved, RmPattern.slotInBitmap, RmPattern.unitSlots, h, Nat.mod_one]

/-! ### Groups and dynamic indication (clause 5.1.4.1) -/

/-- How the PDSCH is scheduled, as far as the rate matching of the patterns is concerned. The two
indicator bits are the bits of the `Rate matching indicator` field of DCI format 1_1 that
correspond to `rateMatchPatternGroup1` and `rateMatchPatternGroup2`. -/
inductive RmSched where
  | dci10
  | dci11 (ind1 ind2 : Bool)
  | spsActivatedBy10
  | spsActivatedBy11 (ind1 ind2 : Bool)
  deriving DecidableEq, Repr

/-- The groups of pattern indices. -/
structure RmGroups where
  group1 : List Nat
  group2 : List Nat
  deriving DecidableEq, Repr

/-- The resources of pattern `i` are not available for the PDSCH.

A pattern outside both groups is always declared not available (DCI format 1_0, 1_1 and SPS).
For a pattern in a group, DCI format 1_0 and SPS activated by DCI format 1_0 declare it not
available; for DCI format 1_1 and for SPS activated by DCI format 1_1 it is not available iff the
indicator bit of a group that contains it is 1 (the union over the two groups). -/
@[req "REQ-38214-5.1.4.1-021" "REQ-38214-5.1.4.1-022" "REQ-38214-5.1.4.1-023"
  "REQ-38214-5.1.4.1-024"]
def rmPatternBlocked (g : RmGroups) (s : RmSched) (i : Nat) : Bool :=
  let in1 := g.group1.contains i
  let in2 := g.group2.contains i
  if !in1 && !in2 then true
  else match s with
    | .dci10 => true
    | .spsActivatedBy10 => true
    | .dci11 a b => (in1 && a) || (in2 && b)
    | .spsActivatedBy11 a b => (in1 && a) || (in2 && b)

/-- A pattern that is in no group is blocked for every kind of scheduling. -/
theorem rmPatternBlocked_ungrouped (g : RmGroups) (s : RmSched) (i : Nat)
    (h1 : g.group1.contains i = false) (h2 : g.group2.contains i = false) :
    rmPatternBlocked g s i = true := by
  unfold rmPatternBlocked
  simp only [h1, h2]
  simp

/-- With DCI format 1_0 every configured pattern is blocked. -/
theorem rmPatternBlocked_dci10 (g : RmGroups) (i : Nat) : rmPatternBlocked g .dci10 i = true := by
  unfold rmPatternBlocked
  split <;> simp_all

/-- Setting an indicator bit to 1 never makes a pattern available again. -/
theorem rmPatternBlocked_mono (g : RmGroups) (a b a' b' : Bool) (i : Nat)
    (ha : a = true → a' = true) (hb : b = true → b' = true) :
    rmPatternBlocked g (.dci11 a b) i = true → rmPatternBlocked g (.dci11 a' b') i = true := by
  unfold rmPatternBlocked
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all <;> (intro h; rcases h with h | h <;> simp_all)

/-- `true` if one of the patterns is reserved at the resource and blocked (not available). -/
def rmAnyBlocked (g : RmGroups) (s : RmSched) (sfn spf slot rb sym : Nat) :
    List RmPattern → Nat → Bool
  | [], _ => false
  | p :: ps, i =>
    (p.reserved sfn spf slot rb sym && rmPatternBlocked g s i) ||
      rmAnyBlocked g s sfn spf slot rb sym ps (i + 1)

/-- The resource is not available for the PDSCH because of the configured `RateMatchPattern`s:
the union of the reserved resources of all the blocked patterns. -/
def rmPatternsUnavailable (ps : List RmPattern) (g : RmGroups) (s : RmSched)
    (sfn spf slot rb sym : Nat) : Bool :=
  rmAnyBlocked g s sfn spf slot rb sym ps 0

/-- The rate matching is only applied in the slots where the patterns are present: no pattern at
all means that nothing is reserved. -/
theorem rmPatternsUnavailable_nil (g : RmGroups) (s : RmSched) (sfn spf slot rb sym : Nat) :
    rmPatternsUnavailable [] g s sfn spf slot rb sym = false := rfl

/-! ### PDCCH that scheduled the PDSCH (clause 5.1.4.1) -/

/-- If the UE monitors aggregation level 8 and 16 candidates with the same starting CCE index in a
non-interleaved CORESET of one OFDM symbol and the detected PDCCH has aggregation level 8, the
resources of the aggregation level 16 candidate are not available for the PDSCH. -/
@[req "REQ-38214-5.1.4.1-027"]
def rmAl16Unavailable (detectedAl : Nat) (monitorsAl8And16SameStartCce nonInterleaved oneSymbol :
    Bool) : Bool :=
  monitorsAl8And16SameStartCce && nonInterleaved && oneSymbol && detectedAl == 8

/-- The REGs whose DM-RS are the "associated PDCCH DM-RS": all the REGs of the CORESET when
`precoderGranularity` is `allContiguousRBs`, otherwise the REGs of the PDCCH. -/
@[req "REQ-38214-5.1.4.1-031" "REQ-38214-5.1.4.1-032"]
def rmAssociatedDmrsRegs (allContiguousRBs : Bool) (coresetRegs pdcchRegs : List Nat) :
    List Nat :=
  if allContiguousRBs then coresetRegs else pdcchRegs

/-- The REs of the detected PDCCH (or of the two PDCCH candidates when the reception includes two
candidates) and of the associated DM-RS are not available for a PDSCH that overlaps with the
CORESET containing the PDCCH. -/
@[req "REQ-38214-5.1.4.1-029" "REQ-38214-5.1.4.1-030"]
def rmPdcchUnavailable (pdcch1 : Nat → Bool) (pdcch2 : Option (Nat → Bool))
    (dmrs : Nat → Bool) (re : Nat) : Bool :=
  pdcch1 re || (match pdcch2 with | none => false | some f => f re) || dmrs re

/-- The union of the PDCCH and DM-RS resources contains each of its parts. -/
theorem rmPdcchUnavailable_dmrs (p1 : Nat → Bool) (p2 : Option (Nat → Bool)) (d : Nat → Bool)
    (re : Nat) (h : d re = true) : rmPdcchUnavailable p1 p2 d re = true := by
  simp [rmPdcchUnavailable, h]

/-! ### LTE CRS (clause 5.1.4.2) -/

/-- One `RateMatchPatternLTE-CRS`: the LTE-CRS-vshift (0 to 5), the number of CRS ports, the offset
`carrierFreqDL` in units of 15 kHz subcarriers from point A, the LTE carrier bandwidth, and the
optional MBSFN subframe configuration. -/
structure RmLteCrsPattern where
  vShift : Nat
  nrofCrsPorts : Nat
  carrierFreqDL : Nat
  carrierBandwidthDL : Nat
  mbsfnSubframeConfigured : Bool
  deriving DecidableEq, Repr

/-- The number of CRS ports is 1, 2 or 4 and the v-shift is one of the 6 values. -/
def RmLteCrsPattern.valid (p : RmLteCrsPattern) : Bool :=
  [1, 2, 4].contains p.nrofCrsPorts && p.vShift < 6

/-- The LTE CRS rate matching applies only to a PDSCH of 15 kHz subcarrier spacing. -/
def rmLteCrsApplies (scsKHz : Nat) : Bool := scsKHz == 15

/-- The RRC lists of LTE CRS patterns of a serving cell (pattern identifiers). `legacy` is
`lte-CRS-ToMatchAround`, `l1` to `l4` are `lte-CRS-PatternList1-r16`, `-List2-r16`, `-List3-r18`
and `-List4-r18`. `twoPools` says that `PDCCH-Config` contains two different values of
`coresetPoolIndex` and `perPool` that `crs-RateMatch-PerCoresetPoolIndex` is configured. -/
structure RmLteCrsCfg where
  legacy : List Nat := []
  l1 : List Nat := []
  l2 : List Nat := []
  l3 : List Nat := []
  l4 : List Nat := []
  twoPools : Bool := false
  perPool : Bool := false
  deriving DecidableEq, Repr

/-- The LTE CRS patterns declared not available for a PDSCH associated with `coresetPoolIndex`
`pool` (0 or 1).

* without two pool indices, the Release 16 list 1 and the Release 18 lists 3 and 4 are used;
* with two pool indices and `crs-RateMatch-PerCoresetPoolIndex`, list 1 (Release 16) and list 3
  (Release 18) for pool 0, list 2 and list 4 for pool 1;
* with two pool indices otherwise, all the lists. -/
@[req "REQ-38214-5.1.4.2-011" "REQ-38214-5.1.4.2-012" "REQ-38214-5.1.4.2-013"
  "REQ-38214-5.1.4.2-014"]
def rmLteCrsBlocked (c : RmLteCrsCfg) (pool : Nat) : List Nat :=
  c.legacy ++
    (if !c.twoPools then c.l1 ++ c.l3 ++ c.l4
     else if c.perPool then (if pool == 0 then c.l1 ++ c.l3 else c.l2 ++ c.l4)
     else c.l1 ++ c.l2 ++ c.l3 ++ c.l4)

/-- The Release 18 rule with two pool indices (lists 3 and 4). -/
@[req "REQ-38214-5.1.4.2-015" "REQ-38214-5.1.4.2-016" "REQ-38214-5.1.4.2-017"]
def rmLteCrsBlockedR18 (c : RmLteCrsCfg) (pool : Nat) : List Nat :=
  if c.perPool then (if pool == 0 then c.l3 else c.l4) else c.l3 ++ c.l4

/-- The Release 18 patterns are contained in the blocked patterns with two pool indices. -/
theorem rmLteCrsBlockedR18_sub (c : RmLteCrsCfg) (pool : Nat) (h : c.twoPools = true) :
    ∀ x ∈ rmLteCrsBlockedR18 c pool, x ∈ rmLteCrsBlocked c pool := by
  intro x hx
  unfold rmLteCrsBlockedR18 at hx
  unfold rmLteCrsBlocked
  cases hp : c.perPool <;> cases hpool : (pool == 0) <;>
    simp_all [List.mem_append]

/-! ### ZP CSI-RS (clause 5.1.4.2) -/

/-- Time domain behaviour of a ZP CSI-RS resource set. -/
inductive ZpKind where
  | periodic
  | semiPersistent
  | aperiodic
  deriving DecidableEq, Repr

/-- At most 16 ZP CSI-RS resources per resource set. -/
@[req "REQ-38214-5.1.4.2-018"]
def zpSetSizeOk (n : Nat) : Bool := n ≤ 16

/-- Whether the REs of a ZP CSI-RS resource set are not available for the PDSCH.

* periodic: always;
* semi-persistent: when the activation is applied;
* aperiodic: when triggered, except that with DCI format 1_0 (and SPS activated by DCI format 1_0)
  the aperiodic ZP CSI-RS resources are available for the PDSCH. -/
@[req "REQ-38214-5.1.4.2-019" "REQ-38214-5.1.4.2-020" "REQ-38214-5.1.4.2-043"]
def zpUnavailable (k : ZpKind) (appliedOrTriggered : Bool) (s : RmSched) : Bool :=
  match k with
  | .periodic => true
  | .semiPersistent => appliedOrTriggered
  | .aperiodic =>
    appliedOrTriggered && (match s with | .dci10 => false | .spsActivatedBy10 => false | _ => true)

/-- An aperiodic ZP CSI-RS never makes REs unavailable for DCI format 1_0. -/
theorem zpUnavailable_aperiodic_dci10 (b : Bool) : zpUnavailable .aperiodic b .dci10 = false := by
  simp [zpUnavailable]

/-- Maximum number of aperiodic ZP CSI-RS resource sets per BWP. -/
@[req "REQ-38214-5.1.4.2-038"]
def zpMaxAperiodicSets : Nat := 3

/-- Bit length of the DCI field `ZP CSI-RS trigger` for `n ≤ 3` configured aperiodic resource sets
(`⌈log2 (n + 1)⌉`, at most 2 bits). -/
@[req "REQ-38214-5.1.4.2-039"]
def zpTriggerBits (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

theorem zpTriggerBits_le (n : Nat) (h : n ≤ zpMaxAperiodicSets) : zpTriggerBits n ≤ 2 := by
  unfold zpMaxAperiodicSets at h
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases this with h | h | h | h <;> subst h <;> decide

/-- Codepoint of the `ZP CSI-RS trigger` field of DCI format 1_1: codepoint `00` triggers
nothing; codepoints `01`, `10`, `11` trigger the aperiodic resource set with `ZP-CSI-RS-ResourceSetId`
1, 2, 3. -/
@[req "REQ-38214-5.1.4.2-040" "REQ-38214-5.1.4.2-041" "REQ-38214-5.1.4.2-042"]
def zpTriggeredSet (codepoint : Nat) : Option Nat :=
  if codepoint = 0 then none else if codepoint ≤ 3 then some codepoint else none

theorem zpTriggeredSet_spec (c : Nat) (h : c ≤ 3) :
    zpTriggeredSet c = if c = 0 then none else some c := by
  unfold zpTriggeredSet; split <;> simp_all <;> omega

/-- The triggered aperiodic ZP CSI-RS is applied to all the slots of the PDSCHs scheduled (or
activated for SPS) by the PDCCH that contains the trigger. -/
def zpAppliedSlots (pdschSlots : List Nat) : List Nat := pdschSlots

/-- First slot from which the activation (or the cessation after a deactivation) of a
semi-persistent ZP CSI-RS applies, `n` being the slot of the PUCCH with the HARQ-ACK of the
command: the first slot after `n + 3 · N_slot^{subframe,μ}` (plus `K-Mac` slots if provided).
`nSlotSubframe` is the number of slots per subframe of the PUCCH numerology. -/
@[req "REQ-38214-5.1.4.2-046" "REQ-38214-5.1.4.2-047"]
def zpSpApplyFromSlot (n nSlotSubframe : Nat) (mu : Nat := 0) (muKMac : Nat := 0)
    (kMac : Nat := 0) : Nat :=
  n + 3 * nSlotSubframe + 2 ^ mu * kMac / 2 ^ muKMac + 1

theorem zpSpApplyFromSlot_gt (n s m mk k : Nat) : n < zpSpApplyFromSlot n s m mk k := by
  unfold zpSpApplyFromSlot
  generalize 2 ^ m * k / 2 ^ mk = q
  omega

end FiveGLean.TS38214
