/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 8: sidelink resource pools

* The slots and resource blocks of a sidelink resource pool (clause 8): slots
  left after S-SSB and non-sidelink slots, reserved slots, the pool bitmap, the
  sub-channels of the contiguous and interlaced transmission structures and the
  intra-cell guard bands.
* The general PSSCH rules of clauses 8.1 and 8.1.1 and the SCI contents the UE
  sets from higher layers.
* Clause 8.1.7: reservation period in logical slots.
-/

namespace FiveGLean.TS38214.Sidelink

/-- `sl-TransmissionStructureForPSCCHandPSSCH`; an absent parameter behaves as
`contiguousRB`. -/
inductive TxStructure where
  | contiguousRB
  | interlaceRB
  deriving DecidableEq, Repr

/-- The effective structure of an optionally configured parameter. -/
def effStructure (p : Option TxStructure) : TxStructure := p.getD .contiguousRB

/-- The two uses of a sidelink resource pool. -/
structure PoolUse where
  pssch : Bool
  slPrs : Bool
  deriving DecidableEq, Repr

/-- Kind of a pool that can carry SL PRS. -/
inductive PrsPoolKind where
  | shared
  | dedicated
  deriving DecidableEq, Repr

/-- Clause 8: a pool usable for both SL PRS and PSSCH is a *shared* SL PRS
pool; one usable for SL PRS but not for PSSCH is a *dedicated* SL PRS pool. -/
@[req "REQ-38214-8-002" "REQ-38214-8-003" "REQ-38214-8-004"]
def prsPoolKind (u : PoolUse) : Option PrsPoolKind :=
  match u.slPrs, u.pssch with
  | true, true => some .shared
  | true, false => some .dedicated
  | false, _ => none

/-! ### Slots of a resource pool -/

/-- A symbol of a sidelink slot: a slot is *not* usable for sidelink when at
least one of the symbols `Y, …, Y + X − 1` is not semi-statically configured
as uplink (`isUl slot symbol`). -/
@[req "REQ-38214-8-019"]
def nonSlSlot (isUl : Nat → Nat → Bool) (y x t : Nat) : Bool :=
  (List.range x).any fun k => !isUl t (y + k)

/-- `Y`: the first sidelink symbol, `sl-StartingSymbolFirst` when both starting
symbols are provided, else `sl-StartSymbol`. -/
def firstSlSymbol (startSymbol : Nat) (firstSecond : Option (Nat × Nat)) : Nat :=
  match firstSecond with
  | some (f, _) => f
  | none => startSymbol

/-- The slots `0 … total − 1` without S-SSB slots and non-sidelink slots,
in increasing order (`(l_0, l_1, …)`). -/
@[req "REQ-38214-8-014" "REQ-38214-8-017" "REQ-38214-8-018" "REQ-38214-8-021"]
def candidateSlots (total : Nat) (isSsb nonSl : Nat → Bool) : List Nat :=
  (List.range total).filter fun t => !isSsb t && !nonSl t

/-- Number of slots of a frame numbering cycle: `10240 · 2^μ`. -/
@[req "REQ-38214-8-015"]
def slotsPerCycle (mu : Nat) : Nat := 10240 * 2 ^ mu

/-- Positions `r = ⌊m · n / N_reserved⌋` of the reserved slots among `n`
candidate slots, where `N_reserved = n mod L_bitmap`. -/
@[req "REQ-38214-8-020" "REQ-38214-8-022"]
def reservedPositions (n lbitmap : Nat) : List Nat :=
  let nres := n % lbitmap
  (List.range nres).map fun m => m * n / nres

/-- Removes the reserved slots from the candidate slots. -/
def withoutReserved (l : List Nat) (lbitmap : Nat) : List Nat :=
  (l.zipIdx.filter fun p => !(reservedPositions l.length lbitmap).contains p.2).map Prod.fst

/-- The logical slots `t'_0, t'_1, …` of a pool: slot `t_k` of the remaining
slots belongs to the pool if bit `b_{k mod L_bitmap}` is set. The list index is
the logical slot index. -/
@[req "REQ-38214-8-023" "REQ-38214-8-025" "REQ-38214-8-026" "REQ-38214-8-027"]
def poolSlots (candidates : List Nat) (bitmap : List Bool) : List Nat :=
  ((withoutReserved candidates bitmap.length).zipIdx.filter fun p =>
    bitmap.getD (p.2 % bitmap.length) false).map Prod.fst

/-- A reserved position is a position of a candidate slot. -/
theorem reservedPositions_lt (n l : Nat) (p : Nat) (hn : 0 < n)
    (h : p ∈ reservedPositions n l) : p < n := by
  simp only [reservedPositions, List.mem_map, List.mem_range] at h
  obtain ⟨m, hm, rfl⟩ := h
  have hpos : 0 < n % l := by omega
  apply Nat.div_lt_of_lt_mul
  exact Nat.mul_lt_mul_of_pos_right hm hn

/-- The pool is a sublist of the candidate slots: it keeps their increasing
order and adds no slot. -/
theorem poolSlots_sublist (c : List Nat) (b : List Bool) :
    (poolSlots c b).Sublist c := by
  have h : ∀ (l : List Nat) (q : Nat × Nat → Bool), ((l.zipIdx.filter q).map Prod.fst).Sublist l := by
    intro l q
    have h1 := (List.filter_sublist (p := q) (l := l.zipIdx)).map Prod.fst
    rwa [List.zipIdx_map_fst] at h1
  exact (h _ _).trans (h _ _)

/-- Number of slots of the pool, `T'_max`. -/
def tMaxPrime (candidates : List Nat) (bitmap : List Bool) : Nat :=
  (poolSlots candidates bitmap).length

/-! ### Resource blocks of a resource pool -/

/-- Configuration of the contiguous structure. -/
structure ContigPool where
  /-- `sl-StartRB-Subchannel`. -/
  startRb : Nat
  /-- `sl-SubchannelSize` in PRBs. -/
  subchSize : Nat
  /-- `sl-NumSubchannel`. -/
  numSubch : Nat
  deriving DecidableEq, Repr

/-- Physical resource block numbers of sub-channel `m` (contiguous structure):
`n_subCHRBstart + m · n_subCHsize + j`. -/
@[req "REQ-38214-8-007" "REQ-38214-8-030"]
def subchPrbs (p : ContigPool) (m : Nat) : List Nat :=
  (List.range p.subchSize).map fun j => p.startRb + m * p.subchSize + j

/-- Two different sub-channels share no PRB. -/
@[req "REQ-38214-8-007"]
theorem subchPrbs_disjoint (p : ContigPool) (m m' x : Nat) (hm : x ∈ subchPrbs p m)
    (hm' : x ∈ subchPrbs p m') : m = m' := by
  simp only [subchPrbs, List.mem_map, List.mem_range] at hm hm'
  obtain ⟨j, hj, rfl⟩ := hm
  obtain ⟨j', hj', h⟩ := hm'
  have key : ∀ a b : Nat, a < b → (a + 1) * p.subchSize ≤ b * p.subchSize :=
    fun a b h => Nat.mul_le_mul_right _ h
  rcases Nat.lt_trichotomy m m' with h1 | h1 | h1
  · have := key _ _ h1; rw [Nat.succ_mul] at this; omega
  · exact h1
  · have := key _ _ h1; rw [Nat.succ_mul] at this; omega

/-- A contiguous pool consists of `sl-NumSubchannel` contiguous sub-channels:
each has `sl-SubchannelSize` PRBs and the next one starts where it ends. -/
@[req "REQ-38214-8-006" "REQ-38214-8-007"]
def poolPrbs (p : ContigPool) : List Nat :=
  (List.range p.numSubch).flatMap (subchPrbs p)

theorem poolPrbs_length (p : ContigPool) :
    (poolPrbs p).length = p.numSubch * p.subchSize := by
  simp [poolPrbs, subchPrbs, List.length_flatMap, List.map_const']

/-- The last `N_PRB mod n_subCHsize` PRBs of a pool of `nPrb` PRBs are not used,
except in a dedicated SL PRS resource pool. -/
@[req "REQ-38214-8-035"]
def usablePrbs (nPrb subchSize : Nat) (dedicatedSlPrs : Bool) : Nat :=
  if dedicatedSlPrs then nPrb else nPrb - nPrb % subchSize

theorem usablePrbs_mod (nPrb s : Nat) : usablePrbs nPrb s false % s = 0 := by
  simp only [usablePrbs, Bool.false_eq_true, ite_false]
  have h := Nat.div_add_mod nPrb s
  have h' : nPrb - nPrb % s = s * (nPrb / s) := by omega
  rw [h', Nat.mul_mod_right]

/-- Interlaces of sub-channel `m` within one RB set (interlaced structure):
`sl-NumInterlacePerSubchannel` contiguous interlace indices. -/
@[req "REQ-38214-8-008" "REQ-38214-8-031" "REQ-38214-8-034"]
def subchInterlaces (perSubch m : Nat) : List Nat :=
  (List.range perSubch).map fun k => m * perSubch + k

/-- Number of sub-channels of each RB set: the number of interlaces of the RB
set divided by the number of interlaces per sub-channel. -/
@[req "REQ-38214-8-031"]
def subchPerRbSet (interlacesPerRbSet perSubch : Nat) : Nat := interlacesPerRbSet / perSubch

/-- Sub-channel `m` is indexed per RB set: in every RB set it is mapped to the
interlaces with the same indices, as pairs `(RB set, interlace)`. -/
@[req "REQ-38214-8-032" "REQ-38214-8-033"]
def subchInterlacesAllSets (rbSets : List Nat) (perSubch m : Nat) : List (Nat × Nat) :=
  rbSets.flatMap fun z => (subchInterlaces perSubch m).map fun i => (z, i)

/-- A resource block pool given by a number of RB sets starting with the lowest
RB set and ending with the highest one. -/
structure RbSetPool where
  /-- `(first RB, last RB)` of each RB set in increasing frequency. -/
  rbSets : List (Nat × Nat)
  deriving Repr

/-- Lowest and highest RB of a pool made of whole RB sets (shared spectrum in
FR1): aligned with the lowest RB of the lowest set and the highest RB of the
highest set. -/
@[req "REQ-38214-8-009"]
def RbSetPool.bounds (p : RbSetPool) : Option (Nat × Nat) :=
  match p.rbSets.head?, p.rbSets.getLast? with
  | some f, some l => some (f.1, l.2)
  | _, _ => none

/-- Source of the intra-cell guard bands: the higher layer list when configured,
else the nominal pattern of TS 38.101-1. -/
@[req "REQ-38214-8-010"]
def intraCellGuards (configured : Option (List Nat)) (nominal : List Nat) : List Nat :=
  configured.getD nominal

/-- Guard band PRBs between two adjacent RB sets are usable for PSSCH only if
channel access succeeded in both sets and the UE uses both. -/
@[req "REQ-38214-8-011"]
def guardUsable (lbtOkLow lbtOkHigh usesLow usesHigh : Bool) : Bool :=
  lbtOkLow && lbtOkHigh && usesLow && usesHigh

/-- With more than one sub-channel in the contiguous structure, PSSCH is sent on
the allocated PRBs except the guard band PRBs of the highest sub-channel(s):
`highest` are the PRBs of those sub-channels. -/
@[req "REQ-38214-8-012" "REQ-38214-8-013"]
def psschPrbsAvoidingGuards (allocated highest guards : List Nat) : List Nat :=
  allocated.filter fun prb => !(highest.contains prb && guards.contains prb)

/-- Only guard band PRBs of the highest sub-channel(s) are removed. -/
theorem psschPrbsAvoidingGuards_keeps (a h g : List Nat) (x : Nat) (hx : x ∈ a)
    (hg : x ∉ g) : x ∈ psschPrbsAvoidingGuards a h g := by
  simp [psschPrbsAvoidingGuards, hx, hg]

/-- Coexistence with LTE sidelink: the allowed SL BWP subcarrier spacings are
15 and 30 kHz. -/
def lteCoexScsAllowed (scsKhz : Nat) : Bool := scsKhz == 15 || scsKhz == 30

/-! ### Reservation period in logical slots (clause 8.1.7) -/

/-- `P' = ⌈T'_max / 10240 ms · P_rsvp⌉` for `P_rsvp` in milliseconds. -/
@[req "REQ-38214-8.1.7-001" "REQ-38214-8.1.7-004"]
def periodInLogicalSlots (tMax prsvpMs : Nat) : Nat := (tMax * prsvpMs + 10239) / 10240

/-- The converted period is monotone in the period. -/
theorem periodInLogicalSlots_mono (t a b : Nat) (h : a ≤ b) :
    periodInLogicalSlots t a ≤ periodInLogicalSlots t b := by
  unfold periodInLogicalSlots
  apply Nat.div_le_div_right
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

/-- A period of one cycle of 10240 ms is exactly `T'_max` logical slots. -/
theorem periodInLogicalSlots_cycle (t : Nat) : periodInLogicalSlots t 10240 = t := by
  unfold periodInLogicalSlots; omega

/-! ### General PSSCH rules (clauses 8.1 and 8.1.1) -/

/-- Static properties of a PSSCH transmission. -/
structure PsschTx where
  /-- Antenna ports used (subset of 1000, 1001). -/
  ports : List Nat
  /-- Number of transport blocks. -/
  transportBlocks : Nat
  transformPrecoding : Bool
  widebandPrecoding : Bool
  /-- Slot and PSCCH resource of the associated PSCCH. -/
  pscchSlot : Nat
  slot : Nat
  deriving DecidableEq, Repr

/-- The only PSSCH transmission scheme: one transport block with up to two
layers on antenna ports 1000 and 1001, wideband precoding, no transform
precoding, in the slot of its PSCCH. -/
@[req "REQ-38214-8.1-004" "REQ-38214-8.1-008" "REQ-38214-8.1-009" "REQ-38214-8.1.1-002"]
def psschWellFormed (t : PsschTx) : Bool :=
  t.transportBlocks == 1 && (t.ports == [1000] || t.ports == [1000, 1001]) &&
    !t.transformPrecoding && t.widebandPrecoding

/-- Every PSSCH transmission has an associated PSCCH in the same slot. -/
@[req "REQ-38214-8.1-001" "REQ-38214-8.1-003" "REQ-38214-8.1.1-001" "REQ-38214-8.1.2.1-001"]
def psschAssociated (t : PsschTx) : Bool := psschWellFormed t && t.pscchSlot == t.slot

/-- The number of layers follows the `Number of DMRS port` field of the SCI
(0 for one port, 1 for two ports). -/
@[req "REQ-38214-8.1-005"]
def psschLayers (numDmrsPortField : Bool) : Nat := if numDmrsPortField then 2 else 1

/-- The DM-RS antenna ports of the SCI port count, in the order of Table
8.3.1.1-3 of TS 38.212. -/
@[req "REQ-38214-8.1-010" "REQ-38214-8.1.1-002"]
def psschPorts (numDmrsPortField : Bool) : List Nat :=
  if numDmrsPortField then [1000, 1001] else [1000]

theorem psschPorts_length (f : Bool) : (psschPorts f).length = psschLayers f := by
  cases f <;> rfl

/-- The two stages of the SCI of a PSSCH: the first on PSCCH, the second inside
the PSSCH resource. -/
inductive SciCarrier where
  | pscch
  | psschResource
  deriving DecidableEq, Repr

/-- Carrier of SCI stage 1 or 2. -/
@[req "REQ-38214-8.1-002"]
def sciStageCarrier : Nat → Option SciCarrier
  | 1 => some .pscch
  | 2 => some .psschResource
  | _ => none

/-! ### Contents of the second stage SCI formats (clause 8.1) -/

/-- Second stage SCI formats. -/
inductive Sci2Format where
  | f2a
  | f2b
  | f2c
  | f2d
  deriving DecidableEq, Repr

/-- Fields of the second stage SCI formats. -/
inductive Sci2Field where
  | harqProcess | ndi | rv | sourceId | destId | harqFeedback | castType
  | csiRequest | capc | cotCastType | cotAdditionalId | remainingCot
  | zoneId | commRange
  | providingRequesting | priority | numSubch | numRbSets | period
  | windowLocation | resourceSetType | resourceCombinations | lowestSubch
  | lowestRbSet | firstResource | referenceSlot
  | prsResourceId | prsRequest | embeddedFormat
  deriving DecidableEq, Repr

/-- Fields of SCI format 2-A taken from higher layers. -/
@[req "REQ-38214-8.1-012" "REQ-38214-8.1-013" "REQ-38214-8.1-014" "REQ-38214-8.1-015"]
def sci2aIdFields : List Sci2Field := [.harqProcess, .ndi, .rv, .sourceId]

@[req "REQ-38214-8.1-016" "REQ-38214-8.1-017" "REQ-38214-8.1-018" "REQ-38214-8.1-019"]
def sci2aCastFields : List Sci2Field := [.destId, .harqFeedback, .castType, .csiRequest]

/-- The channel occupancy fields of SCI 2-A, present only when configured. -/
@[req "REQ-38214-8.1-020" "REQ-38214-8.1-021" "REQ-38214-8.1-022" "REQ-38214-8.1-023"]
def sci2aCotFields : List Sci2Field := [.capc, .cotCastType, .cotAdditionalId, .remainingCot]

/-- Fields of SCI format 2-B. -/
@[req "REQ-38214-8.1-025" "REQ-38214-8.1-026" "REQ-38214-8.1-027" "REQ-38214-8.1-028"]
def sci2bIdFields : List Sci2Field := [.harqProcess, .ndi, .rv, .sourceId]

@[req "REQ-38214-8.1-029" "REQ-38214-8.1-030" "REQ-38214-8.1-031" "REQ-38214-8.1-032"]
def sci2bCastFields : List Sci2Field := [.destId, .harqFeedback, .zoneId, .commRange]

/-- Common fields of SCI format 2-C. -/
@[req "REQ-38214-8.1-034" "REQ-38214-8.1-035" "REQ-38214-8.1-036" "REQ-38214-8.1-037"]
def sci2cIdFields : List Sci2Field := [.harqProcess, .ndi, .rv, .sourceId]

@[req "REQ-38214-8.1-038" "REQ-38214-8.1-039" "REQ-38214-8.1-040" "REQ-38214-8.1-041"]
def sci2cCastFields : List Sci2Field :=
  [.destId, .harqFeedback, .csiRequest, .providingRequesting]

/-- Fields of an SCI 2-C carrying an explicit request for inter-UE coordination
information; `Number of RB sets` only with `interlaceRB` and `Resource set type`
only when `sl-DetermineResourceType` is `UE-B's request`. -/
@[req "REQ-38214-8.1-042" "REQ-38214-8.1-043" "REQ-38214-8.1-044" "REQ-38214-8.1-045"]
def sci2cRequestFields (s : TxStructure) (ueBRequest : Bool) : List Sci2Field :=
  [.priority, .numSubch] ++ (if s = .interlaceRB then [.numRbSets] else []) ++
    [.period, .windowLocation] ++ (if ueBRequest then [.resourceSetType] else [])

@[req "REQ-38214-8.1-046" "REQ-38214-8.1-047" "REQ-38214-8.1-048"]
theorem sci2cRequest_setType (s : TxStructure) (b : Bool) :
    (.resourceSetType ∈ sci2cRequestFields s b) ↔ b = true := by
  cases s <;> cases b <;> decide

/-- Fields of an SCI 2-C conveying inter-UE coordination information. -/
@[req "REQ-38214-8.1-049" "REQ-38214-8.1-050" "REQ-38214-8.1-051" "REQ-38214-8.1-052"]
def sci2cInfoFields (s : TxStructure) : List Sci2Field :=
  [.resourceSetType, .resourceCombinations, .lowestSubch] ++
    (if s = .interlaceRB then [.lowestRbSet] else []) ++ [.firstResource, .referenceSlot]

@[req "REQ-38214-8.1-053" "REQ-38214-8.1-054" "REQ-38214-8.1-055"]
theorem sci2cInfo_lowestRbSet (s : TxStructure) :
    (.lowestRbSet ∈ sci2cInfoFields s) ↔ s = .interlaceRB := by
  cases s <;> decide

/-- Own fields of SCI format 2-D. -/
@[req "REQ-38214-8.1-057" "REQ-38214-8.1-058" "REQ-38214-8.1-059"]
def sci2dFields : List Sci2Field := [.prsResourceId, .prsRequest, .embeddedFormat]

/-- SCI 2-D embeds the fields of the SCI format its `Embedded SCI format` field
indicates, set as for that format. -/
@[req "REQ-38214-8.1-056" "REQ-38214-8.1-060" "REQ-38214-8.1-061"]
def sci2dPayload : Sci2Format → Option (List Sci2Field)
  | .f2a => some (sci2aIdFields ++ sci2aCastFields ++ sci2aCotFields)
  | .f2b => some (sci2bIdFields ++ sci2bCastFields)
  | _ => none

/-- The fields of a format (with the structure and the `Providing/Requesting`
direction of SCI 2-C). -/
@[req "REQ-38214-8.1-011" "REQ-38214-8.1-024" "REQ-38214-8.1-033"]
def sci2Fields (f : Sci2Format) (s : TxStructure) (request ueBRequest : Bool)
    (embedded : Sci2Format) : List Sci2Field :=
  match f with
  | .f2a => sci2aIdFields ++ sci2aCastFields ++ sci2aCotFields
  | .f2b => sci2bIdFields ++ sci2bCastFields
  | .f2c => sci2cIdFields ++ sci2cCastFields ++
      (if request then sci2cRequestFields s ueBRequest else sci2cInfoFields s)
  | .f2d => sci2dFields ++ (sci2dPayload embedded).getD []

/-- The UE fills each field of the format with the value indicated by higher
layers, and no other field. -/
def sci2Contents (fields : List Sci2Field) (higherLayer : Sci2Field → Nat) :
    List (Sci2Field × Nat) :=
  fields.map fun f => (f, higherLayer f)

theorem sci2Contents_values (fields : List Sci2Field) (hl : Sci2Field → Nat)
    (f : Sci2Field) (v : Nat) (h : (f, v) ∈ sci2Contents fields hl) :
    f ∈ fields ∧ v = hl f := by
  simp only [sci2Contents, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨a, ha, rfl, rfl⟩ := h
  exact ⟨ha, rfl⟩

/-! ### Checks -/

#guard reservedPositions 10 4 = [0, 5]
#guard (withoutReserved (List.range 10) 4).length = 8
#guard poolSlots (List.range 10) [true, false, true, false] = [1, 3, 6, 8]
#guard periodInLogicalSlots 10240 100 = 100
#guard periodInLogicalSlots 7000 100 = 69
#guard (sci2Fields .f2c .contiguousRB true true .f2a).length = 13

end FiveGLean.TS38214.Sidelink
