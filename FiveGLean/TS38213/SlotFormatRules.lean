/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.SlotFormat
import FiveGLean.TS38214.Alloc

/-!
# TS 38.213 clause 11.1: SBFD, configured traffic, directional collisions and DCI format 2_0

Symbols are counted on one timeline (`slot * 14 + symbol`). Times such as `T_proc,2` are
given in symbols by the caller. The behaviour after a detected DCI format is modelled as a
decision on each symbol set; whether a DCI was detected is an input.
-/

namespace FiveGLean.TS38213.SlotRules

open SlotFormat

/-! ### SBFD symbols -/

/-- A downlink or flexible symbol inside the configured range of SBFD symbols is an SBFD
symbol; uplink symbols of the common configuration never are. The range runs from
`first` to `last` (both inclusive, on the symbol timeline). -/
@[req "REQ-38213-11.1-040" "REQ-38213-11.1-041" "REQ-38213-11.1-043" "REQ-38213-11.1-048"]
def isSbfd (semi : Sym) (first last t : Nat) : Bool := semi != .U && first ≤ t && t ≤ last

theorem uplink_not_sbfd (first last t : Nat) : isSbfd .U first last t = false := by
  simp [isSbfd]

/-- Length in milliseconds (times 8, to stay integral) of the configuration period of the
SBFD symbols: `P`, or `P + P₂` when `pattern2` is provided. -/
@[req "REQ-38213-11.1-049" "REQ-38213-11.1-050"]
def sbfdPeriod (p : Nat) (p2 : Option Nat) : Nat := p + p2.getD 0

/-- The RBs of an uplink or downlink sub-band: the RIV (with a size of 275 RBs) gives a
start and a length, both counted from `offsetToCarrier`. -/
@[req "REQ-38213-11.1-047"]
def subBand (offsetToCarrier riv : Nat) : Nat × Nat :=
  let r := TS38214.rivDecode 275 riv
  (offsetToCarrier + r.1, r.2)

/-- In an SBFD symbol the UE uses only RBs that are both in the active BWP and in the
sub-band of the same direction. -/
@[req "REQ-38213-11.1-066"]
def rbUsable (bwp subband : Nat × Nat) (rb : Nat) : Bool :=
  (bwp.1 ≤ rb && rb < bwp.1 + bwp.2) && (subband.1 ≤ rb && rb < subband.1 + subband.2)

/-- No uplink transmission in SBFD symbols that carry SS/PBCH blocks of the active BWP. -/
@[req "REQ-38213-11.1-067"]
def sbfdUlAllowed (sbfd ssbSymbol : Bool) : Bool := !(sbfd && ssbSymbol)

/-- All elements have the same kind (all SBFD or all non-SBFD). -/
def sameKind (kinds : List Bool) : Bool := kinds.all id || kinds.all (!·)

/-- Repetitions, and the transmissions after a latest activation, stay in symbols of one
kind unless the UE is provided `sbfd-Config2-Transmission` (for `receptions`:
`sbfd-Config2-Reception`). -/
@[req "REQ-38213-11.1-060" "REQ-38213-11.1-061" "REQ-38213-11.1-064" "REQ-38213-11.1-065"]
def repetitionKindsOk (config2 : Bool) (kinds : List Bool) : Bool := config2 || sameKind kinds

/-- Type 1 CG PUSCH and periodic or semi-persistent PUCCH or SRS stay in symbols of one
kind, and a PUCCH occasion that is mapped to both kinds is not transmitted. -/
@[req "REQ-38213-11.1-051" "REQ-38213-11.1-052" "REQ-38213-11.1-062"]
def occasionSent (kinds : List Bool) : Bool := sameKind kinds

/-- With `sbfd-Config2`, the first transmission or reception can be in non-SBFD symbols and
the second in SBFD symbols. -/
@[req "REQ-38213-11.1-053" "REQ-38213-11.1-054" "REQ-38213-11.1-055" "REQ-38213-11.1-056"]
theorem config2_mixes (kinds : List Bool) : repetitionKindsOk true kinds = true := by
  simp [repetitionKindsOk]

theorem single_kind (b : Bool) : occasionSent [b] = true := by
  cases b <;> rfl

/-! ### Configured reception and transmission without DCI format 2_0 -/

/-- A reception configured by higher layers on a set of symbols happens unless a DCI format
indicates an uplink transmission in one of them. -/
@[req "REQ-38213-11.1-088"]
def configuredRxHappens (set dciUl : List Nat) : Bool := set.all fun s => !dciUl.contains s

/-- A symbol is too close to the PDCCH to be cancelled: it starts within `tproc` symbols
after the last symbol `pdcchLast` of the PDCCH reception. -/
def tooLate (pdcchLast tproc s : Nat) : Bool := s ≤ pdcchLast + tproc

/-- Without `partialCancellation`: nothing is cancelled if the first symbol of the set is
within `T_proc,2`, otherwise the whole transmission is. -/
@[req "REQ-38213-11.1-092"]
def cancelFull (set : List Nat) (pdcchLast tproc : Nat) : List Nat :=
  if set.head?.any (tooLate pdcchLast tproc) then [] else set

/-- With `partialCancellation`: the symbols that are not within `T_proc,2` are cancelled.
The same holds for SRS on the symbols of the indicated reception. -/
@[req "REQ-38213-11.1-093" "REQ-38213-11.1-094" "REQ-38213-11.1-095" "REQ-38213-11.1-096"]
def cancelPartial (set : List Nat) (pdcchLast tproc : Nat) : List Nat :=
  set.filter fun s => !tooLate pdcchLast tproc s

theorem cancelFull_cases (set : List Nat) (l t : Nat) :
    cancelFull set l t = [] ∨ cancelFull set l t = set := by
  unfold cancelFull
  split <;> simp

theorem cancelPartial_late (set : List Nat) (l t s : Nat) (h : s ∈ cancelPartial set l t) :
    l + t < s := by
  simp [cancelPartial, tooLate] at h
  omega

/-- On symbols indicated as uplink, no PDCCH, PDSCH, CSI-RS or (without measurement gap)
DL PRS is received, even if the overlap is partial. -/
@[req "REQ-38213-11.1-098" "REQ-38213-11.1-099"]
def semiRxAllowed (set : List Sym) : Bool := set.all (· != .U)

/-- On symbols indicated as downlink and not as SBFD, nothing is transmitted, even if the
overlap is partial. -/
@[req "REQ-38213-11.1-100"]
def semiTxAllowed (set : List (Sym × Bool)) : Bool := set.all fun x => x.1 != .D || x.2

/-- On flexible symbols (or SBFD symbols) the UE is not configured both to transmit and to
receive. -/
@[req "REQ-38213-11.1-101"]
def flexConfigOk (hasTx hasRx : Bool) : Bool := !(hasTx && hasRx)

/-- Symbols of SS/PBCH blocks and of the CORESET of Type0-PDCCH are not indicated as
uplink. -/
@[req "REQ-38213-11.1-103" "REQ-38213-11.1-114" "REQ-38213-11.1-115"]
def notUplinkOk (semi : Sym) : Bool := semi != .U

/-- Symbols of a PRACH occasion are not indicated as downlink unless they are SBFD. -/
@[req "REQ-38213-11.1-112"]
def prachSymbolOk (semi : Sym) (sbfd : Bool) : Bool := semi != .D || sbfd

/-- No PDCCH, PDSCH or CSI-RS in a slot if the reception overlaps a valid PRACH occasion
(symbols `first` to `last`) or the `ngap` symbols before it. -/
@[req "REQ-38213-11.1-111"]
def prachBlocksRx (first last ngap : Nat) (rx : List Nat) : Bool :=
  rx.any fun s => first ≤ s + ngap && s ≤ last

/-- A multi-slot scheduled PDSCH skips the slots where a scheduled symbol is uplink. -/
@[req "REQ-38213-11.1-117"]
def pdschSlots (slots : List (List Sym)) : List (List Sym) := slots.filter semiRxAllowed

/-- A multi-slot scheduled PUSCH skips the slots where a scheduled symbol is downlink. -/
@[req "REQ-38213-11.1-118"]
def puschSlots (slots : List (List Sym)) : List (List Sym) :=
  slots.filter fun s => s.all (· != .D)

theorem pdschSlots_uplink (s : List Sym) (slots : List (List Sym)) (h : s ∈ pdschSlots slots) :
    .U ∉ s := by
  simp [pdschSlots, semiRxAllowed, List.mem_filter] at h
  intro hu
  exact (h.2 _ hu) rfl

/-! ### Directional collision handling on multiple serving cells -/

/-- Directional collision handling applies to a UE with several serving cells that is
provided `directionalCollisionHandling-r16`, indicates the half-duplex CA capability and is
not configured to monitor DCI format 2_0. -/
@[req "REQ-38213-11.1-105" "REQ-38213-11.1-106" "REQ-38213-11.1-107"]
def collisionApplies (cells : Nat) (provided halfDuplex monitorsDci20 : Bool) : Bool :=
  decide (1 < cells) && provided && halfDuplex && !monitorsDci20

/-- A serving cell of the set: its index, frequency band and whether it is active. -/
structure CaCell where
  index : Nat
  band : Nat
  active : Bool
  deriving DecidableEq, Repr

/-- The reference cell of a band (`some b`, UE with simultaneous Rx and Tx between bands)
or of all cells (`none`): the active cell with the smallest index. -/
@[req "REQ-38213-11.1-123" "REQ-38213-11.1-124" "REQ-38213-11.1-125"]
def referenceCell (cells : List CaCell) (band : Option Nat) : Option Nat :=
  ((cells.filter fun c => c.active && band.all (· == c.band)).map (·.index)).min?

/-- Direction of a symbol on the reference cell: the semi-static one, or, for a flexible
symbol, the direction of the higher layer configuration (`cfgUl`: SRS, PUCCH, PUSCH or
PRACH; `cfgDl`: PDCCH, PDSCH or CSI-RS). -/
@[req "REQ-38213-11.1-127" "REQ-38213-11.1-128" "REQ-38213-11.1-129"]
def refDirection (semi : Sym) (cfgUl cfgDl : Bool) : Sym :=
  match semi with
  | .F => if cfgUl then .U else if cfgDl then .D else .F
  | d => d

/-- Cells of the same band do not have opposite semi-static directions on a symbol. -/
@[req "REQ-38213-11.1-130" "REQ-38213-11.1-131"]
def sameBandOk (ref other : Sym) : Bool := dedConsistent ref other

/-- For cells of the same band, a UE does not expect a DCI scheduling a transmission on
another cell on a symbol that is downlink on the reference cell, or that is flexible there
and configured for reception. -/
@[req "REQ-38213-11.1-132" "REQ-38213-11.1-133"]
def sameBandDciTxOk (refSemi : Sym) (refCfgDl dciTxOther : Bool) : Bool :=
  !(dciTxOther && (refSemi = .D || (refSemi = .F && refCfgDl)))

/-- Higher layer configured transmission on another cell over a set of symbols: allowed unless
one of them is downlink on the reference cell (indicated or configured for reception). -/
@[req "REQ-38213-11.1-143"]
def otherMayTransmit (refDirs : List Sym) : Bool := refDirs.all (· != .D)

/-- Higher layer configured reception on another cell over a set of symbols: allowed unless one
of them is uplink on the reference cell (indicated or configured for transmission). -/
@[req "REQ-38213-11.1-145"]
def otherMayReceive (refDirs : List Sym) : Bool := refDirs.all (· != .U)

/-- On a symbol with a direction on the reference cell, configured transmission and
configured reception on another cell are never both allowed. -/
theorem no_configured_collision (d : Sym) (h : d ≠ .F) :
    ¬ (otherMayTransmit d = true ∧ otherMayReceive d = true) := by
  cases d <;> simp_all [otherMayTransmit, otherMayReceive]

/-- A DCI scheduled reception on another cell is not expected on a symbol that is uplink on
the reference cell, nor a configured transmission on a flexible reference symbol together
with such a DCI. -/
@[req "REQ-38213-11.1-141" "REQ-38213-11.1-142"]
def dciRxOk (refSemi : Sym) (refCfgUl dciRxOther : Bool) : Bool :=
  !(dciRxOther && (refSemi = .U || (refSemi = .F && refCfgUl)))

/-- The UE does not expect two DCI formats that schedule opposite directions on a symbol of
two cells. -/
@[req "REQ-38213-11.1-147"]
def dciPairOk (first second : Option Sym) : Bool :=
  match first, second with
  | some a, some b => dedConsistent a b
  | _, _ => true

/-- For cells of different bands, a symbol with opposite semi-static directions on the
other and the reference cell is treated as flexible on the other cell: higher layer
configured signals are then not required to be received nor transmitted there. -/
@[req "REQ-38213-11.1-136"]
def otherAssumed (ref other : Sym) : Sym := if dedConsistent ref other then other else .F

/-! ### DCI format 2_0: reference SCS and splitting -/

/-- The SCS configuration of an active BWP is not smaller than the reference SCS
configuration of the slot format. -/
@[req "REQ-38213-11.1.1-818" "REQ-38213-11.1.1-825" "REQ-38213-11.1.1-826" "REQ-38213-11.1.1-833"]
def muOk (mu muSfi : Nat) : Bool := muSfi ≤ mu

/-- A reference SCS configuration is 0, 1 or 2 in FR1 and 2 or 3 in FR2. -/
@[req "REQ-38213-11.1.1-841"]
def refScsValid (fr1 : Bool) (mu : Nat) : Bool := if fr1 then mu ≤ 2 else mu == 2 || mu == 3

/-- A slot format for reference SCS `muSfi` applied to a BWP with SCS `mu`: each symbol of
the format covers `2^(mu - muSfi)` consecutive symbols. -/
@[req "REQ-38213-11.1.1-817" "REQ-38213-11.1.1-819" "REQ-38213-11.1.1-827" "REQ-38213-11.1.1-828"]
def expandFormat (f : List Sym) (d : Nat) : List Sym := f.flatMap (List.replicate (2 ^ d))

theorem expandFormat_length (f : List Sym) (d : Nat) :
    (expandFormat f d).length = f.length * 2 ^ d := by
  induction f with
  | nil => simp [expandFormat]
  | cons a t ih =>
    simp only [expandFormat, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_cons] at ih ⊢
    rw [ih, Nat.add_mul]
    omega

/-- Splits one group of values of `slotFormats` of an SFI-index value into the slot formats
of the reference DL BWP and of the reference UL BWP (paired spectrum). -/
@[req "REQ-38213-11.1.1-820" "REQ-38213-11.1.1-823" "REQ-38213-11.1.1-824"]
def splitPaired (muDl muUl : Nat) (group : List Nat) : List Nat × List Nat :=
  if muUl ≤ muDl then
    (group.take (2 ^ (muDl - muUl)), group.drop (2 ^ (muDl - muUl)))
  else
    (group.take 1, group.drop 1)

/-- With `2^Δ + 1` values in a group, one side gets `2^Δ` of them and the other one. -/
theorem splitPaired_sizes (muDl muUl : Nat) (group : List Nat)
    (h : group.length = 2 ^ (muDl - muUl + (muUl - muDl)) + 1) :
    (splitPaired muDl muUl group).1.length = 2 ^ (muDl - muUl) ∧
      (splitPaired muDl muUl group).2.length = 2 ^ (muUl - muDl) := by
  unfold splitPaired
  split
  case isTrue hle =>
    have hz : muUl - muDl = 0 := by omega
    rw [hz, Nat.add_zero] at h
    simp [hz, h]
  case isFalse hlt =>
    have hz : muDl - muUl = 0 := by omega
    rw [hz, Nat.zero_add] at h
    simp [hz, h]

/-- The same split for a first and a supplementary UL carrier. -/
@[req "REQ-38213-11.1.1-829" "REQ-38213-11.1.1-830" "REQ-38213-11.1.1-831" "REQ-38213-11.1.1-832"]
def splitSul (mu muSul : Nat) (group : List Nat) : List Nat × List Nat :=
  (group.take (2 ^ (mu - muSul)), group.drop (2 ^ (mu - muSul)))

/-- Normal cyclic prefix symbols that overlap symbol `i` of a slot with extended cyclic
prefix (12 symbols over the duration of 14). -/
def ecpOverlap (i : Nat) : List Nat := [i * 14 / 12, ((i + 1) * 14 - 1) / 12]

/-- Format of a slot with extended CP, from the format with normal CP: downlink or uplink
if every overlapping symbol is; flexible if one of them is flexible or if they are a
downlink and an uplink symbol. -/
@[req "REQ-38213-11.1.1-837" "REQ-38213-11.1.1-838" "REQ-38213-11.1.1-839" "REQ-38213-11.1.1-840"]
def ecpSym (normal : List Sym) (i : Nat) : Sym :=
  let over := (ecpOverlap i).filterMap (normal[·]?)
  if over.all (· == .D) then .D else if over.all (· == .U) then .U else .F

def ecpFormat (normal : List Sym) : List Sym := (List.range 12).map (ecpSym normal)

theorem ecpFormat_length (normal : List Sym) : (ecpFormat normal).length = 12 := by
  simp [ecpFormat]

/-- All extended CP symbols of an all-downlink slot are downlink. -/
theorem ecpFormat_allDl : ecpFormat (List.replicate 14 .D) = List.replicate 12 .D := by
  decide

/-! ### DCI format 2_0: what the UE does on a symbol set -/

/-- An SFI that marks symbols as uplink is not combined with a DCI scheduling a reception
there, and an SFI marking them as downlink is not combined with a DCI (or RAR grant)
scheduling a transmission. -/
@[req "REQ-38213-11.1.1-842" "REQ-38213-11.1.1-843" "REQ-38213-11.1.1-859" "REQ-38213-11.1.1-861"]
def sfiDciOk (sfi : Sym) (dciRx dciTx : Bool) : Bool :=
  !(sfi = .U && dciRx) && !(sfi = .D && dciTx)

/-- A symbol once announced inside the remaining channel occupancy (ending at `oldEnd`) is
never later announced outside it. -/
@[req "REQ-38213-11.1.1-844"]
def cotMonotone (oldEnd newEnd : Nat) : Bool := oldEnd ≤ newEnd

/-- The UE ignores the SFI on SBFD symbols. -/
@[req "REQ-38213-11.1.1-846"]
def sfiOnSymbol (sbfd : Bool) (semi : Sym) (sfi : Option Sym) : Sym :=
  if sbfd then semi else effectiveSym semi sfi

/-- The SFI does not indicate uplink on SS/PBCH block or Type0 CORESET symbols, nor
downlink on a PRACH occasion or its gap. -/
@[req "REQ-38213-11.1.1-847" "REQ-38213-11.1.1-848" "REQ-38213-11.1.1-849"]
def sfiProtectedOk (ssbOrCoreset0 prach : Bool) (sfi : Sym) : Bool :=
  !(ssbOrCoreset0 && sfi = .U) && !(prach && sfi = .D)

/-- What the UE is asked to do on a set of flexible symbols. -/
inductive Activity
  | pdcchCoreset
  | dciRx
  | dciTx
  | cfgPdschCsiRs
  | cfgDlPrs
  | cfgUl
  | cfgSrs
  deriving DecidableEq, Repr

/-- Flexible symbols with a DCI format 2_0 whose value is not 255: whether the activity
takes place, for the indicated direction `sfi` (and, for configured PDSCH and CSI-RS,
whether the set is inside the remaining channel occupancy). -/
@[req "REQ-38213-11.1.1-851" "REQ-38213-11.1.1-855" "REQ-38213-11.1.1-856" "REQ-38213-11.1.1-857"]
def withSfi (a : Activity) (sfi : Sym) (inCot : Bool) : Bool :=
  match a with
  | .pdcchCoreset => sfi = .D
  | .dciRx => sfi != .U
  | .dciTx => sfi != .D
  | .cfgPdschCsiRs => sfi = .D && inCot
  | .cfgDlPrs => sfi != .U
  | .cfgUl => sfi = .U
  | .cfgSrs => sfi = .U

/-- On flexible symbols indicated flexible, scheduled reception and transmission happen
(they need the DCI), configured reception of PDSCH and CSI-RS and configured transmission
do not. -/
@[req "REQ-38213-11.1.1-852" "REQ-38213-11.1.1-853" "REQ-38213-11.1.1-854" "REQ-38213-11.1.1-858"]
theorem withSfi_flexible (inCot : Bool) :
    withSfi .dciRx .F inCot = true ∧ withSfi .dciTx .F inCot = true ∧
      withSfi .cfgPdschCsiRs .F inCot = false ∧ withSfi .cfgSrs .F inCot = false := by
  cases inCot <;> decide

/-- Flexible symbols without a DCI format 2_0: configured PDSCH is not received (`isPdsch`),
CSI-RS only inside the channel occupancy of `CO-DurationsPerCell`, DL PRS is received, configured
uplink only with `enableConfiguredUL` (otherwise it is cancelled with the `T_proc,2`
rule). -/
@[req "REQ-38213-11.1.1-878" "REQ-38213-11.1.1-879" "REQ-38213-11.1.1-880" "REQ-38213-11.1.1-892"]
def withoutSfi (a : Activity) (isPdsch coDurations inCot enableConfiguredUl : Bool) : Bool :=
  match a with
  | .pdcchCoreset | .dciRx | .dciTx | .cfgDlPrs => true
  | .cfgPdschCsiRs => !isPdsch && coDurations && inCot
  | .cfgUl | .cfgSrs => enableConfiguredUl

/-- Without DCI format 2_0 and without `enableConfiguredUL`, the configured uplink
transmissions on flexible symbols are cancelled as when a DCI format indicates
reception. -/
@[req "REQ-38213-11.1.1-882" "REQ-38213-11.1.1-885" "REQ-38213-11.1.1-889" "REQ-38213-11.1.1-890"]
def cancelNoSfi (partialCap : Bool) (set : List Nat) (pdcchLast tproc : Nat) : List Nat :=
  if partialCap then cancelPartial set pdcchLast tproc else cancelFull set pdcchLast tproc

/-- A configured CSI-RS or PDSCH reception is cancelled when the SFI (value not 255) marks
some symbol of it as uplink or flexible, or a DCI schedules an uplink transmission in
it. -/
@[req "REQ-38213-11.1.1-862"]
def rxCancelled (sfi : Option (List Sym)) (set dciUl : List Nat) : Bool :=
  (sfi.any fun f => set.any fun s => f[s]?.any (· != .D)) || set.any dciUl.contains

/-- A configured DL PRS is cancelled only by an uplink indication or transmission. -/
@[req "REQ-38213-11.1.1-864"]
def prsCancelled (sfi : Option (List Sym)) (set dciUl : List Nat) : Bool :=
  (sfi.any fun f => set.any fun s => f[s]?.any (· == .U)) || set.any dciUl.contains

/-- On a shared spectrum channel, the CSI-RS symbols outside the remaining channel
occupancy are cancelled. -/
@[req "REQ-38213-11.1.1-863"]
def csiRsOutsideCot (set : List Nat) (cotEnd : Nat) : List Nat := set.filter (cotEnd < ·)

/-- A CSI-RS over RB sets is cancelled when one of them is indicated unavailable. -/
@[req "REQ-38213-11.1.1-872"]
def csiRsRbSetsCancelled (rbSets : List Nat) (available : Nat → Bool) : Bool :=
  rbSets.any fun r => !available r

/-- A PRS is cancelled no more often than a CSI-RS or PDSCH. -/
theorem prsCancelled_rxCancelled (sfi : Option (List Sym)) (set dciUl : List Nat)
    (h : prsCancelled sfi set dciUl = true) : rxCancelled sfi set dciUl = true := by
  unfold prsCancelled at h
  unfold rxCancelled
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · left
    cases sfi with
    | none => simp at h
    | some f =>
      simp only [Option.any_some, List.any_eq_true] at h ⊢
      obtain ⟨s, hs, hu⟩ := h
      refine ⟨s, hs, ?_⟩
      cases hg : f[s]? with
      | none => simp [hg] at hu
      | some v =>
        simp only [hg, Option.any_some] at hu ⊢
        cases v <;> simp_all
  · exact Or.inr h

/-- A flexible CORESET symbol is taken as downlink when no SFI marks it flexible or uplink
and no DCI schedules a transmission on it. -/
@[req "REQ-38213-11.1.1-873"]
def coresetSym (sfi : Option Sym) (dciTx : Bool) : Sym :=
  if sfi = some .F || sfi = some .U || dciTx then .F else .D

/-- A DCI format that schedules a transmission lets the UE skip the RRM measurements on
other cells of the band (FR1, when the RRM restrictions do not apply). -/
@[req "REQ-38213-11.1.1-893"]
def rrmRequired (fr1 : Bool) (measurement dciTx : List Nat) : Bool :=
  !(fr1 && measurement.any dciTx.contains)

end FiveGLean.TS38213.SlotRules
