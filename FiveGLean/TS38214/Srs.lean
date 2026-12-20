/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.214 clause 6.2.1: UE sounding procedure (SRS)

Clause 6.3 of TS 38.214 is the PUSCH frequency hopping procedure, not SRS (see `FreqHop.lean`);
the SRS procedures are in clause 6.2.1 and its sub-clauses.

* usage, time domain behaviour, defaults of the configuration, limits on resources per set;
* slot level periodicity and offset of periodic and semi-persistent SRS, activation and
  deactivation delay of semi-persistent SRS;
* aperiodic SRS: slot of the transmission from the triggering slot, `slotOffset` `k`,
  `availableSlotOffsetList` value `t` and the available slot counting, minimum gap between the
  triggering PDCCH and the SRS;
* repetition factor and frequency hopping within a resource (clause 6.2.1.1);
* antenna switching resource set shapes (clause 6.2.1.2);
* dropping rules of SRS against PUCCH, PUSCH and other SRS.

The equations of the aperiodic slot are missing from the converted text. They are written without
the `ca-SlotOffset` terms (AMB-3836); the `K_offset` term is taken already converted to slots of the
SRS numerology.
-/

namespace FiveGLean.TS38214

/-- `usage` of an `SRS-ResourceSet`. -/
inductive SrsUsage where
  | beamManagement
  | codebook
  | nonCodebook
  | antennaSwitching
  deriving DecidableEq, Repr

/-- `resourceType` of an SRS resource (set). -/
inductive SrsType where
  | periodic
  | semiPersistent
  | aperiodic
  deriving DecidableEq, Repr

/-- The number of SRS resources `K` of an `SRS-PosResourceSet` is between 1 and 16. -/
@[req "REQ-38214-6.2.1-003"]
def srsPosSetSizeOk (k : Nat) : Bool := 1 ≤ k && k ≤ 16

/-- Number of SRS ports; 1 if `nrofSRS-Ports` is not configured. -/
@[req "REQ-38214-6.2.1-027"]
def srsNrofPorts (configured : Option Nat) : Nat := configured.getD 1

/-- The UE is not expected to be configured with SRS resources of one set with different slot level
periodicities. -/
@[req "REQ-38214-6.2.1-030"]
def srsSetPeriodicitiesOk (periodicities : List Nat) : Bool :=
  match periodicities with
  | [] => true
  | p :: rest => rest.all (· == p)

/-- No different time domain behaviour (`resourceType`) inside a set, nor between a resource and its
set. -/
@[req "REQ-38214-6.2.1-129" "REQ-38214-6.2.1-130"]
def srsSetBehaviourOk (setType : SrsType) (resTypes : List SrsType) : Bool :=
  resTypes.all (· == setType)

/-- At most four values of `availableSlotOffsetList`. -/
@[req "REQ-38214-6.2.1-033"]
def srsAvailableSlotOffsetListOk (l : List Nat) : Bool := l.length ≤ 4

/-! ### Slot of a periodic or semi-persistent SRS, activation -/

/-- A periodic or semi-persistent SRS resource with `periodicityAndOffset` `(T, off)` is
transmitted in slot `ns` of frame `nf` iff `(slotsPerFrame · nf + ns − off) mod T = 0` (the
definition is in TS 38.211 clause 6.4.1.4.4, AMB-3836). -/
@[req "REQ-38214-6.2.1-029"]
def srsPeriodicSlot (slotsPerFrame nf ns period off : Nat) : Bool :=
  (slotsPerFrame * nf + ns + period - off % period) % period == 0

/-- The slot from which the activation (or the cessation after a deactivation) of a semi-persistent
SRS resource set applies: the first slot after `n + 3 · N_slot^{subframe,μ}`, `n` being the slot of
the PUCCH with the HARQ-ACK of the command. -/
@[req "REQ-38214-6.2.1-080" "REQ-38214-6.2.1-085"]
def srsSpApplyFromSlot (n nSlotSubframe : Nat) : Nat := n + 3 * nSlotSubframe + 1

theorem srsSpApplyFromSlot_gt (n s : Nat) : n < srsSpApplyFromSlot n s := by
  unfold srsSpApplyFromSlot; omega

/-! ### Aperiodic SRS -/

/-- Reference slot of an aperiodic SRS resource set: `⌊n · 2^μSRS / 2^μPDCCH⌋ + k + K_offset` with
`n` the slot of the triggering DCI, `k` the `slotOffset` and `kOffsetSlots` the `K_offset` converted
to slots of the SRS numerology. -/
def srsRefSlot (n muPdcch muSrs k kOffsetSlots : Nat) : Nat :=
  n * 2 ^ muSrs / 2 ^ muPdcch + k + kOffsetSlots

/-- Without `availableSlotOffsetList` the aperiodic SRS is transmitted in the reference slot
(`t = 0`). -/
@[req "REQ-38214-6.2.1-114"]
def srsAperiodicSlotNoList (n muPdcch muSrs k kOffsetSlots : Nat) : Nat :=
  srsRefSlot n muPdcch muSrs k kOffsetSlots

/-- The `(t+1)`-th available slot counting from slot `s` (included); `fuel` bounds the search. -/
def nthAvailableSlot (avail : Nat → Bool) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, s, t =>
    if avail s then (if t = 0 then some s else nthAvailableSlot avail fuel (s + 1) (t - 1))
    else nthAvailableSlot avail fuel (s + 1) t

/-- A set configured without `availableSlotOffsetList` while another set has one still follows the
`(t + 1)`-th available slot rule, with `t = 0`. -/
@[req "REQ-38214-6.2.1-111"]
def srsAperiodicSlotMixedNoList (avail : Nat → Bool) (fuel n muPdcch muSrs k kOffsetSlots : Nat) :
    Option Nat :=
  nthAvailableSlot avail fuel (srsRefSlot n muPdcch muSrs k kOffsetSlots) 0

/-- With `availableSlotOffsetList`, the SRS is transmitted in the `(t + 1)`-th available slot
counting from the reference slot, `t` being the indicated value of the list. -/
@[req "REQ-38214-6.2.1-100" "REQ-38214-6.2.1-106"]
def srsAperiodicSlotWithList (avail : Nat → Bool) (fuel n muPdcch muSrs k kOffsetSlots t : Nat) :
    Option Nat :=
  nthAvailableSlot avail fuel (srsRefSlot n muPdcch muSrs k kOffsetSlots) t

theorem nthAvailableSlot_sound (avail : Nat → Bool) :
    ∀ fuel s t r, nthAvailableSlot avail fuel s t = some r → s ≤ r ∧ avail r = true := by
  intro fuel
  induction fuel with
  | zero => intro s t r h; simp [nthAvailableSlot] at h
  | succ f ih =>
    intro s t r h
    unfold nthAvailableSlot at h
    split at h
    · rename_i ha
      split at h
      · cases h; exact ⟨Nat.le_refl _, ha⟩
      · have := ih _ _ _ h; exact ⟨by omega, this.2⟩
    · have := ih _ _ _ h; exact ⟨by omega, this.2⟩

/-- The transmission slot is an available slot, never before the reference slot. -/
theorem srsAperiodicSlotWithList_sound (avail : Nat → Bool) (fuel n mp ms k ko t r : Nat)
    (h : srsAperiodicSlotWithList avail fuel n mp ms k ko t = some r) :
    srsRefSlot n mp ms k ko ≤ r ∧ avail r = true :=
  nthAvailableSlot_sound avail fuel _ t r h

/-- With `t = 0` the first available slot from the reference slot is used (and it is the same as
the reference slot when that slot is available). -/
theorem srsAperiodicSlotWithList_zero (avail : Nat → Bool) (fuel n mp ms k ko : Nat)
    (h : avail (srsRefSlot n mp ms k ko) = true) :
    srsAperiodicSlotWithList avail (fuel + 1) n mp ms k ko 0 = some (srsRefSlot n mp ms k ko) := by
  simp [srsAperiodicSlotWithList, nthAvailableSlot, h]

/-- The slot of the triggered SRS never precedes the slot of the DCI when both use the same
numerology. -/
theorem srsRefSlot_ge (n mu k ko : Nat) : n ≤ srsRefSlot n mu mu k ko := by
  unfold srsRefSlot
  have : 0 < 2 ^ mu := Nat.two_pow_pos mu
  rw [Nat.mul_div_cancel _ this]; omega

/-- Minimal time interval, in OFDM symbols, between the last symbol of the PDCCH that triggers an
aperiodic SRS and the first symbol of the SRS (not counting `T_switch`): `N2` for usage 'codebook'
or 'antennaSwitching', `N2 + 14` otherwise. -/
@[req "REQ-38214-6.2.1-092" "REQ-38214-6.2.1-093"]
def srsMinTriggerGap (u : SrsUsage) (n2 : Nat) : Nat :=
  match u with
  | .codebook => n2
  | .antennaSwitching => n2
  | .beamManagement => n2 + 14
  | .nonCodebook => n2 + 14

theorem srsMinTriggerGap_ge (u : SrsUsage) (n2 : Nat) : n2 ≤ srsMinTriggerGap u n2 := by
  cases u <;> simp [srsMinTriggerGap]

/-! ### Repetition and frequency hopping within a resource (clause 6.2.1.1) -/

/-- Allowed repetition factors `R`: 1, 2, 4 (or 1 to 8, 10, 12, 14), with `R ≤ N_s`. -/
@[req "REQ-38214-6.2.1.1-001"]
def srsRepetitionOk (r ns : Nat) : Bool :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14].contains r) && r ≤ ns

/-- How the antenna ports are mapped to subcarriers over the symbols of a resource. -/
inductive SrsHopMode where
  /-- no hopping within the slot (`R = N_s`): the same subcarriers in all symbols -/
  | none
  /-- hopping without repetition (`R = 1`): different subcarrier sets in each symbol -/
  | perSymbol
  /-- hopping with repetition (`N_s ≥ 4`, `R ≥ 2`): the same subcarriers within a set of `R`
  adjacent symbols, hopping across the sets -/
  | perRepetition
  deriving DecidableEq, Repr

/-- The hopping mode within a slot for `N_s` symbols and repetition factor `R`. -/
@[req "REQ-38214-6.2.1.1-002" "REQ-38214-6.2.1.1-003" "REQ-38214-6.2.1.1-004"]
def srsHopMode (hopping : Bool) (ns r : Nat) : SrsHopMode :=
  if !hopping || r == ns then .none
  else if r == 1 then .perSymbol
  else .perRepetition

/-- Frequency hopping with repetition needs `N_s ≥ 4`, `R ≥ 2` and `N_s` divisible by `R`. -/
@[req "REQ-38214-6.2.1.1-004" "REQ-38214-6.2.1.1-007"]
def srsHopRepetitionOk (ns r : Nat) : Bool := 4 ≤ ns && 2 ≤ r && r ≤ ns && ns % r == 0

/-- Number of hops (sets of `R` adjacent symbols) of a resource with hopping and repetition. -/
def srsNumSymbolSets (ns r : Nat) : Nat := ns / r

theorem srsNumSymbolSets_mul (ns r : Nat) (h : srsHopRepetitionOk ns r = true) :
    srsNumSymbolSets ns r * r = ns := by
  unfold srsHopRepetitionOk at h
  unfold srsNumSymbolSets
  simp at h
  exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)

/-! ### Antenna switching (clause 6.2.1.2) -/

/-- The supported antenna switching configurations `xTyR` (the capability `supportedSRS-TxPortSwitch`). -/
inductive SrsAntSwitch where
  | t1r2
  | t2r4
  | t1r4
  | t1r6
  | t1r8
  | t2r6
  | txRx (x : Nat)
  deriving DecidableEq, Repr

/-- Shape `(resources per set, ports per resource)` of a periodic or semi-persistent resource set
for `1T2R`, `2T4R`, `1T4R` and `1T6R`. -/
@[req "REQ-38214-6.2.1.2-007" "REQ-38214-6.2.1.2-019" "REQ-38214-6.2.1.2-028"
  "REQ-38214-6.2.1.2-047"]
def srsSwitchShapeA : SrsAntSwitch → Option (Nat × Nat)
  | .t1r2 => some (2, 1)
  | .t2r4 => some (2, 2)
  | .t1r4 => some (4, 1)
  | .t1r6 => some (6, 1)
  | _ => none

/-- Shape for `1T8R` and `2T6R`. -/
@[req "REQ-38214-6.2.1.2-053" "REQ-38214-6.2.1.2-059"]
def srsSwitchShapeB : SrsAntSwitch → Option (Nat × Nat)
  | .t1r8 => some (8, 1)
  | .t2r6 => some (3, 2)
  | _ => none

/-- Shape for `xT = xR`: one resource of `x` ports, except `3T = 3R` where the resource has 4 ports
(port 1003 disabled by `fourPortSRS-3Tx`). -/
@[req "REQ-38214-6.2.1.2-043"]
def srsSwitchShapeC : SrsAntSwitch → Option (Nat × Nat)
  | .txRx x => some (1, if x == 3 then 4 else x)
  | _ => none

/-- Shape of a periodic or semi-persistent set of every configuration. -/
def srsSwitchShape (c : SrsAntSwitch) : Nat × Nat :=
  (srsSwitchShapeA c <|> srsSwitchShapeB c <|> srsSwitchShapeC c).getD (0, 0)

/-- With the per-port-pair configurations the set sounds all receive antennas exactly once:
resources times ports equals the number of receive antennas. -/
theorem srsSwitchShape_covers_rx :
    (srsSwitchShape .t1r2).1 * (srsSwitchShape .t1r2).2 = 2 ∧
    (srsSwitchShape .t2r4).1 * (srsSwitchShape .t2r4).2 = 4 ∧
    (srsSwitchShape .t1r4).1 * (srsSwitchShape .t1r4).2 = 4 ∧
    (srsSwitchShape .t1r6).1 * (srsSwitchShape .t1r6).2 = 6 ∧
    (srsSwitchShape .t1r8).1 * (srsSwitchShape .t1r8).2 = 8 ∧
    (srsSwitchShape .t2r6).1 * (srsSwitchShape .t2r6).2 = 6 := by decide

/-! ### Dropping rules -/

/-- What a PUCCH that overlaps an SRS symbol carries. -/
inductive PucchContent where
  /-- only CSI, L1-RSRP, L1-SINR, P-CRI/P-SSBRI/P-L1-RSRP or RS-PAI reports -/
  | reportsOnly
  /-- HARQ-ACK, link recovery request, SR and/or UEIRI -/
  | ackSrEtc
  deriving DecidableEq, Repr

/-- The SRS symbol is not transmitted because of an overlapping PUCCH: a PUCCH with HARQ-ACK, link
recovery request, SR or UEIRI always wins; a PUCCH with reports only wins against semi-persistent
and periodic SRS. -/
@[req "REQ-38214-6.2.1-140" "REQ-38214-6.2.1-141"]
def srsDroppedByPucch (t : SrsType) (p : PucchContent) (overlap : Bool) : Bool :=
  overlap && (match p with | .ackSrEtc => true | .reportsOnly => t != .aperiodic)

/-- A PUCCH with reports only is not transmitted when an aperiodic SRS is triggered in the same
symbol and the PUCCH starts no earlier than the PUSCH preparation time `gap` (symbols) after the
last symbol `trigEnd` of the PDCCH carrying the trigger (`pucchStart` is its first symbol, all on
a common symbol timeline). -/
@[req "REQ-38214-6.2.1-143"]
def pucchDroppedByAperiodicSrs (t : SrsType) (p : PucchContent) (overlap : Bool)
    (pucchStart trigEnd gap : Nat) : Bool :=
  overlap && t == .aperiodic && p == .reportsOnly && decide (trigEnd + gap ≤ pucchStart)

/-- Exactly one of the two is dropped when an SRS overlaps with a PUCCH with reports only that
starts late enough after the trigger. -/
theorem srs_pucch_reports_exclusive (t : SrsType) (s e g : Nat) (h : e + g ≤ s) :
    srsDroppedByPucch t .reportsOnly true ≠ pucchDroppedByAperiodicSrs t .reportsOnly true s e g := by
  cases t <;> simp [srsDroppedByPucch, pucchDroppedByAperiodicSrs, h] <;> decide

/-- Only the SRS symbols that overlap with PUCCH symbols are dropped. -/
@[req "REQ-38214-6.2.1-142"]
def srsSymbolsKept (srsSyms pucchSyms : List Nat) : List Nat :=
  srsSyms.filter fun s => !pucchSyms.contains s

theorem srsSymbolsKept_sub (a b : List Nat) : ∀ x ∈ srsSymbolsKept a b, x ∈ a := by
  intro x hx; exact (List.mem_filter.mp hx).1

theorem srsSymbolsKept_disjoint (a b : List Nat) : ∀ x ∈ srsSymbolsKept a b, x ∉ b := by
  intro x hx
  have := (List.mem_filter.mp hx).2
  simpa using this

/-- A PUSCH or PUCCH of priority index 1 overlapping an SRS: no SRS in the overlapping symbols. -/
@[req "REQ-38214-6.2.1-074"]
def srsDroppedByHighPriority (priorityIndex : Nat) (overlap : Bool) : Bool :=
  overlap && priorityIndex == 1

/-- Aperiodic SRS prevails over semi-persistent and periodic, semi-persistent over periodic: the
overlapping symbols of the SRS `a` are dropped when `b` has the higher rank. -/
@[req "REQ-38214-6.2.1-147" "REQ-38214-6.2.1-148"]
def srsDroppedBySrs (a b : SrsType) : Bool :=
  match a, b with
  | .periodic, .semiPersistent => true
  | .periodic, .aperiodic => true
  | .semiPersistent, .aperiodic => true
  | _, _ => false

theorem srsDroppedBySrs_asymm (a b : SrsType) :
    srsDroppedBySrs a b = true → srsDroppedBySrs b a = false := by
  cases a <;> cases b <;> decide

end FiveGLean.TS38214
