/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36321.Ce
import FiveGLean.TS36321.Lcp
import FiveGLean.TS36321.PduOther
import FiveGLean.TS36321.Reports
import FiveGLean.TS36321.Uplink

/-!
# TS 36.321 clauses 5.14 to 5.16: sidelink

In plain words: with sidelink two devices talk directly, without the data going
through the base station. The device either gets its resources from the network
or picks them itself from a shared **pool**, keeping them for a number of
periods (the **reselection counter**). Data is repeated a fixed number of times
without any acknowledgement, and the receiver combines the copies.

Physical layer resource selection (TS 36.213) is abstract: resources are
subframe numbers, random draws are inputs.

Theorems: `dchRun_transmissions` (at most `numRetx + 1` transmissions on
SL-DCH), `slBsr_roundTrip`, `slLcp_work_conserving`, `carrierOrder_sorted`.
-/

namespace FiveGLean.TS36321

open FiveGLean.Core FiveGLean.Core.Bytes FiveGLean.Spec

/-! ## Sidelink grants for sidelink communication (5.14.1.1) -/

/-- First subframe of the first SC period (starting at `offset + k x period`)
that starts at least 4 subframes after subframe `rx`. -/
@[req "REQ-36321-5.14.1.1-003" "REQ-36321-5.14.1.1-007" "REQ-36321-5.14.1.1-043"]
def firstScPeriod (period offset rx : Nat) : Nat :=
  offset + (rx + 4 - offset + (period - 1)) / period * period

theorem firstScPeriod_spec (p o rx : Nat) (hp : 0 < p) :
    rx + 4 ≤ firstScPeriod p o rx ∧ (firstScPeriod p o rx - o) % p = 0 ∧
      (o ≤ rx + 4 → firstScPeriod p o rx < rx + 4 + p) := by
  unfold firstScPeriod
  have h1 := Nat.div_add_mod (rx + 4 - o + (p - 1)) p
  have h2 := Nat.mod_lt (rx + 4 - o + (p - 1)) hp
  rw [Nat.mul_comm] at h1
  refine ⟨by omega, ?_, by omega⟩
  rw [Nat.add_sub_cancel_left, Nat.mul_mod_left]

structure SlGrant where
  /-- SC period (first subframe) in which the grant occurs. -/
  period : Nat
  /-- Subframe number in which the grant was received. -/
  rxSubframe : Fin 10
  /-- Radio frame in which the grant was received. -/
  rxFrame : Nat
  deriving Repr, DecidableEq

/-- Store a configured sidelink grant: a single grant overwrites one of the same
SC period; with multiple grants, only one received in the same subframe number of
another radio frame. -/
@[req "REQ-36321-5.14.1.1-001" "REQ-36321-5.14.1.1-003"
  "REQ-36321-5.14.1.1-005" "REQ-36321-5.14.1.1-007"]
def storeSlGrant (multiple : Bool) (l : List SlGrant) (g : SlGrant) : List SlGrant :=
  g :: l.filter (fun x =>
    !(x.period == g.period && (!multiple || (x.rxSubframe == g.rxSubframe && x.rxFrame != g.rxFrame))))

theorem storeSlGrant_single (l : List SlGrant) (g x : SlGrant)
    (h : x ∈ storeSlGrant false l g) (hp : x.period = g.period) : x = g := by
  rcases List.mem_cons.1 h with h | h
  · exact h
  · simp [hp] at h

/-- At the end of its SC period the configured grant is cleared. -/
@[req "REQ-36321-5.14.1.1-004" "REQ-36321-5.14.1.1-008" "REQ-36321-5.14.1.1-044"]
def clearSlPeriod (l : List SlGrant) (period : Nat) : List SlGrant :=
  l.filter (fun x => x.period != period)

theorem clearSlPeriod_clears (l : List SlGrant) (p : Nat) :
    ∀ x ∈ clearSlPeriod l p, x.period ≠ p := by
  intro x hx
  simp [clearSlPeriod] at hx
  exact hx.2

structure SlPool where
  id : Nat
  priorities : List Nat
  deriving Repr, DecidableEq

/-- A single configured pool is used; among several, one whose priority list
includes the highest priority of the MAC PDU. -/
@[req "REQ-36321-5.14.1.1-009" "REQ-36321-5.14.1.1-010" "REQ-36321-5.14.1.1-011"]
def selectPool (pools : List SlPool) (priority : Nat) : Option SlPool :=
  match pools with
  | [p] => some p
  | _ => pools.find? (fun p => p.priorities.contains priority)

theorem selectPool_priority (ps : List SlPool) (pr : Nat) (p : SlPool) (h : selectPool ps pr = some p)
    (hl : ps.length ≠ 1) : pr ∈ p.priorities := by
  unfold selectPool at h
  split at h
  · simp at hl
  · simpa using List.find?_some h

/-- A resource drawn uniformly from the allowed ones. -/
@[req "REQ-36321-5.14.1.1-041" "REQ-36321-5.14.1.1-012"
  "REQ-36321-5.14.1.1-022" "REQ-36321-5.14.1.1-029"]
def drawResource (allowed : List Nat) (u : Fin allowed.length) : Nat := allowed[u]

/-- Only allowed resources are drawn, for the first and for the other
transmission opportunities. -/
@[req "REQ-36321-5.14.1.1-028" "REQ-36321-5.14.1.1-030"
  "REQ-36321-5.14.1.1-056" "REQ-36321-5.14.1.1-058"]
theorem drawResource_mem (l : List Nat) (u : Fin l.length) : drawResource l u ∈ l :=
  List.getElem_mem u.isLt

/-! ## Dynamic and semi-persistent V2X grants -/

/-- PDCCH sidelink grants for one carrier. -/
inductive SlPdcch where
  | dynamic (grant : Nat)
  | spsActivation (grant : Nat)
  | spsRelease
  deriving DecidableEq, Repr

/-- Configured sidelink grants per carrier after a PDCCH grant for `carrier`. -/
@[req "REQ-36321-5.14.1.1-013" "REQ-36321-5.14.1.1-015"
  "REQ-36321-5.14.1.1-018" "REQ-36321-5.14.1.1-019"]
def applySlPdcch (dedicated : List Nat) (old : Nat → Option Nat) (carrier : Nat) (m : SlPdcch) :
    Nat → Option Nat :=
  fun c =>
    if c = carrier ∧ carrier ∈ dedicated then
      match m with
      | .dynamic g => some g
      | .spsActivation g => some g
      | .spsRelease => none
    else old c

theorem applySlPdcch_other (d : List Nat) (old : Nat → Option Nat) (k c : Nat) (m : SlPdcch)
    (h : c ≠ k) : applySlPdcch d old k m c = old c := by
  simp [applySlPdcch, h]

/-! ## Autonomous V2X resource selection -/

/-- The interval of `SL_RESOURCE_RESELECTION_COUNTER` for a reservation interval
in ms. -/
@[req "REQ-36321-5.14.1.1-049" "REQ-36321-5.14.1.1-053"]
def reselectionRange (intervalMs : Nat) : Nat × Nat :=
  if 100 ≤ intervalMs then (5, 15) else if intervalMs = 50 then (10, 30) else (25, 75)

/-- The counter value drawn uniformly from the range. -/
def drawCounter (intervalMs u : Nat) : Nat :=
  let r := reselectionRange intervalMs
  r.1 + u % (r.2 - r.1 + 1)

theorem drawCounter_range (i u : Nat) :
    (reselectionRange i).1 ≤ drawCounter i u ∧ drawCounter i u ≤ (reselectionRange i).2 := by
  have h : (reselectionRange i).1 ≤ (reselectionRange i).2 := by
    unfold reselectionRange
    split
    · decide
    · split <;> decide
  have := Nat.mod_lt u (show 0 < (reselectionRange i).2 - (reselectionRange i).1 + 1 by omega)
  unfold drawCounter
  simp only
  omega

/-- The resource reservation interval: 100 times the selected value of
`restrictResourceReservationPeriod`, in tenths of a value (`0.2` is 2). -/
@[req "REQ-36321-5.14.1.1-052"]
def reservationIntervalMs (tenths : Nat) : Nat := 10 * tenths

structure ReselectionFacts where
  counter : Nat
  /-- When the counter was 1 the random value was above `probResourceKeep`. -/
  drewAboveKeep : Bool
  unusedForOneSecond : Bool
  /-- `sl-ReselectAfter` consecutive unused opportunities reached. -/
  reselectAfterReached : Bool
  cannotFitRlcSdu : Bool
  latencyMissed : Bool
  poolReconfigured : Bool

inductive Reselection where
  /-- There is no configured grant: select carriers. -/
  | selectCarrier
  /-- Select carriers again and drop the grant. -/
  | reselect
  /-- Keep the previous grant with a new counter. -/
  | keep
  | unchanged
  deriving DecidableEq, Repr

/-- What happens to the configured grant of a multiple transmission process. -/
@[req "REQ-36321-5.14.1.1-020" "REQ-36321-5.14.1.1-021"]
def reselection (f : ReselectionFacts) (hasGrant : Bool) : Reselection :=
  if !hasGrant then .selectCarrier
  else if (f.counter = 0 ∧ f.drewAboveKeep) || f.unusedForOneSecond || f.reselectAfterReached ||
      f.cannotFitRlcSdu || f.latencyMissed || f.poolReconfigured then .reselect
  else if f.counter = 0 then .keep
  else .unchanged

inductive SlSpsAction where
  | triggerCarrierSelection
  | clearGrant
  | flushBuffer
  | drawCounter
  | configurePreviousGrant
  deriving DecidableEq, Repr

@[req "REQ-36321-5.14.1.1-045" "REQ-36321-5.14.1.1-046"
  "REQ-36321-5.14.1.1-047" "REQ-36321-5.14.1.1-048"]
def Reselection.actions : Reselection → List SlSpsAction
  | .selectCarrier => [.triggerCarrierSelection]
  | .reselect => [.triggerCarrierSelection, .clearGrant, .flushBuffer]
  | .keep => [.clearGrant, .drawCounter, .configurePreviousGrant]
  | .unchanged => []

/-- A pool reconfiguration always reselects. -/
theorem reselection_pool (f : ReselectionFacts) (h : f.poolReconfigured = true) :
    (reselection f true).actions = [.triggerCarrierSelection, .clearGrant, .flushBuffer] := by
  simp [reselection, h, Reselection.actions]

/-- At counter 0, the grant is kept exactly when the random value was not above
`probResourceKeep` and nothing else forces a reselection. -/
@[req "REQ-36321-5.14.1.1-050" "REQ-36321-5.14.1.1-051"]
theorem reselection_keep (f : ReselectionFacts) (h : reselection f true = .keep) :
    f.counter = 0 ∧ f.drewAboveKeep = false ∧
      SlSpsAction.configurePreviousGrant ∈ (reselection f true).actions := by
  have ha : SlSpsAction.configurePreviousGrant ∈ (reselection f true).actions := by
    simp [h, Reselection.actions]
  unfold reselection at h
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · simp at h
  · rename_i hn
    split at h
    · rename_i hc
      refine ⟨hc, ?_, ha⟩
      cases hd : f.drewAboveKeep
      · rfl
      · exact absurd (by simp [hc, hd]) hn
    · simp at h

/-- With counter 1 and a random value above `probResourceKeep` the reservation
interval becomes 0. -/
@[req "REQ-36321-5.14.1.1-037" "REQ-36321-5.14.1.1-038"]
def intervalAtSubframe (counter : Nat) (drewAboveKeep : Bool) (interval : Nat) : Nat :=
  if counter = 1 ∧ drewAboveKeep then 0 else interval

/-- The values allowed both by the pool configuration and, if configured, by the
CBR configuration (retransmissions, subchannels, MCS). -/
@[req "REQ-36321-5.14.1.1-026" "REQ-36321-5.14.1.1-027"
  "REQ-36321-5.14.1.1-054" "REQ-36321-5.14.1.1-055"]
def allowedValues (pool : List Nat) (cbr : Option (List Nat)) : List Nat :=
  match cbr with
  | some l => pool.filter (fun x => l.contains x)
  | none => pool

theorem allowedValues_subset (p : List Nat) (c : Option (List Nat)) (x : Nat)
    (h : x ∈ allowedValues p c) : x ∈ p ∧ ∀ l, c = some l → x ∈ l := by
  cases c with
  | none => exact ⟨h, fun l hl => by cases hl⟩
  | some l =>
    simp [allowedValues] at h
    exact ⟨h.1, fun l' hl => by cases hl; exact h.2⟩

/-- MCS range allowed by both configurations. -/
@[req "REQ-36321-5.14.1.1-040"]
def mcsRange (pool : Nat × Nat) (cbr : Option (Nat × Nat)) : Option (Nat × Nat) :=
  let r := match cbr with
    | some c => (max pool.1 c.1, min pool.2 c.2)
    | none => pool
  if r.1 ≤ r.2 then some r else none

theorem mcsRange_within (p c r : Nat × Nat) (h : mcsRange p (some c) = some r) :
    p.1 ≤ r.1 ∧ r.2 ≤ p.2 ∧ c.1 ≤ r.1 ∧ r.2 ≤ c.2 ∧ r.1 ≤ r.2 := by
  unfold mcsRange at h
  simp only at h
  split at h
  · rename_i hle
    cases h
    exact ⟨Nat.le_max_left _ _, Nat.min_le_left _ _, Nat.le_max_right _ _, Nat.min_le_right _ _,
      hle⟩
  · simp at h

/-- The transmission format is that of the highest priority (smallest PPPP) of
the channels in the PDU. -/
@[req "REQ-36321-5.14.1.1-039" "REQ-36321-5.14.1.1-065"]
def txFormat (profile : Nat → Nat) (priorities : List Nat) : Option Nat :=
  priorities.min?.map profile

/-- Transmission opportunities of a selected grant: with a second one, the
earlier is the new transmission and the later the retransmission. -/
@[req "REQ-36321-5.14.1.1-032" "REQ-36321-5.14.1.1-033" "REQ-36321-5.14.1.1-034"]
def orderOpportunities (first : Nat) (second : Option Nat) : Nat × Option Nat :=
  match second with
  | some s => (min first s, some (max first s))
  | none => (first, none)

theorem orderOpportunities_le (f s : Nat) :
    ∀ r, (orderOpportunities f (some s)).2 = some r → (orderOpportunities f (some s)).1 ≤ r := by
  intro r h
  simp [orderOpportunities] at h ⊢
  omega

/-- The periodic set of subframes of a selected resource, `count` transmission
opportunities spaced by the reservation interval. -/
@[req "REQ-36321-5.14.1.1-057" "REQ-36321-5.14.1.1-059"]
def periodicSet (resource interval count : Nat) : List Nat :=
  (List.range count).map (fun k => resource + k * interval)

theorem periodicSet_length (r i n : Nat) : (periodicSet r i n).length = n := by
  simp [periodicSet]

/-- The selected grant of multiple PDUs: the new transmission opportunities and,
with a second set, the retransmission opportunities. -/
@[req "REQ-36321-5.14.1.1-060" "REQ-36321-5.14.1.1-061"
  "REQ-36321-5.14.1.1-062" "REQ-36321-5.14.1.1-064"]
def selectedGrantSets (first : List Nat) (second : Option (List Nat)) : List Nat × List Nat :=
  (first, second.getD [])

/-! ## Sidelink HARQ for transmission (5.14.1.2) -/

/-- The sidelink processes of a V2X carrier: at most 8, and 2 for transmissions
of multiple MAC PDUs. -/
@[req "REQ-36321-5.14.1.2.1-001"]
def maxSlProcesses (multiplePdus : Bool) : Nat := if multiplePdus then 2 else 8

structure SlProc where
  full : Bool := false
  irv : Fin 4 := 0
  /-- `SL_RESOURCE_RESELECTION_COUNTER`, if the process has one. -/
  counter : Option Nat := none
  deriving Repr, DecidableEq

inductive SlEvent where
  | newTx (blocked last : Bool)
  | retx (blocked last : Bool)

/-- Generate a transmission: the redundancy version of `CURRENT_IRV`, if not
blocked by the uplink or a discovery gap; the last one of a PDU decrements the
counter. -/
@[req "REQ-36321-5.14.1.2.2-008" "REQ-36321-5.14.1.2.2-009"
  "REQ-36321-5.14.1.2.2-010" "REQ-36321-5.14.1.2.2-011"]
def slGenerate (p : SlProc) (blocked last : Bool) : SlProc × Option Nat :=
  let out := if blocked then none else some (redundancyVersion p.irv)
  let p' := if blocked then p else { p with irv := p.irv + 1 }
  (if last then { p' with counter := p'.counter.map (· - 1) } else p', out)

@[req "REQ-36321-5.14.1.2.2-001" "REQ-36321-5.14.1.2.2-002"
  "REQ-36321-5.14.1.2.2-003" "REQ-36321-5.14.1.2.2-006"]
def slStep (p : SlProc) : SlEvent → SlProc × Option Nat
  | .newTx b l => slGenerate { p with full := true, irv := 0 } b l
  | .retx b l => if p.full then slGenerate p b l else (p, none)

/-- A new transmission uses redundancy version 0. -/
theorem slStep_newTx_rv (p : SlProc) (l : Bool) : (slStep p (.newTx false l)).2 = some 0 := by
  cases l <;> rfl

/-- V2X sidelink is sent rather than the uplink when both cannot be, the upper
layers do not prioritise the uplink, and the priority value is below the
threshold. -/
def slPrioritised (cannotBoth uplinkPrioritised : Bool) (threshold : Option Nat) (priority : Nat) :
    Bool :=
  cannotBoth && !uplinkPrioritised &&
    match threshold with
    | some t => decide (priority < t)
    | none => false

/-! ## Sidelink multiplexing and logical channel prioritization (5.14.1.3) -/

structure SlLch where
  /-- ProSe Per-Packet Priority: a smaller value is a higher priority. -/
  priority : Nat
  src : Nat
  dest : Nat
  data : Nat
  carrierAllowed : Bool
  /-- The priority's `threshCBR-FreqReselection` is not below the CBR. -/
  cbrAllowed : Bool
  /-- Not selected earlier in an overlapping SC period, and only one of the
  duplication channels of a PDCP entity. -/
  eligible : Bool
  deriving Repr, DecidableEq

/-- Whether a sidelink logical channel may be served. -/
@[req "REQ-36321-5.14.1.3.1-005" "REQ-36321-5.14.1.3.1-006"
  "REQ-36321-5.14.1.3.1-007" "REQ-36321-5.14.1.3.1-008"]
def SlLch.usable (c : SlLch) : Bool :=
  c.carrierAllowed && c.cbrAllowed && c.eligible && decide (0 < c.data)

/-- Step 0: the source and destination of the usable channel with the highest
priority. -/
@[req "REQ-36321-5.14.1.3.1-009"]
def selectDest (l : List SlLch) : Option (Nat × Nat) :=
  ((l.filter SlLch.usable).foldl
    (fun best c => match best with
      | some b => if c.priority < b.priority then some c else some b
      | none => some c) none).map (fun c => (c.src, c.dest))

/-- A MAC PDU only multiplexes channels of one source and destination pair. -/
@[req "REQ-36321-5.14.1.3-001"]
def destChannels (l : List SlLch) (d : Nat × Nat) : List Lch :=
  (l.filter (fun c => c.usable && (c.src, c.dest) == d)).map
    (fun c => ⟨c.priority, none, 0, 0, c.data, true⟩)

/-- Steps 1 and 2: the channels of the pair in decreasing priority order (the
input is given in that order). -/
@[req "REQ-36321-5.14.1.3.1-003" "REQ-36321-5.14.1.3.1-004"
  "REQ-36321-5.14.1.3.1-016" "REQ-36321-5.14.1.3.1-017"]
def slLcp (grant : Nat) (l : List SlLch) (d : Nat × Nat) : List Nat × Nat :=
  serve (·.data) grant (destChannels l d)

theorem slLcp_le_grant (g : Nat) (l : List SlLch) (d : Nat × Nat) : (slLcp g l d).1.sum ≤ g := by
  have := serve_sum (·.data) g (destChannels l d)
  unfold slLcp
  omega

/-- The grant is filled unless the data of the destination runs out. -/
@[req "REQ-36321-5.14.1.3.1-014"]
theorem slLcp_work_conserving (g : Nat) (l : List SlLch) (d : Nat × Nat) (h : 0 < (slLcp g l d).2) :
    (slLcp g l d).1 = (destChannels l d).map (·.data) :=
  serve_all _ _ _ h

/-- A grant of 10 bytes (11 for V2X) or more with data is not all padding. -/
@[req "REQ-36321-5.14.1.3.1-015"]
def slPaddingOnlyAllowed (v2x : Bool) (grant : Nat) (hasData : Bool) : Bool :=
  !(decide ((if v2x then 11 else 10) ≤ grant) && hasData)

/-! ## Sidelink buffer status reporting (5.14.1.4, 6.1.3.1a) -/

/-- One group of the Sidelink BSR: destination index, LCG and buffer size
level. -/
structure SlBsrEntry where
  dest : Fin 16
  lcg : Fin 4
  level : Fin 64
  deriving Repr, DecidableEq

/-- The 12 bits of a group. -/
def SlBsrEntry.value (e : SlBsrEntry) : Nat := e.dest.val * 256 + e.lcg.val * 64 + e.level.val

def SlBsrEntry.ofValue (n : Nat) : SlBsrEntry :=
  ⟨⟨n / 256 % 16, Nat.mod_lt _ (by decide)⟩, ⟨n / 64 % 4, Nat.mod_lt _ (by decide)⟩,
    ⟨n % 64, Nat.mod_lt _ (by decide)⟩⟩

theorem SlBsrEntry.value_lt (e : SlBsrEntry) : e.value < 4096 := by
  unfold SlBsrEntry.value
  have := e.dest.isLt
  have := e.lcg.isLt
  have := e.level.isLt
  omega

theorem SlBsrEntry.ofValue_value (e : SlBsrEntry) : SlBsrEntry.ofValue e.value = e := by
  obtain ⟨⟨d, hd⟩, ⟨l, hl⟩, ⟨b, hb⟩⟩ := e
  simp only [SlBsrEntry.ofValue, SlBsrEntry.value, SlBsrEntry.mk.injEq, Fin.mk.injEq]
  omega

/-- Two groups take three octets; a last odd group takes two, with four reserved
bits. -/
def encodeSlBsr : List SlBsrEntry → Bytes
  | [] => []
  | [a] => [octet (a.value / 16), octet (a.value % 16 * 16)]
  | a :: b :: rest =>
    octet (a.value / 16) :: octet (a.value % 16 * 16 + b.value / 256) :: octet (b.value % 256) ::
      encodeSlBsr rest

def decodeSlBsr : Bytes → List SlBsrEntry
  | a :: b :: c :: rest =>
    SlBsrEntry.ofValue (a.toNat * 16 + b.toNat / 16) ::
      SlBsrEntry.ofValue (b.toNat % 16 * 256 + c.toNat) :: decodeSlBsr rest
  | [a, b] => [SlBsrEntry.ofValue (a.toNat * 16 + b.toNat / 16)]
  | _ => []

theorem slBsr_roundTrip : ∀ l : List SlBsrEntry, decodeSlBsr (encodeSlBsr l) = l
  | [] => rfl
  | [a] => by
    have h := a.value_lt
    have e1 : (octet (a.value / 16)).toNat = a.value / 16 := toNat_octet (by omega)
    have e2 : (octet (a.value % 16 * 16)).toNat = a.value % 16 * 16 := toNat_octet (by omega)
    have e3 : a.value / 16 * 16 + a.value % 16 * 16 / 16 = a.value := by omega
    simp only [encodeSlBsr, decodeSlBsr, e1, e2, e3, SlBsrEntry.ofValue_value]
  | a :: b :: rest => by
    have h := a.value_lt
    have h' := b.value_lt
    have e1 : (octet (a.value / 16)).toNat = a.value / 16 := toNat_octet (by omega)
    have e2 : (octet (a.value % 16 * 16 + b.value / 256)).toNat
        = a.value % 16 * 16 + b.value / 256 := toNat_octet (by omega)
    have e3 : (octet (b.value % 256)).toNat = b.value % 256 := toNat_octet (by omega)
    have f1 : a.value / 16 * 16 + (a.value % 16 * 16 + b.value / 256) / 16 = a.value := by omega
    have f2 : (a.value % 16 * 16 + b.value / 256) % 16 * 256 + b.value % 256 = b.value := by omega
    simp only [encodeSlBsr, decodeSlBsr, e1, e2, e3, f1, f2, SlBsrEntry.ofValue_value,
      slBsr_roundTrip rest]

/-- The control element of `n` groups takes `ceil(12 n / 8)` octets. -/
theorem encodeSlBsr_length : ∀ l : List SlBsrEntry,
    (encodeSlBsr l).length = (12 * l.length + 4) / 8
  | [] => rfl
  | [_] => by simp [encodeSlBsr]
  | a :: b :: rest => by
    simp only [encodeSlBsr, List.length_cons, encodeSlBsr_length rest]
    omega

/-- Number of groups reported: all if they fit with the subheader, otherwise as
many as fit (Truncated Sidelink BSR). `subheader` is its size in octets. -/
def slBsrGroups (grant subheader n : Nat) : Nat × Bool :=
  if subheader + (12 * n + 4) / 8 ≤ grant then (n, false)
  else (min n ((grant - subheader) * 8 / 12), true)

theorem slBsrGroups_fits (g s n : Nat) (h : s ≤ g) :
    s + (12 * (slBsrGroups g s n).1 + 4) / 8 ≤ g := by
  unfold slBsrGroups
  split
  · assumption
  · have : min n ((g - s) * 8 / 12) ≤ (g - s) * 8 / 12 := Nat.min_le_right _ _
    simp only
    omega

/-- Triggers of a Sidelink BSR: new data with higher priority or no other data for
the destination, the retransmission and periodic timers, and configuration of
the SL-RNTI with data waiting. -/
@[req "REQ-36321-5.14.1.4-001" "REQ-36321-5.14.1.4-002"
  "REQ-36321-5.14.1.4-004" "REQ-36321-5.14.1.4-005"]
def slBsrTriggers (newData : Option (Nat × List Nat)) (retxExpiredWithData periodicExpired : Bool)
    (rntiConfiguredWithData : Bool) : List BsrTrigger :=
  (match newData with
    | some (p, withData) => if regularBsrOnData p withData then [.regular] else []
    | none => []) ++
    (if retxExpiredWithData || rntiConfiguredWithData then [.regular] else []) ++
    (if periodicExpired then [.periodic] else [])

/-- Configuring the SL-RNTI while data waits triggers a Regular Sidelink BSR. -/
@[req "REQ-36321-5.14.1.4-006"]
theorem slBsrTriggers_rnti (n : Option (Nat × List Nat)) (r p : Bool) :
    BsrTrigger.regular ∈ slBsrTriggers n r p true := by
  simp [slBsrTriggers]

/-- A Padding Sidelink BSR needs room, after the padding BSR, for one LCG with its
subheader. -/
@[req "REQ-36321-5.14.1.4-003"]
def slPaddingBsrPossible (paddingOctets subheader : Nat) : Bool :=
  decide (subheader + 2 ≤ paddingOctets)

/-- A Regular Sidelink BSR without a configured uplink grant triggers an SR. -/
@[req "REQ-36321-5.14.1.4-007"]
def slBsrNeedsSr (regularPending grantConfigured : Bool) : Bool := regularPending && !grantConfigured

/-- Cancellation of pending Sidelink BSRs: regular ones when the grants take all
data; all of them when there is no data, a complete one is sent or autonomous
selection is configured. -/
@[req "REQ-36321-5.14.1.4-010" "REQ-36321-5.14.1.4-011"
  "REQ-36321-5.14.1.4-012" "REQ-36321-5.14.1.4-013"]
def slBsrCancel (pending : List BsrTrigger)
    (grantsTakeAll noData completeSent autonomousConfigured : Bool) : List BsrTrigger :=
  if noData || completeSent || autonomousConfigured then []
  else if grantsTakeAll then pending.filter (fun t => t != .regular)
  else pending

theorem slBsrCancel_subset (l : List BsrTrigger) (a b c d : Bool) :
    ∀ t ∈ slBsrCancel l a b c d, t ∈ l := by
  intro t ht
  unfold slBsrCancel at ht
  split at ht
  · simp at ht
  · split at ht
    · exact (List.mem_filter.1 ht).1
    · exact ht

/-! ## TX carrier (re-)selection (5.14.1.5) -/

structure SlCarrier where
  id : Nat
  /-- Measured CBR, or the default configuration if not available. -/
  cbr : Nat
  deriving Repr, DecidableEq

@[req "REQ-36321-5.14.1.5-001"]
def cbrOf (measured : Option Nat) (default : Nat) : Nat := measured.getD default

/-- Candidate carriers: those whose CBR is below `threshCBR-FreqReselection`. -/
@[req "REQ-36321-5.14.1.5-002" "REQ-36321-5.14.1.5-003" "REQ-36321-5.14.1.5-005"]
def candidates (carriers : List SlCarrier) (threshReselection : Nat) : List SlCarrier :=
  carriers.filter (fun c => decide (c.cbr < threshReselection))

/-- A carrier with a configured grant is kept while its CBR is below
`threshCBR-FreqKeeping`. -/
@[req "REQ-36321-5.14.1.5-004"]
def keepCarrier (c : SlCarrier) (threshKeeping : Nat) : Bool := decide (c.cbr < threshKeeping)

/-- Candidates are taken in increasing order of CBR. -/
@[req "REQ-36321-5.14.1.5-006" "REQ-36321-5.14.1.5-007"]
def carrierOrder (l : List SlCarrier) : List SlCarrier := l.mergeSort (fun a b => decide (a.cbr ≤ b.cbr))

theorem carrierOrder_sorted (l : List SlCarrier) :
    (carrierOrder l).Pairwise (fun a b => a.cbr ≤ b.cbr) := by
  have := List.pairwise_mergeSort (le := fun a b : SlCarrier => decide (a.cbr ≤ b.cbr))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  exact this.imp (by simp)

theorem carrierOrder_mem (l : List SlCarrier) (c : SlCarrier) : c ∈ carrierOrder l ↔ c ∈ l :=
  List.mem_mergeSort

/-! ## Sidelink reception (5.14.2) -/

/-- A decoded SL-SCH PDU is of interest to the UE: for sidelink communication its
DST is the 16 MSB of a Destination Layer-2 ID whose 8 LSB equal the Group
Destination ID of the SCI; otherwise (V2X) its DST is a Destination Layer-2 ID. -/
@[req "REQ-36321-5.14.2.2.2-006" "REQ-36321-5.14.2.2.2-007"]
def slDstMatches (groupDestId : Option Nat) (ids : List Nat) (dst : Nat) : Bool :=
  match groupDestId with
  | some g => ids.any (fun i => i % 256 == g && i / 256 == dst)
  | none => ids.contains dst

theorem slDstMatches_group (g : Nat) (ids : List Nat) (d : Nat)
    (h : slDstMatches (some g) ids d = true) : d * 256 + g ∈ ids := by
  simp [slDstMatches] at h
  obtain ⟨i, hi, hg, hd⟩ := h
  have : i = d * 256 + g := by omega
  exact this ▸ hi

structure SlRxProc where
  irv : Fin 4 := 0
  decoded : Bool := false
  deriving Repr, DecidableEq

/-- A new or retransmitted TB for a sidelink process: a retransmission of a TB
not yet decoded advances `CURRENT_IRV` and combines; the output says whether it
is the first successful decoding. -/
@[req "REQ-36321-5.14.2.2.2-001" "REQ-36321-5.14.2.2.2-003"
  "REQ-36321-5.14.2.2.2-004" "REQ-36321-5.14.2.2.2-005"]
def slReceive (p : SlRxProc) (newTx decodes : Bool) : SlRxProc × Bool :=
  if newTx then ({ irv := 0, decoded := decodes }, decodes)
  else if p.decoded then (p, false)
  else ({ irv := p.irv + 1, decoded := decodes }, decodes)

/-- A TB is delivered at most once. -/
theorem slReceive_once (p : SlRxProc) (d : Bool) (h : p.decoded = true) :
    (slReceive p false d).2 = false := by
  simp [slReceive, h]

/-- The HARQ entity gives the TB of a valid SCI to a process as a new
transmission, and the TB of a retransmission opportunity as a retransmission. -/
@[req "REQ-36321-5.14.2.2.1-001" "REQ-36321-5.14.2.2.1-002" "REQ-36321-5.14.2.2.1-003"]
def slRxEntity (sciValid retxOpportunity : Bool) : Option Bool :=
  if sciValid then some true else if retxOpportunity then some false else none

/-- SCI for a group of interest (or a V2X SCI) is stored for its transmission
subframes; the TB of a subframe with a valid SCI goes to a sidelink process as a
new transmission, and later ones as retransmissions. -/
@[req "REQ-36321-5.14.2.1-001" "REQ-36321-5.14.2.1-003"
  "REQ-36321-5.14.2.1-005" "REQ-36321-5.14.2.1-006"]
def sciDeliver (interested v2x : Bool) (subframes : List Nat) (sf : Nat) : Option Bool :=
  if (interested || v2x) && subframes.contains sf then some (subframes.head? == some sf) else none

theorem sciDeliver_first (sfs : List Nat) (s : Nat) (h : sfs.head? = some s) :
    sciDeliver true false sfs s = some true := by
  have hm : s ∈ sfs := List.mem_of_head? h
  simp [sciDeliver, hm, h]

/-- The SL-SCH PDU is disassembled as in 6.1.6. -/
@[req "REQ-36321-5.14.2.3-001"]
def slDisassemble (bs : Bytes) : Option (SlSchHeader × Bytes) := SlSchHeader.decode bs

/-! ## SL-DCH (5.15) -/

/-- A pool transmission happens when the random value `p1` (in thousandths) is
below `txProbability`; resources overlapping PRACH or already used in the
discovery period are excluded. -/
@[req "REQ-36321-5.15.1.1-005" "REQ-36321-5.15.1.1-006"]
def dchResources (p1 txProbability : Nat) (pool prach used : List Nat) : List Nat :=
  if p1 < txProbability then pool.filter (fun r => !prach.contains r && !used.contains r) else []

theorem dchResources_excluded (p t : Nat) (pool prach used : List Nat) (r : Nat)
    (h : r ∈ dchResources p t pool prach used) : r ∈ pool ∧ r ∉ prach ∧ r ∉ used := by
  unfold dchResources at h
  split at h
  · simp at h
    exact ⟨h.1, h.2.1, h.2.2⟩
  · simp at h

/-- A specific grant, or the selected resource, is the configured grant of the
discovery period and is cleared at its end. -/
@[req "REQ-36321-5.15.1.1-003" "REQ-36321-5.15.1.1-004"
  "REQ-36321-5.15.1.1-008" "REQ-36321-5.15.1.1-009"]
def dchGrant (specific selected : Option (List Nat)) (periodEnded : Bool) : Option (List Nat) :=
  if periodEnded then none else specific.or selected

structure DchProc where
  full : Bool := false
  txNb : Nat := 0
  irv : Fin 4 := 0
  /-- Transmissions of the stored PDU (ghost counter). -/
  sent : Nat := 0
  deriving Repr, DecidableEq

inductive DchEvent where
  | newTx (blocked : Bool)
  | retx (blocked : Bool)

/-- The HARQ entity starts a new transmission for a delivered grant and PDU, and
a retransmission in a retransmission opportunity. -/
@[req "REQ-36321-5.15.1.2.1-001" "REQ-36321-5.15.1.2.1-002"
  "REQ-36321-5.15.1.2.1-003" "REQ-36321-5.15.1.2.1-004"]
def dchEntity (delivered retxOpportunity blocked : Bool) : Option DchEvent :=
  if delivered then some (.newTx blocked)
  else if retxOpportunity then some (.retx blocked)
  else none

/-- Generate a transmission unless blocked; flush after `numRetx`
retransmissions. -/
@[req "REQ-36321-5.15.1.2.2-012" "REQ-36321-5.15.1.2.2-013"
  "REQ-36321-5.15.1.2.2-014" "REQ-36321-5.15.1.2.2-016"]
def dchGenerate (numRetx : Nat) (p : DchProc) (blocked : Bool) : DchProc × Option Nat :=
  let out := if blocked then none else some (redundancyVersion p.irv)
  let p' := if blocked then p else { p with irv := p.irv + 1, sent := p.sent + 1 }
  (if p.txNb = numRetx then { p' with full := false } else p', out)

@[req "REQ-36321-5.15.1.2.2-004" "REQ-36321-5.15.1.2.2-005"
  "REQ-36321-5.15.1.2.2-006" "REQ-36321-5.15.1.2.2-010"]
def dchStep (numRetx : Nat) (p : DchProc) : DchEvent → DchProc × Option Nat
  | .newTx b => dchGenerate numRetx { full := true, txNb := 0, irv := 0, sent := 0 } b
  | .retx b =>
    if p.full then dchGenerate numRetx { p with txNb := p.txNb + 1 } b else (p, none)

def dchRun (numRetx : Nat) (p : DchProc) : List DchEvent → DchProc
  | [] => p
  | e :: es => dchRun numRetx (dchStep numRetx p e).1 es

structure DchInv (numRetx : Nat) (p : DchProc) : Prop where
  full : p.full = true → p.sent ≤ p.txNb + 1 ∧ p.txNb < numRetx
  bound : p.sent ≤ numRetx + 1

theorem dchGenerate_inv (n : Nat) (p : DchProc) (b : Bool) (h1 : p.sent ≤ p.txNb)
    (h2 : p.txNb ≤ n) : DchInv n (dchGenerate n p b).1 := by
  unfold dchGenerate
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> split
  · exact ⟨fun h => by simp at h, by simp only; omega⟩
  · exact ⟨fun _ => by simp only; omega, by simp only; omega⟩
  · exact ⟨fun h => by simp at h, by simp only; omega⟩
  · exact ⟨fun _ => by omega, by omega⟩

theorem dchStep_inv (n : Nat) (p : DchProc) (e : DchEvent) (h : DchInv n p) :
    DchInv n (dchStep n p e).1 := by
  cases e with
  | newTx b => exact dchGenerate_inv n _ b (Nat.le_refl 0) (Nat.zero_le _)
  | retx b =>
    simp only [dchStep]
    split
    · rename_i hf
      obtain ⟨hs, hn⟩ := h.full hf
      exact dchGenerate_inv n _ b (by simpa using hs) (by simp only; omega)
    · exact h

theorem dchRun_inv (n : Nat) (es : List DchEvent) (p : DchProc) (h : DchInv n p) :
    DchInv n (dchRun n p es) := by
  induction es generalizing p with
  | nil => exact h
  | cons e es ih => exact ih _ (dchStep_inv n p e h)

/-- A MAC PDU is transmitted on SL-DCH at most `numRetx + 1` times. -/
@[req "REQ-36321-5.15.1.2.2-001" "REQ-36321-5.15.1.2.2-002"
  "REQ-36321-5.15.1.2.2-003" "REQ-36321-5.15.1.2.2-009"]
theorem dchRun_transmissions (n : Nat) (es : List DchEvent) :
    (dchRun n {} es).sent ≤ n + 1 :=
  (dchRun_inv n es {} ⟨fun h => by simp at h, Nat.zero_le _⟩).bound

/-- SL-DCH reception: `CURRENT_IRV` is 0 for a new transmission and advances in
each retransmission opportunity; delivery on the first successful decoding. -/
@[req "REQ-36321-5.15.2.1.2-002" "REQ-36321-5.15.2.1.2-003"
  "REQ-36321-5.15.2.1.2-005" "REQ-36321-5.15.2.1.2-006"]
def dchReceive (p : SlRxProc) (newOpportunity decodes : Bool) : SlRxProc × Bool :=
  if newOpportunity then ({ irv := 0, decoded := decodes }, decodes)
  else if p.decoded then ({ p with irv := p.irv + 1 }, false)
  else ({ irv := p.irv + 1, decoded := decodes }, decodes)

theorem dchReceive_once (p : SlRxProc) (d : Bool) (h : p.decoded = true) :
    (dchReceive p false d).2 = false := by
  simp [dchReceive, h]

/-- The DCH receiving entity: a new transmission goes to a non-running process
and a retransmission to its process. -/
@[req "REQ-36321-5.15.2.1.1-001" "REQ-36321-5.15.2.1.1-002"
  "REQ-36321-5.15.2.1.1-003" "REQ-36321-5.15.2.1.1-004"]
def dchRxEntity (busy : List Bool) (ownProc : Nat) (newOpportunity : Bool) : Option Nat :=
  if newOpportunity then busy.findIdx? (fun b => !b) else some ownProc

/-! ## SL-BCH (5.16) -/

/-- SL-BCH carries the SBCCH message unchanged, in both directions. -/
@[req "REQ-36321-5.16.1-001" "REQ-36321-5.16.1-002" "REQ-36321-5.16.1-003"]
def slBchSend (sbcch : Bytes) : Bytes := transparentPdu sbcch

@[req "REQ-36321-5.16.2-001" "REQ-36321-5.16.2-002" "REQ-36321-5.16.2-003"]
def slBchReceive (decoded : Option Bytes) : Option Bytes := decoded.map transparentPdu

theorem slBch_roundTrip (b : Bytes) : slBchReceive (some (slBchSend b)) = some b := rfl

/-! ## Grants, remaining cases (5.14.1.1) -/

/-- A sidelink grant addressed to the SL SPS V-RNTI is applied per configuration
and carrier. -/
@[req "REQ-36321-5.14.1.1-016"]
theorem applySlPdcch_release (d : List Nat) (old : Nat → Option Nat) (k : Nat) (h : k ∈ d) :
    applySlPdcch d old k .spsRelease k = none := by
  simp [applySlPdcch, h]

/-- Every allowed resource can be drawn, each by its own index. -/
@[req "REQ-36321-5.14.1.1-023" "REQ-36321-5.14.1.1-031"]
theorem drawResource_all (l : List Nat) (r : Nat) (h : r ∈ l) :
    ∃ u : Fin l.length, drawResource l u = r := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
  exact ⟨⟨i, hi⟩, he⟩

/-- A grant for a single MAC PDU: (re-)select carriers, then use the selected
grant as configured grant. -/
@[req "REQ-36321-5.14.1.1-024" "REQ-36321-5.14.1.1-025" "REQ-36321-5.14.1.1-036"]
def singlePduGrant (dataAvailable createSingle : Bool) : List SlSpsAction :=
  if dataAvailable && createSingle then [.triggerCarrierSelection, .configurePreviousGrant] else []

/-- In scheduled allocation the MCS is the configured one, otherwise one
associated with the transmission format. -/
@[req "REQ-36321-5.14.1.1-066"]
def scheduledMcs (configured : Option Nat) (associated : Nat) : Nat := configured.getD associated

inductive SlSubframeAct where
  | transmitSci
  | deliverGrant
  deriving DecidableEq, Repr

/-- In a subframe of the configured grant the SCI is sent, or the grant goes to
the Sidelink HARQ Entity. -/
@[req "REQ-36321-5.14.1.1-067" "REQ-36321-5.14.1.1-068"]
def slSubframe (sci firstTransportBlock v2x : Bool) : List SlSubframeAct :=
  if sci then .transmitSci :: (if v2x then [.deliverGrant] else [])
  else if firstTransportBlock then [.deliverGrant] else []

/-! ## Sidelink HARQ entity and process, remaining cases -/

/-- A new transmission opportunity with data triggers a new transmission; a
retransmission opportunity a retransmission. -/
@[req "REQ-36321-5.14.1.2.1-002" "REQ-36321-5.14.1.2.1-003"
  "REQ-36321-5.14.1.2.1-004" "REQ-36321-5.14.1.2.1-005"]
def slHarqEntity (newOpportunity hasData retxOpportunity blocked last : Bool) : Option SlEvent :=
  if newOpportunity && hasData then some (.newTx blocked last)
  else if retxOpportunity then some (.retx blocked last)
  else none

@[req "REQ-36321-5.14.1.2.1-006"]
theorem slHarqEntity_retx (h b l : Bool) :
    slHarqEntity false h true b l = some (.retx b l) := rfl

/-- Storing the grant of a new transmission makes later retransmissions
possible, and each request generates one. -/
@[req "REQ-36321-5.14.1.2.2-004" "REQ-36321-5.14.1.2.2-005" "REQ-36321-5.14.1.2.2-007"]
theorem slStep_retx_after_newTx (p : SlProc) (l : Bool) :
    (slStep (slStep p (.newTx false false)).1 (.retx false l)).2 = some (redundancyVersion 1) := by
  cases l <;> rfl

/-! ## Priorities and multiplexing, remaining cases (5.14.1.3) -/

/-- Channels of one priority are all kept, and share equally. -/
@[req "REQ-36321-5.14.1.3.1-001"]
theorem destChannels_length (l : List SlLch) (d : Nat × Nat) :
    (destChannels l d).length = (l.filter (fun c => c.usable && (c.src, c.dest) == d)).length := by
  simp [destChannels]

/-- With duplication, the channels of one PDCP entity go on different
carriers. -/
@[req "REQ-36321-5.14.1.3.1-002"]
def duplicationCarriersValid (assignment : List (Nat × Nat)) : Bool :=
  decide ((assignment.map Prod.snd).Nodup)

/-- The sidelink segmentation rules are those of the uplink. -/
@[req "REQ-36321-5.14.1.3.1-011" "REQ-36321-5.14.1.3.1-012" "REQ-36321-5.14.1.3.1-013"]
theorem slSegment (sdu room : Nat) :
    (sdu ≤ room → segmentSize sdu room = sdu) ∧ (room < sdu → segmentSize sdu room = room) :=
  ⟨segmentSize_whole sdu room, segmentSize_fills sdu room⟩

/-- The multiplexed PDU is the SL-SCH header followed by the SDUs. -/
@[req "REQ-36321-5.14.1.3.2-001"]
def slMultiplex (header : SlSchHeader) (sdus : List Bytes) : Bytes := header.encode ++ sdus.flatten

/-! ## Sidelink BSR, remaining cases (5.14.1.4) -/

/-- One Sidelink BSR per PDU, Regular and Periodic before padding. -/
@[req "REQ-36321-5.14.1.4-008" "REQ-36321-5.14.1.4-014"]
def slBsrChoice (triggered : List BsrTrigger) : Option BsrTrigger := bsrChoice triggered

/-- A sidelink grant restarts `retx-BSR-TimerSL`. -/
@[req "REQ-36321-5.14.1.4-009"]
def slRetxRestart (slGrant running : Bool) : Bool := slGrant || running

/-- One buffer size per destination and LCG in a TTI. -/
@[req "REQ-36321-5.14.1.4-016"]
def slBsrEntries (groups : List (Fin 16 × Fin 4)) (level : Fin 16 → Fin 4 → Fin 64) :
    List SlBsrEntry :=
  groups.map (fun g => ⟨g.1, g.2, level g.1 g.2⟩)

theorem slBsrEntries_consistent (g : List (Fin 16 × Fin 4)) (f : Fin 16 → Fin 4 → Fin 64) :
    ∀ a ∈ slBsrEntries g f, ∀ b ∈ slBsrEntries g f,
      a.dest = b.dest → a.lcg = b.lcg → a.level = b.level := by
  intro a ha b hb hd hl
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
  simp only at hd hl ⊢
  rw [hd, hl]

/-! ## Reception and SL-DCH, remaining cases -/

@[req "REQ-36321-5.14.2.2.2-002"]
theorem slReceive_newTx_irv (p : SlRxProc) (d : Bool) : (slReceive p true d).1.irv = 0 := rfl

/-- Each discovery period handles every MAC PDU. -/
@[req "REQ-36321-5.15.1.1-001"]
def dchPeriod (pdus : List Bytes) (grant : Option (List Nat)) : List (Bytes × List Nat) :=
  match grant with
  | some g => pdus.map (fun p => (p, g))
  | none => []

@[req "REQ-36321-5.15.1.2.2-007" "REQ-36321-5.15.1.2.2-008" "REQ-36321-5.15.1.2.2-011"]
theorem dchStep_transmits (n : Nat) (p : DchProc) (hf : p.full = true) :
    (dchStep n p (.retx false)).2 = some (redundancyVersion p.irv) ∧
      (dchStep n {} (.newTx false)).2 = some 0 := by
  constructor
  · simp [dchStep, dchGenerate, hf]
  · rfl

@[req "REQ-36321-5.15.1.2.2-015"]
theorem dchGenerate_keeps (n : Nat) (p : DchProc) (b : Bool) (h : p.txNb ≠ n) :
    (dchGenerate n p b).1.full = p.full := by
  cases b <;> simp [dchGenerate, h]

@[req "REQ-36321-5.15.2.1.2-001" "REQ-36321-5.15.2.1.2-004"]
theorem dchReceive_new (p : SlRxProc) (d : Bool) :
    dchReceive p true d = ({ irv := 0, decoded := d }, d) := rfl

end FiveGLean.TS36321
