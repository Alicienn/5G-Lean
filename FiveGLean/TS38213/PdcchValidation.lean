/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.213 clauses 10.2, 10.2A and 10.3: activation PDCCH validation and power saving

* Validation of a DL SPS or configured grant Type 2 activation or release (clause 10.2, Tables
  10.2-1 to 10.2-4), and of sidelink configured grants (clause 10.2A).
* DCI format 2_6 wake-up bit and SCell dormancy indications (clause 10.3).

A bit field is a `List Bool`; "set to all '0's" is `allZeros`.
-/

namespace FiveGLean.TS38213.Validation

def allZeros (b : List Bool) : Bool := b.all (!·)

def allOnes (b : List Bool) : Bool := b.all id

/-! ### DL SPS and configured grant Type 2 (clause 10.2) -/

inductive Purpose | activation | release
  deriving Repr, DecidableEq

/-- The frequency domain resource assignment type of a release pattern. -/
inductive Fdra | type0 | type1 | dynamicSwitch | type2Mu1
  deriving Repr, DecidableEq

/-- A DCI format with the fields the validation reads. -/
structure ActivationDci where
  csRnti : Bool
  ndi : Bool
  dfi : Bool := false
  singleSliv : Bool := true
  /-- the PDSCH-to-HARQ_feedback timing indicator gives an inapplicable value -/
  inapplicableK1 : Bool := false
  harqProcess : List Bool
  rv : List Bool
  mcs : List Bool := []
  fdra : List Bool := []
  deriving Repr, DecidableEq

/-- The preconditions: CS-RNTI, new data indicator 0, DFI flag 0, a single SLIV row and, for an
activation, an applicable feedback timing. -/
@[req "REQ-38213-10.2-002" "REQ-38213-10.2-003" "REQ-38213-10.2-004" "REQ-38213-10.2-006"]
def preconditions (p : Purpose) (d : ActivationDci) : Bool :=
  d.csRnti && !d.ndi && !d.dfi && d.singleSliv && !(p == .activation && d.inapplicableK1)

/-- The release pattern of the frequency domain resource assignment (Table 10.2-2 and 10.2-4).
`uplink` selects the column of the DCI formats 0_0, 0_1 and 0_2: zeros for type 2 with `μ = 1`,
ones otherwise. The downlink column has zeros for type 0 and dynamic switch and ones for type 1;
it has no type 2. -/
@[req "REQ-38213-10.2-049" "REQ-38213-10.2-050" "REQ-38213-10.2-051" "REQ-38213-10.2-052"]
def fdraRelease (uplink : Bool) (t : Fdra) (b : List Bool) : Bool :=
  if uplink then
    match t with
    | .type2Mu1 => allZeros b
    | _ => allOnes b
  else
    match t with
    | .type0 | .dynamicSwitch => allZeros b
    | .type1 => allOnes b
    | .type2Mu1 => false

/-- The uplink column of Table 10.2-4. -/
@[req "REQ-38213-10.2-075" "REQ-38213-10.2-076"]
theorem fdraRelease_uplink (t : Fdra) (b : List Bool) :
    fdraRelease true t b = if t = .type2Mu1 then allZeros b else allOnes b := by
  cases t <;> rfl

/-- The downlink column of Table 10.2-4. -/
@[req "REQ-38213-10.2-077" "REQ-38213-10.2-078"]
theorem fdraRelease_downlink (b : List Bool) :
    fdraRelease false .type0 b = allZeros b ∧ fdraRelease false .dynamicSwitch b = allZeros b ∧
      fdraRelease false .type1 b = allOnes b := ⟨rfl, rfl, rfl⟩

/-- Tables 10.2-1 and 10.2-2: one configuration. The HARQ process number is all zeros; a release
also needs all-ones MCS and the release pattern of the FDRA. -/
@[req "REQ-38213-10.2-007"]
def validSingle (uplink : Bool) (p : Purpose) (t : Fdra) (d : ActivationDci) : Bool :=
  preconditions p d && allZeros d.harqProcess && allZeros d.rv &&
    match p with
    | .activation => true
    | .release => allOnes d.mcs && fdraRelease uplink t d.fdra

/-- Tables 10.2-3 and 10.2-4: several configurations, the HARQ process number selects one, so it
is not fixed. -/
@[req "REQ-38213-10.2-009" "REQ-38213-10.2-014"]
def validMultiple (uplink : Bool) (p : Purpose) (t : Fdra) (d : ActivationDci) : Bool :=
  preconditions p d && allZeros d.rv &&
    match p with
    | .activation => true
    | .release => allOnes d.mcs && fdraRelease uplink t d.fdra

/-- A single configuration check is stricter than the several configurations one. -/
theorem validSingle_multiple (u : Bool) (p : Purpose) (t : Fdra) (d : ActivationDci)
    (h : validSingle u p t d = true) : validMultiple u p t d = true := by
  simp only [validSingle, validMultiple, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1, h.1.2⟩, h.2⟩

/-- Validation failing discards the whole DCI format. -/
@[req "REQ-38213-10.2-015" "REQ-38213-10.2-016"]
def accept {α : Type} (valid : Bool) (info : α) : Option α := if valid then some info else none

/-- The configuration an activation addresses, or the configurations a release addresses: an
entry of the deactivation state list when there is one, else the HARQ process number itself. -/
@[req "REQ-38213-10.2-011" "REQ-38213-10.2-012"]
def released (stateList : Option (List (List Nat))) (harqValue : Nat) : List Nat :=
  match stateList with
  | some l => l.getD harqValue []
  | none => [harqValue]

/-- A multicast DCI format does not release a unicast configuration or several at once. -/
@[req "REQ-38213-10.2-013"]
def multicastReleaseOk (targets : List (Nat × Bool)) : Bool :=
  targets.length ≤ 1 && targets.all (·.2)

/-- `N` symbols after an SPS release PDCCH before the HARQ-ACK, in half symbols, for the smallest
SCS of the PDCCH and the PUCCH. -/
@[req "REQ-38213-10.2-080"]
def releaseN (cap2 : Bool) (mu : Nat) : Option Nat :=
  if cap2 then
    match mu with | 0 => some 10 | 1 => some 11 | 2 => some 22 | _ => none
  else
    match mu with
    | 0 => some 20 | 1 => some 24 | 2 => some 44 | 3 => some 50 | 5 => some 200 | 6 => some 400
    | _ => none

theorem releaseN_cap2_faster (mu a b : Nat) (h2 : releaseN true mu = some a)
    (h1 : releaseN false mu = some b) : a ≤ b := by
  match mu, h2, h1 with
  | 0, h2, h1 => simp [releaseN] at h2 h1; omega
  | 1, h2, h1 => simp [releaseN] at h2 h1; omega
  | 2, h2, h1 => simp [releaseN] at h2 h1; omega
  | _ + 3, h2, _ => simp [releaseN] at h2

/-! ### Sidelink configured grants (clause 10.2A) -/

structure SlActivationDci where
  slCsRnti : Bool
  ndi : Bool
  harqProcess : List Bool
  frequency : Option (List Bool) := none
  deriving Repr, DecidableEq

/-- Tables 10.2A-1 and 10.2A-2: the HARQ process number is all zeros to activate and all ones to
release, with the frequency resource assignment all ones. -/
@[req "REQ-38213-10.2A-002" "REQ-38213-10.2A-004" "REQ-38213-10.2A-009" "REQ-38213-10.2A-012"]
def validSl (p : Purpose) (d : SlActivationDci) : Bool :=
  d.slCsRnti && !d.ndi &&
    match p with
    | .activation => allZeros d.harqProcess
    | .release => allOnes d.harqProcess && (d.frequency.map allOnes).getD true

/-- An SL PRS activation or release by DCI format 3_2 reads the indication field. -/
@[req "REQ-38213-10.2A-015" "REQ-38213-10.2A-016"]
def slPrsIndication (slPrsCsRnti field : Bool) : Option Purpose :=
  if slPrsCsRnti then some (if field then .activation else .release) else none

/-! ### Wake-up indication and SCell dormancy (clause 10.3) -/

/-- The value reported to higher layers for the next long DRX cycle: the detected bit, nothing
when it is not detected, 1 when the UE cannot or need not monitor. -/
@[req "REQ-38213-10.3-026" "REQ-38213-10.3-027" "REQ-38213-10.3-029" "REQ-38213-10.3-031"]
def wakeUpReport (detected : Option Bool) (cannotMonitor : Bool) : Option Bool :=
  if cannotMonitor then some true else detected

/-- A UE does not monitor for DCI format 2_6 during Active Time. -/
@[req "REQ-38213-10.3-019"]
def monitors26 (activeTime : Bool) : Bool := !activeTime

/-- The DL BWP of an SCell. -/
inductive Bwp | dormant | firstWithin | firstOutside | other (id : Nat)
  deriving Repr, DecidableEq

/-- Bit 0 of a dormancy group indicates the dormant BWP; bit 1 leaves the dormant BWP for the
first non-dormant one, and keeps any other active BWP. -/
@[req "REQ-38213-10.3-011" "REQ-38213-10.3-013" "REQ-38213-10.3-014" "REQ-38213-10.3-015"]
def dormancyOutside (bit : Bool) (current : Bwp) : Bwp :=
  if !bit then .dormant else if current = .dormant then .firstOutside else current

/-- The same within Active Time, with `firstWithinActiveTimeBWP-Id`. -/
@[req "REQ-38213-10.3-036" "REQ-38213-10.3-038" "REQ-38213-10.3-039" "REQ-38213-10.3-040"]
def dormancyWithin (bit : Bool) (current : Bwp) : Bwp :=
  if !bit then .dormant else if current = .dormant then .firstWithin else current

/-- A '1' bit leaves a BWP that is not the dormant one unchanged. -/
@[req "REQ-38213-10.3-062"]
theorem dormancyWithin_active (c : Bwp) (h : c ≠ .dormant) : dormancyWithin true c = c := by
  simp [dormancyWithin, h]

/-- A `1` never leaves the UE on the dormant BWP, and a `0` always puts it there. -/
theorem dormancyWithin_spec (b : Bool) (c : Bwp) :
    dormancyWithin b c = .dormant ↔ b = false := by
  cases b <;> cases c <;> simp [dormancyWithin]

/-- The bitmap over the SCell groups within Active Time: every activated SCell follows the bit of
its group. -/
@[req "REQ-38213-10.3-033" "REQ-38213-10.3-034"]
def applyGroups (bitmap : List Bool) (scells : List (Nat × Bwp)) : List Bwp :=
  scells.map fun c => dormancyWithin (bitmap.getD c.1 true) c.2

/-- The bitmap over the SCell groups outside Active Time. -/
@[req "REQ-38213-10.3-008" "REQ-38213-10.3-010"]
def applyGroupsOutside (bitmap : List Bool) (scells : List (Nat × Bwp)) : List Bwp :=
  scells.map fun c => dormancyOutside (bitmap.getD c.1 true) c.2

theorem applyGroups_length (b : List Bool) (s : List (Nat × Bwp)) :
    (applyGroups b s).length = s.length := by simp [applyGroups]

/-- DCI format 1_1 or 1_3 indicates SCell dormancy without scheduling by an all-zero or all-one
FDRA for the resource allocation type, given C-RNTI or MCS-C-RNTI, no one-shot request and no
retransmission indication. -/
@[req "REQ-38213-10.3-042" "REQ-38213-10.3-043" "REQ-38213-10.3-044" "REQ-38213-10.3-047"]
def indicatesDormancy (cRnti oneShot retx : Bool) (allocation : Fdra) (fdra : List Bool) : Bool :=
  cRnti && !oneShot && !retx &&
    match allocation with
    | .type0 => allZeros fdra
    | .type1 => allOnes fdra
    | .dynamicSwitch => allZeros fdra || allOnes fdra
    | .type2Mu1 => false

/-- With that indication the fields after the FDRA form a bitmap over the SCells, in ascending
SCell index order. -/
@[req "REQ-38213-10.3-058" "REQ-38213-10.3-059" "REQ-38213-10.3-061" "REQ-38213-10.3-063"]
def applyPerCell (bitmap : List Bool) (scells : List Bwp) : List Bwp :=
  scells.mapIdx fun i c => dormancyWithin (bitmap.getD i true) c

theorem applyPerCell_length (b : List Bool) (s : List Bwp) :
    (applyPerCell b s).length = s.length := by simp [applyPerCell]

/-- `N` symbols after a DCI format 1_1/1_3 indicating SCell dormancy before the HARQ-ACK, in
half symbols. -/
@[req "REQ-38213-10.3-066"]
def dormancyN (cap2 : Bool) (mu : Nat) : Option Nat :=
  if cap2 then
    match mu with | 0 => some 14 | 1 => some 15 | 2 => some 30 | _ => none
  else
    match mu with
    | 0 => some 28 | 1 => some 32 | 2 => some 54 | 3 => some 62 | 5 => some 248 | 6 => some 496
    | _ => none

end FiveGLean.TS38213.Validation
