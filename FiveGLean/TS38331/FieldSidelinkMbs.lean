/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38331.FieldPhy

/-!
# TS 38.331 clauses 6.3.5 and 6.3.6: sidelink and MBS field descriptions
-/

namespace FiveGLean.TS38331.FieldSlMbs

open FiveGLean.Spec

/-! ## Sidelink bandwidth parts, grants and channel access (6.3.5) -/

/-- The first sidelink symbol, `sym0` when not configured. -/
@[req "REQ-38331-6.3.5-001"]
def startSymbol (configured : Option Nat) : Nat := configured.getD 0

/-- With two starting symbols, a transmission from either ends on the same
symbol. -/
@[req "REQ-38331-6.3.5-002"]
def slotSymbols (first second finish : Nat) : (Nat × Nat) × (Nat × Nat) :=
  ((first, finish), (second, finish))

theorem same_end (a b e : Nat) : (slotSymbols a b e).1.2 = (slotSymbols a b e).2.2 := rfl

/-- The later release of a value replaces the earlier one, whose MCS bounds or
index are ignored. -/
@[req "REQ-38331-6.3.5-003" "REQ-38331-6.3.5-013" "REQ-38331-6.3.5-028"]
def superseding {α : Type} (r16 : α) (later : Option α) : α := later.getD r16

theorem later_wins {α : Type} (a b : α) : superseding a (some b) = b := rfl

/-- The UE transmits synchronisation only when the field says so. -/
@[req "REQ-38331-6.3.5-004"]
def transmitsSync (field : Option Bool) : Bool := field.getD false

/-- A configured grant index is not reused for a PRS resource pool grant. -/
@[req "REQ-38331-6.3.5-005"]
def grantIndicesDistinct (data positioning : List Nat) : Bool :=
  positioning.all fun i => !data.contains i

/-- Sidelink DRX timers count physical slots. -/
@[req "REQ-38331-6.3.5-006"]
def drxExpiry (startSlot lengthSlots : Nat) : Nat := startSlot + lengthSlots

/-- UEs sharing a channel occupancy use the energy detection threshold
configured for it. -/
@[req "REQ-38331-6.3.5-007" "REQ-38331-6.3.5-008"]
def edThreshold (sharedOccupancy : Option Int) (own : Int) : Int := sharedOccupancy.getD own

/-- A logical channel may use the listed type 1 grants if allowed, and no type
1 grant otherwise. -/
@[req "REQ-38331-6.3.5-009"]
def usableGrants (type1Allowed : Bool) (listed type1 : List Nat) : List Nat :=
  if type1Allowed then listed else listed.filter fun g => !type1.contains g

theorem no_type1_unless_allowed (l t : List Nat) : ∀ g ∈ usableGrants false l t, g ∉ t := by
  intro g hg
  simpa using (List.mem_filter.mp hg).2

/-- HARQ feedback on a logical channel needs PSFCH in some pool. -/
@[req "REQ-38331-6.3.5-010"]
def PsfchValid (harqChannels : List Bool) (poolsWithPsfch : List Bool) : Prop :=
  true ∈ harqChannels → true ∈ poolsWithPsfch

instance (a b : List Bool) : Decidable (PsfchValid a b) := by unfold PsfchValid; infer_instance

/-- A PDCP field keeps its presence once the bearer is established. -/
@[req "REQ-38331-6.3.5-011"]
def presenceUnchanged {α : Type} (established : Bool) (old new : Option α) : Bool :=
  !established || old.isSome == new.isSome

/-! ## Sensing thresholds and resource pools (6.3.5) -/

/-- A list of 64 thresholds, one for each pair of priorities, the decoded one
and the one to be sent. `index` is the order of the list, which TS 38.214
fixes. -/
@[req "REQ-38331-6.3.5-012" "REQ-38331-6.3.5-024" "REQ-38331-6.3.5-025"
  "REQ-38331-6.3.5-027"]
def threshold (index : Fin 8 → Fin 8 → Fin 64) (list : Fin 64 → Int)
    (decoded toSend : Fin 8) : Int :=
  list (index decoded toSend)

/-- Sub-channel counts allowed on PSSCH. -/
@[req "REQ-38331-6.3.5-014"]
def subchannelsAllowed (minimum maximum used : Nat) : Bool := minimum ≤ used && used ≤ maximum

/-- A delay bound in units of 0.5 ms, in microseconds. -/
@[req "REQ-38331-6.3.5-015" "REQ-38331-6.3.5-029"]
def delayBoundMicros (units : Nat) : Nat := units * 500

/-- Whether leaving the condition of a listed frequency is reported. -/
@[req "REQ-38331-6.3.5-016"]
def reportsLeaving (configured left : Bool) : Bool := configured && left

/-- An ignored field has no effect. -/
@[req "REQ-38331-6.3.5-017"]
def withoutIgnored {α β : Type} (used : α) (_ignored : β) : α := used

/-- Without any dedicated A2X pool, a non-dedicated pool may serve A2X. -/
@[req "REQ-38331-6.3.5-018"]
def mayUseNonDedicatedForA2x (dedicatedA2x : List Bool) : Bool := !dedicatedA2x.contains true

/-- Candidate PSFCH occasions and PRB sets correspond one to one. -/
@[req "REQ-38331-6.3.5-019" "REQ-38331-6.3.5-021"]
def occasionsMatchSets (occasions prbSets : Nat) : Bool := occasions == prbSets

/-- The PSFCH candidate occasion offset, `o1` when not configured. -/
@[req "REQ-38331-6.3.5-020"]
def occasionOffset (configured : Option Nat) : Nat := configured.getD 1

/-- Resources near a reserved one of higher priority (a smaller L1 value) the
UE may avoid: `n` before and `m` after. -/
@[req "REQ-38331-6.3.5-022"]
def mayAvoid (n m reserved resource ownPriority reservedPriority : Nat) : Bool :=
  reservedPriority < ownPriority &&
    ((resource < reserved && reserved ≤ resource + n) ||
      (reserved < resource && resource ≤ reserved + m))

theorem equal_priority_not_avoided (n m r x p : Nat) : mayAvoid n m r x p p = false := by
  simp [mayAvoid]

/-- Slots whose channel occupancy can be shared with the reservation are
preferred. -/
@[req "REQ-38331-6.3.5-023"]
def preferred (sharesWith : Nat → Bool) (slots : List Nat) : List Nat :=
  slots.filter sharesWith ++ slots.filter (fun s => !sharesWith s)

@[req "REQ-38331-6.3.5-026"]
def dynamicCoexistence {α : Type} (field : Option α) : Bool := field.isSome

/-- At most one SDAP configuration of a destination is its default. -/
@[req "REQ-38331-6.3.5-030"]
def sdapDefaultsValid (defaults : List Bool) : Bool := defaults.count true ≤ 1

#guard sdapDefaultsValid [false, true, false] = true
#guard sdapDefaultsValid [true, true] = false

/-! ## MBS broadcast and multicast (6.3.6) -/

/-- The control resource set of MCCH and MTCH: the extra one if the common
frequency resource has it. -/
@[req "REQ-38331-6.3.6-001"]
def controlSets {α : Type} (common : List α) (additional : Option α) : List α :=
  common ++ additional.toList

/-- The location and bandwidth of the common frequency resource is a resource
indicator value in a grid of 275 resource blocks. -/
@[req "REQ-38331-6.3.6-002" "REQ-38331-6.3.6-004"]
def cfrAllocation (riv : Nat) : Nat × Nat := FieldPhy.decodeRiv riv

inductive Neighbours where
  | providedIn (cells : List Nat)
  | notProvided
  | unknown
  deriving Repr, DecidableEq

/-- What the UE knows of a service in neighbour cells: an empty neighbour list
says that none provides it; otherwise a missing per-service field says
nothing. -/
@[req "REQ-38331-6.3.6-003" "REQ-38331-6.3.6-006" "REQ-38331-6.3.6-007"]
def neighboursOfService (serviceCells : Option (List Nat)) (neighbourList : Option (List Nat)) :
    Neighbours :=
  match serviceCells, neighbourList with
  | some cs, _ => .providedIn cs
  | none, some [] => .notProvided
  | none, _ => .unknown

/-- The multicast session list follows the same rule. -/
@[req "REQ-38331-6.3.6-009" "REQ-38331-6.3.6-010"]
def neighboursOfMulticast := neighboursOfService

theorem unknown_without_information : neighboursOfService none none = .unknown := rfl

@[req "REQ-38331-6.3.6-005"]
def rohcProfiles (configured : Option (List Nat)) : List Nat := configured.getD []

/-- Without PTM DRX the UE monitors every slot of the MTCH search space. -/
@[req "REQ-38331-6.3.6-008" "REQ-38331-6.3.6-011"]
def monitorsMtch (drxActive : Option (Nat → Bool)) (inSearchSpace : Nat → Bool)
    (slot : Nat) : Bool :=
  inSearchSpace slot && drxActive.all (· slot)

theorem no_drx_every_occasion (s : Nat → Bool) (n : Nat) : monitorsMtch none s n = s n := by
  simp [monitorsMtch]

/-- PDSCH resources rate matched around: LTE CRS and the patterns. -/
@[req "REQ-38331-6.3.6-012" "REQ-38331-6.3.6-013"]
def rateMatched (lteCrs patterns : List Nat) (re : Nat) : Bool :=
  lteCrs.contains re || patterns.contains re

/-- The MCS table of broadcast PDSCH, 64QAM unless configured. -/
@[req "REQ-38331-6.3.6-014"]
def mcsTable (configured : Option String) : String := configured.getD "qam64"

end FiveGLean.TS38331.FieldSlMbs
