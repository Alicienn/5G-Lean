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

/-- Two PSCCH/PSSCH transmissions of a slot, one from each starting symbol,
each given by its first symbol and its number of symbols, end on the same
symbol. -/
@[req "REQ-38331-6.3.5-002"]
def sameEndSymbol (first second : Nat × Nat) : Bool :=
  first.1 + first.2 == second.1 + second.2

#guard sameEndSymbol (0, 14) (7, 7)
#guard !sameEndSymbol (0, 14) (7, 6)

/-- The later release of a value replaces the earlier one, whose MCS bounds or
index are ignored. -/
@[req "REQ-38331-6.3.5-003" "REQ-38331-6.3.5-013" "REQ-38331-6.3.5-028"]
def superseding {α : Type} (r16 : α) (later : Option α) : α := later.getD r16

theorem later_wins {α : Type} (a b : α) : superseding a (some b) = b := rfl

/-- Whether the UE transmits synchronisation information: as
`networkControlledSyncTx` says, else by its own rule. -/
@[req "REQ-38331-6.3.5-004"]
def transmitsSync (networkControlledSyncTx : Option Bool) (ownRule : Bool) : Bool :=
  networkControlledSyncTx.getD ownRule

/-- A configured grant index is not reused for a PRS resource pool grant. -/
@[req "REQ-38331-6.3.5-005"]
def grantIndicesDistinct (data positioning : List Nat) : Bool :=
  positioning.all fun i => !data.contains i

/-- UEs sharing a channel occupancy use the energy detection threshold
configured for it. -/
@[req "REQ-38331-6.3.5-007" "REQ-38331-6.3.5-008"]
def edThreshold (sharedOccupancy : Option Int) (own : Int) : Int := sharedOccupancy.getD own

/-- The type 1 sidelink grants that a logical channel may use: with
`sl-ConfiguredGrantType1Allowed` exactly those of the list, without it none. -/
@[req "REQ-38331-6.3.5-009"]
def usableType1Grants (type1Allowed : Bool) (listed type1 : List Nat) : List Nat :=
  if type1Allowed then type1.filter listed.contains else []

/-- Without `sl-ConfiguredGrantType1Allowed` the list names no type 1 grant. -/
@[req "REQ-38331-6.3.5-009"]
def allowedCgListValid (type1Allowed : Bool) (listed type1 : List Nat) : Bool :=
  type1Allowed || listed.all fun g => !type1.contains g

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

/-- With `sl-ReportOnLeave`, the leaving condition of a frequency in the
triggered list starts the reporting procedure. -/
@[req "REQ-38331-6.3.5-016"]
def reportsLeaving (reportOnLeave : Bool) (triggered : List Nat) (leaving : Nat) : Bool :=
  reportOnLeave && triggered.contains leaving

/-- Without any dedicated A2X pool, a non-dedicated pool may serve A2X. -/
@[req "REQ-38331-6.3.5-018"]
def mayUseNonDedicatedForA2x (dedicatedA2x : List Bool) : Bool := !dedicatedA2x.contains true

/-- The `occasions` candidate PSFCH occasions are associated with as many
different PRB sets. -/
@[req "REQ-38331-6.3.5-019" "REQ-38331-6.3.5-021"]
def occasionsMatchSets (occasions : Nat) (prbSets : List (List Nat)) : Bool :=
  prbSets.length == occasions && prbSets.eraseDups.length == occasions

/-- The number of candidate PSFCH occasions of a PSCCH/PSSCH transmission, one
(`o1`) when not configured. -/
@[req "REQ-38331-6.3.5-020"]
def numberOfCandidateOccasions (configured : Option Nat) : Nat := configured.getD 1

/-- The resources near a reserved one that the UE may avoid: up to `n` before
it when the reservation has higher priority (a smaller L1 value), and up to `m`
after it when its symbols overlap the LBT of the resource. -/
@[req "REQ-38331-6.3.5-022"]
def mayAvoid (n m reserved resource ownPriority reservedPriority : Nat)
    (overlapsLbt : Bool) : Bool :=
  (decide (reservedPriority < ownPriority) &&
      decide (resource < reserved ∧ reserved ≤ resource + n)) ||
    (overlapsLbt && decide (reserved < resource ∧ resource ≤ reserved + m))

theorem nothing_avoided_without_cause (n m r x p : Nat) : mayAvoid n m r x p p false = false := by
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
@[req "REQ-38331-6.3.6-006" "REQ-38331-6.3.6-007" "REQ-38331-6.3.6-009"
  "REQ-38331-6.3.6-010"]
def neighboursOfService (serviceCells : Option (List Nat)) (neighbourList : Option (List Nat)) :
    Neighbours :=
  match serviceCells, neighbourList with
  | some cs, _ => .providedIn cs
  | none, some [] => .notProvided
  | none, _ => .unknown

theorem unknown_without_information : neighboursOfService none none = .unknown := rfl

inductive Direction where
  | uplink
  | downlink
  deriving Repr, DecidableEq

/-- The ROHC profiles that the UE applies for a multicast or broadcast radio
bearer: the configured ones, in downlink. -/
@[req "REQ-38331-6.3.6-005"]
def rohcProfiles (configured : Option (List Nat)) : Direction → List Nat
  | .downlink => configured.getD []
  | .uplink => []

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
