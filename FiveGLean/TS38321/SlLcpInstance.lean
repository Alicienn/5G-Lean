import FiveGLean.TS38321.SlLcp

/-!
# TS 38.321 clause 5.22.1.4.1: one instance of the sidelink LCP procedure

`slLcpInstance` states when and by how much `SBj` is incremented: before the allocation of every
instance, for every logical channel, over the time since its last increment. The A2X branch of the
selection of logical channels is stated here with the services that `sl-A2X-Service` can indicate.
-/

namespace FiveGLean.TS38321

open FiveGLean.Core FiveGLean.Spec

/-- Increment `SBj` of every logical channel by `sPBR x T` (capped at the sidelink bucket size),
where `T` is the time elapsed between the last increment of that channel (second component) and
`now`, which becomes the time of the last increment. -/
def slIncrementSbj (now : Nat) (chs : List (SlLchState × Nat)) : List (SlLchState × Nat) :=
  chs.map fun p => ({ p.1 with sbj := slRefill p.1.cfg p.1.sbj (now - p.2) }, now)

/-- One instance of the sidelink LCP procedure at time `now`: `SBj` of every logical channel is
incremented first, then the resources are allocated. Returns the allocation (its slots carry `SBj`
after the decrement) and the channels with their incremented `SBj` and increment time. -/
@[req "REQ-38321-5.22.1.4.1.1-003"]
def slLcpInstance (hdr rem now : Nat) (g : SlGrantCtx) (chs : List (SlLchState × Nat))
    (pol : SlSchedPolicy := {}) : (Nat × List Slot) × List (SlLchState × Nat) :=
  let incremented := slIncrementSbj now chs
  (slAllocate hdr rem g (incremented.map (·.1)) pol, incremented)

/-- The values that `sl-A2X-Service` of `sl-TxPoolSelectedNormal` can take. -/
inductive SlA2xServiceIndication where
  | brid
  | daa
  | bridAndDaa
  deriving Repr, DecidableEq

/-- The sidelink services that a pool with this `sl-A2X-Service` allows. -/
def SlA2xServiceIndication.services : SlA2xServiceIndication → List SlService
  | .brid => [.a2xBrid]
  | .daa => [.a2xDaa]
  | .bridAndDaa => [.a2xBrid, .a2xDaa]

/-- Grant in an A2X pool: a channel that satisfies the conditions has A2X communication data
(BRID or DAA) available for transmission. -/
@[req "REQ-38321-5.22.1.4.1.2-006"]
theorem slChanOkNoCot_a2xData (g : SlGrantCtx) (c : SlLchState) (ind : SlA2xServiceIndication)
    (hp : g.pool = .a2x ind.services) (h : slChanOkNoCot false false g c = some true) :
    0 < c.avail ∧ (c.cfg.service = .a2xBrid ∨ c.cfg.service = .a2xDaa) := by
  obtain ⟨ha, hs⟩ := slChanOkNoCot_a2x g c ind.services hp h
  refine ⟨ha, ?_⟩
  cases ind <;> simp [SlA2xServiceIndication.services] at hs <;> simp [hs]

-- `sPBR` of 10 per tick and a bucket of 100: two ticks after the last increment `SBj` grows by 20.
#guard (slIncrementSbj 5 [(
    { cfg := { id := 1, priority := 1, spbr := .finite 10, sbsd := 10 }, avail := 0, sbj := 0 },
    3)]).map (fun p => (p.1.sbj, p.2)) == [(20, 5)]

end FiveGLean.TS38321
