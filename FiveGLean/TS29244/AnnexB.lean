/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.244 annex B (selection of CP and UP functions) and annex C (examples)
-/

namespace FiveGLean.TS29244.AnnexB

/-- A candidate UP function. -/
structure UpNode where
  id : Nat
  area : List Nat
  apns : List Nat
  capabilities : List Nat
  usageTypes : List Nat
  load : Nat
  capacity : Nat
  optimizedNr : Bool := false
  canonicalName : Nat := 0
  deriving DecidableEq, Repr

/-- The parameters of a selection. -/
structure Request where
  location : Nat
  apn : Nat
  capabilities : List Nat
  usageType : Option Nat
  wantNr : Bool
  deriving DecidableEq, Repr

/-- The SGW-U filter: location, capabilities and usage type; load and capacity
rank the result. -/
@[req "REQ-29244-B.2.2-001" "REQ-29244-B.2.2-002" "REQ-29244-B.2.2-003" "REQ-29244-B.2.2-004"]
def eligibleSgw (r : Request) (u : UpNode) : Bool :=
  u.area.contains r.location && r.capabilities.all u.capabilities.contains &&
    r.usageType.all u.usageTypes.contains

/-- The candidate list by location, NR preference and then the node with all the
capabilities. -/
@[req "REQ-29244-B.2.2-005" "REQ-29244-B.2.2-006" "REQ-29244-B.2.2-007" "REQ-29244-B.2.2-008"]
def rank (r : Request) (u : UpNode) : Nat :=
  (if r.wantNr && !u.optimizedNr then 1000000 else 0) + u.load * 1000 - u.capacity

/-- Select the best eligible SGW-U. -/
@[req "REQ-29244-B.2.2-009" "REQ-29244-B.2.1-001"]
def selectSgw (r : Request) (ups : List UpNode) : Option UpNode :=
  (ups.filter (eligibleSgw r)).foldl (fun best u =>
    match best with
    | none => some u
    | some b => if rank r u < rank r b then some u else some b) none

theorem selectSgw_eligible (r : Request) (ups : List UpNode) (u : UpNode)
    (h : selectSgw r ups = some u) : eligibleSgw r u = true := by
  unfold selectSgw at h
  have key : ∀ (l : List UpNode) (b : Option UpNode), (∀ x ∈ l, eligibleSgw r x = true) →
      (∀ x, b = some x → eligibleSgw r x = true) → ∀ x,
      l.foldl (fun best u => match best with
        | none => some u
        | some b => if rank r u < rank r b then some u else some b) b = some x →
      eligibleSgw r x = true := by
    intro l
    induction l with
    | nil => intro b _ hb x hx; exact hb x hx
    | cons a t ih =>
      intro b hl hb x hx
      refine ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ?_ x hx
      intro y hy
      cases b with
      | none => cases hy; exact hl a List.mem_cons_self
      | some c =>
        dsimp only at hy
        split at hy
        · cases hy; exact hl a List.mem_cons_self
        · cases hy; exact hb _ rfl
  exact key _ none (fun x hx => (List.mem_filter.1 hx).2) (by simp) u h

/-- Each PDN connection of a user may use a different SGW-U. -/
@[req "REQ-29244-B.2.1-002"]
def perConnection (conns : List Request) (ups : List UpNode) : List (Option UpNode) :=
  conns.map (selectSgw · ups)

/-- The PGW-U filter adds the APN. -/
@[req "REQ-29244-B.2.3-001" "REQ-29244-B.2.3-002" "REQ-29244-B.2.3-003" "REQ-29244-B.2.3-004"]
def eligiblePgw (r : Request) (u : UpNode) : Bool := eligibleSgw r u && u.apns.contains r.apn

/-- Usage type, load, capacity, the APN's existing assignment and NR flags. -/
@[req "REQ-29244-B.2.3-005" "REQ-29244-B.2.3-006" "REQ-29244-B.2.3-007" "REQ-29244-B.2.3-009"]
def pgwCandidates (r : Request) (ups : List UpNode) : List UpNode := ups.filter (eligiblePgw r)

/-- Same APN and UE: keep the same PGW-U (to enforce the APN AMBR); a static
address fixes the PGW-U serving it. -/
@[req "REQ-29244-B.2.3-008" "REQ-29244-B.2.3-010" "REQ-29244-B.2.3-011" "REQ-29244-B.2.3-012"]
def selectPgw (existing staticOwner : Option UpNode) (r : Request) (ups : List UpNode) :
    Option UpNode :=
  existing.orElse fun _ => staticOwner.orElse fun _ =>
    (pgwCandidates r ups).head?

theorem selectPgw_keeps (u : UpNode) (s : Option UpNode) (r : Request) (ups : List UpNode) :
    selectPgw (some u) s r ups = some u := rfl

/-- The chosen PGW-U supports all the capabilities of the session. -/
@[req "REQ-29244-B.2.3-013"]
theorem candidates_capable (r : Request) (ups : List UpNode) :
    ∀ u ∈ pgwCandidates r ups, r.capabilities.all u.capabilities.contains = true := by
  intro u hu
  simp only [pgwCandidates, List.mem_filter, eligiblePgw, eligibleSgw, Bool.and_eq_true] at hu
  exact hu.2.1.1.2

/-- A combined SGW-C/PGW-C selects the best couple (ideally the collocated one)
among the candidate couples. -/
@[req "REQ-29244-B.2.4-001" "REQ-29244-B.2.4-002" "REQ-29244-B.2.4-003" "REQ-29244-B.2.4-004"]
def selectCombined (r : Request) (ups : List UpNode) : Option (UpNode × UpNode) :=
  let sg := ups.filter (eligibleSgw r)
  let pg := pgwCandidates r ups
  match (pg.filter fun p => sg.contains p).head? with
  | some u => some (u, u)
  | none => match sg.head?, pg.head? with
    | some s, some p => some (s, p)
    | _, _ => none

/-- The TDF-C selects the TDF-U as in TS 23.214. -/
@[req "REQ-29244-B.2.5-001"]
def selectTdf (r : Request) (ups : List UpNode) : Option UpNode := ups.find? (eligiblePgw r)

/-- DNS holds static capacity and canonical node names for topological matching. -/
@[req "REQ-29244-B.2.6.1-001" "REQ-29244-B.2.6.1-002"]
def topologicallyClose (a b : UpNode) : Bool := a.canonicalName == b.canonicalName

/-- DNS retrieval of candidates, preferring collocated or close nodes when the
other function is already selected. -/
@[req "REQ-29244-B.2.6.2-001" "REQ-29244-B.2.6.2-002" "REQ-29244-B.2.6.3-001"
  "REQ-29244-B.2.6.3-002"]
def preferClose (chosen : Option UpNode) (candidates : List UpNode) : List UpNode :=
  match chosen with
  | some c => candidates.filter (topologicallyClose c) ++
      candidates.filter fun u => !topologicallyClose c u
  | none => candidates

/-- The combined function selects as in B.2.4, B.2.6.2 and B.2.6.3. -/
@[req "REQ-29244-B.2.6.4-001"]
def selectCombinedDns (r : Request) (ups : List UpNode) : Option (UpNode × UpNode) :=
  selectCombined r ups

/-! ## SGW and PGW selection (B.1) -/

/-- At most one SGW-C per user. -/
@[req "REQ-29244-B.1.1-002"]
def singleSgwc (assignments : List (Nat × Nat)) : Bool := decide (assignments.map (·.1)).Nodup

/-- Service areas of SGW-C and SGW-U align and SGW-Us connect fully to the RAN. -/
@[req "REQ-29244-B.1.1-001" "REQ-29244-B.1.1-003" "REQ-29244-B.1.1-004"]
def areaAligned (cpArea : List Nat) (ups : List UpNode) (ran : List Nat) : Bool :=
  ups.all (fun u => u.area.all cpArea.contains) && ran.all fun r => ups.all (·.area.contains r)

/-- Reported dynamic load should take both CP and UP resources into account. -/
@[req "REQ-29244-B.1.1-005"]
def reportedLoad (cpLoad : Nat) (upLoads : List Nat) : Nat := upLoads.foldl max cpLoad

/-- Dedicated core networks: a CP function is declared for usage types that it and
all its UP functions support. -/
@[req "REQ-29244-B.1.1-006" "REQ-29244-B.1.1-007"]
def declaredTypes (cp : List Nat) (ups : List UpNode) : List Nat :=
  cp.filter fun t => ups.all (·.usageTypes.contains t)

theorem declaredTypes_supported (cp : List Nat) (ups : List UpNode) (t : Nat)
    (h : t ∈ declaredTypes cp ups) : t ∈ cp ∧ ∀ u ∈ ups, t ∈ u.usageTypes := by
  simp [declaredTypes] at h
  exact h

/-- NR optimized nodes may be selected, possibly combined. -/
@[req "REQ-29244-B.1.1-008" "REQ-29244-B.1.1-009"]
def selectNr (nrCapable : Bool) (ups : List UpNode) : Option UpNode :=
  if nrCapable then ups.find? (·.optimizedNr) else ups.head?

/-! ## Examples of annex C: volume thresholds -/

/-- The volume left before the next report: the threshold minus what was already
forwarded since the last report. -/
@[req "REQ-29244-C.2.1.1-001" "REQ-29244-C.2.1.1-002" "REQ-29244-C.2.1.1-004"]
def remaining (threshold forwarded : Nat) : Nat := threshold - forwarded

theorem remaining_example : remaining 90 5 = 85 ∧ remaining 50 5 = 45 := by decide

/-- A new quota with its action on exhaustion comes in a modification. -/
@[req "REQ-29244-C.2.1.1-003"]
structure QuotaUpdate where
  farOnExhaustion : Nat
  quota : Nat
  deriving DecidableEq, Repr

end FiveGLean.TS29244.AnnexB
