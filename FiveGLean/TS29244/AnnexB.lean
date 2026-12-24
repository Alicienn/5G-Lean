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
rank the result. An SGW-U dedicated to Dedicated Core Networks (non-empty
`usageTypes`) serves only the mapped UE usage types it is dedicated to; the usage
type does not restrict an SGW-U that is not dedicated. -/
@[req "REQ-29244-B.2.2-002" "REQ-29244-B.2.2-003" "REQ-29244-B.2.2-004"]
def eligibleSgw (r : Request) (u : UpNode) : Bool :=
  u.area.contains r.location && r.capabilities.all u.capabilities.contains &&
    (u.usageTypes.isEmpty || r.usageType.any u.usageTypes.contains)

/-- The rank of a candidate (lower is better): a node not optimized for NR when one is
wanted comes last, then a lower dynamic load, then a higher relative static capacity. -/
@[req "REQ-29244-B.2.2-005" "REQ-29244-B.2.2-006" "REQ-29244-B.2.2-007"]
def rank (r : Request) (u : UpNode) : Nat :=
  (if r.wantNr && !u.optimizedNr then 1000000 else 0) + u.load * 1000 + (999 - min u.capacity 999)

/-- The best ranked node of a list. -/
def pickBest (r : Request) (l : List UpNode) : Option UpNode :=
  l.foldl (fun best u =>
    match best with
    | none => some u
    | some b => if rank r u < rank r b then some u else some b) none

theorem pickBest_mem (r : Request) (l : List UpNode) (u : UpNode) (h : pickBest r l = some u) :
    u ∈ l := by
  have key : ∀ (t : List UpNode) (b : Option UpNode), (∀ x ∈ t, x ∈ l) →
      (∀ x, b = some x → x ∈ l) → ∀ x,
      t.foldl (fun best u => match best with
        | none => some u
        | some b => if rank r u < rank r b then some u else some b) b = some x → x ∈ l := by
    intro t
    induction t with
    | nil => intro b _ hb x hx; exact hb x hx
    | cons a t ih =>
      intro b ht hb x hx
      refine ih _ (fun y hy => ht y (List.mem_cons_of_mem _ hy)) ?_ x hx
      intro y hy
      cases b with
      | none => cases hy; exact ht a List.mem_cons_self
      | some c =>
        dsimp only at hy
        split at hy
        · cases hy; exact ht a List.mem_cons_self
        · cases hy; exact hb _ rfl
  exact key l none (fun _ hx => hx) (by simp) u h

/-- Select the best eligible SGW-U. -/
@[req "REQ-29244-B.2.2-009"]
def selectSgw (r : Request) (ups : List UpNode) : Option UpNode :=
  pickBest r (ups.filter (eligibleSgw r))

theorem selectSgw_eligible (r : Request) (ups : List UpNode) (u : UpNode)
    (h : selectSgw r ups = some u) : eligibleSgw r u = true :=
  (List.mem_filter.1 (pickBest_mem r _ u h)).2

/-- Each PDN connection of a user may use a different SGW-U. -/
@[req "REQ-29244-B.2.1-002"]
def perConnection (conns : List Request) (ups : List UpNode) : List (Option UpNode) :=
  conns.map (selectSgw · ups)

/-- The PGW-U filter adds the APN. -/
@[req "REQ-29244-B.2.3-002" "REQ-29244-B.2.3-003" "REQ-29244-B.2.3-004" "REQ-29244-B.2.3-005"]
def eligiblePgw (r : Request) (u : UpNode) : Bool := eligibleSgw r u && u.apns.contains r.apn

/-- Usage type, load, capacity, the APN's existing assignment and NR flags. -/
def pgwCandidates (r : Request) (ups : List UpNode) : List UpNode := ups.filter (eligiblePgw r)

/-- The best candidate PGW-U: dynamic load, static capacity and NR optimization among the
nodes with the capabilities of the session. -/
@[req "REQ-29244-B.2.3-006" "REQ-29244-B.2.3-007" "REQ-29244-B.2.3-009" "REQ-29244-B.2.3-013"]
def bestPgw (r : Request) (ups : List UpNode) : Option UpNode := pickBest r (pgwCandidates r ups)

/-- A PGW-U already assigned to a UE for the PDN connection of an APN. -/
structure Assignment where
  ue : Nat
  apn : Nat
  pgwU : UpNode
  deriving DecidableEq, Repr

/-- The PGW-U that serves an existing PDN connection of this UE to this APN, if any. -/
def assignedPgw (assigned : List Assignment) (ue apn : Nat) : Option UpNode :=
  (assigned.find? fun a => a.ue == ue && a.apn == apn).map (·.pgwU)

/-- A PDN connection of the same UE and APN keeps its PGW-U (to enforce the APN AMBR).
Otherwise select among the candidates that can support the requested static address,
if any. -/
@[req "REQ-29244-B.2.3-008" "REQ-29244-B.2.3-010" "REQ-29244-B.2.3-012"]
def selectPgw (assigned : List Assignment) (ue : Nat)
    (supportsRequestedAddress : UpNode → Bool) (r : Request) (ups : List UpNode) :
    Option UpNode :=
  (assignedPgw assigned ue r.apn).orElse fun _ =>
    pickBest r ((pgwCandidates r ups).filter supportsRequestedAddress)

/-- With a non-null IPv4 address or an IPv6 prefix received in the PDN Address Allocation
IE, the PGW-C selects a PGW-U that supports it (`0` stands for the null IPv4 address). -/
@[req "REQ-29244-B.2.3-011"]
def selectPgwForAddress (paaIpv4 paaIpv6Prefix : Option Nat)
    (supportsIpv4 supportsIpv6Prefix : UpNode → Nat → Bool) (r : Request) (ups : List UpNode) :
    Option UpNode :=
  pickBest r ((pgwCandidates r ups).filter fun u =>
    (paaIpv4.filter (· != 0)).all (supportsIpv4 u) &&
      paaIpv6Prefix.all (supportsIpv6Prefix u))

theorem selectPgw_keeps (assigned : List Assignment) (ue : Nat) (u : UpNode) (f : UpNode → Bool)
    (r : Request) (ups : List UpNode) (h : assignedPgw assigned ue r.apn = some u) :
    selectPgw assigned ue f r ups = some u := by simp [selectPgw, h]

/-- The chosen PGW-U supports all the capabilities of the session. -/
theorem candidates_capable (r : Request) (ups : List UpNode) :
    ∀ u ∈ pgwCandidates r ups, r.capabilities.all u.capabilities.contains = true := by
  intro u hu
  simp only [pgwCandidates, List.mem_filter, eligiblePgw, eligibleSgw, Bool.and_eq_true] at hu
  exact hu.2.1.1.2

/-- All the candidate couples of SGW-U and PGW-U. -/
def couples (r : Request) (ups : List UpNode) : List (UpNode × UpNode) :=
  (ups.filter (eligibleSgw r)).flatMap fun s => (pgwCandidates r ups).map fun p => (s, p)

/-- A combined node comes first, then the sum of the ranks. -/
def coupleRank (r : Request) (c : UpNode × UpNode) : Nat :=
  (if c.1 = c.2 then 0 else 1000000000) + rank r c.1 + rank r c.2

/-- A combined SGW-C/PGW-C selects the best couple (ideally a combined SGW-U/PGW-U) among
all the candidate couples, not each node on its own. -/
@[req "REQ-29244-B.2.4-001" "REQ-29244-B.2.4-004"]
def selectCombined (r : Request) (ups : List UpNode) : Option (UpNode × UpNode) :=
  (couples r ups).foldl (fun best c =>
    match best with
    | none => some c
    | some b => if coupleRank r c < coupleRank r b then some c else some b) none

/-- The TDF-C selects the TDF-U as in TS 23.214. -/
def selectTdf (r : Request) (ups : List UpNode) : Option UpNode := ups.find? (eligiblePgw r)

/-- DNS holds static capacity and canonical node names for topological matching. -/
def topologicallyClose (a b : UpNode) : Bool := a.canonicalName == b.canonicalName

/-- When a collocated or topologically closer node is preferred and the PGW-U is already
selected, the SGW-C tries the collocated SGW-U, then a close one. -/
def selectSgwNear (preferred : Bool) (pgw : UpNode) (r : Request) (ups : List UpNode) :
    Option UpNode :=
  let sg := ups.filter (eligibleSgw r)
  if preferred then
    (sg.find? (· == pgw)).orElse fun _ =>
      (pickBest r (sg.filter (topologicallyClose pgw))).orElse fun _ => pickBest r sg
  else pickBest r sg

/-- In a non-roaming or local breakout scenario where the PGW-U is already selected and a
collocated or closer node is preferred, the SGW-C tries the SGW-U collocated with it. -/
@[req "REQ-29244-B.2.6.2-002"]
def selectSgwForPgw (nonRoamingOrLbo preferred : Bool) (selectedPgw : Option UpNode)
    (r : Request) (ups : List UpNode) : Option UpNode :=
  match selectedPgw with
  | some pgw => selectSgwNear (nonRoamingOrLbo && preferred) pgw r ups
  | none => pickBest r (ups.filter (eligibleSgw r))

/-! ## SGW and PGW selection (B.1) -/

/-- At most one SGW-C per user. -/
@[req "REQ-29244-B.1.1-002"]
def singleSgwc (assignments : List (Nat × Nat)) : Bool := decide (assignments.map (·.1)).Nodup

/-- The service areas of the SGW-C and of its SGW-Us are aligned: they cover each other. -/
@[req "REQ-29244-B.1.1-003"]
def areaAligned (cpArea : List Nat) (ups : List UpNode) : Bool :=
  ups.all (fun u => u.area.all cpArea.contains) && cpArea.all fun a => ups.any (·.area.contains a)

/-- Every SGW-U of the service area is connected to all the base stations of the area. -/
@[req "REQ-29244-B.1.1-004"]
def fullMesh (ran : List Nat) (ups : List UpNode) : Bool :=
  ups.all fun u => ran.all u.area.contains

/-- Reported dynamic load should take both CP and UP resources into account. -/
@[req "REQ-29244-B.1.1-005"]
def reportedLoad (cpLoad : Nat) (upLoads : List Nat) : Nat := upLoads.foldl max cpLoad

/-- Dedicated core networks: the CP function is declared as dedicated if it is, or
if all the UP functions it controls are; it is then provisioned with the usage
types that both it and its UP functions support (a UP function that is not
dedicated supports every type). Otherwise no type is declared. -/
@[req "REQ-29244-B.1.1-006" "REQ-29244-B.1.1-007"]
def declaredTypes (cpDedicated : Bool) (cpSupported : List Nat) (ups : List UpNode) : List Nat :=
  if cpDedicated || (!ups.isEmpty && ups.all (!·.usageTypes.isEmpty)) then
    cpSupported.filter fun t => ups.all fun u => u.usageTypes.isEmpty || u.usageTypes.contains t
  else []

theorem declaredTypes_supported (cpDedicated : Bool) (cp : List Nat) (ups : List UpNode) (t : Nat)
    (h : t ∈ declaredTypes cpDedicated cp ups) :
    t ∈ cp ∧ ∀ u ∈ ups, u.usageTypes = [] ∨ t ∈ u.usageTypes := by
  unfold declaredTypes at h
  split at h
  · simpa using h
  · simp at h

/-! ## Examples of annex C: volume thresholds -/

/-- The volume left before the next report: the threshold minus what was already
forwarded since the last report. -/
def remaining (threshold forwarded : Nat) : Nat := threshold - forwarded

theorem remaining_example : remaining 90 5 = 85 ∧ remaining 50 5 = 45 := by decide

end FiveGLean.TS29244.AnnexB
