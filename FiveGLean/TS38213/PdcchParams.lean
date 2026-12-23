/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38213.Pdcch
import FiveGLean.TS38213.PdcchLimits

/-!
# TS 38.213 clause 10.1: parameters of PDCCH monitoring and assorted rules
-/

namespace FiveGLean.TS38213.PdcchParams

/-! ### Search space sets of a CSS -/

/-- The sources of a CSS set. -/
inductive CssSource
  | searchSpaceZero | sib1 | otherSi | paging | pei | ra | pdcchConfig
  deriving Repr, DecidableEq

/-- The RNTIs of CSS monitoring that clause 10.1 lists. -/
inductive CssRnti
  | si | p | pei | ra | msgB | sfi | int | tpcPusch | tpcPucch | tpcSrs
  deriving Repr, DecidableEq

@[req "REQ-38213-10.1-050" "REQ-38213-10.1-051" "REQ-38213-10.1-052"]
def cssConfigured (sources : List CssSource) (rntis : List CssRnti) : Bool :=
  !sources.isEmpty && !rntis.isEmpty

/-! ### CORESET parameters -/

/-- What `ControlResourceSet` gives: index, DM-RS scrambling, precoder granularity, duration and
frequency domain resources, mapping, TCI states and the TCI field. -/
@[req "REQ-38213-10.1-062" "REQ-38213-10.1-063" "REQ-38213-10.1-066" "REQ-38213-10.1-067"]
structure Coreset where
  index : Nat
  dmrsId : Option Nat
  precoderContiguous : Bool
  duration : Nat
  frequencyDomain : List Bool
  interleaved : Bool
  tciStates : List Nat
  tciFieldPresent : Bool
  deriving Repr

@[req "REQ-38213-10.1-068"]
def coresetSymbols (c : Coreset) : List Nat := List.range c.duration

/-- The number of 6-PRB groups set in `frequencyDomainResources`. -/
@[req "REQ-38213-10.1-069"]
def resourceGroups (c : Coreset) : Nat := c.frequencyDomain.count true

@[req "REQ-38213-10.1-070"]
def isInterleaved (c : Coreset) : Bool := c.interleaved

/-- The quasi co-location comes from one of the configured TCI states. -/
@[req "REQ-38213-10.1-071"]
def qclFrom (c : Coreset) (i : Nat) : Option Nat := c.tciStates[i]?

@[req "REQ-38213-10.1-072"]
def hasTciField (c : Coreset) (otherThan10 : Bool) : Bool := c.tciFieldPresent && otherThan10

/-- The bitmap of `frequencyDomainResources`: with `freqMonitorLocations` the first
`N_RBG,set0` bits are repeated over the RB sets. -/
@[req "REQ-38213-10.1-079" "REQ-38213-10.1-081"]
def monitorLocations (bitmap : List Bool) (nRbgSet0 nRbSets : Nat) : List Bool :=
  (List.replicate nRbSets (bitmap.take nRbgSet0)).flatten

theorem monitorLocations_length (b : List Bool) (n k : Nat) (h : n ≤ b.length) :
    (monitorLocations b n k).length = k * n := by
  simp [monitorLocations, List.length_flatten, Nat.min_eq_left h]

/-! ### Two pools and unified TCI states -/

/-- With pools 0 and 1 and `followUnifiedTCI-State`, each pool follows its indicated state. -/
@[req "REQ-38213-10.1-121" "REQ-38213-10.1-122" "REQ-38213-10.1-123" "REQ-38213-10.1-125"]
def followedState {State : Type} (first second : State) (pool : Option Nat) : State :=
  if pool = some 1 then second else first

/-- PUSCH scheduled by a pool's DCI format uses that pool's indicated state. -/
@[req "REQ-38213-10.1-124" "REQ-38213-10.1-126"]
def puschState {State : Type} (first second : State) (pool : Option Nat) : State :=
  followedState first second pool

/-- A MAC CE activates codepoints of the TCI field for pool 0 and 1 separately. -/
@[req "REQ-38213-10.1-127"]
def poolCodepoints (first second : List Nat) (pool : Nat) : List Nat :=
  if pool = 1 then second else first

/-! ### Search space set parameters -/

structure SearchSpace where
  coreset : Nat
  periodicity : Nat
  offset : Nat
  firstSymbols : List Bool
  candidates : Nat → Nat
  css : Bool

/-- A search space set is associated with one CORESET and has a monitoring pattern in the slot,
candidates per aggregation level and a type. -/
@[req "REQ-38213-10.1-132" "REQ-38213-10.1-134" "REQ-38213-10.1-141" "REQ-38213-10.1-142"]
def candidatesAt (s : SearchSpace) (level : Nat) : Nat := s.candidates level

@[req "REQ-38213-10.1-143" "REQ-38213-10.1-155"]
def isCss (s : SearchSpace) : Bool := s.css

/-- A monitoring occasion follows from the periodicity, offset and pattern within a slot. -/
@[req "REQ-38213-10.1-167"]
def occasion (s : SearchSpace) (slot symbol : Nat) : Bool :=
  (slot + s.periodicity - s.offset) % s.periodicity == 0 && s.firstSymbols.getD symbol false

/-! ### Candidates -/

/-- The CCE aggregation levels of a USS. -/
@[req "REQ-38213-10.1-172"]
def ussLevels : List Nat := [1, 2, 4, 8, 16]

/-- A UE monitors candidates at least for the serving cell of its DL BWP. -/
@[req "REQ-38213-10.1-179"]
def monitoredCells (cell : Nat) (others : List Nat) : List Nat := cell :: others

/-- The `Y` recursion of a USS: `Y_{p,n} = (A_p · Y_{p,n-1}) mod D`, starting from the RNTI,
which is not zero. -/
@[req "REQ-38213-10.1-185" "REQ-38213-10.1-196"]
def yStep (p prev : Nat) : Nat := hashA p * prev % hashD

theorem yStep_lt (p y : Nat) : yStep p y < hashD := Nat.mod_lt _ (by decide)

/-- For CORESET 0 the CCEs are numbered before any puncturing. -/
@[req "REQ-38213-10.1-186" "REQ-38213-10.1-187" "REQ-38213-10.1-188"]
def candidateCces (nCceTotal level first : Nat) : List Nat :=
  (List.range level).map fun i => (first + i) % nCceTotal

/-- The indices of the candidates of a set are `0, .., M - 1`. -/
@[req "REQ-38213-10.1-193"]
def candidateIndices (m : Nat) : List Nat := List.range m

/-! ### Scheduling another cell -/

/-- With search space sharing and carrier aggregation, a candidate of one cell's set may carry a
DCI format of another cell of the second DCI size. -/
@[req "REQ-38213-10.1-212" "REQ-38213-10.1-213" "REQ-38213-10.1-214" "REQ-38213-10.1-215"]
def sharingApplies (ca indicatesSharing hasCandidate : Bool) : Bool :=
  ca && indicatesSharing && hasCandidate

@[req "REQ-38213-10.1-216" "REQ-38213-10.1-217" "REQ-38213-10.1-218" "REQ-38213-10.1-231"]
def shareWith (applies monitorsSharing : Bool) (cell other : Nat) : Nat :=
  if applies && monitorsSharing then other else cell

/-- With linked and unlinked sets for two cells, the UE assumes a detected format is the first
one. -/
@[req "REQ-38213-10.1-232" "REQ-38213-10.1-233" "REQ-38213-10.1-234" "REQ-38213-10.1-235"]
def assumedFormat (first _second : Nat) : Nat := first

/-! ### The tables of per-slot and per-span limits -/

/-- Tables 10.1-2 to 10.1-3B give the candidate and non-overlapped CCE limits of a single cell
for a slot, a span or a slot group. -/
inductive Window | slot | span | slotGroup
  deriving Repr, DecidableEq

structure Limits where
  window : Window
  candidates : Nat
  cces : Nat
  deriving Repr

@[req "REQ-38213-10.1-237" "REQ-38213-10.1-253"]
def withinLimits (l : Limits) (candidates cces : Nat) : Bool :=
  decide (candidates ≤ l.candidates) && decide (cces ≤ l.cces)

/-- Table 10.1-2A and 10.1-3A are per span, 10.1-2B and 10.1-3B per group of slots. -/
@[req "REQ-38213-10.1-247" "REQ-38213-10.1-250" "REQ-38213-10.1-266" "REQ-38213-10.1-269"]
def windowOfTable (suffix : Option Bool) : Window :=
  match suffix with
  | none => .slot
  | some false => .span
  | some true => .slotGroup

def slotLimits (mu : Nat) : Option Limits :=
  match maxCandidatesPerSlot mu, maxCcesPerSlot mu with
  | some m, some c => some ⟨.slot, m, c⟩
  | _, _ => none

/-- Cells with search space sets are the scheduled cells of the rules that follow. -/
@[req "REQ-38213-10.1-275"]
def scheduledCells (cells : List (Nat × Bool)) : List Nat :=
  (cells.filter (·.2)).map (·.1)

end FiveGLean.TS38213.PdcchParams
