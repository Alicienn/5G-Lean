/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.10.13: V2X sidelink transmission

How the UE obtains resources for V2X transmission, how a P2X transmission picks
between partial sensing and random selection, and the zone based and reference
based choice of pools.
-/

namespace FiveGLean.TS36331.Procs.V2xTx

/-! ## The source of resources (clause 5.10.13.1) -/

/-- What lower layers are told to do. -/
inductive Method
  /-- Random selection on the exceptional pool. -/
  | randomExceptional
  /-- Ask E-UTRAN for resources. -/
  | request
  /-- Sensing on a pool of the dedicated or frequency list configuration. -/
  | sensingDedicated
  /-- Sensing on a common pool of the cell. -/
  | sensingCommon
  /-- P2X on a pool selected from the dedicated configuration. -/
  | p2xDedicated
  /-- P2X on a common pool, whatever the zone configuration of the SIB. -/
  | p2xCommon
  /-- Sensing on a preconfigured pool. -/
  | sensingPreconfigured
  | nothing
  deriving Repr, DecidableEq

structure Ctx where
  /-- Conditions of clause 5.10.1d and data to transmit. -/
  allowed : Bool
  /-- In coverage, or on a frequency of `v2x-InterFreqInfoList`. -/
  inRange : Bool
  /-- RRC_CONNECTED using the PCell or a frequency configured in it. -/
  onPCell : Bool
  scheduled : Bool
  /-- T310, T311, T301 or T304 runs and the matching exceptional pool exists. -/
  failureWithExceptional : Bool
  dedicatedPools : Bool
  p2x : Bool
  /-- Sensing, or partial sensing when chosen, has a result on the normal pools. -/
  sensingResult : Bool
  /-- Partial sensing chosen for P2X, otherwise random selection. -/
  partialSensing : Bool
  exceptional : Bool
  /-- The cell broadcasts SIB21 or SIB26. -/
  broadcasts : Bool
  commonPools : Bool
  p2xCommonPools : Bool
  idle : Bool
  /-- Between the start of connection establishment and the configuration,
  release or reject. -/
  establishing : Bool

/-- A sensing based or partial sensing based UE that lacks a result. -/
def Ctx.lacksSensing (c : Ctx) : Bool :=
  !c.sensingResult && (!c.p2x || c.partialSensing)

/-- On the PCell, from the dedicated configuration. -/
def pcellMethod (c : Ctx) : Method :=
  if c.scheduled then
    if c.failureWithExceptional then .randomExceptional else .request
  else if !c.dedicatedPools then .nothing
  else if c.lacksSensing then
    if c.exceptional then .randomExceptional else .nothing
  else if c.p2x then .p2xDedicated
  else .sensingDedicated

/-- Elsewhere, from the system information of the cell. -/
def cellMethod (c : Ctx) : Method :=
  if !c.broadcasts then .nothing
  else if !c.p2x && c.commonPools && c.sensingResult then .sensingCommon
  else if c.p2x && c.p2xCommonPools && (!c.partialSensing || c.sensingResult) then .p2xCommon
  else if c.exceptional && (c.establishing || (c.idle && c.lacksSensing)) then .randomExceptional
  else .nothing

@[req "REQ-36331-5.10.13.1-001"]
def method (c : Ctx) : Method :=
  if !c.allowed then .nothing
  else if !c.inRange then .sensingPreconfigured
  else if c.onPCell then pcellMethod c
  else cellMethod c

@[req "REQ-36331-5.10.13.1-002" "REQ-36331-5.10.13.1-003"]
theorem scheduled_method (c : Ctx) (ha : c.allowed = true) (hr : c.inRange = true)
    (hp : c.onPCell = true) (hs : c.scheduled = true) :
    method c = if c.failureWithExceptional then .randomExceptional else .request := by
  simp [method, pcellMethod, ha, hr, hp, hs]

@[req "REQ-36331-5.10.13.1-004"]
theorem no_sensing_result_uses_exceptional (c : Ctx) (ha : c.allowed = true)
    (hr : c.inRange = true) (hp : c.onPCell = true) (hs : c.scheduled = false)
    (hd : c.dedicatedPools = true) (hl : c.lacksSensing = true) (he : c.exceptional = true) :
    method c = .randomExceptional := by
  simp [method, pcellMethod, ha, hr, hp, hs, hd, hl, he]

@[req "REQ-36331-5.10.13.1-005" "REQ-36331-5.10.13.1-006" "REQ-36331-5.10.13.1-007"]
theorem dedicated_pool_method (c : Ctx) (ha : c.allowed = true) (hr : c.inRange = true)
    (hp : c.onPCell = true) (hs : c.scheduled = false) (hd : c.dedicatedPools = true)
    (hl : c.lacksSensing = false) :
    method c = if c.p2x then .p2xDedicated else .sensingDedicated := by
  simp [method, pcellMethod, ha, hr, hp, hs, hd, hl]

/-- Elsewhere, sensing on a common pool needs a sensing result; P2X on a common
pool needs one only with partial sensing. -/
@[req "REQ-36331-5.10.13.1-008" "REQ-36331-5.10.13.1-009" "REQ-36331-5.10.13.1-010"]
theorem common_pool_method (c : Ctx) (ha : c.allowed = true) (hr : c.inRange = true)
    (hp : c.onPCell = false) (hb : c.broadcasts = true)
    (h : (c.p2x = false ∧ c.commonPools = true ∧ c.sensingResult = true) ∨
      (c.p2x = true ∧ c.p2xCommonPools = true ∧
        (c.partialSensing = false ∨ c.sensingResult = true))) :
    method c = if c.p2x then .p2xCommon else .sensingCommon := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3 | h3⟩ <;>
    simp [method, cellMethod, ha, hr, hp, hb, h1, h2, h3]

/-- Without a usable normal pool, the exceptional pool is used while the
connection is being established, and in idle for lack of a sensing result. -/
@[req "REQ-36331-5.10.13.1-011" "REQ-36331-5.10.13.1-012"]
theorem common_exceptional_method (c : Ctx) (ha : c.allowed = true) (hr : c.inRange = true)
    (hp : c.onPCell = false) (hb : c.broadcasts = true)
    (hn : (c.p2x = false ∧ (c.commonPools && c.sensingResult) = false) ∨
      (c.p2x = true ∧ (c.p2xCommonPools && (!c.partialSensing || c.sensingResult)) = false))
    (he : c.exceptional = true)
    (h : c.establishing = true ∨ (c.idle = true ∧ c.lacksSensing = true)) :
    method c = .randomExceptional := by
  have hc : (c.establishing || (c.idle && c.lacksSensing)) = true := by
    rcases h with h | ⟨h1, h2⟩
    · simp [h]
    · simp [h1, h2]
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Bool.and_eq_false_iff] at h2
    rcases h2 with h2 | h2 <;> simp [method, cellMethod, ha, hr, hp, hb, h1, h2, he, hc]
  · simp [method, cellMethod, ha, hr, hp, hb, h1, h2, he, hc]

/-- The exceptional pool of another cell is used only while connecting or, in
idle, for lack of a sensing result. -/
theorem exceptional_bounded (c : Ctx) (hp : c.onPCell = false)
    (h : method c = .randomExceptional) :
    c.establishing = true ∨ (c.idle = true ∧ c.lacksSensing = true) := by
  unfold method cellMethod at h
  simp only [hp] at h
  repeat' split at h
  all_goals simp_all

/-- Out of range: the method, the preconfigured pool list of the kind of
transmission, and the timing of the selected synchronisation reference. -/
def preconfiguredTx {α : Type} (c : Ctx) (v2xPools p2xPools : List Nat) (referenceTiming : α) :
    Method × List Nat × α :=
  (method c, if c.p2x then p2xPools else v2xPools, referenceTiming)

@[req "REQ-36331-5.10.13.1-013"]
theorem out_of_range_uses_preconfiguration {α : Type} (c : Ctx) (ha : c.allowed = true)
    (hr : c.inRange = false) (v2xPools p2xPools : List Nat) (referenceTiming : α) :
    preconfiguredTx c v2xPools p2xPools referenceTiming =
      (.sensingPreconfigured, if c.p2x then p2xPools else v2xPools, referenceTiming) := by
  simp [preconfiguredTx, method, ha, hr]

/-- A non P2X UE senses every pool it might transmit on. -/
@[req "REQ-36331-5.10.13.1-014"]
def sensedPools (preconfigured common dedicated interFreq : List Nat) : List Nat :=
  (preconfigured ++ common ++ dedicated ++ interFreq).eraseDups

/-! ## P2X transmission (clause 5.10.13.1a) -/

inductive P2x
  | partialSensing
  | random (multiplePdus : Bool)
  | nothing
  deriving Repr, DecidableEq

/-- `resourceSelectionConfigP2X` of the selected pool decides; when it allows both
the UE chooses. -/
@[req "REQ-36331-5.10.13.1-015" "REQ-36331-5.10.13.1-016" "REQ-36331-5.10.13.1-017"
  "REQ-36331-5.10.13.1-018"]
def p2xMethod (partialIncluded randomIncluded chooseRandom supportsPartial : Bool) : P2x :=
  match partialIncluded, randomIncluded with
  | true, false => if supportsPartial then .partialSensing else .nothing
  | true, true =>
    if chooseRandom then .random true
    else if supportsPartial then .partialSensing else .nothing
  | false, true => .random false
  | false, false => .nothing

theorem partial_only_if_supported (a b c s : Bool) (h : p2xMethod a b c s = .partialSensing) :
    s = true ∧ a = true := by
  revert h
  cases a <;> cases b <;> cases c <;> cases s <;> decide

/-! ## Pool selection (clause 5.10.13.2) -/

/-- The zone of a UE at distance `x` in longitude and `y` in latitude from the
origin, in metres. -/
@[req "REQ-36331-5.10.13.2-003"]
def zoneId (x y length width nx ny : Nat) : Nat := y / width % ny * nx + x / length % nx

theorem zoneId_lt (x y l w nx ny : Nat) (hx : 0 < nx) (hy : 0 < ny) :
    zoneId x y l w nx ny < nx * ny := by
  have h1 : x / l % nx < nx := Nat.mod_lt _ hx
  have h2 : y / w % ny < ny := Nat.mod_lt _ hy
  have h3 : (y / w % ny + 1) * nx ≤ ny * nx := Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul] at h3
  rw [Nat.mul_comm nx ny]
  unfold zoneId
  omega

/-- A transmission pool: its `zoneID` and the reference sources it goes with. -/
structure Pool where
  zone : Option Nat
  references : List Nat
  deriving Repr, DecidableEq

/-- The pools the UE may use: those of the selected reference and, where zones
apply, of its own zone. -/
@[req "REQ-36331-5.10.13.2-001" "REQ-36331-5.10.13.2-002" "REQ-36331-5.10.13.2-004"]
def usablePools (zonesApply : Bool) (myZone reference : Nat) (pools : List Pool) : List Pool :=
  pools.filter fun p => p.references.contains reference && (!zonesApply || p.zone == some myZone)

theorem usable_pool_matches (z : Bool) (mine r : Nat) (l : List Pool) (p : Pool)
    (h : p ∈ usablePools z mine r l) :
    p ∈ l ∧ r ∈ p.references ∧ (z = true → p.zone = some mine) := by
  obtain ⟨hm, hp⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hp
  refine ⟨hm, hp.1, fun hz => ?_⟩
  subst hz
  simpa using hp.2

end FiveGLean.TS36331.Procs.V2xTx
