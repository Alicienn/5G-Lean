/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Core

/-!
# TS 23.558 clause 8.2 and 7.2: identifiers and profiles

The information that the entities of the Edge Enabler Layer register and exchange: AC, EAS and
EES profiles, the ACR scenarios, the EAS bundle and the unique identification of an EAS.
-/

namespace FiveGLean.TS23558

open FiveGLean.Spec

/-! ## ACR scenarios (clause 8.8.2) -/

/-- The scenarios of application context relocation: who detects, decides and executes. -/
inductive AcrScenario where
  | eecRegularDiscovery
  | eecViaSEes
  | sEasDecided
  | sEesExecuted
  | eecViaTEes
  deriving Repr, DecidableEq

/-- The scenarios that all of the given entities support, in the order of the first list. -/
def commonScenarios (first : List AcrScenario) (others : List (List AcrScenario)) :
    List AcrScenario :=
  first.filter fun s => others.all (·.contains s)

/-- A common scenario is supported by every entity. -/
theorem mem_commonScenarios (first : List AcrScenario) (others : List (List AcrScenario))
    (s : AcrScenario) (h : s ∈ commonScenarios first others) :
    s ∈ first ∧ ∀ l ∈ others, s ∈ l := by
  simp only [commonScenarios, List.mem_filter, List.all_eq_true, List.contains_iff_mem] at h
  exact h

/-! ## AC profile (clause 8.2.2) -/

/-- What an AC needs: the EAS it wants and its service KPIs. -/
structure AcProfile where
  acId : String
  acType : String := ""
  easIds : List String := []
  /-- Expected response time of the application service, in milliseconds. -/
  expectedResponseMs : Option Nat := none
  /-- Longest response time with which the AC still works. -/
  minimumResponseMs : Option Nat := none
  preferredEcsps : List String := []
  scenarios : List AcrScenario := []
  preferredScenarios : List AcrScenario := []
  /-- Application group of the UE (clause 7.2), when the AC serves a group. -/
  appGroupId : Option String := none
  deriving Repr, DecidableEq

/-! ## EAS identification and profile (clauses 7.2 and 8.2.4) -/

/-- An EAS instance is identified by its EASID and its end point. -/
structure EasKey where
  easId : String
  endpoint : String
  deriving Repr, DecidableEq

/-- When an EAS offers its service: a half-open time window. -/
structure Window where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

/-- The information of the EAS bundle to which an EAS belongs (clauses 7.2.10 and 8.2.10). -/
structure Bundle where
  bundleId : String
  members : List String := []
  /-- The main EAS, whose EES is the main EES of the bundle. -/
  mainEasId : Option String := none
  /-- An EAS discovery for one member returns all members. -/
  coordinatedDiscovery : Bool := false
  /-- An ACR of one member initiates the ACR of all members. -/
  coordinatedAcr : Bool := false
  /-- When the ACR of one member fails, the ACR of the others is cancelled. -/
  cancelAllOnFailure : Bool := false
  /-- A direct bundle: the EASs exchange traffic with each other. -/
  direct : Bool := false
  deriving Repr, DecidableEq

/-- The EAS bundle information may name a main EAS and the bundle requirements. -/
@[req "REQ-23558-7.2.10-001"]
def Bundle.hasMainAndRequirements (b : Bundle) : Bool :=
  b.mainEasId.isSome && (b.coordinatedDiscovery || b.coordinatedAcr)

/-- An EAS profile. -/
structure EasProfile where
  key : EasKey
  provider : String := ""
  category : String := ""
  area : ServiceArea := {}
  /-- Times at which the EAS is available; empty means always. -/
  schedule : List Window := []
  scenarios : List AcrScenario := []
  /-- Response time that the EAS offers, in milliseconds. -/
  responseMs : Option Nat := none
  dnais : List String := []
  permissionLevel : Nat := 0
  appGroupId : Option String := none
  bundle : Option Bundle := none
  /-- The EAS performs the AF traffic influence itself. -/
  influencesTraffic : Bool := false
  deriving Repr, DecidableEq

/-- The EAS is available at a time: the availability that it exposes varies with time. -/
def EasProfile.availableAt (p : EasProfile) (now : Nat) : Bool :=
  p.schedule.isEmpty || p.schedule.any fun w => w.start ≤ now && now < w.stop

/-- An EAS exposes an availability that varies with time and location. -/
@[req "REQ-23558-5.2.3.3-002"]
def EasProfile.availableFor (p : EasProfile) (now : Nat) (l : Location) : Bool :=
  p.availableAt now && p.area.covers l

/-- UEs outside the service area of an EAS are not served by it. -/
@[req "REQ-23558-8.2.4-001" "REQ-23558-8.2.4-002"]
def EasProfile.serves (p : EasProfile) (l : Location) : Bool := p.area.covers l

theorem EasProfile.serves_of_available (p : EasProfile) (now : Nat) (l : Location)
    (h : p.availableFor now l = true) : p.serves l = true := by
  simp only [EasProfile.availableFor, Bool.and_eq_true] at h
  exact h.2

/-! ## EES profile (clause 8.2.6) -/

/-- An EAS that is not running but can be instantiated, with the time this takes. -/
structure Instantiable where
  easId : String
  deploymentTime : Nat
  deriving Repr, DecidableEq

/-- An EES profile, as registered at the ECS. -/
structure EesProfile where
  eesId : String
  endpoint : String
  ecsp : String := ""
  easIds : List String := []
  instantiable : List Instantiable := []
  area : ServiceArea := {}
  /-- The EES supports service continuity. -/
  continuity : Bool := false
  dnais : List String := []
  /-- Load of the EASs registered at the EES. -/
  load : Nat := 0
  /-- Response time that the EASs of the EES offer, in milliseconds. -/
  responseMs : Option Nat := none
  satelliteIds : List String := []
  trajectoryIds : List String := []
  deriving Repr, DecidableEq

/-- An EEC in a UE outside the service area of the EES is not served by it. -/
@[req "REQ-23558-8.2.6-001" "REQ-23558-8.3.3.3.3-001"]
def EesProfile.serves (p : EesProfile) (l : Location) : Bool := p.area.covers l

end FiveGLean.TS23558
