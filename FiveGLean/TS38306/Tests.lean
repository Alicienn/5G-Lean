/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38306.Annex
import FiveGLean.TS38306.Params
import FiveGLean.TS38306.Rules

/-!
# Checks of the generated constraints

The constraints are not contradictory: there is a report that satisfies all of them. The other
checks show reports that the constraints accept or reject.
-/

namespace FiveGLean.TS38306

/-- The names of the parameters every UE has to set. -/
def mandatoryNames : List Name :=
  Rules.all.filterMap fun | .mandatory s => some s | _ => none

/-- The names of the parameters no UE may report. -/
def forbiddenNames : List Name :=
  Rules.all.filterMap fun | .forbidden s => some s | _ => none

/-- A UE with an FR1 TDD band and an FR2 band that reports the mandatory parameters. -/
def minimalReport : Report where
  bands := [{ band := 78, duplex := .tdd, range := .fr1 },
    { band := 258, duplex := .tdd, range := .fr21 }]
  entries := (mandatoryNames.map fun n => { name := n }) ++
    [{ name := "uplinkBeamManagement", band := some 258 }]

/-- The constraints of TS 38.306 can be satisfied together. -/
theorem rules_satisfiable : ∃ r : Report, r.satisfies Rules.all = true :=
  ⟨minimalReport, by decide +kernel⟩

-- No parameter is both mandatory and forbidden.
#guard mandatoryNames.all (!forbiddenNames.contains ·)
-- An FR2 band needs uplink beam management or beam correspondence without sweeping.
#guard !Report.satisfies { minimalReport with
  entries := mandatoryNames.map fun n => { name := n } } Rules.all
-- A forbidden parameter makes the report invalid.
#guard forbiddenNames.all fun n =>
  !Report.satisfies { minimalReport with entries := { name := n } :: minimalReport.entries }
    Rules.all
-- A parameter is rejected without its prerequisite and accepted with it.
#guard !Rule.holds ⟨[], [{ name := "drx-Adaptation-r17" }]⟩
  (.requires ["drx-Adaptation-r17"] (.has "sharedSpectrumChAccess-r17"))
#guard Rule.holds ⟨[], [{ name := "drx-Adaptation-r17" }, { name := "sharedSpectrumChAccess-r17" }]⟩
  (.requires ["drx-Adaptation-r17"] (.has "sharedSpectrumChAccess-r17"))

-- The catalogue has one row per parameter of the tables of clause 4.2.
#guard params.length == 2046

end FiveGLean.TS38306
