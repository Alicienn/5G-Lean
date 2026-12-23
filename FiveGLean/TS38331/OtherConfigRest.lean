/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.5.9: further assistance permissions of `otherConfig`

Each permission is set, cleared or left unchanged by the field that carries it.
Three shapes exist: setup or release fields, fields whose absence clears the
permission, and fields whose presence alone sets it.
-/

namespace FiveGLean.TS38331.OtherConfigRest

open FiveGLean.Spec

inductive Field where
  | absent
  | setup
  | release
  deriving Repr, DecidableEq

structure Effect where
  configured : Bool
  stopped : List String := []
  deriving Repr, DecidableEq

/-- A setup or release field: absent leaves the permission as it was; release
clears it and stops its timers. -/
def switched (timers : List String) (before : Bool) : Field → Effect
  | .absent => { configured := before }
  | .setup => { configured := true }
  | .release => { configured := false, stopped := timers }

theorem release_clears (t : List String) (b : Bool) : (switched t b .release).configured = false :=
  rfl

theorem absent_keeps (t : List String) (b : Bool) : (switched t b .absent).configured = b := rfl

theorem only_release_stops (t : List String) (b : Bool) (f : Field) (h : f ≠ .release) :
    (switched t b f).stopped = [] := by
  cases f <;> simp_all [switched]

/-- A field whose absence clears the permission. -/
def presence (present : Bool) : Effect := { configured := present }

/-! ## Presence alone -/

@[req "REQ-38331-5.3.5.9-028"]
def sidelinkGrant (before included : Bool) : Bool := before || included

@[req "REQ-38331-5.3.5.9-061"]
def flightPath (before included : Bool) : Bool := before || included

@[req "REQ-38331-5.3.5.9-064"]
def n3cRelayInfo (before included : Bool) : Bool := before || included

/-! ## Absence clears -/

@[req "REQ-38331-5.3.5.9-031" "REQ-38331-5.3.5.9-032"]
def referenceTime (included : Bool) : Effect := presence included

@[req "REQ-38331-5.3.5.9-033" "REQ-38331-5.3.5.9-034"]
def successHandover (successHoSetup : Bool) : Effect := presence successHoSetup

@[req "REQ-38331-5.3.5.9-039" "REQ-38331-5.3.5.9-040"]
def ulGap (included : Bool) : Effect := presence included

@[req "REQ-38331-5.3.5.9-045" "REQ-38331-5.3.5.9-046"]
def musimGapPriority (included : Bool) : Effect := presence included

/-! ## Setup or release -/

@[req "REQ-38331-5.3.5.9-029" "REQ-38331-5.3.5.9-030"]
def closestReference (before : Bool) (f : Field) : Effect := switched [] before f

@[req "REQ-38331-5.3.5.9-041" "REQ-38331-5.3.5.9-042"]
def musimGap (before : Bool) (f : Field) : Effect := switched ["T346h"] before f

@[req "REQ-38331-5.3.5.9-043" "REQ-38331-5.3.5.9-044"]
def musimLeave (before : Bool) (f : Field) : Effect := switched ["T346g"] before f

@[req "REQ-38331-5.3.5.9-047" "REQ-38331-5.3.5.9-048"]
def musimCapability (before : Bool) (f : Field) : Effect := switched ["T348", "T346n"] before f

@[req "REQ-38331-5.3.5.9-049" "REQ-38331-5.3.5.9-050"]
def rlmRelaxation (before : Bool) (f : Field) : Effect := switched ["T346j"] before f

@[req "REQ-38331-5.3.5.9-051" "REQ-38331-5.3.5.9-052"]
def bfdRelaxation (before : Bool) (f : Field) : Effect := switched ["T346k"] before f

@[req "REQ-38331-5.3.5.9-053" "REQ-38331-5.3.5.9-054"]
def scgDeactivation (before : Bool) (f : Field) : Effect := switched ["T346i"] before f

@[req "REQ-38331-5.3.5.9-055" "REQ-38331-5.3.5.9-056"]
def propagationDelay (before : Bool) (f : Field) : Effect := switched [] before f

@[req "REQ-38331-5.3.5.9-057" "REQ-38331-5.3.5.9-058"]
def rrmRelaxation (before : Bool) (f : Field) : Effect := switched [] before f

@[req "REQ-38331-5.3.5.9-059" "REQ-38331-5.3.5.9-060"]
def multiRx (before : Bool) (f : Field) : Effect := switched ["T346m"] before f

@[req "REQ-38331-5.3.5.9-062" "REQ-38331-5.3.5.9-063"]
def ulTraffic (before : Bool) (f : Field) : Effect := switched ["T346l"] before f

@[req "REQ-38331-5.3.5.9-065" "REQ-38331-5.3.5.9-066" "REQ-38331-5.3.5.9-067"]
def gapCancellation (before : Bool) (f : Field) : Effect := switched ["T346o"] before f

@[req "REQ-38331-5.3.5.9-068" "REQ-38331-5.3.5.9-069"]
def dataCollection (before : Bool) (f : Field) : Effect := switched [] before f

@[req "REQ-38331-5.3.5.9-070" "REQ-38331-5.3.5.9-071"]
def loggedDataAssistance (before : Bool) (f : Field) : Effect := switched [] before f

@[req "REQ-38331-5.3.5.9-072" "REQ-38331-5.3.5.9-073"]
def fastBeamSweeping (before : Bool) (f : Field) : Effect := switched ["T346q"] before f

/-! ## Successful PSCell change configuration -/

structure PSCellConfig where
  snInitiated : Bool := false
  successConfig : Field := .absent
  t304Threshold : Bool := false
  alreadyForScg : Bool := false
  deriving Repr, DecidableEq

inductive Configurer where
  | cellGroup
  | sourcePSCell
  | targetPSCell
  deriving Repr, DecidableEq

/-- The cells that configure the successful PSCell report. -/
@[req "REQ-38331-5.3.5.9-035" "REQ-38331-5.3.5.9-036" "REQ-38331-5.3.5.9-037"]
def configurers (c : PSCellConfig) : List Configurer :=
  (if !c.snInitiated && c.successConfig == .setup then [.cellGroup] else [])
    ++ (if c.snInitiated && ((c.successConfig == .setup && !c.t304Threshold) || c.alreadyForScg)
      then [.sourcePSCell] else [])
    ++ (if c.successConfig == .setup && c.t304Threshold then [.targetPSCell] else [])

@[req "REQ-38331-5.3.5.9-038"]
def released (c : PSCellConfig) : Bool := c.successConfig == .release

theorem cell_group_only_when_not_sn_initiated (c : PSCellConfig) (h : .cellGroup ∈ configurers c) :
    c.snInitiated = false := by
  obtain ⟨a, b, d, e⟩ := c
  cases a <;> cases b <;> cases d <;> cases e <;> simp_all [configurers]

theorem release_configures_nothing_new (c : PSCellConfig) (h : released c = true)
    (k : c.alreadyForScg = false) : configurers c = [] := by
  obtain ⟨a, b, d, e⟩ := c
  cases a <;> cases b <;> cases d <;> simp_all [configurers, released]

/-! ## Examples -/

#guard (musimCapability true .release).stopped = ["T348", "T346n"]
#guard (gapCancellation false .setup).configured = true
#guard configurers { successConfig := .setup, t304Threshold := true } =
  [.cellGroup, .targetPSCell]

end FiveGLean.TS38331.OtherConfigRest
