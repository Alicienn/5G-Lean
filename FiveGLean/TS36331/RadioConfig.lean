/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.10: radio resource configuration

The order in which the parts of `radioResourceConfigDedicated` are applied
(5.3.10.0), the STAGs (5.3.10.4), the radio link timers (5.3.10.7), the SCell
state (5.3.10.3b), the LWIP directions (5.3.10.3a3) and the delayed use of
sidelink resources (5.3.10.15).

Not modelled: the contents of the configurations. SRB and DRB handling is in
`Bearers.lean`.
-/

namespace FiveGLean.TS36331.RadioConfig

/-- The sub-procedures of clause 5.3.10.0, the last ones being NAICS, SRB
release and scheduling request. -/
@[req "REQ-36331-5.3.10.0-010" "REQ-36331-5.3.10.0-011" "REQ-36331-5.3.10.0-012"
  "REQ-36331-5.3.10.0-013"]
inductive Step
  | srbAddMod | drbRelease | drbAddMod | macMain | sps | physical | rlfTimers
  | measSubframe | naicsPCell | naicsPSCell | naicsSCell | srbRelease | schedulingRequest
  deriving Repr, DecidableEq

/-- Which parts the message contains. -/
def Present := Step → Bool

/-- The order of clause 5.3.10.0. -/
@[req "REQ-36331-5.3.10.0-006" "REQ-36331-5.3.10.0-007" "REQ-36331-5.3.10.0-008"
  "REQ-36331-5.3.10.0-009"]
def order : List Step :=
  [.srbAddMod, .drbRelease, .drbAddMod, .macMain, .sps, .physical, .rlfTimers,
    .measSubframe, .naicsPCell, .naicsPSCell, .naicsSCell, .srbRelease, .schedulingRequest]

/-- The steps performed for a message, in order. -/
@[req "REQ-36331-5.3.10.0-002" "REQ-36331-5.3.10.0-003" "REQ-36331-5.3.10.0-004"
  "REQ-36331-5.3.10.0-005"]
def plan (p : Present) : List Step := order.filter p

/-- DRBs are released before DRBs are added. -/
theorem release_before_add (p : Present) (h1 : p .drbRelease = true)
    (h2 : p .drbAddMod = true) : [Step.drbRelease, Step.drbAddMod].Sublist (plan p) := by
  have h : [Step.drbRelease, Step.drbAddMod].Sublist order := by decide
  have e : List.filter p [Step.drbRelease, Step.drbAddMod] = [.drbRelease, .drbAddMod] :=
    List.filter_eq_self.mpr fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · rw [List.mem_singleton.mp hx]; exact h2
  exact e ▸ h.filter p

/-- The C-RNTI after a transmission using PUR: the new UE identity, else the
PUR RNTI. -/
@[req "REQ-36331-5.3.10.0-015" "REQ-36331-5.3.10.0-016"]
def cRntiAfterPur (newUeIdentity : Option Nat) (purRnti : Nat) : Nat :=
  newUeIdentity.getD purRnti

/-- A timing advance group: identity and `timeAlignmentTimerSTAG`. -/
abbrev Stag := Nat × Nat

/-- Release then addition or reconfiguration of STAGs (clause 5.3.10.4). -/
@[req "REQ-36331-5.3.10.4-004" "REQ-36331-5.3.10.4-005" "REQ-36331-5.3.10.4-006"]
def stags (v : List Stag) (toRelease : List Nat) (toAddMod : List Stag) : List Stag :=
  toAddMod.foldl (fun acc s => acc.filter (fun x => x.1 != s.1) ++ [s])
    (v.filter fun x => !toRelease.contains x.1)

/-- The radio link timers in use. -/
structure Timers where
  /-- T301, T310, T311, N310, N311 as one set of values. -/
  values : Nat
  t313 : Option Nat := none
  t316 : Option Nat := none
  t313Running : Bool := false
  t316Running : Bool := false
  deriving Repr, DecidableEq

/-- The values of SIB2, replaced by the dedicated ones when given. -/
@[req "REQ-36331-5.3.10.7-002" "REQ-36331-5.3.10.7-003"]
def timerValues (sib2 : Nat) (dedicated : Option Nat) : Nat := dedicated.getD sib2

/-- Release of the SCG timers: stop T313 and drop its values. -/
@[req "REQ-36331-5.3.10.7-004" "REQ-36331-5.3.10.7-005"]
def releaseScgTimers (t : Timers) : Timers := { t with t313 := none, t313Running := false }

/-- Release of the fast MCG recovery timer. -/
@[req "REQ-36331-5.3.10.7-007" "REQ-36331-5.3.10.7-008"]
def releaseMcgFailureTimer (t : Timers) : Timers :=
  { t with t316 := none, t316Running := false }

/-- A released timer is not left running. -/
theorem released_not_running (t : Timers) :
    (releaseScgTimers t).t313Running = false ∧
      (releaseMcgFailureTimer t).t316Running = false := ⟨rfl, rfl⟩

/-- The state of a secondary cell in lower layers. -/
inductive ScellState
  | activated | dormant | deactivated
  deriving Repr, DecidableEq

/-- The state given to an added or modified SCell (clause 5.3.10.3b): as
indicated, deactivated by default. -/
@[req "REQ-36331-5.3.10.3-094" "REQ-36331-5.3.10.3-095" "REQ-36331-5.3.10.3-096"]
def scellStateOnAdd (indicated : Option ScellState) : ScellState :=
  indicated.getD .deactivated

/-- The same on modification. -/
@[req "REQ-36331-5.3.10.3-099" "REQ-36331-5.3.10.3-100" "REQ-36331-5.3.10.3-101"]
def scellStateOnModify (indicated : Option ScellState) : ScellState :=
  scellStateOnAdd indicated

/-- The directions in which a DRB uses LWIP. -/
structure Lwip where
  dl : Bool := false
  ul : Bool := false
  deriving Repr, DecidableEq

/-- The configured LWIP use. -/
inductive LwipUse
  | both | dlOnly | ulOnly | off
  deriving Repr, DecidableEq

/-- Indications to higher layers for each configured use. -/
@[req "REQ-36331-5.3.10.3-074" "REQ-36331-5.3.10.3-079" "REQ-36331-5.3.10.3-081"
  "REQ-36331-5.3.10.3-083"]
def lwip : LwipUse → Lwip
  | .both => ⟨true, true⟩
  | .dlOnly => ⟨true, false⟩
  | .ulOnly => ⟨false, true⟩
  | .off => ⟨false, false⟩

/-- Resources in use and resources that take over at the next period. -/
structure Sidelink where
  current : Option Nat := none
  pending : Option (Option Nat) := none
  deriving Repr, DecidableEq

/-- A new or released resource configuration only counts from the next period
(SC period, discovery period or gap period, clause 5.3.10.15). -/
@[req "REQ-36331-5.3.10.15-002" "REQ-36331-5.3.10.15-003"]
def reconfigure (s : Sidelink) (new : Option Nat) : Sidelink := { s with pending := some new }

/-- The period boundary. -/
def boundary (s : Sidelink) : Sidelink :=
  match s.pending with
  | some new => ⟨new, none⟩
  | none => s

/-- Discovery transmission resources, same rule. -/
@[req "REQ-36331-5.3.10.15-004" "REQ-36331-5.3.10.15-005" "REQ-36331-5.3.10.15-006"
  "REQ-36331-5.3.10.15-007"]
def reconfigureDisc (s : Sidelink) (new : Option Nat) : Sidelink := reconfigure s new

/-- Discovery gaps, same rule. -/
@[req "REQ-36331-5.3.10.15-010" "REQ-36331-5.3.10.15-011" "REQ-36331-5.3.10.15-012"
  "REQ-36331-5.3.10.15-013"]
def reconfigureGaps (s : Sidelink) (new : Option Nat) : Sidelink := reconfigure s new

theorem unchanged_before_boundary (s : Sidelink) (n : Option Nat) :
    (reconfigure s n).current = s.current := rfl

theorem applied_at_boundary (s : Sidelink) (n : Option Nat) :
    (boundary (reconfigure s n)).current = n := rfl

end FiveGLean.TS36331.RadioConfig
