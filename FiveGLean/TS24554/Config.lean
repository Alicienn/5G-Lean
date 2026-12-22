/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.554 clause 5: configuration and ProSeP policy provisioning
-/

namespace FiveGLean.TS24554.Config

/-! ## Precedence of configuration information (5.2.2) -/

/-- Where a piece of configuration information comes from. -/
inductive Source where
  | pcf | applicationServer | uicc | me
  deriving Repr, DecidableEq

/-- Lower rank wins. -/
@[req "REQ-24554-5.2.2-002" "REQ-24554-5.2.2-003" "REQ-24554-5.2.2-004"
  "REQ-24554-5.2.2-005"]
def Source.rank : Source → Nat
  | .pcf => 0 | .applicationServer => 1 | .uicc => 2 | .me => 3

/-- The value of the best-ranked source that provides one. -/
@[req "REQ-24554-5.2.2-001"]
def select {α : Type} (offers : Source → Option α) : Option α :=
  (offers .pcf).or ((offers .applicationServer).or ((offers .uicc).or (offers .me)))

theorem select_respects_precedence {α : Type} (offers : Source → Option α) (s : Source) (v : α)
    (h : offers s = some v) :
    ∃ t w, offers t = some w ∧ t.rank ≤ s.rank ∧ select offers = some w := by
  cases hp : offers .pcf with
  | some w => exact ⟨.pcf, w, hp, Nat.zero_le _, by simp [select, hp]⟩
  | none =>
    cases ha : offers .applicationServer with
    | some w =>
      refine ⟨.applicationServer, w, ha, ?_, by simp [select, hp, ha]⟩
      cases s <;> simp [Source.rank]
      rw [hp] at h; cases h
    | none =>
      cases hu : offers .uicc with
      | some w =>
        refine ⟨.uicc, w, hu, ?_, by simp [select, hp, ha, hu]⟩
        cases s <;> simp [Source.rank]
        · rw [hp] at h; cases h
        · rw [ha] at h; cases h
      | none =>
        cases hm : offers .me with
        | some w =>
          refine ⟨.me, w, hm, ?_, by simp [select, hp, ha, hu, hm]⟩
          cases s <;> simp [Source.rank]
          · rw [hp] at h; cases h
          · rw [ha] at h; cases h
          · rw [hu] at h; cases h
        | none => cases s <;> simp_all

/-! ## Access node selection for layer-3 relays (5.2.5, 5.2.8) -/

/-- Which FQDN form selects an N3IWF in a PLMN. -/
inductive N3iwfFqdn where
  | trackingAreaIdentity | operatorIdentifier
  deriving Repr, DecidableEq

structure AccessNodeSelection where
  /-- PLMNs for N3IWF selection, most preferred first. -/
  plmns : List (List UInt8)
  form : N3iwfFqdn
  deriving Repr, DecidableEq

/-- The first configured PLMN that is available is chosen. -/
@[req "REQ-24554-5.2.5-001" "REQ-24554-5.2.8-001"]
def AccessNodeSelection.choose (s : AccessNodeSelection) (available : List UInt8 → Bool) :
    Option (List UInt8 × N3iwfFqdn) :=
  (s.plmns.find? available).map fun p => (p, s.form)

/-! ## UE-requested ProSeP provisioning (5.3.2) -/

/-- The kinds of UE policy that can be requested. -/
inductive Policy where
  | directDiscovery | directCommunications | u2nRelay | remoteUe | usageReporting
  | u2uRelay | endUe | multiHopU2nRelay | multiHopRemote | intermediateRelay
  | multiHopU2uRelay | multiHopEnd
  deriving Repr, DecidableEq

/-- Validity timer of a ProSeP, per kind. -/
def Policy.validityTimer : Policy → Nat
  | .directDiscovery => 5051 | .directCommunications => 5052 | .u2nRelay => 5053
  | .remoteUe => 5054 | .usageReporting => 5057 | .u2uRelay => 5058 | .endUe => 5059
  | .multiHopU2nRelay => 5120 | .multiHopRemote => 5121 | .intermediateRelay => 5122
  | .multiHopU2uRelay => 5123 | .multiHopEnd => 5124

/-- Timer of the security related parameters for discovery (control plane security),
for the kinds that have them. -/
def Policy.securityTimer : Policy → Option Nat
  | .u2nRelay => some 5055 | .remoteUe => some 5056 | .u2uRelay => some 5101
  | .endUe => some 5102 | .multiHopU2nRelay => some 5127 | .multiHopRemote => some 5128
  | .intermediateRelay => some 5129 | .multiHopU2uRelay => some 5130
  | .multiHopEnd => some 5131
  | _ => none

structure Request where
  pti : Nat
  requested : List Policy
  deriving Repr, DecidableEq

/-- UE state of the provisioning procedure. -/
structure UeState where
  usedPti : List Nat := []
  t5040 : Option Nat := none
  /-- Policies in use, by kind. -/
  active : List Policy := []
  runningTimers : List Nat := []
  deriving Repr, DecidableEq

/-- The request allocates an unused PTI, carries the requested kinds, is sent with the NAS
transport procedure and starts T5040. -/
@[req "REQ-24554-5.3.2.1-001" "REQ-24554-5.3.2.2-001" "REQ-24554-5.3.2.2-002"
  "REQ-24554-5.3.2.2-003"]
def initiate (s : UeState) (pti : Nat) (requested : List Policy) :
    Option (UeState × Request) :=
  if pti ∈ s.usedPti ∨ requested = [] then none
  else some ({ s with usedPti := pti :: s.usedPti, t5040 := some pti }, ⟨pti, requested⟩)

@[req "REQ-24554-5.3.2.2-004" "REQ-24554-5.3.2.2-005"]
theorem initiate_starts_t5040 (s s' : UeState) (pti : Nat) (r : List Policy) (m : Request)
    (h : initiate s pti r = some (s', m)) : s'.t5040 = some pti ∧ m.pti = pti := by
  unfold initiate at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-- Restart a timer. -/
def restart (t : Nat) (timers : List Nat) : List Nat := t :: timers.filter (· != t)

/-- A MANAGE UE POLICY COMMAND: new policies, and for which kinds security related
parameters are included. -/
structure Command where
  policies : List Policy
  securityParams : List Policy := []
  controlPlane : Bool := false
  deriving Repr

/-- Apply one new policy: stop and start its timer and use it. -/
@[req "REQ-24554-5.3.2.3-002" "REQ-24554-5.3.2.3-003" "REQ-24554-5.3.2.3-004"
  "REQ-24554-5.3.2.3-006"]
def applyPolicy (s : UeState) (p : Policy) : UeState :=
  { s with runningTimers := restart p.validityTimer s.runningTimers,
           active := p :: s.active.filter (· != p) }

/-- Apply the security related parameters under the control plane procedure. -/
@[req "REQ-24554-5.3.2.3-005" "REQ-24554-5.3.2.3-007" "REQ-24554-5.3.2.3-010"
  "REQ-24554-5.3.2.3-012"]
def applySecurity (s : UeState) (p : Policy) : UeState :=
  match p.securityTimer with
  | some t => { s with runningTimers := restart t s.runningTimers }
  | none => s

/-- Handling of the command: T5040 stops, then every new policy is taken into use. -/
@[req "REQ-24554-5.3.2.3-001" "REQ-24554-5.3.2.3-008" "REQ-24554-5.3.2.3-009"
  "REQ-24554-5.3.2.3-011"]
def accept (s : UeState) (c : Command) : UeState :=
  let s := c.policies.foldl applyPolicy { s with t5040 := none }
  if c.controlPlane then c.securityParams.foldl applySecurity s else s

/-- The multi-hop kinds follow the same rule as the others, with their own timers. -/
@[req "REQ-24554-5.3.2.3-013" "REQ-24554-5.3.2.3-015" "REQ-24554-5.3.2.3-017"
  "REQ-24554-5.3.2.3-019"]
theorem multiHop_timers :
    [Policy.multiHopU2nRelay, .multiHopRemote, .intermediateRelay, .multiHopU2uRelay].map
      Policy.validityTimer = [5120, 5121, 5122, 5123] := rfl

@[req "REQ-24554-5.3.2.3-014" "REQ-24554-5.3.2.3-016" "REQ-24554-5.3.2.3-018"
  "REQ-24554-5.3.2.3-020"]
theorem multiHop_security_timers :
    [Policy.multiHopU2nRelay, .multiHopRemote, .intermediateRelay, .multiHopU2uRelay].map
      Policy.securityTimer = [some 5127, some 5128, some 5129, some 5130] := rfl

@[req "REQ-24554-5.3.2.3-021" "REQ-24554-5.3.2.3-022"]
theorem multiHopEnd_timers :
    Policy.validityTimer .multiHopEnd = 5124 ∧ Policy.securityTimer .multiHopEnd = some 5131 :=
  ⟨rfl, rfl⟩

theorem applyPolicy_timer_runs (s : UeState) (p : Policy) :
    p.validityTimer ∈ (applyPolicy s p).runningTimers := by simp [applyPolicy, restart]

/-- Rejection and abnormal cases are those of TS 24.587 clauses 5.3.2.4 to 5.3.2.6: they
are not modelled here, the procedure only stops T5040 and keeps the policies. -/
@[req "REQ-24554-5.3.2.4-001" "REQ-24554-5.3.2.5-001" "REQ-24554-5.3.2.6-001"]
def reject (s : UeState) : UeState := { s with t5040 := none }

theorem reject_keeps_policies (s : UeState) : (reject s).active = s.active := rfl

end FiveGLean.TS24554.Config
