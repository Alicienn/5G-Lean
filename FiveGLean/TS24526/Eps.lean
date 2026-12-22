/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Select

/-!
# TS 24.526 clause 4.4: UEs that support both S1 mode and N1 mode

Which rules steer uplink data for each registration state (4.4.1), and the use of URSP rules
in EPS (4.4.2, tables 4.4.2.1 and 4.4.2.2).

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS24526

open FiveGLean.Core FiveGLean.Spec
open FiveGLean.TS24501.IE.Sm

/-! ## Registration states (4.4.1) -/

/-- The core network an access is registered to. -/
inductive CoreNet where
  | epc
  | fiveGc
  deriving Repr, DecidableEq

/-- The rules applied to uplink user data of one access. -/
inductive Steering where
  /-- URSP rules and applicable local configuration. -/
  | ursp
  /-- ANDSF rules and RAN rules. -/
  | andsf
  /-- ANDSF and RAN rules where one applies, otherwise URSP rules mapped to EPS. -/
  | andsfThenUrspInEps
  deriving Repr, DecidableEq

/-- Steering of data sent over non-3GPP and other accesses. -/
structure Policy where
  /-- Data sent through the non-3GPP access (the ePDG when it goes to EPC). -/
  nonThreeGpp : Steering
  other : Steering
  deriving Repr, DecidableEq

/-- The case analysis of clause 4.4.1; `none` for registration states it does not list. -/
@[req "REQ-24526-4.4.1-002" "REQ-24526-4.4.1-003" "REQ-24526-4.4.1-004"
  "REQ-24526-4.4.1-005"]
def steeringFiveGc : Option CoreNet → Option Policy
  | none => some ⟨.ursp, .ursp⟩
  | some .fiveGc => some ⟨.ursp, .ursp⟩
  | some .epc => some ⟨.andsf, .ursp⟩

/-- Registered to the EPC over 3GPP access. -/
@[req "REQ-24526-4.4.1-006" "REQ-24526-4.4.1-007" "REQ-24526-4.4.1-008"
  "REQ-24526-4.4.1-009"]
def steeringEpcBoth : Policy := ⟨.andsfThenUrspInEps, .andsfThenUrspInEps⟩

/-- Registered to the EPC over 3GPP access and to the 5GCN over non-3GPP access. -/
@[req "REQ-24526-4.4.1-010" "REQ-24526-4.4.1-011" "REQ-24526-4.4.1-012"]
def steeringSplit : Policy := ⟨.ursp, .andsfThenUrspInEps⟩

/-- The steering for the registrations over 3GPP and non-3GPP access. -/
def steering (threeGpp non3gpp : Option CoreNet) : Option Policy :=
  match threeGpp, non3gpp with
  | some .fiveGc, n => steeringFiveGc n
  | some .epc, some .fiveGc => some steeringSplit
  | some .epc, _ => some steeringEpcBoth
  | none, _ => none

/-- ANDSP and user preferences are always used to select the non-3GPP access node, whatever
the registration state. -/
@[req "REQ-24526-4.4.1-001"]
def andspUsedForSelection (_threeGpp _non3gpp : Option CoreNet) (available : Bool) : Bool :=
  available

/-- Over 5GC via 3GPP access, URSP steers everything except data sent over the ePDG. -/
theorem steering_fiveGc_other (n : Option CoreNet) :
    ∃ p, steering (some .fiveGc) n = some p ∧ p.other = .ursp := by
  rcases n with _ | ⟨_ | _⟩ <;> exact ⟨_, rfl, rfl⟩

/-! ## URSP in EPS (4.4.2) -/

/-- A UE without local rules for the application and provisioned with URSP uses the
matching URSP rule to derive the PDN connection parameters. -/
@[req "REQ-24526-4.4.2-001"]
def usesUrspInEps (bothModes localRules hasUrsp : Bool) : Bool :=
  bothModes && !localRules && hasUrsp

/-- PDN types of a PDN connection. -/
inductive PdnType where
  | ipv4 | ipv6 | ipv4v6 | nonIp | ethernet
  deriving Repr, DecidableEq

/-- Mapping of the PDU session type (table 4.4.2.2). -/
def pdnType (ethernetSupported : Bool) : PduSessionType → PdnType
  | .ipv4 => .ipv4 | .ipv6 => .ipv6 | .ipv4v6 => .ipv4v6 | .reserved => .ipv4v6
  | .unstructured => .nonIp
  | .ethernet => if ethernetSupported then .ethernet else .nonIp

/-- A component that makes the descriptor unusable in EPS. -/
def notApplicableInEps (ladn : Bytes → Bool) (maPdn : Bool) : RsdComp → Bool
  | .sscMode m => m != .mode1
  | .dnn d => ladn d
  | .proseRelayOffload | .timeWindow _ | .location _ | .proseMultiPath => true
  | .multiAccess => !maPdn
  | _ => false

/-- A component that EPS ignores. -/
def ignoredInEps : RsdComp → Bool
  | .sscMode _ | .pairId _ | .rsn _ => true
  | _ => false

/-- The descriptor as used in EPS: not at all if one of its parameters is not applicable,
otherwise without the ignored parameters. -/
@[req "REQ-24526-4.4.2-004" "REQ-24526-4.4.2-005" "REQ-24526-4.4.2-006"
  "REQ-24526-4.4.2-007"]
def epsRsd (ladn : Bytes → Bool) (maPdn : Bool) (r : Rsd) : Option Rsd :=
  if r.comps.any (notApplicableInEps ladn maPdn) then none
  else some { r with comps := r.comps.filter fun c => !ignoredInEps c }

/-- Traffic descriptor parameters without EPS equivalent (table 4.4.2.1). -/
def Rule.applicableInEps (r : Rule) : Bool := !r.effectiveTd.any fun c => c.typ == 0xA2 || c.typ == 0xA3

/-- A descriptor used in EPS has only parameters that EPS takes into account. -/
theorem epsRsd_clean (ladn : Bytes → Bool) (maPdn : Bool) (r r' : Rsd)
    (h : epsRsd ladn maPdn r = some r') :
    ∀ c ∈ r'.comps, notApplicableInEps ladn maPdn c = false ∧ ignoredInEps c = false := by
  unfold epsRsd at h
  split at h
  · cases h
  · rename_i hn
    cases h
    intro c hc
    obtain ⟨hm, hi⟩ := List.mem_filter.mp hc
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at hn
    exact ⟨hn c hm, by simpa using hi⟩

/-- In S1 mode the UE may pick one S-NSSAI among those of the descriptor. -/
@[req "REQ-24526-4.4.2-002"]
def epsSnssaiChoices (r : Rsd) := r.snssais

end FiveGLean.TS24526
