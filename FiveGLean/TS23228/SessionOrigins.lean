/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.AnnexExposure

/-!
# TS 23.228 clauses 5.4.7.0 and 5.5: IP-CAN bearer control and the serving-to-serving procedures

The cases S-S#1 to S-S#4: the path between the originating S-CSCF and the terminating side, the
offer and confirmation SDP, the HSS query and the breakout through a BGCF.
-/

namespace FiveGLean.TS23228.SS

open FiveGLean.Spec

/-! ## 5.4.7.0: the IP-CAN with and without policy control -/

/-- The services a user gets at bearer activation. -/
inductive IpCanAccess where
  | withoutPolicyControl | withPolicyControl
  deriving DecidableEq, Repr

/-- The enforcement function polices flows and restricts the destinations reachable through a
bearer by a packet classifier; without policy control there is no restriction. -/
@[req "REQ-23228-5.4.7.0-001" "REQ-23228-5.4.7.0-002"]
def destinationAllowed (access : IpCanAccess) (classifier : List String) (dest : String) : Bool :=
  match access with
  | .withoutPolicyControl => true
  | .withPolicyControl => classifier.contains dest

theorem gated_destination_rejected (c : List String) (d : String) (h : d ∉ c) :
    destinationAllowed .withPolicyControl c d = false := by
  simp [destinationAllowed, h]

/-! ## 5.5: serving-to-serving procedures -/

/-- The scenarios of clause 5.5. -/
inductive Scenario where
  /-- Different operators originate and terminate. -/
  | interOperator
  /-- One operator originates and terminates. -/
  | sameOperator
  /-- PSTN termination in the network of the originating S-CSCF. -/
  | pstnSameNetwork
  /-- PSTN termination in another network. -/
  | pstnOtherNetwork
  deriving DecidableEq, Repr

/-- A node of the path. -/
inductive Node where
  | scscf (side : String) | icscf | hss | bgcf (n : Nat) | mgcf | externalSip
  deriving DecidableEq, Repr

/-- The path after the originating S-CSCF. Non-IMS SIP servers may sit on it. -/
@[req "REQ-23228-5.5.1-001" "REQ-23228-5.5.1-002" "REQ-23228-5.5.3-001"
  "REQ-23228-5.5.4-001"]
def path (s : Scenario) (intermediate : List Node) : List Node :=
  match s with
  | .interOperator => intermediate ++ [.icscf, .hss, .scscf "terminating"]
  | .sameOperator => [.icscf, .hss, .scscf "terminating"]
  | .pstnSameNetwork => [.bgcf 1, .mgcf]
  | .pstnOtherNetwork => [.bgcf 1, .bgcf 2, .mgcf]

theorem intermediate_servers_allowed (l : List Node) (n : Node) (h : n ∈ l) :
    n ∈ path .interOperator l := List.mem_append_left _ h

/-- The BGCF decides where the breakout happens: in its own network it picks an MGCF, elsewhere it
forwards to a BGCF there, which then picks the MGCF. -/
inductive Breakout where
  | mgcfHere (mgcf : String) | toBgcf (other : String)
  deriving DecidableEq, Repr

@[req "REQ-23228-5.5.3-003" "REQ-23228-5.5.4-003" "REQ-23228-5.5.4-004"]
def bgcfDecide (interworkingNetwork : Option String) (mgcf : String) : Breakout :=
  match interworkingNetwork with
  | none => .mgcfHere mgcf
  | some n => .toBgcf n

theorem same_network_selects_mgcf (m : String) : bgcfDecide none m = .mgcfHere m := rfl

theorem other_network_forwards (n m : String) : bgcfDecide (some n) m = .toBgcf n := rfl

/-- The I-CSCF at the terminating border asks the HSS for the current location. -/
@[req "REQ-23228-5.5.1-004" "REQ-23228-5.5.2-002"]
def locate (hss : String → Option String) (callee : String) : Option String := hss callee

/-- An SDP is a list of media descriptions. The request carries the initial offer. -/
structure Invite where
  offer : List String
  deriving DecidableEq, Repr

@[req "REQ-23228-5.5.1-003" "REQ-23228-5.5.2-001" "REQ-23228-5.5.3-002"
  "REQ-23228-5.5.4-002"]
def invite (media : List String) : Invite := { offer := media }

theorem invite_carries_offer (m : List String) : (invite m).offer = m := rfl

/-- The Response Confirmation may carry SDP: the same as the Offer Response or a subset. -/
def confirmationValid (answer : List String) : Option (List String) → Bool
  | none => true
  | some c => c.all answer.contains

@[req "REQ-23228-5.5.1-005" "REQ-23228-5.5.1-006" "REQ-23228-5.5.2-003"
  "REQ-23228-5.5.2-004"]
def confirm (answer : List String) (keep : Option (String → Bool)) : Option (List String) :=
  keep.map fun p => answer.filter p

theorem confirmation_is_subset (a : List String) (k : Option (String → Bool)) :
    confirmationValid a (confirm a k) = true := by
  cases k with
  | none => rfl
  | some p =>
    refine List.all_eq_true.2 fun x hx => ?_
    simpa using (List.mem_filter.1 hx).1

@[req "REQ-23228-5.5.3-004" "REQ-23228-5.5.3-005" "REQ-23228-5.5.4-005"
  "REQ-23228-5.5.4-006"]
def confirmPstn (answer : List String) : Option (List String) → Option (List String)
  | none => none
  | some c => some (c.filter answer.contains)

theorem pstn_confirmation_is_subset (a : List String) (c : Option (List String)) :
    confirmationValid a (confirmPstn a c) = true := by
  cases c with
  | none => rfl
  | some l =>
    refine List.all_eq_true.2 fun x hx => ?_
    exact (List.mem_filter.1 hx).2

end FiveGLean.TS23228.SS
