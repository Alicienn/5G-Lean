/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clauses 4.5.8, 4.5.9 and 5.13: overload control

Restrictions applied towards an overloaded PDN GW, the back-off timers and the
exemption of MPS traffic.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-- The Overload Control Information of a GTP node: the node, a reduction, and the APNs it
concerns. -/
structure OverloadInfo where
  node : String
  reduction : Nat
  apns : List Apn
  deriving DecidableEq, Repr

@[req "REQ-23402-4.5.9.2-001" "REQ-23402-4.5.9.2-002"]
def reductionFor (i : OverloadInfo) (apn : Apn) : Nat :=
  if i.apns.isEmpty || i.apns.contains apn then i.reduction else 0

/-- A back-off timer running at a gateway, per APN. -/
structure BackOff where
  apn : Apn
  expiresAt : Nat
  deriving DecidableEq, Repr

/-- The ePDG rejects PDN connection requests while the back-off timer of the APN runs. -/
@[req "REQ-23402-4.5.9.2-003" "REQ-23402-4.5.9.2-004" "REQ-23402-4.5.9.2-005"]
def rejectedByBackOff (timers : List BackOff) (apn : Apn) (now : Nat) : Bool :=
  timers.any fun t => t.apn == apn && decide (now < t.expiresAt)

theorem rejected_while_running (ts : List BackOff) (a : Apn) (now : Nat) (t : BackOff)
    (h : t ∈ ts) (ha : t.apn = a) (he : now < t.expiresAt) : rejectedByBackOff ts a now = true :=
  List.any_eq_true.2 ⟨t, h, by simp [ha, he]⟩

/-- Other actions towards an overloaded PDN GW: throttling and implementation specific ones. -/
inductive OverloadAction where
  | reject | throttle | implementationSpecific
  deriving DecidableEq, Repr

/-- MPS sessions are exempted from overload controls, up to network instability: no rejection or
throttling for them. -/
@[req "REQ-23402-4.5.9.2-011" "REQ-23402-4.5.9.2-012"
  "REQ-23402-4.5.9.2-013" "REQ-23402-4.5.9.2-014"]
def overloadActions (mps : Bool) (unstable : Bool) (chosen : List OverloadAction) :
    List OverloadAction :=
  if mps && !unstable then [] else chosen

theorem mps_not_restricted (l : List OverloadAction) : overloadActions true false l = [] := rfl

/-- Termination requests with an MPS ARP are not congestion controlled, and MPS sessions are
kept during overload. -/
@[req "REQ-23402-4.5.9.2-015" "REQ-23402-4.5.9.2-016"]
def releasedByCongestion (congested arpIsMps : Bool) : Bool := congested && !arpIsMps

theorem mps_session_kept (c : Bool) : releasedByCongestion c true = false := by cases c <;> rfl

/-- A UE with a Session Management back-off timer over non-3GPP access sends no Session
Management request for that APN over WLAN while it runs. -/
@[req "REQ-23402-4.5.9.2-009"]
def ueMaySendSm (timers : List BackOff) (apn : Apn) (now : Nat) : Bool :=
  !rejectedByBackOff timers apn now

theorem ue_blocked (ts : List BackOff) (a : Apn) (now : Nat) (t : BackOff) (h : t ∈ ts)
    (ha : t.apn = a) (he : now < t.expiresAt) : ueMaySendSm ts a now = false := by
  simp [ueMaySendSm, rejected_while_running ts a now t h ha he]

/-- A TWAN, during authentication or WLCP procedures, or a PDN GW towards a TWAN or ePDG, may
apply the restrictions for overload. -/
@[req "REQ-23402-4.5.9.2-006" "REQ-23402-4.5.9.2-007"
  "REQ-23402-4.5.9.2-008" "REQ-23402-4.5.9.2-010"]
def restrictions (overloaded : Bool) (available : List OverloadAction) : List OverloadAction :=
  if overloaded then available else []

theorem none_without_overload (l : List OverloadAction) : restrictions false l = [] := rfl

/-- A PDN GW serving eHRPD over S2a may avoid overload by the 3GPP access mechanisms, and a
rejected HSGW behaves as specified by 3GPP2. -/
@[req "REQ-23402-4.5.8-001" "REQ-23402-4.5.8-002" "REQ-23402-4.5.8-003"]
def ehrpdOverload (pdnGwOverloaded : Bool) : Option String :=
  if pdnGwOverloaded then some "reject as for 3GPP access" else none

/-- With PMIP on S5/S8 the PDN GW may reject a Proxy Binding Update because the APN is
congested, with a PDN GW back-off time for the MME. -/
@[req "REQ-23402-5.13.2-001" "REQ-23402-5.13.2-002" "REQ-23402-5.13.2-003"]
def rejectCongested (congested : Bool) (apn : Apn) (backOff : Nat) : Option (Apn × Nat) :=
  if congested then some (apn, backOff) else none

theorem rejection_names_apn (a : Apn) (b : Nat) : rejectCongested true a b = some (a, b) := rfl

/-- The Serving GW forwards the overload indicator to the PDN GW in the binding update. -/
@[req "REQ-23402-5.13.3-001"]
def forwardIndicator (indicator : Option Nat) : Option Nat := indicator

end FiveGLean.TS23402
