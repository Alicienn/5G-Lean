/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Basic

/-!
# TS 23.402 clauses 4.13, 5.3, 6.4, 6.5, 7.4 and 7.5: detach and PDN disconnection

A UE attached over several accesses is modelled by the list of its PDN
connections, each on one access; detach and disconnection remove entries.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-- A PDN connection of a multi access UE: its identity, APN and access. -/
structure Leg where
  id : Nat
  apn : Apn
  access : Access
  deriving DecidableEq, Repr

/-- The accesses the UE is registered on. -/
def registeredAccesses (legs : List Leg) : List Access := (legs.map (·.access)).eraseDups

/-- A UE leaving the EPC (powering off) detaches on each access it is attached through. -/
@[req "REQ-23402-4.13-001" "REQ-23402-4.13-002"]
def powerOffDetaches (legs : List Leg) : List Access := registeredAccesses legs

theorem power_off_covers (legs : List Leg) : ∀ l ∈ legs, l.access ∈ powerOffDetaches legs := by
  intro l hl
  simp only [powerOffDetaches, registeredAccesses, List.mem_eraseDups, List.mem_map]
  exact ⟨l, hl, rfl⟩

/-- The connections that a UE detaching from one access does not keep: it disconnects each of
them, then moves the preserved ones to another access. -/
structure LeavePlan where
  disconnect : List Nat
  handover : List Nat
  deriving DecidableEq, Repr

/-- Plan for leaving access `a` keeping the connections `keep`. -/
@[req "REQ-23402-4.13-003" "REQ-23402-4.13-004"]
def leave (legs : List Leg) (a : Access) (keep : List Nat) : LeavePlan :=
  let here := legs.filter fun l => l.access == a
  ⟨(here.filter fun l => !keep.contains l.id).map (·.id),
    (here.filter fun l => keep.contains l.id).map (·.id)⟩

/-- Every connection on the access is either disconnected or handed over, never both. -/
theorem leave_complete (legs : List Leg) (a : Access) (keep : List Nat) (l : Leg)
    (hl : l ∈ legs) (ha : l.access = a) :
    (l.id ∈ (leave legs a keep).disconnect ∨ l.id ∈ (leave legs a keep).handover) := by
  by_cases h : keep.contains l.id = true
  · right
    exact List.mem_map.2 ⟨l, List.mem_filter.2 ⟨List.mem_filter.2 ⟨hl, by simpa⟩, h⟩, rfl⟩
  · left
    exact List.mem_map.2 ⟨l, List.mem_filter.2
      ⟨List.mem_filter.2 ⟨hl, by simpa⟩, by simpa using h⟩, rfl⟩

/-- Detach triggered from E-UTRAN while connected to a non-3GPP access and keeping some
connections: the UE disconnects each connection that need not be preserved, then hands the
others over. -/
@[req "REQ-23402-5.3-001" "REQ-23402-5.3-002"]
def detachFromEutran (legs : List Leg) (keep : List Nat) : LeavePlan :=
  leave legs (.threeGpp .eutran) keep

/-- An HSS or AAA initiated detach runs towards every node registered for the UE, and on every
access it is registered to. -/
@[req "REQ-23402-4.13-005" "REQ-23402-6.4.2.1-001" "REQ-23402-6.4.5-001"]
def networkDetachTargets (registered : List String) : List String := registered

/-- The same for the other accesses: the HSS or AAA initiated detach of clauses 6.4.2.2,
6.5.3, 7.4.2.1, 7.4.4.1 and 7.5.3. -/
@[req "REQ-23402-6.4.2.2-001" "REQ-23402-6.5.3-001" "REQ-23402-7.4.2.1-001" "REQ-23402-7.4.4.1-001"]
def detachPerAccess (legs : List Leg) : List Access := registeredAccesses legs

theorem every_registered_access (legs : List Leg) (l : Leg) (hl : l ∈ legs) :
    l.access ∈ detachPerAccess legs := power_off_covers legs l hl

@[req "REQ-23402-7.5.3-001"]
def detachPerAccessS2c (legs : List Leg) : List Access := detachPerAccess legs

/-- With several PDN connections, the detach steps are repeated for each connection. -/
@[req "REQ-23402-7.4.1.1-002" "REQ-23402-7.4.2.1-002"
  "REQ-23402-7.4.3.1-002" "REQ-23402-7.4.4.1-002"]
def perConnection (legs : List Leg) (step : Nat) : List (Nat × Nat) :=
  legs.map fun l => (step, l.id)

theorem perConnection_covers (legs : List Leg) (s : Nat) (l : Leg) (h : l ∈ legs) :
    (s, l.id) ∈ perConnection legs s := List.mem_map.2 ⟨l, h, rfl⟩

/-! ## Explicit and implicit disconnection (clauses 6.5.1 and 7.5.1) -/

/-- A UE is disconnected explicitly, with signalling, or implicitly, without notifying it. -/
inductive Disconnection where
  | explicit
  | implicit
  deriving DecidableEq, Repr

/-- The network disconnects implicitly when it presumes it cannot reach the UE. -/
@[req "REQ-23402-6.5.1-001" "REQ-23402-6.5.1-002" "REQ-23402-6.5.1-003" "REQ-23402-6.5.1-004"]
def kindOfDisconnection (ueReachable : Bool) : Disconnection :=
  if ueReachable then .explicit else .implicit

@[req "REQ-23402-7.5.1-001" "REQ-23402-7.5.1-002" "REQ-23402-7.5.1-003" "REQ-23402-7.5.1-004"]
def notifiesUe : Disconnection → Bool
  | .explicit => true
  | .implicit => false

theorem unreachable_not_notified : notifiesUe (kindOfDisconnection false) = false := rfl

/-- The messages of a network initiated explicit disconnection over S2c: the PDN GW requests,
the UE acknowledges. -/
@[req "REQ-23402-6.5.3-005" "REQ-23402-6.5.3-006" "REQ-23402-6.5.4-003" "REQ-23402-6.5.4-004"]
def explicitDetachMessages (d : Disconnection) : List (String × String) :=
  if notifiesUe d then [("PDN GW", "Detach Request"), ("UE", "Detach Ack")] else []

/-- At the binding lifetime expiry the request and acknowledgement may be omitted. -/
@[req "REQ-23402-6.5.4-002" "REQ-23402-7.5.4-002"]
theorem expiry_omits_messages : explicitDetachMessages .implicit = [] := rfl

/-- A UE ending an S2c session sends a Binding Update with lifetime zero, and the PDN GW
acknowledges. -/
structure BindingUpdate where
  homeAddress : String
  careOfAddress : Option String
  lifetime : Nat
  deriving DecidableEq, Repr

@[req "REQ-23402-6.5.2-002" "REQ-23402-7.5.2-002"]
def deregistration (homeAddress : String) (careOf : Option String) : BindingUpdate :=
  ⟨homeAddress, careOf, 0⟩

theorem deregistration_lifetime_zero (h : String) (c : Option String) :
    (deregistration h c).lifetime = 0 := rfl

/-- The PDN GW answers with a Binding Acknowledgement. -/
@[req "REQ-23402-6.5.2-005" "REQ-23402-7.5.2-003"]
def bindingAck (u : BindingUpdate) : String × Nat := (u.homeAddress, u.lifetime)

/-- On termination, the PDN GW runs the PCEF initiated IP-CAN session termination when a PCC
session exists, the PCRF removes the rules of the Home Address, and the AAA server gets the
acknowledgement. -/
@[req "REQ-23402-6.5.2-004" "REQ-23402-6.5.3-007" "REQ-23402-7.5.4-006" "REQ-23402-7.5.3-005"]
def terminationSteps (pccSession : Bool) : List String :=
  (if pccSession then ["IP-CAN session termination"] else []) ++ ["acknowledge AAA"]

theorem pcc_terminated_first : (terminationSteps true).head? = some "IP-CAN session termination" :=
  rfl

/-- The PCRF removes every rule referring to the Home Address. -/
@[req "REQ-23402-6.5.2-006" "REQ-23402-6.5.3-009"]
def removeRules (rules : List (String × String)) (homeAddress : String) : List (String × String) :=
  rules.filter fun r => r.1 != homeAddress

theorem rules_removed (rs : List (String × String)) (h : String) :
    ∀ r ∈ removeRules rs h, r.1 ≠ h := by
  intro r hr
  simpa [removeRules] using (List.mem_filter.1 hr).2

/-- The AAA server asks the PDN GW by a Session Termination message to end an S2c session
immediately. -/
@[req "REQ-23402-6.5.3-003" "REQ-23402-7.5.3-003" "REQ-23402-6.5.3-008"]
def aaaTermination (pdnGw apn : String) : List (String × String) :=
  [("AAA to " ++ pdnGw, "Session Termination " ++ apn), (pdnGw ++ " to AAA", "acknowledge")]

/-! ## Keeping or dropping the IPsec tunnel (clause 7.5) -/

/-- A UE with no other PDN session left terminates the IPsec tunnel to the ePDG. -/
@[req "REQ-23402-7.5.2-004" "REQ-23402-7.5.3-006"]
def terminatesIpsec (remainingSessions : Nat) : Bool := remainingSessions == 0

/-- The security associations between UE and PDN GW are not deleted at once. -/
@[req "REQ-23402-8.4.1-010"]
def deleteSecurityAssociationsAt (requested delay : Nat) : Nat := requested + delay

theorem not_immediate (t d : Nat) (h : 0 < d) : t < deleteSecurityAssociationsAt t d := by
  simp [deleteSecurityAssociationsAt, h]

/-- The PDN GW may end the DSMIPv6 binding before the UE's de-registration, and then sends a
Binding Revocation Indication. -/
@[req "REQ-23402-8.4.1-008" "REQ-23402-8.4.1-009"]
def revokeBinding (deregisteredByUe revokedByPgw : Bool) : List String :=
  if revokedByPgw && !deregisteredByUe then ["Binding Revocation Indication"] else []

theorem revocation_notifies : revokeBinding false true = ["Binding Revocation Indication"] := rfl

/-! ## Release by the ePDG (clause 7.4) -/

/-- The ePDG releases a connection by administrative decision or when the IKEv2 tunnel is
released, at a time set by local policy: with a Proxy Binding Update of lifetime zero
(PMIP) or a Delete Session Request (GTP). -/
@[req "REQ-23402-7.4.1.1-001" "REQ-23402-7.4.1.1-004" "REQ-23402-7.4.1.1-005"]
def epdgReleasePmip (mnNai apn : String) : String × String × Nat := (mnNai, apn, 0)

@[req "REQ-23402-7.4.3.1-001" "REQ-23402-7.4.3.1-003" "REQ-23402-7.4.3.1-004"]
def epdgReleaseGtp (linkedBearer : Nat) (cause : Option String) (userLocation : Option String) :
    Nat × Option String × Option String :=
  (linkedBearer, cause, userLocation)

/-- Disconnecting one of several connections to an APN, the UE names it with the access
specific mechanism, so that the gateway picks the connection identity. -/
@[req "REQ-23402-6.4.1.1-002" "REQ-23402-6.4.1.1-003"]
def connectionToRelease (legs : List Leg) (apn : Apn) (marker : Option Nat) : Option Nat :=
  match marker with
  | some m => (legs.find? fun l => l.apn == apn && l.id == m).map (·.id)
  | none => (legs.find? fun l => l.apn == apn).map (·.id)

theorem marked_connection_of_apn (legs : List Leg) (a : Apn) (m n : Nat)
    (h : connectionToRelease legs a (some m) = some n) : n = m := by
  unfold connectionToRelease at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hl
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.2

/-- When the last PDN connection is released, detach procedures may follow. -/
@[req "REQ-23402-6.4.1.1-004" "REQ-23402-6.4.1.2-002"]
def detachAfterRelease (remaining : List Leg) : Bool := remaining.isEmpty

end FiveGLean.TS23402
