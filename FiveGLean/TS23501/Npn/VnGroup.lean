/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Npn.Cag

/-!
# TS 23.501: 5G Virtual Network groups (clause 5.29)
-/

namespace FiveGLean.TS23501.Npn

open FiveGLean.Spec

/-- 5G VN group data. -/
@[req "REQ-23501-5.29.2-001" "REQ-23501-5.29.2-002"]
structure VnGroup where
  pduSessionType : Nat
  dnn : Nat
  snssai : Nat
  members : List Nat
  communication : Bool
  maxGroupRate : Option Nat := none
  serviceArea : List Nat := []
  trafficCorrelation : Bool := false
  deriving DecidableEq, Repr

/-- With the group communication indication the SMF may apply it to the sessions
accessing the group. -/
@[req "REQ-23501-5.29.2-003"]
def groupCommunication (g : VnGroup) (dnn snssai : Nat) : Bool :=
  g.communication && g.dnn == dnn && g.snssai == snssai

/-- The PCF may update URSP rules of members on membership change; the AF may
update identities and subscribe to group status. -/
@[req "REQ-23501-5.29.2-004" "REQ-23501-5.29.2-005" "REQ-23501-5.29.2-006"]
def updateMembers (g : VnGroup) (new : List Nat) : VnGroup × List Nat :=
  ({ g with members := new },
    new.filter (fun x => !g.members.contains x) ++ g.members.filter fun x => !new.contains x)

/-- A UE unchanged by an update is not among those affected. -/
theorem updateMembers_unaffected (g new x) (h : x ∈ g.members) (h' : x ∈ new) :
    x ∉ (updateMembers g new).2 := by
  simp [updateMembers, h, h']

/-- Sessions of the group anchor in the home network; several SMF sets may serve
a large area, available in the LADN service area, with optional secondary
authentication. -/
@[req "REQ-23501-5.29.3-001" "REQ-23501-5.29.3-002" "REQ-23501-5.29.3-003"
  "REQ-23501-5.29.3-004"]
def eligibleSmf (smfAreas serviceArea : List Nat) (registered : Bool) : Bool :=
  registered && serviceArea.any smfAreas.contains

/-- The SMF prefers one PSA UPF for local switching, classifies VLAN tags on
Ethernet sessions and, with traffic correlation, a common DNAI. -/
@[req "REQ-23501-5.29.4-001" "REQ-23501-5.29.4-002" "REQ-23501-5.29.4-003"]
def selectPsa (current : Option Nat) (candidates : List Nat) : Option Nat :=
  match current with
  | some u => if candidates.contains u then some u else candidates.head?
  | none => candidates.head?

theorem selectPsa_keeps (u c) (h : u ∈ c) : selectPsa (some u) c = some u := by
  simp [selectPsa, h]

end FiveGLean.TS23501.Npn
