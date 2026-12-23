/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29558.Procedures.Core
import FiveGLean.Core.Spec

/-!
# TS 23.558: what the models of the Edge Enabler Layer share

* service areas (clause 7.3.3): a topological part, a geographical part or both;
* subscriptions with an expiration time, used by every subscribe/notify procedure of clause 8:
  an entity that does not send an update before the expiration time is implicitly unsubscribed.

Resources with an expiration time and their deletion are those of the TS 29.558 model
(`Timed`, `purge`), so that the architecture and its APIs use the same notion of expiry.
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29558 (Timed purge refreshInTime purge_live)
open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-! ## Locations and service areas (clause 7.3.3) -/

/-- A UE location: the cell, the tracking area and a geographical point. -/
structure Location where
  cell : String
  tai : String := ""
  lat : Int := 0
  lon : Int := 0
  deriving Repr, DecidableEq

/-- A topological service area (clause 8.2.7): cells and tracking areas. -/
structure TopoArea where
  cells : List String := []
  tais : List String := []
  deriving Repr, DecidableEq

/-- A geographical service area (clause 8.2.9), as a rectangle of coordinates. -/
structure GeoArea where
  latMin : Int
  latMax : Int
  lonMin : Int
  lonMax : Int
  deriving Repr, DecidableEq

/-- Membership of a location in a topological area. -/
@[req "REQ-23558-8.2.7-001" "REQ-23558-8.5.3.2-004"]
def TopoArea.contains (a : TopoArea) (l : Location) : Bool :=
  a.cells.contains l.cell || a.tais.contains l.tai

/-- Membership of a location in a geographical area. -/
@[req "REQ-23558-8.2.9-001" "REQ-23558-8.5.3.2-003"]
def GeoArea.contains (a : GeoArea) (l : Location) : Bool :=
  a.latMin ≤ l.lat && l.lat ≤ a.latMax && a.lonMin ≤ l.lon && l.lon ≤ a.lonMax

/-- A service area, expressed topologically, geographically or both. No part at all means that
there is no restriction. -/
structure ServiceArea where
  topo : Option TopoArea := none
  geo : Option GeoArea := none
  deriving Repr, DecidableEq

/-- A location is served when the area has no restriction or when one of the expressions of the
area contains it (AMB-2355801). -/
@[req "REQ-23558-7.3.3.4-001" "REQ-23558-7.3.3.5-001" "REQ-23558-7.3.3.6-001"
  "REQ-23558-7.3.3.1-001"]
def ServiceArea.covers (a : ServiceArea) (l : Location) : Bool :=
  match a.topo, a.geo with
  | none, none => true
  | t, g => t.any (·.contains l) || g.any (·.contains l)

/-- An area without restriction serves every location. -/
theorem ServiceArea.covers_unrestricted (l : Location) : ({} : ServiceArea).covers l = true := rfl

/-- A topological area covers exactly the locations in one of its cells or tracking areas. -/
theorem ServiceArea.covers_topo (t : TopoArea) (l : Location) :
    ({ topo := some t } : ServiceArea).covers l = t.contains l := by
  simp [ServiceArea.covers]

/-! ## Subscriptions with an expiration time -/

/-- Where the notifications of a subscription go: the Notification Target Address, or the EEC
triggering service when the EEC asked for application triggering instead. -/
inductive Target where
  | url (address : String)
  | trigger (ueId : String)
  deriving Repr, DecidableEq

/-- A subscription: the subscriber, what it asked for and where to notify it. -/
structure Subscription (α : Type) where
  subscriber : String
  target : Target
  filter : α
  deriving Repr, DecidableEq

/-- The subscriptions of a server, by subscription identifier. -/
abbrev Subs (α : Type) := Store (Timed (Subscription α))

namespace Subs

variable {α : Type}

/-- Create a subscription; the answer carries the identifier and may carry the expiry. -/
def subscribe (s : Subs α) (id : String) (sub : Subscription α) (expiry : Option Nat) :
    Subs α × String × Option Nat :=
  (s.put id { value := sub, expiry }, id, expiry)

/-- Update a subscription that still exists at time `now`; the server may give a new expiry. -/
def update (now : Nat) (s : Subs α) (id : String) (change : Subscription α → Subscription α)
    (expiry : Option Nat) : Option (Subs α) :=
  match (purge now s).get id with
  | none => none
  | some t => some ((purge now s).put id { value := change t.value, expiry })

/-- The subscriptions that hold at time `now`: the others are implicitly unsubscribed. -/
def current (now : Nat) (s : Subs α) : Subs α := purge now s

/-- Delete a subscription. -/
def unsubscribe (s : Subs α) (id : String) : Subs α := s.del id

/-- Every current subscription is unexpired. -/
theorem current_live (now : Nat) (s : Subs α) : ∀ e ∈ current now s, e.2.live now = true :=
  purge_live now s

/-- A subscription whose expiration time has passed without an update is no longer current. -/
theorem expired_not_current (now T : Nat) (s : Subs α) (e : String × Timed (Subscription α))
    (hT : e.2.expiry = some T) (h : T ≤ now) : e ∉ current now s :=
  FiveGLean.TS29558.purge_expired now T s e hT h

/-- A fresh subscription is current until its expiration time. -/
theorem subscribe_current (now : Nat) (s : Subs α) (id : String) (sub : Subscription α)
    (expiry : Option Nat) (h : expiry.all (now < ·) = true) :
    (id, ({ value := sub, expiry } : Timed (Subscription α))) ∈
      current now (subscribe s id sub expiry).1 :=
  List.mem_filter.mpr ⟨List.mem_cons_self, h⟩

/-- An unsubscribed identifier has no subscription. -/
theorem get_unsubscribe (s : Subs α) (id : String) : (unsubscribe s id).get id = none :=
  Store.get_del s id

end Subs

end FiveGLean.TS23558
