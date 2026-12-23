/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.273 clause 6.17: Positioning Reference Units (PRU)

PRU association, update, disassociation and the use of PRUs to locate a target UE.

Main properties: `reject_without_subscription` (a UE without PRU subscription is never
accepted), `disassociated_not_selected` (a disassociated PRU is never used to locate a UE),
`selected_on` (only PRUs that are switched on are used).
-/

namespace FiveGLean.TS23273.Pru

open FiveGLean.Spec

/-- A PRU known at its serving LMF. -/
structure PruRecord where
  supi : String
  tai : Nat
  cell : Nat
  on : Bool := true
  stationary : Bool := false
  location : Option (Int × Int) := none
  verified : Bool := false
  deriving DecidableEq, Repr

/-- The state of a serving LMF for its PRUs. -/
structure Lmf where
  prus : List PruRecord := []

/-- The request of a PRU: the reason, capability, location and ON/OFF state, and what the
AMF verified from the subscription. -/
structure Request where
  pru : PruRecord
  /-- The PRU is in its home PLMN. -/
  inHplmn : Bool
  /-- The subscription, as checked by the AMF, says the UE may be a PRU. -/
  subscribed : Bool
  initial : Bool
  deriving Repr

/-- The answer of the serving LMF. -/
inductive Answer where
  | accept (correlationId : Nat)
  | reject (newRoutingId : Option Nat)
  deriving DecidableEq, Repr

/-- The PRU performs the association only in its home PLMN. -/
@[req "REQ-23273-6.17.1-001" "REQ-23273-6.17.1-002"]
def mayAssociate (r : Request) : Bool := r.inHplmn

/-- A routing identifier configured in the PRU names the serving LMF; the AMF may override
it by the criteria of clause 5.1. -/
@[req "REQ-23273-6.17.1-003" "REQ-23273-6.17.1-004"]
def servingLmfId (configured amfOverride : Option Nat) (bySelection : Nat) : Nat :=
  amfOverride.getD (configured.getD bySelection)

/-- The serving LMF accepts only subscribed PRUs that it can serve; otherwise it rejects,
with the routing identifier of another LMF when the request comes from a PRU. -/
@[req "REQ-23273-6.17.1-006"]
def associate (l : Lmf) (r : Request) (canServe : Bool) (other : Option Nat) (id : Nat) :
    Lmf × Answer :=
  if r.subscribed && canServe && mayAssociate r then
    ({ l with prus := r.pru :: l.prus.filter (·.supi != r.pru.supi) }, .accept id)
  else (l, .reject (if r.subscribed then other else none))

/-- A UE without subscription as PRU is rejected, without any new routing identifier, and the
LMF keeps nothing about it. -/
@[req "REQ-23273-6.17.1-006"]
theorem reject_without_subscription (l : Lmf) (r : Request) (b : Bool) (o : Option Nat)
    (id : Nat) (h : r.subscribed = false) : associate l r b o id = (l, .reject none) := by
  simp [associate, h]

/-- The update conditions the accept gives: a periodic timer and the changes that trigger an
update. -/
@[req "REQ-23273-6.17.1-005"]
structure UpdateConditions where
  periodicTimer : Option Nat := none
  onLocationChange : Bool := false
  onTaiChange : Bool := false
  onAmfChange : Bool := false
  onStateChange : Bool := false
  deriving DecidableEq, Repr

/-- Whether an update is due. -/
def UpdateConditions.due (c : UpdateConditions) (elapsed : Nat)
    (moved newTai newAmf stateChanged : Bool) : Bool :=
  c.periodicTimer.any (fun t => decide (t ≤ elapsed)) || (c.onLocationChange && moved) ||
    (c.onTaiChange && newTai) || (c.onAmfChange && newAmf) || (c.onStateChange && stateChanged)

/-- After success the LMF may verify or refine the location; for a state change only, it may
keep the previous verified location as valid. -/
@[req "REQ-23273-6.17.1-007" "REQ-23273-6.17.1-008"]
def afterUpdate (old new_ : PruRecord) (stateChangeOnly : Bool) (measured : Option (Int × Int)) :
    PruRecord :=
  if stateChangeOnly then { new_ with location := old.location, verified := old.verified }
  else match measured with
    | some p => { new_ with location := some p, verified := true }
    | none => { new_ with verified := false }

/-- A state change only keeps the verified location. -/
theorem state_change_keeps_location (o n : PruRecord) (m : Option (Int × Int)) :
    (afterUpdate o n true m).location = o.location ∧
      (afterUpdate o n true m).verified = o.verified := by
  simp [afterUpdate]

/-- For a stationary PRU, a new or changed association may be reported to the NRF with the
tracking area. -/
@[req "REQ-23273-6.17.1-009"]
def nrfUpdate (initial changed stationary : Bool) (tai : Nat) : Option Nat :=
  if (initial || changed) && stationary then some tai else none

/-- A rejected PRU may associate with the new serving LMF when a routing identifier was
given. -/
@[req "REQ-23273-6.17.1-010"]
def retryAt : Answer → Option Nat
  | .reject (some id) => some id
  | _ => none

/-! ## Disassociation (6.17.2, 6.17.3) -/

/-- The LMF removes a PRU, possibly to move it to another serving LMF before maintenance,
removal or replacement; the request may carry the new routing identifier. -/
@[req "REQ-23273-6.17.2-001" "REQ-23273-6.17.2-002"]
def disassociateByLmf (l : Lmf) (supi : String) (newId : Option Nat) : Lmf × Option Nat :=
  ({ l with prus := l.prus.filter (·.supi != supi) }, newId)

/-- A PRU given a new routing identifier may associate with that LMF. -/
@[req "REQ-23273-6.17.2-003"]
def follow (newId : Option Nat) : Option Nat := newId

/-- The PRU may also disassociate, before becoming unavailable or moving to another LMF. -/
@[req "REQ-23273-6.17.3-001"]
def disassociateByPru (l : Lmf) (supi : String) : Lmf :=
  { l with prus := l.prus.filter (·.supi != supi) }

/-! ## Locating a target UE with PRUs (6.17.4) -/

/-- The PRUs that the serving LMF of the target selects: switched on, and near the cell of the
target. -/
@[req "REQ-23273-6.17.4-006"]
def select (l : Lmf) (near : Nat → Bool) : List PruRecord :=
  l.prus.filter (fun p => p.on && near p.cell)

/-- Only switched on PRUs are used. -/
theorem selected_on (l : Lmf) (f : Nat → Bool) (p : PruRecord) (h : p ∈ select l f) :
    p.on = true ∧ p ∈ l.prus := by
  simp [select] at h
  exact ⟨h.2.1, h.1⟩

/-- A disassociated PRU is never selected. -/
theorem disassociated_not_selected (l : Lmf) (s : String) (f : Nat → Bool) (p : PruRecord)
    (h : p ∈ select (disassociateByPru l s) f) : p.supi ≠ s := by
  have h2 := (selected_on _ _ _ h).2
  simp [disassociateByPru] at h2
  exact h2.2

/-- The kinds of location request that trigger the use of PRUs. -/
@[req "REQ-23273-6.17.4-003" "REQ-23273-6.17.4-004"]
inductive Trigger where
  | determineLocation (kind : String)
  | eventReport
  deriving DecidableEq, Repr

/-- The serving LMF and other PRU serving LMFs may first locate the PRUs themselves, then the
target, from the UE and the RAN; it may also get an initial estimate. -/
@[req "REQ-23273-6.17.4-001" "REQ-23273-6.17.4-002" "REQ-23273-6.17.4-005"]
structure Measurements where
  prus : List (String × (Int × Int)) := []
  ranOnly : Bool := false
  target : Option (Int × Int) := none
  deriving Repr

/-- The serving LMF may discover other PRU serving LMFs through the NRF and ask them for
measurements. -/
@[req "REQ-23273-6.17.4-007" "REQ-23273-6.17.4-008"]
def otherLmfs (discover : Bool) (area : Nat) (nrf : Nat → List String) : List String :=
  if discover then nrf area else []

/-- Without discovery, no other LMF is asked. -/
theorem no_discovery_no_request (a : Nat) (f : Nat → List String) :
    otherLmfs false a f = [] := rfl

end FiveGLean.TS23273.Pru
