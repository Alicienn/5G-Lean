/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36423.EnDc.Interface
import FiveGLean.TS36423.EnDc.MeNB
import FiveGLean.TS36423.EnDc.SgNB

/-!
# Non UE-associated EN-DC procedures (TS 36.423 clauses 8.7.14, 8.7.17, 8.7.18 and 8.7.24)

Partial reset of EN-DC, gNB status indication, EN-DC configuration transfer and UE radio
capability ID mapping.
-/

namespace FiveGLean.TS36423.EnDc

/-! ## Partial reset -/

/-- One UE association listed in `PARTIAL RESET REQUIRED`. -/
structure ResetItem where
  sgnbUeId : Option Nat := none
  /-- `MeNB UE S1AP ID`. -/
  s1apId : Option Nat := none
  deriving DecidableEq, Repr

/-- The UE associations a node holds, with their state. -/
structure EndcUe (σ : Type) where
  sgnbUeId : Option Nat := none
  s1apId : Nat
  ue : σ

/-- Whether an item designates a UE association: by the SgNB UE X2AP ID, when included, or the
MeNB UE S1AP ID. -/
@[req "REQ-36423-8.7.14.2-005"]
def ResetItem.designates {σ : Type} (i : ResetItem) (u : EndcUe σ) : Bool :=
  (i.sgnbUeId.isSome && i.sgnbUeId == u.sgnbUeId) || i.s1apId == some u.s1apId

/-- The item the initiating node lists for a UE: with the SgNB UE X2AP ID once allocated. -/
@[req "REQ-36423-8.7.14.2-004"]
def resetItem {σ : Type} (u : EndcUe σ) : ResetItem :=
  { sgnbUeId := u.sgnbUeId, s1apId := some u.s1apId }

theorem resetItem_designates {σ : Type} (u : EndcUe σ) : (resetItem u).designates u = true := by
  simp [resetItem, ResetItem.designates]

/-- Whether any item of the request designates the UE association. -/
def listed {σ : Type} (items : List ResetItem) (u : EndcUe σ) : Bool :=
  items.any (·.designates u)

/-- The en-gNB releases the listed UEs, with their contexts and pending procedures. -/
@[req "REQ-36423-8.7.14.2-001" "REQ-36423-8.7.14.2-010"]
def snPartialReset (items : List ResetItem) (ues : List (EndcUe SnUe)) : List (EndcUe SnUe) :=
  ues.filter (fun u => !listed items u)

/-- What the MeNB keeps of a UE that it reconfigures for MN terminated MCG bearers. -/
def withoutSn (s : MnUe) : MnUe := { handover := s.handover, location := s.location }

/-- The MeNB either releases a listed UE or reconfigures it for MN terminated MCG bearers. -/
@[req "REQ-36423-8.7.14.2-002"]
def mnPartialReset (release : EndcUe MnUe → Bool) (items : List ResetItem)
    (ues : List (EndcUe MnUe)) : List (EndcUe MnUe) :=
  ues.filterMap (fun u =>
    if listed items u then
      if release u then none else some { u with sgnbUeId := none, ue := withoutSn u.ue }
    else some u)

/-- A UE that survives the reset at the en-gNB was not listed. -/
theorem mem_snPartialReset (items : List ResetItem) (ues : List (EndcUe SnUe))
    (u : EndcUe SnUe) : u ∈ snPartialReset items ues ↔ u ∈ ues ∧ listed items u = false := by
  simp [snPartialReset, List.mem_filter]

/-- After the reset the MeNB has no SN for any listed UE that remains. -/
theorem mnPartialReset_no_sn (release : EndcUe MnUe → Bool) (items : List ResetItem)
    (ues : List (EndcUe MnUe)) (v : EndcUe MnUe) (h : v ∈ mnPartialReset release items ues) :
    (v ∈ ues ∧ listed items v = false) ∨ (v.sgnbUeId = none ∧ v.ue.added = false) := by
  obtain ⟨u, hu, hv⟩ := List.mem_filterMap.mp h
  split at hv
  · split at hv
    · cases hv
    · cases hv
      exact Or.inr ⟨rfl, rfl⟩
  · rename_i hl
    cases hv
    exact Or.inl ⟨hu, by simpa using hl⟩

/-- `PARTIAL RESET CONFIRM` has the list of the request, in the same order, including unknown
UE associations. -/
@[req "REQ-36423-8.7.14.2-006" "REQ-36423-8.7.14.2-007" "REQ-36423-8.7.14.2-008"
  "REQ-36423-8.7.14.2-003"]
def partialResetConfirm (items : List ResetItem) : List ResetItem := items

theorem partialResetConfirm_order (items : List ResetItem) (n : Nat) :
    (partialResetConfirm items)[n]? = items[n]? := rfl

/-! ## gNB status indication -/

/-- The eNB's overload flag after a `GNB STATUS INDICATION` with `gNB Overload Information`
`overloaded`. -/
@[req "REQ-36423-8.7.17.2-001"]
def overloadStep (_reducing overloaded : Bool) : Bool := overloaded

/-- The eNB keeps reducing load until an indication says "not-overloaded". -/
theorem overload_persists (l : List Bool) (h : ∀ x ∈ l, x = true) :
    l.foldl overloadStep true = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = true := h x (List.mem_cons_self ..)
    simp only [List.foldl_cons, overloadStep, hx]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A "not-overloaded" indication ends the reduction. -/
theorem overload_ends (l : List Bool) (s : Bool) : (l ++ [false]).foldl overloadStep s = false := by
  simp [List.foldl_append, overloadStep]

/-! ## EN-DC configuration transfer -/

/-- The `X2 TNL Configuration Info` of an eNB. -/
structure EnbTnlInfo where
  gtpAddresses : List Nat := []
  ipsecAddress : Option Nat := none
  deriving DecidableEq, Repr

/-- The `EN-DC SON Configuration Transfer` IE as the en-gNB receives it. -/
structure SonTransfer where
  sourceEnb : Nat
  /-- The `SON Information Request` is present. -/
  requestsInformation : Bool := false
  tnlInfo : Option EnbTnlInfo := none
  deriving DecidableEq, Repr

/-- The eNB to which the en-gNB transfers the requested information back, if it does. -/
@[req "REQ-36423-8.7.18.2-001"]
def transferBack (answers : Bool) (t : SonTransfer) : Option Nat :=
  if t.requestsInformation && answers then some t.sourceEnb else none

/-- The addresses the en-gNB adds to its access control list, when it has one. -/
@[req "REQ-36423-8.7.18.2-002"]
def aclAddresses (acl : Bool) (t : SonTransfer) : List Nat :=
  match t.tnlInfo with
  | some i => if acl then i.gtpAddresses ++ i.ipsecAddress.toList else []
  | none => []

/-- The IPsec tunnel end point used toward the eNB: the en-gNB's own tunnel in a star topology,
whatever address was received. -/
@[req "REQ-36423-8.7.18.2-003"]
def ipsecEndpoint (starTunnel : Option Nat) (received : Option Nat) : Option Nat :=
  starTunnel.or received

theorem ipsecEndpoint_star (t : Nat) (x y : Option Nat) :
    ipsecEndpoint (some t) x = ipsecEndpoint (some t) y := rfl

/-! ## UE radio capability ID mapping -/

/-- The eNB's answer to `UE RADIO CAPABILITY ID MAPPING REQUEST`: the capability information
that maps to the ID. -/
@[req "REQ-36423-8.7.24.2-001"]
def capabilityMapping (table : List (Nat × Nat)) (id : Nat) : Option Nat :=
  table.lookup id

end FiveGLean.TS36423.EnDc
