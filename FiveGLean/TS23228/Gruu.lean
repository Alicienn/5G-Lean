/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Identity

/-!
# TS 23.228 clauses 4.3.3.2, 4.3.3.5 and 4.6.3: Globally Routable User Agent URIs

The S-CSCF as a GRUU registrar. A GRUU is modelled by its contents rather than its wire form: a
P-GRUU carries the Public User Identity and instance ID; a T-GRUU additionally carries the
registration number that produced it.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-- A GRUU as the registrar builds it (RFC 5627). -/
inductive Gruu where
  | pub (identity : PublicId) (instanceId : String)
  | temp (identity : PublicId) (instanceId : String) (serial : Nat)
  deriving DecidableEq, Repr

/-- The Public User Identity is derived directly from a P-GRUU. -/
@[req "REQ-23228-4.3.3.2-033"]
def Gruu.identity : Gruu → PublicId
  | .pub i _ => i
  | .temp i _ _ => i

/-- The same pair (identity, instance) always gives the same P-GRUU. -/
@[req "REQ-23228-4.3.3.2-031"]
def pGruu (i : PublicId) (inst : String) : Gruu := .pub i inst

theorem pGruu_identity (i : PublicId) (n : String) : (pGruu i n).identity = i := rfl

/-- One registration of a UE instance: the identity, the instance ID, the contact and the current
temporary GRUUs. -/
structure GruuBinding where
  identity : PublicId
  instanceId : String
  contact : String
  tGruus : List Gruu := []
  deriving DecidableEq, Repr

/-- The registrar: its bindings and the number of the next registration. -/
structure Registrar where
  bindings : List GruuBinding := []
  serial : Nat := 0
  deriving Repr

/-- Whether a binding belongs to the identity and instance. -/
def GruuBinding.is (b : GruuBinding) (i : PublicId) (inst : String) : Bool :=
  b.identity == i && b.instanceId == inst

/-- The temporary GRUUs are retained from earlier registrations or replaced; with `keep = false`
the old ones are dropped. -/
@[req "REQ-23228-4.3.3.5-002"]
def renewTemps (old : List Gruu) (new : Gruu) (keep : Bool) : List Gruu :=
  if keep then old ++ [new] else [new]

theorem renewTemps_has_new (o : List Gruu) (n : Gruu) (k : Bool) : n ∈ renewTemps o n k := by
  cases k <;> simp [renewTemps]

/-- A registration with an instance ID and GRUU support: the P-GRUU of the pair and a new, unique
T-GRUU are assigned, at every registration and re-registration. -/
@[req "REQ-23228-4.6.3-002" "REQ-23228-4.3.3.2-032" "REQ-23228-4.3.3.2-023"]
def Registrar.register (r : Registrar) (i : PublicId) (inst contact : String) (keep : Bool) :
    Registrar × Gruu × Gruu :=
  let t := Gruu.temp i inst r.serial
  let old := (r.bindings.find? (·.is i inst)).elim [] (·.tGruus)
  let b : GruuBinding := { identity := i, instanceId := inst, contact,
                           tGruus := renewTemps old t keep }
  ({ bindings := r.bindings.filter (fun x => !x.is i inst) ++ [b], serial := r.serial + 1 },
    pGruu i inst, t)

theorem register_pgruu_stable (r : Registrar) (i : PublicId) (n c c' : String) (k k' : Bool) :
    ((r.register i n c k).1.register i n c' k').2.1 = (r.register i n c k).2.1 := rfl

theorem register_tgruu_fresh (r : Registrar) (i : PublicId) (n c c' : String) (k k' : Bool) :
    ((r.register i n c k).1.register i n c' k').2.2 ≠ (r.register i n c k).2.2 := by
  simp [Registrar.register]

/-- Registering an identity with GRUU support also produces GRUUs for every other identity of its
implicit registration set, and the UE is told all of them. -/
@[req "REQ-23228-4.3.3.2-027" "REQ-23228-4.3.3.2-028" "REQ-23228-4.3.3.2-029"]
def Registrar.registerSet (r : Registrar) (ids : List PublicId) (inst contact : String) :
    Registrar × List (PublicId × Gruu × Gruu) :=
  ids.foldl (fun acc i =>
    let (r', p, t) := acc.1.register i inst contact true
    (r', acc.2 ++ [(i, p, t)])) (r, [])

theorem registerSet_answers_all (inst c : String) :
    ∀ (ids : List PublicId) (acc : Registrar × List (PublicId × Gruu × Gruu)),
      (ids.foldl (fun acc i =>
        let (r', p, t) := acc.1.register i inst c true
        (r', acc.2 ++ [(i, p, t)])) acc).2.map (·.1) = acc.2.map (·.1) ++ ids := by
  intro ids
  induction ids with
  | nil => intro acc; simp
  | cons i ids ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    simp [Registrar.register]

/-- The S-CSCF returns the GRUU set of every currently registered instance, and notifies it to
the subscribers of the registration state. -/
@[req "REQ-23228-4.6.3-003" "REQ-23228-4.6.3-004"]
def Registrar.gruuSet (r : Registrar) (i : PublicId) : List (String × Gruu × List Gruu) :=
  (r.bindings.filter (·.identity == i)).map fun b =>
    (b.instanceId, pGruu i b.instanceId, b.tGruus)

/-- A request addressed to a GRUU reaches the one UE instance that registered it. -/
@[req "REQ-23228-4.3.3.2-036" "REQ-23228-4.3.3.2-037" "REQ-23228-4.3.3.2-039"]
def Registrar.route (r : Registrar) : Gruu → Option String
  | .pub i inst => (r.bindings.find? (·.is i inst)).map (·.contact)
  | g@(.temp i inst _) =>
    (r.bindings.find? (fun b => b.is i inst && b.tGruus.contains g)).map (·.contact)

theorem register_pgruu_routes (r : Registrar) (i : PublicId) (n c : String) (k : Bool) :
    (r.register i n c k).1.route (pGruu i n) = some c := by
  have h : ∀ x ∈ r.bindings.filter (fun x => !x.is i n), ¬ (x.is i n) = true := by
    intro x hx
    simpa using (List.mem_filter.1 hx).2
  have hn : (r.bindings.filter (fun x => !x.is i n)).find? (·.is i n) = none :=
    List.find?_eq_none.2 h
  have hs : ∀ l, (GruuBinding.mk i n c l).is i n = true := by
    intro l
    simp [GruuBinding.is]
  simp only [Registrar.register, pGruu, Registrar.route, List.find?_append, hn, Option.none_or,
    List.find?_cons, hs, Option.map_some]

/-- A request whose Contact claims to be a GRUU is refused when it does not meet the
requirements or no registration matches it; otherwise the identity derived from it must be the
initiator's or an associated one. -/
@[req "REQ-23228-4.3.3.2-034" "REQ-23228-4.3.3.2-035"]
def Registrar.acceptContactGruu (r : Registrar) (claimsGruu : Bool) (g : Gruu)
    (associated : List PublicId) : Bool :=
  !claimsGruu || ((r.route g).isSome && associated.contains g.identity)

theorem unregistered_gruu_refused (r : Registrar) (g : Gruu) (a : List PublicId)
    (h : r.route g = none) : r.acceptContactGruu true g a = false := by
  simp [Registrar.acceptContactGruu, h]

/-- What a UE that supports GRUUs does with them. -/
structure GruuUe where
  supports : Bool := true
  /-- The instance ID, one per UE whatever the access network. -/
  instanceId : String
  deriving DecidableEq, Repr

/-- The instance ID sent in a registration is the same over every access network, and a function
registering for the UE uses the UE's own. -/
@[req "REQ-23228-4.3.3.2-025" "REQ-23228-4.3.3.2-026"]
def GruuUe.instanceFor (u : GruuUe) (_accessNetwork : String) : String := u.instanceId

theorem instance_independent_of_access (u : GruuUe) (a b : String) :
    u.instanceFor a = u.instanceFor b := rfl

/-- The GRUU indication of a registration for one identity. A UE engaged in services that must
address it among UEs sharing the identity supports GRUU. -/
@[req "REQ-23228-4.3.3.2-022" "REQ-23228-4.3.3.2-024"]
def GruuUe.indicates (u : GruuUe) (i : PublicId) : Option (PublicId × String) :=
  if u.supports then some (i, u.instanceId) else none

/-- A GRUU-capable UE tells a GRUU apart from a Public User Identity. -/
@[req "REQ-23228-4.3.3.2-038"]
inductive Address where
  | identity (i : PublicId)
  | gruu (g : Gruu)
  deriving DecidableEq, Repr

/-- A GRUU peer is used only when both ends support GRUU; otherwise the identity is used, so
UEs and networks without GRUU are not affected. -/
@[req "REQ-23228-4.3.3.2-040" "REQ-23228-4.3.3.2-041" "REQ-23228-4.3.3.2-042"]
def addressFor (localSupports peerSupports : Bool) (i : PublicId) (g : Gruu) : Address :=
  if localSupports && peerSupports then .gruu g else .identity i

theorem no_gruu_without_support (p : Bool) (i : PublicId) (g : Gruu) :
    addressFor false p i g = .identity i := rfl

/-- Filter criteria match the identity part of a GRUU, and can tell whether a Request-URI is a
GRUU to select Application Servers only for GRUUs. -/
@[req "REQ-23228-4.3.3.2-043" "REQ-23228-4.3.3.2-044"]
def ifcMatches (wantedIdentity : PublicId) (gruuOnly : Bool) : Address → Bool
  | .identity i => !gruuOnly && i == wantedIdentity
  | .gruu g => g.identity == wantedIdentity

theorem ifc_matches_gruu_identity (i : PublicId) (n : String) (b : Bool) :
    ifcMatches i b (.gruu (pGruu i n)) = true := by
  simp [ifcMatches, Gruu.identity, pGruu]

/-- Terminating services also apply to a GRUU of a currently unregistered subscriber, and the same
privacy level applies with or without GRUU. -/
@[req "REQ-23228-4.3.3.2-045" "REQ-23228-4.3.3.2-046"]
def terminatingServices (services : PublicId → List String) : Address → List String
  | .identity i => services i
  | .gruu g => services g.identity

/-- The IMS network generates GRUUs for any UE registered with a valid SIP URI. -/
@[req "REQ-23228-4.3.3.2-054" "REQ-23228-4.3.3.2-020" "REQ-23228-4.3.3.2-021"]
def gruusFor (i : PublicId) (inst : String) (serial : Nat) : Option (Gruu × Gruu) :=
  if i.scheme == .sip then some (pGruu i inst, .temp i inst serial) else none

/-- A UE has one or more GRUUs per identity, and the registrations of all of them go to the
S-CSCF of the identity. -/
@[req "REQ-23228-4.3.3.5-001" "REQ-23228-4.3.3.2-030"]
def scscfOfGruu (assigned : PublicId → String) (g : Gruu) : String := assigned g.identity

theorem all_gruus_same_scscf (a : PublicId → String) (i : PublicId) (n : String) (k : Nat) :
    scscfOfGruu a (pGruu i n) = scscfOfGruu a (.temp i n k) := rfl

end FiveGLean.TS23228
