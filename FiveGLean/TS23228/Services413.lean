/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Entities

/-!
# TS 23.228 clauses 4.13 and 4.14: IMS Communication Service and application identifiers

The IMS Communication Service Identifier (ICSI): who sets it, who validates and asserts it, what
it drives (filter criteria, charging, policy, UE selection) and the interfaces that carry it.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-- An identifier of an IMS communication service: a single name, standardized or specific to an
operator or enterprise. It identifies a service and nothing else, so the service is told apart by
its identifier alone. -/
@[req "REQ-23228-4.13.2-001" "REQ-23228-4.13.2-009" "REQ-23228-4.13.2-014"]
structure Icsi where
  name : String
  deriving DecidableEq, Repr

/-- A request as far as communication services are concerned. -/
structure ServiceRequest where
  method : String
  /-- The requested identifiers; more than one can be carried. -/
  requested : List Icsi := []
  /-- Services also supported by the originator. -/
  supported : List Icsi := []
  /-- Identifiers that a network node has validated. -/
  asserted : Option Icsi := none
  deriving DecidableEq, Repr

/-- The originator puts one requested identifier into the request that starts a dialog or a
standalone transaction, without any user interaction; it may add the supported ones. A UE or
AS can set it, in REGISTER as in INVITE. -/
@[req "REQ-23228-4.13.2-002" "REQ-23228-4.13.2-004" "REQ-23228-4.13.2-024"
  "REQ-23228-4.13.2-025"]
def originate (method : String) (service : Option Icsi) (also : List Icsi) : ServiceRequest :=
  { method, requested := service.toList, supported := also }

theorem one_requested (m : String) (s : Icsi) (l : List Icsi) :
    (originate m (some s) l).requested = [s] := rfl

theorem supported_included (m : String) (s : Option Icsi) (l : List Icsi) :
    (originate m s l).supported = l := rfl

/-- The network accepts several requested identifiers but acts on one. -/
@[req "REQ-23228-4.13.2-026" "REQ-23228-4.13.2-027" "REQ-23228-4.13.2-036"
  "REQ-23228-4.13.2-037"]
def ServiceRequest.actedOn (r : ServiceRequest) : Option Icsi := r.requested.head?

theorem acted_on_is_requested (r : ServiceRequest) (i : Icsi) (h : r.actedOn = some i) :
    i ∈ r.requested :=
  List.mem_of_head? h

/-- The operator's knowledge of the services: the syntax an identifier must have and who may use
it. -/
structure ServicePolicy where
  syntaxOk : Icsi → Bool
  authorized : String → Icsi → Bool
  /-- The service assumed when a request carries no identifier. -/
  default? : Option Icsi := none

/-- The S-CSCF or an AS validates the identifier of a request: syntax and authorization of the
subscriber to use the service. It then marks it as asserted. -/
@[req "REQ-23228-4.13.2-005" "REQ-23228-4.13.2-006" "REQ-23228-4.13.2-007"
  "REQ-23228-4.13.2-017"]
def validate (p : ServicePolicy) (user : String) (r : ServiceRequest) : Option ServiceRequest :=
  match r.actedOn with
  | none => some { r with asserted := none }
  | some i =>
    if p.syntaxOk i && p.authorized user i then some { r with asserted := some i } else none

theorem asserted_is_authorized (p : ServicePolicy) (u : String) (r r' : ServiceRequest) (i : Icsi)
    (h : validate p u r = some r') (ha : r'.asserted = some i) :
    p.syntaxOk i = true ∧ p.authorized u i = true := by
  unfold validate at h
  split at h
  · obtain rfl := Option.some.inj h
    exact absurd ha (by simp)
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj ha
      exact hc
    · exact absurd h (by simp)

/-- A response carries the identifier with the fact that it is asserted. -/
@[req "REQ-23228-4.13.2-008"]
def responseIdentifier (r : ServiceRequest) : Option (Icsi × Bool) :=
  r.asserted.map fun i => (i, true)

/-- Without an identifier the network may assume one, and otherwise applies operator policy; the
request is then still served. -/
@[req "REQ-23228-4.13.2-022" "REQ-23228-4.13.2-035" "REQ-23228-4.13.2-021"]
def effectiveService (p : ServicePolicy) (r : ServiceRequest) : Option Icsi :=
  r.actedOn.or p.default?

theorem explicit_wins (p : ServicePolicy) (r : ServiceRequest) (i : Icsi)
    (h : r.actedOn = some i) : effectiveService p r = some i := by
  simp [effectiveService, h]

/-- The identifier selects the Application Server through the initial filter criteria, and the UE
application that handles a received request. -/
@[req "REQ-23228-4.13.2-010" "REQ-23228-4.13.2-011"]
def routeByIcsi (table : List (Icsi × String)) (r : ServiceRequest) : Option String :=
  r.actedOn.bind fun i => table.lookup i

/-- A UE states its service capabilities with identifiers at registration, and the network tells
the UE the services it offers in the same form. -/
@[req "REQ-23228-4.13.2-012" "REQ-23228-4.13.2-013"]
def commonServices (ue network : List Icsi) : List Icsi := ue.filter network.contains

theorem common_offered_by_both (a b : List Icsi) (i : Icsi) (h : i ∈ commonServices a b) :
    i ∈ a ∧ i ∈ b := by
  have := List.mem_filter.1 h
  exact ⟨this.1, List.contains_iff_mem.1 this.2⟩

/-- With several UEs registered for an identity, the identifier selects those able to serve the
request. A UE that did not declare any identifier is not excluded. -/
@[req "REQ-23228-4.13.2-018"]
def selectUes (ues : List (String × List Icsi)) (wanted : Option Icsi) : List String :=
  (ues.filter fun u => u.2.isEmpty || wanted.all u.2.contains).map (·.1)

theorem undeclared_ue_kept (ues : List (String × List Icsi)) (w : Option Icsi) (n : String)
    (h : (n, []) ∈ ues) : n ∈ selectUes ues w :=
  List.mem_map.2 ⟨(n, []), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩

/-- A node that does not know the identifier forwards the request unchanged, so identifiers do
not reduce interoperability with networks and UEs unaware of them, nor restrict SIP. -/
@[req "REQ-23228-4.13.2-019" "REQ-23228-4.13.2-020" "REQ-23228-4.13.2-023"
  "REQ-23228-4.13.2-029"]
def unawareForward (r : ServiceRequest) : ServiceRequest := r

theorem unaware_transparent (r : ServiceRequest) : unawareForward r = r := rfl

/-- The identifier feeds offline and online charging records and the policy and charging control
rules; a roaming partner can be given the asserted identifier for service aware charging. -/
@[req "REQ-23228-4.13.2-015" "REQ-23228-4.13.2-016" "REQ-23228-4.13.2-028"]
structure ServiceRecord where
  callDetail : Option Icsi
  pccInput : Option Icsi
  toVplmn : Option Icsi
  deriving DecidableEq, Repr

def record (r : ServiceRequest) (roaming : Bool) : ServiceRecord :=
  { callDetail := r.asserted, pccInput := r.asserted,
    toVplmn := if roaming then r.asserted else none }

/-- The interfaces on which the identifier and the application reference are carried. -/
@[req "REQ-23228-4.13.2-030" "REQ-23228-4.13.2-031" "REQ-23228-4.13.2-032"
  "REQ-23228-4.13.2-033"]
def icsiInterfaces : List String :=
  ["ISC", "Gm", "Ma", "Mi", "Mj", "Mk", "Mw", "Mg", "Mr", "Mr'", "Cx", "Dx", "Rx", "N5", "Rf",
    "Ro"]

@[req "REQ-23228-4.13.2-034" "REQ-23228-4.13.3-001" "REQ-23228-4.13.3-002"]
def applicationReferenceInterfaces : List String :=
  icsiInterfaces.filter fun i => !["Cx", "Dx"].contains i

theorem application_reference_subset (i : String) (h : i ∈ applicationReferenceInterfaces) :
    i ∈ icsiInterfaces :=
  (List.mem_filter.1 h).1

/-- The application reference identifies an application and can be registered. -/
@[req "REQ-23228-4.13.3-003" "REQ-23228-4.13.2-003"]
structure ApplicationReference where
  name : String
  deriving DecidableEq, Repr

def registerIari (registered : List ApplicationReference) (a : ApplicationReference) :
    List ApplicationReference :=
  if registered.contains a then registered else registered ++ [a]

theorem iari_registered (l : List ApplicationReference) (a : ApplicationReference) :
    a ∈ registerIari l a := by
  unfold registerIari
  split
  · rename_i h
    exact List.contains_iff_mem.1 h
  · exact List.mem_append_right _ List.mem_cons_self

/-- The IBCF applies border control, and may route in transit, as configured. -/
@[req "REQ-23228-4.14-002"]
def ibcfTransit (configured localDestination : Bool) : Bool := configured && !localDestination

end FiveGLean.TS23228
