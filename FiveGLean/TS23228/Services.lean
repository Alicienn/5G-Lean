/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.228 clauses 4.0 to 4.2.3: services, service interaction, numbers and roaming

The service platforms an operator may offer, the service interaction information Application
Servers exchange, the handling of numbers in non-international format and the home control of
services for roaming users.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 4.0 and 4.1: scope -/

/-- The kinds of media service the IM CN subsystem converges. -/
inductive ServiceFamily where
  | voice | video | messaging | data | web
  deriving DecidableEq, Repr

/-- IP multimedia services are carried by an IETF session control protocol over the
IP-Connectivity Access Network, and the IM CN subsystem converges voice, video, messaging, data
and web technologies for wireless and wireline users. -/
structure ImsService where
  family : ServiceFamily
  sessionControl : String := "SIP"
  usesIpCan : Bool := true
  wireline : Bool := false
  deriving Repr

@[req "REQ-23228-4.0-001" "REQ-23228-4.0-002"]
def ImsService.wellFormed (s : ImsService) : Bool := s.sessionControl == "SIP" && s.usesIpCan

theorem default_service_wellFormed (f : ServiceFamily) (w : Bool) :
    ({ family := f, wireline := w } : ImsService).wellFormed = true := rfl

/-- The network elements a deployment has, some of which may be shared with the CS domain. -/
structure Deployment where
  ims : List String
  cs : List String
  deriving Repr

/-- IMS stays operational without the CS domain: removing every CS-only element keeps every IMS
element, shared ones included. -/
@[req "REQ-23228-4.1-001"]
def Deployment.withoutCs (d : Deployment) : List String :=
  d.ims

theorem ims_independent_of_cs (d : Deployment) (e : String) (h : e ∈ d.ims) :
    e ∈ d.withoutCs := h

/-! ## 4.2.1: service platforms -/

/-- The platforms that can host a service reached over ISC (or Ma). -/
inductive Platform where
  | sipAs | osaScs | imSsf
  deriving DecidableEq, Repr

/-- What an operator chooses to support. CAMEL and OSA are options of the operator: nothing
obliges it to support them, for its own subscribers or for inbound roamers. -/
structure OperatorServices where
  camel : Bool := false
  osa : Bool := false
  deriving DecidableEq, Repr

/-- Whether the operator offers access to services on the platform. The SIP Application Server
is always available; CAMEL/IN and OSA only when the operator chooses them. -/
@[req "REQ-23228-4.2.1.1-001" "REQ-23228-4.2.1.1-002" "REQ-23228-4.2.1.2-001"]
def OperatorServices.offers (o : OperatorServices) : Platform → Bool
  | .sipAs => true
  | .osaScs => o.osa
  | .imSsf => o.camel

theorem camel_optional : ({} : OperatorServices).offers .imSsf = false := rfl

theorem camel_possible : ({ camel := true } : OperatorServices).offers .imSsf = true := rfl

/-- The interface between a platform and the network behind it: OSA services go through an OSA
API between the Application Server and the network. -/
@[req "REQ-23228-4.2.1.2-002"]
def Platform.networkApi : Platform → String
  | .sipAs => "ISC"
  | .osaScs => "OSA API"
  | .imSsf => "CAP"

/-! ## 4.2.1.3: service interaction information -/

/-- A service identifier: a standardized one, or a globally unique one for a non-standardized
service. -/
@[req "REQ-23228-4.2.1.3.2-006"]
inductive ServiceId where
  | standard (number : Nat)
  | global (uri : String)
  deriving DecidableEq, Repr

/-- The service interaction information exchanged between Application Servers: the services
already performed and, optionally, those that should be avoided. -/
@[req "REQ-23228-4.2.1.3.1-001" "REQ-23228-4.2.1.3.1-002" "REQ-23228-4.2.1.3.1-003"]
structure Interaction where
  performed : List ServiceId := []
  avoid : List ServiceId := []
  deriving DecidableEq, Repr

/-- An AS that executed services records them; one whose services are harmed by a later
execution also records the services to avoid. -/
@[req "REQ-23228-4.2.1.3.2-001" "REQ-23228-4.2.1.3.2-002" "REQ-23228-4.2.1.3.2-003"]
def Interaction.afterExecution (i : Interaction) (executed harmedBy : List ServiceId) :
    Interaction :=
  { performed := i.performed ++ executed, avoid := i.avoid ++ harmedBy }

theorem afterExecution_records (i : Interaction) (e a : List ServiceId) (s : ServiceId)
    (h : s ∈ e) : s ∈ (i.afterExecution e a).performed :=
  List.mem_append_right _ h

/-- An AS receiving interaction information keeps only the identifiers it recognizes, so it
cannot misread an unknown one. -/
@[req "REQ-23228-4.2.1.3.2-005"]
def Interaction.understood (i : Interaction) (known : ServiceId → Bool) : Interaction :=
  { performed := i.performed.filter known, avoid := i.avoid.filter known }

theorem understood_ignores_unknown (i : Interaction) (known : ServiceId → Bool) (s : ServiceId)
    (h : known s = false) :
    s ∉ (i.understood known).performed ∧ s ∉ (i.understood known).avoid := by
  simp [Interaction.understood, h]

/-- Whether an AS executes a service: it may, by local policy, honour the request to avoid it. -/
@[req "REQ-23228-4.2.1.3.2-004"]
def Interaction.shouldExecute (i : Interaction) (honourAvoid : Bool) (s : ServiceId) : Bool :=
  !(honourAvoid && i.avoid.contains s)

theorem shouldExecute_without_policy (i : Interaction) (s : ServiceId) :
    i.shouldExecute false s = true := rfl

/-- Where a SIP message carrying service interaction information is being sent. -/
structure Destination where
  toUe : Bool
  trusted : Bool
  permittedBySla : Bool
  deriving DecidableEq, Repr

/-- The information is removed towards a UE (through the P-CSCF), towards an entity outside the
trust domain, and whenever a service level agreement does not allow it. -/
@[req "REQ-23228-4.2.1.3.3-001"]
def Interaction.leaving (i : Interaction) (d : Destination) : Option Interaction :=
  if d.toUe || !d.trusted || !d.permittedBySla then none else some i

theorem leaving_to_ue (i : Interaction) (d : Destination) (h : d.toUe = true) :
    i.leaving d = none := by
  simp [Interaction.leaving, h]

theorem leaving_kept_iff (i : Interaction) (d : Destination) :
    i.leaving d = some i ↔ d.toUe = false ∧ d.trusted = true ∧ d.permittedBySla = true := by
  cases d with
  | mk u t s => cases u <;> cases t <;> cases s <;> simp [Interaction.leaving]

/-! ## 4.2.2: numbers in non-international format -/

/-- How the user means a dialled number. -/
inductive DialIntent where
  | international
  | visitedPlan
  | localService
  deriving DecidableEq, Repr

/-- The Request-URI of a session request built by the UE. -/
structure RequestUri where
  number : String
  /-- The indication that the number is not in international format. -/
  localIndication : Bool
  /-- Information about the visited access network, independent of the P-CSCF's location. -/
  visitedAccess : Option String
  deriving DecidableEq, Repr

/-- The UE builds the Request-URI. A number to be read in the visited plan, and a local or
geo-local service number, carry the same indication and name the visited access network. -/
@[req "REQ-23228-4.2.2-001" "REQ-23228-4.2.2-003" "REQ-23228-4.2.2-004" "REQ-23228-4.2.2-005"]
def dial (intent : DialIntent) (number visited : String) : RequestUri :=
  match intent with
  | .international => { number, localIndication := false, visitedAccess := none }
  | _ => { number, localIndication := true, visitedAccess := some visited }

/-- The HPLMN tells a number in non-international format from the indication. -/
@[req "REQ-23228-4.2.2-002" "REQ-23228-4.2.2-006"]
def isLocalRequest (r : RequestUri) : Bool := r.localIndication

theorem isLocalRequest_dial (i : DialIntent) (n v : String) :
    isLocalRequest (dial i n v) = (i != .international) := by
  cases i <;> rfl

theorem local_names_visited (i : DialIntent) (n v : String) (h : i ≠ .international) :
    (dial i n v).visitedAccess = some v := by
  cases i <;> first | rfl | exact absurd rfl h

/-- Where a session request is processed: the P-CSCF passes it to the S-CSCF following the
origination procedures, and the address analysis and translation of a non-international
Request-URI is done by an AS in the home network. -/
inductive Hop where
  | pcscf | scscf | homeAs
  deriving DecidableEq, Repr

@[req "REQ-23228-4.2.2-007" "REQ-23228-4.2.2-008"]
def originationPath (r : RequestUri) : List Hop :=
  if isLocalRequest r then [.pcscf, .scscf, .homeAs] else [.pcscf, .scscf]

theorem local_processed_at_home_as (i : DialIntent) (n v : String) (h : i ≠ .international) :
    Hop.homeAs ∈ originationPath (dial i n v) := by
  cases i
  · exact absurd rfl h
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The AS identifies the visited access network from the SIP signalling, else from the HSS
over Sh. -/
@[req "REQ-23228-4.2.2-009"]
def visitedNetworkAtAs (r : RequestUri) (fromSh : Option String) : Option String :=
  r.visitedAccess.or fromSh

/-- A request carries enough to route: either a number in international format, or the
indication together with the visited access network. -/
@[req "REQ-23228-4.2.2-011"]
def routable (r : RequestUri) : Bool := !r.localIndication || r.visitedAccess.isSome

theorem dial_routable (i : DialIntent) (n v : String) : routable (dial i n v) = true := by
  cases i <;> rfl

/-! ## 4.2.3: roaming users -/

/-- A network, identified by its domain. -/
abbrev Domain := String

/-- The placement of the two CSCFs that serve a registration. -/
structure Serving where
  home : Domain
  visiting : Domain
  pcscf : Domain
  scscf : Domain
  deriving Repr

/-- Service control of home subscribed services is in the home network: the S-CSCF is there,
and a P-CSCF is present whether or not the user roams. -/
@[req "REQ-23228-4.2.3-001" "REQ-23228-4.2.3-004"]
def serve (home visiting pcscf : Domain) : Serving :=
  { home, visiting, pcscf, scscf := home }

theorem scscf_in_home (h v p : Domain) : (serve h v p).scscf = (serve h v p).home := rfl

/-- The P-CSCF passes session control to the S-CSCF, which invokes the service logic. -/
@[req "REQ-23228-4.2.3-002" "REQ-23228-4.2.3-003"]
def controlPath (s : Serving) : List (Domain × Hop) :=
  [(s.pcscf, .pcscf), (s.scscf, .scscf), (s.home, .homeAs)]

theorem services_invoked_at_home (h v p : Domain) :
    ∀ x ∈ controlPath (serve h v p), x.2 ≠ .pcscf → x.1 = h := by
  intro x hx hne
  simp only [controlPath, serve, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact absurd rfl hne
  · rfl
  · rfl

/-- Each UE of a user registering may get its own P-CSCF. -/
@[req "REQ-23228-4.2.3-006"]
def assignPcscf (pool : List String) (ue : Nat) : Option String :=
  pool[ue % pool.length]?

theorem assignPcscf_distinct (pool : List String) (h : pool.Nodup) (i j : Nat)
    (hi : i < pool.length) (hj : j < pool.length) (hij : i ≠ j) :
    assignPcscf pool i ≠ assignPcscf pool j := by
  simp only [assignPcscf, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj,
    List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, ne_eq, Option.some.injEq]
  exact fun e => hij ((List.Nodup.getElem_inj h).1 e)

/-- Functions that additional border elements provide (clause 4.14 and Annex I). -/
@[req "REQ-23228-4.2.3-007"]
inductive BorderFunction where
  | topologyHiding | screening | interworking | charging
  deriving DecidableEq, Repr

end FiveGLean.TS23228
