/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Services

/-!
# TS 23.228 clause 4.2.4: the IMS Service Control interface

The S-CSCF applies filter criteria to initial requests, visits the Application Servers in the
order given by the HSS, feeds each one the output of the previous one, and treats requests
coming back from an AS according to whom they are destined. The session legs and state machines
of the S-CSCF and AS internal models are represented by their state-keeping obligations.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-- The three kinds of server reached over ISC. -/
inductive AsKind where
  | sipAs | osaScs | imSsf
  deriving DecidableEq, Repr

/-- An Application Server: from the S-CSCF's point of view all kinds behave identically on ISC,
so the kind plays no role in processing. -/
@[req "REQ-23228-4.2.4-001" "REQ-23228-4.2.4-008" "REQ-23228-4.2.4-011"]
structure AppServer where
  name : String
  kind : AsKind := .sipAs
  deriving DecidableEq, Repr

/-- A SIP request as far as filtering is concerned. -/
structure IscRequest where
  method : String
  target : String
  /-- Services that have acted on the request, in order. -/
  trail : List String := []
  deriving DecidableEq, Repr

/-- One filter criterion: the AS, the requests it applies to, its priority and the optional
service indication identifying the service to run within the transaction. -/
@[req "REQ-23228-4.2.4-005"]
structure FilterCriterion where
  priority : Nat
  server : AppServer
  applies : IscRequest → Bool
  serviceIndication : Option String := none

/-- Information the S-CSCF sends with the request so that an AS can run several services in order
in a single SIP transaction. -/
@[req "REQ-23228-4.2.4-002"]
def serviceInfo (cs : List FilterCriterion) (a : AppServer) : List String :=
  (cs.filter (·.server == a)).filterMap (·.serviceIndication)

/-- The S-CSCF decides whether an AS needs information about an initial request: it does when
one of the filter criteria matches. -/
@[req "REQ-23228-4.2.4-004"]
def asNeeded (cs : List FilterCriterion) (r : IscRequest) : Bool := cs.any (·.applies r)

/-- What an AS does with a request: forward it (possibly changed) or answer it. In both cases it
sends a message back to the S-CSCF, so the S-CSCF learns what happened. -/
inductive AsAction where
  | proceed (r : IscRequest)
  | final (code : Nat)
  deriving Repr

/-- The S-CSCF applies the matching criteria in the order the HSS supplied them; the output of
one AS is the input of the next. -/
@[req "REQ-23228-4.2.4-007" "REQ-23228-4.2.4-009" "REQ-23228-4.2.4-010"]
def chain (behave : AppServer → IscRequest → AsAction) :
    List FilterCriterion → IscRequest → AsAction
  | [], r => .proceed r
  | c :: cs, r =>
    if c.applies r then
      match behave c.server r with
      | .proceed r' => chain behave cs r'
      | .final code => .final code
    else chain behave cs r

/-- The order in which the servers of the matching criteria are contacted. -/
def contacted (behave : AppServer → IscRequest → AsAction) :
    List FilterCriterion → IscRequest → List AppServer
  | [], _ => []
  | c :: cs, r =>
    if c.applies r then
      match behave c.server r with
      | .proceed r' => c.server :: contacted behave cs r'
      | .final _ => [c.server]
    else contacted behave cs r

theorem contacted_order (behave : AppServer → IscRequest → AsAction) :
    ∀ (cs : List FilterCriterion) (r : IscRequest),
      List.Sublist (contacted behave cs r) (cs.map (·.server)) := by
  intro cs
  induction cs with
  | nil => intro r; exact List.Sublist.slnil
  | cons c cs ih =>
    intro r
    simp only [contacted, List.map_cons]
    split
    · split
      · exact List.Sublist.cons_cons _ (ih _)
      · exact List.Sublist.cons_cons _ (List.nil_sublist _)
    · exact List.Sublist.cons _ (ih _)

theorem chain_none_matching (behave : AppServer → IscRequest → AsAction)
    (cs : List FilterCriterion) (r : IscRequest) (h : asNeeded cs r = false) :
    chain behave cs r = .proceed r := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [asNeeded, List.any_cons, Bool.or_eq_false_iff] at h
    simp only [chain, h.1, Bool.false_eq_true, ite_false]
    exact ih h.2

/-- What the S-CSCF does next with an initial request towards a terminating user: filtering for
ISC always comes before the other routing procedures, such as forking and caller preferences. -/
inductive TermStep where
  | filtering | routing | forking
  deriving DecidableEq, Repr

@[req "REQ-23228-4.2.4-006"]
def terminatingSteps : List TermStep := [.filtering, .routing, .forking]

theorem filtering_first : terminatingSteps.head? = some .filtering := rfl

/-- The reference point a SIP request reaches the S-CSCF on; the protocol must allow requests on
ISC to be told apart from those on Mw, Mm and Mg. -/
@[req "REQ-23228-4.2.4-018" "REQ-23228-4.2.4-019" "REQ-23228-4.2.4-047"]
inductive RefPoint where
  | mw | mm | mg | isc | ma
  deriving DecidableEq, Repr

def RefPoint.fromApplicationServer : RefPoint → Bool
  | .isc | .ma => true
  | _ => false

/-- The treatment of a request by the S-CSCF. -/
inductive Treatment where
  | terminating | originating | forwardToServing | transit
  deriving DecidableEq, Repr

/-- A request that an AS originated: towards a user of this S-CSCF it gets terminating
treatment, whether that user is registered or not; on behalf of a user it gets originating
treatment at the S-CSCF of that user. -/
@[req "REQ-23228-4.2.4-012" "REQ-23228-4.2.4-013" "REQ-23228-4.2.4-015" "REQ-23228-4.2.4-016"]
def scscfTreatment (ref : RefPoint) (destServedHere onBehalfOfServedUser : Bool) : Treatment :=
  if ref.fromApplicationServer && destServedHere then .terminating
  else if onBehalfOfServedUser then .originating
  else .transit

theorem as_request_to_served_user_terminating (o : Bool) :
    scscfTreatment .isc true o = .terminating := rfl

/-- Where an AS sends a request it originates on behalf of a user or Public Service Identity. -/
@[req "REQ-23228-4.2.4-014" "REQ-23228-4.2.4-043" "REQ-23228-4.2.4-044" "REQ-23228-4.2.4-045"]
def asOriginationTarget (knownScscf : Option String) (icscf : String) : String × RefPoint :=
  match knownScscf with
  | some s => (s, .isc)
  | none => (icscf, .ma)

theorem unknown_scscf_goes_to_icscf (i : String) : asOriginationTarget none i = (i, .ma) := rfl

/-- Charging information carried on ISC and Ma (TS 32.240 and TS 32.260). -/
@[req "REQ-23228-4.2.4-017" "REQ-23228-4.2.4-046"]
structure ChargingInfo where
  chargingIdentity : String
  accessType : Option String := none
  deriving DecidableEq, Repr

/-- The HSS is reached over Sh by both the SIP Application Server and the OSA service capability
server; it is an intra-operator interface. -/
inductive HssPeer where
  | sipAs | osaScs | imSsf | externalAs
  deriving DecidableEq, Repr

@[req "REQ-23228-4.2.4-020" "REQ-23228-4.2.4-021" "REQ-23228-4.2.4-022" "REQ-23228-4.2.4-023"]
def mayUseSh (peer : HssPeer) (sameOperator : Bool) : Bool :=
  sameOperator && (peer == .sipAs || peer == .osaScs)

theorem sh_is_intra_operator (p : HssPeer) : mayUseSh p false = false := rfl

/-- The HSS decides which information each AS gets; transparent data shared by several AS is
opaque to the HSS, and those AS agree on its format. -/
@[req "REQ-23228-4.2.4-024" "REQ-23228-4.2.4-025" "REQ-23228-4.2.4-026"]
structure ShRepository where
  policy : String → String → Bool
  transparent : String → Option (List UInt8)
  format : String → String

def ShRepository.read (s : ShRepository) (server key : String) : Option (List UInt8) :=
  if s.policy server key then s.transparent key else none

theorem read_denied (s : ShRepository) (a k : String) (h : s.policy a k = false) :
    s.read a k = none := by
  simp [ShRepository.read, h]

/-! ## Session legs and the S-CSCF internal model -/

/-- A session seen from the AS or S-CSCF: any number of incoming legs and of outgoing legs,
outgoing ones being possible even without any incoming one. -/
@[req "REQ-23228-4.2.4-027" "REQ-23228-4.2.4-028" "REQ-23228-4.2.4-029"]
structure LegSet where
  incoming : List String := []
  outgoing : List String := []
  deriving DecidableEq, Repr

def LegSet.addOutgoing (s : LegSet) (l : String) : LegSet :=
  { s with outgoing := s.outgoing ++ [l] }

theorem outgoing_without_incoming (l : String) :
    (LegSet.addOutgoing {} l).incoming = [] ∧ (LegSet.addOutgoing {} l).outgoing = [l] :=
  ⟨rfl, rfl⟩

/-- State that travels between S-CSCF and AS: implicitly, in the SIP information of the message
itself, or explicitly. -/
@[req "REQ-23228-4.2.4-030" "REQ-23228-4.2.4-031"]
inductive LegInformation where
  | implicit (message : IscRequest)
  | explicit (message : IscRequest) (state : String)
  deriving Repr

/-- The S-CSCF and the AS each act as a proxy (stateful or not) or as a user agent. -/
@[req "REQ-23228-4.2.4-032" "REQ-23228-4.2.4-033" "REQ-23228-4.2.4-034" "REQ-23228-4.2.4-035"]
inductive Behaviour where
  | statefulProxy | statelessProxy | userAgent
  deriving DecidableEq, Repr

/-- What a leg handler keeps: transaction state, and session state when it is a session. -/
structure LegState where
  transaction : Bool
  session : Bool
  deriving DecidableEq, Repr

/-- The incoming and outgoing leg control modules of the S-CSCF and of the AS store transaction
state; the AS ones store session state when the service needs it, and the combined I/OLSM of the
AS can store session state. -/
@[req "REQ-23228-4.2.4-039" "REQ-23228-4.2.4-040"]
def scscfLegState : LegState := { transaction := true, session := false }

@[req "REQ-23228-4.2.4-041" "REQ-23228-4.2.4-042"]
def asLegState (serviceNeedsSession : Bool) : LegState :=
  { transaction := true, session := serviceNeedsSession }

/-- The combined incoming/outgoing leg state model of the AS can store session state. -/
@[req "REQ-23228-4.2.4-036"]
def combinedLegState : LegState := { transaction := true, session := true }

theorem leg_modules_keep_transaction_state (b : Bool) :
    scscfLegState.transaction = true ∧ (asLegState b).transaction = true := ⟨rfl, rfl⟩

/-- How an AS treats one leg: independently, as proxy, redirect server or user agent, chosen
from the request, the filter conditions or the state of the session. -/
@[req "REQ-23228-4.2.4-037" "REQ-23228-4.2.4-038"]
inductive LegRole where
  | proxy | redirect | userAgent
  deriving DecidableEq, Repr

def legRoles (choose : String → LegRole) (s : LegSet) : List (String × LegRole) :=
  (s.incoming ++ s.outgoing).map fun l => (l, choose l)

theorem each_leg_treated (choose : String → LegRole) (s : LegSet) (l : String)
    (h : l ∈ s.incoming ++ s.outgoing) : (l, choose l) ∈ legRoles choose s :=
  List.mem_map.2 ⟨l, h, rfl⟩

/-- The services operating on behalf of a user: an AS may generate requests and dialogs for a
user (B2BUA-like behaviour), and may itself execute a service. -/
@[req "REQ-23228-4.2.4-003"]
structure Subscription where
  events : List String
  implicitIdentities : Bool := true
  registrationState : Bool := true
  capabilities : Bool := true
  deriving Repr

/-- The S-CSCF notifies a subscribing AS of the events it asked for: the implicitly registered
Public User Identities, registration state and UE capabilities. -/
def Subscription.notify (s : Subscription) (event : String) : Bool := s.events.contains event

end FiveGLean.TS23228
