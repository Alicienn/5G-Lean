/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.LoadOverload

/-!
# Who may use load and overload control, and when (clauses 12.1 to 12.3)

The parts of clause 12 that say which node may advertise what, under which
operator policy, and where the information is sent. The store, the sequence
numbers and the "Loss" algorithm are in `LoadOverload.lean`. Statements about
network design (homogeneous support, self protection) appear as predicates over
the set of nodes that support the feature.
-/

namespace FiveGLean.TS29274.ControlPolicy

open FiveGLean.Spec FiveGLean.TS29274

/-- Nodes that exchange load and overload information. -/
inductive Node where
  | mme | s4sgsn | sgw | pgw | epdg | twan
  deriving DecidableEq, Repr

/-- The two features. -/
inductive Feature where
  | load | overload
  deriving DecidableEq, Repr

/-- Operator configuration for a PLMN. -/
structure Policy where
  nodeLevel : Bool := false
  apnLevel : Bool := false
  /-- Whether the information is exchanged with this other PLMN. -/
  acrossPlmn : Bool := false
  deriving DecidableEq, Repr

/-! ## Support and activation -/

/-- Load and overload control are activated independently. -/
@[req "REQ-29274-12.1.3-001"]
def active (load overload : Bool) : Feature → Bool
  | .load => load
  | .overload => overload

theorem active_independent (l l' o : Bool) : active l o .overload = active l' o .overload := rfl

/-- The feature is used towards a peer when configuration allows it within the
PLMN, or across the boundary for a peer of another PLMN. -/
@[req "REQ-29274-12.2.6-001" "REQ-29274-12.2.6-002" "REQ-29274-12.3.11-001"
  "REQ-29274-12.3.11-002"]
def used (p : Policy) (samePlmn : Bool) : Bool :=
  (p.nodeLevel || p.apnLevel) && (samePlmn || p.acrossPlmn)

/-- The level allowed: node, node and APN, or none. -/
@[req "REQ-29274-12.3.11-003" "REQ-29274-12.3.11-004" "REQ-29274-12.3.1-010"
  "REQ-29274-12.2.1-009"]
def levelsAllowed (p : Policy) : Bool × Bool := (p.nodeLevel, p.nodeLevel && p.apnLevel)

theorem levelsAllowed_apn_needs_node (p : Policy) (h : (levelsAllowed p).2 = true) :
    (levelsAllowed p).1 = true := by
  cases p; simp_all [levelsAllowed]

/-! ## Who advertises to whom -/

/-- Load information flows from the SGW and PGW towards the MME, S4-SGSN, ePDG
and TWAN. -/
@[req "REQ-29274-12.2.1-004" "REQ-29274-12.2.1-005" "REQ-29274-12.2.1-006"
  "REQ-29274-12.2.2-001"]
def loadFlows : Node → Node → Bool
  | .sgw, .mme | .sgw, .s4sgsn | .pgw, .mme | .pgw, .s4sgsn | .pgw, .epdg
  | .pgw, .twan => true
  | _, _ => false

/-- Overload information flows between the core nodes named by clause 12.3.1. -/
@[req "REQ-29274-12.3.1-003" "REQ-29274-12.3.1-004" "REQ-29274-12.3.1-005"
  "REQ-29274-12.3.1-006"]
def overloadFlows : Node → Node → Bool
  | .mme, .pgw | .s4sgsn, .pgw | .sgw, .mme | .sgw, .s4sgsn | .sgw, .pgw | .pgw, .mme
  | .pgw, .s4sgsn | .pgw, .epdg | .pgw, .twan | .epdg, .pgw | .twan, .pgw => true
  | _, _ => false

/-- A sender on a path through the SGW reaches the MME from the PGW. -/
theorem loadFlows_pgw_mme : loadFlows .pgw .mme = true := rfl

/-- Only a PGW advertises APN level information, and it should do so when the
feature is supported and activated. -/
@[req "REQ-29274-12.2.4.1-001" "REQ-29274-12.2.4.1-002" "REQ-29274-12.2.4.1-003"
  "REQ-29274-12.3.4.1-001"]
def mayAdvertiseApn (n : Node) (supported : Bool) : Bool := n == .pgw && supported

/-- A selecting node that supports APN level load control uses it. -/
@[req "REQ-29274-12.2.4.1-004" "REQ-29274-12.2.1-012" "REQ-29274-12.2.4.3-001"
  "REQ-29274-12.2.1-001"]
def preferred (load : Nat → Nat) (dnsWeight : Nat → Nat) (candidates : List Nat) : Option Nat :=
  candidates.foldl (fun best c =>
    match best with
    | none => some c
    | some b =>
      if (100 - load c) * dnsWeight c > (100 - load b) * dnsWeight b then some c else best) none

theorem preferred_single (l w : Nat → Nat) (c : Nat) : preferred l w [c] = some c := rfl

/-- Without APN level information the node level selection may pick a PGW that
is full for the APN. -/
@[req "REQ-29274-12.2.4.2-006" "REQ-29274-12.2.4.2-007" "REQ-29274-12.2.4.2-008"
  "REQ-29274-12.2.4.2-009"]
def admits (apnLoad : Nat) : Bool := decide (apnLoad < 100)

/-- A PGW may allot resources per APN, with ratios that differ between PGWs. -/
@[req "REQ-29274-12.2.4.2-001" "REQ-29274-12.2.4.2-002" "REQ-29274-12.2.4.2-003"
  "REQ-29274-12.2.1-003"]
def apnLoadOf (quota used : String → Nat) (apn : String) : Nat :=
  if quota apn = 0 then 100 else min 100 (used apn * 100 / quota apn)

theorem apnLoadOf_le (q u : String → Nat) (a : String) : apnLoadOf q u a ≤ 100 := by
  unfold apnLoadOf
  split <;> omega

/-! ## Carrying the information -/

/-- The information is piggybacked: no message exists only to carry it. -/
@[req "REQ-29274-12.2.1-007" "REQ-29274-12.2.1-002" "REQ-29274-12.3.1-008"
  "REQ-29274-12.3.1-009"]
def carry {α : Type} (messages : List α) (info : Option Nat) : List (α × Option Nat) :=
  messages.map (·, info)

theorem carry_length {α : Type} (ms : List α) (i : Option Nat) :
    (carry ms i).length = ms.length := by
  simp [carry]

/-- The values may differ between inter-network and intra-network interfaces,
and should agree between 3GPP and non-3GPP access interfaces inside the
network. -/
@[req "REQ-29274-12.2.1-010" "REQ-29274-12.2.1-011" "REQ-29274-12.3.1-011"
  "REQ-29274-12.3.1-012"]
def valueFor (interNetwork : Bool) (intra inter : Nat) : Nat := if interNetwork then inter else intra

/-- The sender's choice of when to include the information. -/
inductive Inclusion where
  | onChange | always | periodic (on off : Nat) | subset (messages : List Nat)
  deriving DecidableEq, Repr

/-- Whether a strategy includes the information in message `msg` at time `t`. -/
@[req "REQ-29274-12.2.5.2-002" "REQ-29274-12.2.5.2-003" "REQ-29274-12.2.5.2-004"
  "REQ-29274-12.2.5.2-005"]
def includes (s : Inclusion) (changed : Bool) (msg t : Nat) : Bool :=
  match s with
  | .onChange => changed
  | .always => true
  | .periodic on off => decide (t % (on + off) < on)
  | .subset ms => ms.contains msg

/-- Overload information uses the same strategies. -/
@[req "REQ-29274-12.3.5.2-002" "REQ-29274-12.3.5.2-003" "REQ-29274-12.3.5.2-004"
  "REQ-29274-12.3.5.2-005"]
def includesOverload : Inclusion → Bool → Nat → Nat → Bool := includes

/-- Strategies may be combined, and restricted to a subset of messages. -/
@[req "REQ-29274-12.2.5.2-006" "REQ-29274-12.2.5.2-007" "REQ-29274-12.3.5.2-006"
  "REQ-29274-12.3.5.2-007"]
def combined (ss : List Inclusion) (changed : Bool) (msg t : Nat) : Bool :=
  ss.any (includes · changed msg t)

/-- A new value reaches a peer within an acceptable delay, and a receiver acts
on it in any message that carries it. -/
@[req "REQ-29274-12.2.5.2-001" "REQ-29274-12.2.5.2-008" "REQ-29274-12.3.5.2-001"
  "REQ-29274-12.3.5.2-008"]
def onReceive (stored : Option Nat) (info : Option Nat) : Option Nat := info.or stored

/-- A node may signal several instances, one per scope; the receiver handles
them all. -/
@[req "REQ-29274-12.2.5.3-001" "REQ-29274-12.2.5.3-002" "REQ-29274-12.3.5.3-001"
  "REQ-29274-12.3.5.3-002"]
def handle (is : List LoadControl.Instance) : List LoadControl.Instance :=
  is.filter LoadControl.Instance.nodeLevel ++ is.filter (!LoadControl.Instance.nodeLevel ·)

theorem handle_length (is : List LoadControl.Instance) : (handle is).length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [handle, List.filter_cons] at *
    cases i.nodeLevel <;> simp_all <;> omega

/-! ## Partial support -/

/-- The nodes of a set that lack support. -/
def unsupporting (supports : Node → Bool) (nodes : List Node) : List Node :=
  nodes.filter (!supports ·)

/-- Load control should be homogeneous over SGWs, PGWs, MMEs, S4-SGSNs, ePDGs
and TWANs; otherwise balancing suffers at the nodes without it. -/
@[req "REQ-29274-12.2.7-001" "REQ-29274-12.2.7-002" "REQ-29274-12.2.7-003"
  "REQ-29274-12.2.7-004"]
def homogeneous (supports : Node → Bool) (nodes : List Node) : Bool :=
  (unsupporting supports nodes).isEmpty

/-- A node without overload control gets an unfair share: it throttles nothing
while a supporting one does. -/
@[req "REQ-29274-12.3.12-001" "REQ-29274-12.3.12-002" "REQ-29274-12.3.12-003"
  "REQ-29274-12.3.12-004"]
def offeredAfterThrottle (supports : Bool) (offered reduction : Nat) : Nat :=
  if supports then offered - offered * reduction / 100 else offered

theorem offeredAfterThrottle_le (s : Bool) (o r : Nat) : offeredAfterThrottle s o r ≤ o := by
  unfold offeredAfterThrottle
  split <;> omega

/-! ## Overload reaction -/

/-- A node whose offered traffic grows beyond its capacity may advertise a
reduction; each direction is independent. -/
@[req "REQ-29274-12.3.3-001" "REQ-29274-12.3.3-002" "REQ-29274-12.3.1-001"
  "REQ-29274-12.3.1-002"]
def reductionFor (offered capacity : Nat) : Nat :=
  if offered ≤ capacity then 0 else (offered - capacity) * 100 / offered

theorem reductionFor_le (o c : Nat) : reductionFor o c ≤ 100 := by
  unfold reductionFor
  split
  · omega
  · exact Nat.div_le_of_le_mul (by omega)

/-- SGW to MME traffic is throttled by Downlink Data Notification throttling. -/
@[req "REQ-29274-12.3.3-003"]
def sgwToMmeThrottling : String := "Downlink Data Notification"

/-- A source reduces what it would send to an overloaded peer by the advertised
percentage, without throttling more than that. -/
@[req "REQ-29274-12.3.9.1-001" "REQ-29274-12.3.10.1-001" "REQ-29274-12.3.10.2.1-001"
  "REQ-29274-12.3.10.2.1-002"]
def allowed (offered reduction : Nat) : Nat := offeredAfterThrottle true offered reduction

theorem allowed_no_reduction (o : Nat) : allowed o 0 = o := by
  simp [allowed, offeredAfterThrottle]

/-- An overloaded node may reject what it cannot handle, by priority. -/
@[req "REQ-29274-12.3.10.2.3-001" "REQ-29274-12.3.10.2.3-002" "REQ-29274-12.3.10.2.3-004"
  "REQ-29274-12.3.13-002"]
def rejectLowestFirst (capacity : Nat) (ranked : List Nat) : List Nat := ranked.drop capacity

theorem rejectLowestFirst_within (c : Nat) (l : List Nat) (h : l.length ≤ c) :
    rejectLowestFirst c l = [] := by
  simp [rejectLowestFirst, h]

/-- Rejections for lack of resources indicate the peer's load level. -/
@[req "REQ-29274-12.3.13-003"]
def peerOverloadEstimate (rejected total : Nat) : Nat := if total = 0 then 0 else rejected * 100 / total

/-- A PGW uses the back-off timer or APN overload control for a congested APN,
possibly both for different APNs; a node holding one of them keeps the newest
information. -/
@[req "REQ-29274-12.3.8-001" "REQ-29274-12.3.8-002" "REQ-29274-12.3.8-004"
  "REQ-29274-12.3.8-005"]
def apnMechanism (perApn : List (String × Bool)) (apn : String) (backOff : Bool) :
    List (String × Bool) :=
  (apn, backOff) :: perApn.filter (·.1 != apn)

theorem apnMechanism_single (l : List (String × Bool)) (a : String) (b : Bool) :
    (apnMechanism l a b).lookup a = some b := by
  simp [apnMechanism]

/-! ## Sharing the identity of the MME or S4-SGSN (clauses 12.3.6 and 12.3.7) -/

/-- Procedures in which the MME/S4-SGSN identity is sent to the SGW. -/
inductive IdentityProcedure where
  | pdnConnectionEstablishment | mmeChange | sgwChange | dedicatedBearerActivation
  | pgwModification | pgwDeactivation
  deriving DecidableEq, Repr

/-- With overload control supported and activated for the PGW's PLMN, the
identity is included in all these procedures. -/
@[req "REQ-29274-12.3.6-001" "REQ-29274-12.3.6-002" "REQ-29274-12.3.6-003"
  "REQ-29274-12.3.6-004"]
def includesIdentity (supported activatedForPgwPlmn : Bool) (_p : IdentityProcedure) : Bool :=
  supported && activatedForPgwPlmn

/-- What the SGW keeps and sends on: it forwards an identity received in a
Create, Update or Delete Bearer Response, and otherwise stores it for the next
Modify Bearer Request. -/
structure SgwIdentity where
  stored : Option Nat := none
  forward : Option Nat := none
  deriving DecidableEq, Repr

/-- The SGW's processing of a received identity. -/
@[req "REQ-29274-12.3.6-005" "REQ-29274-12.3.6-006" "REQ-29274-12.3.6-007"]
def onIdentity (s : SgwIdentity) (inBearerResponse : Bool) (id : Nat) : SgwIdentity :=
  if inBearerResponse then { stored := some id, forward := some id }
  else { s with stored := some id }

/-- Without an SGW change, the SGW forwards the overload information over S5/S8
only with a Modify Bearer Request that is sent anyway. -/
@[req "REQ-29274-12.3.7-001"]
def forwardOverload (modifyBearerNeeded : Bool) (info : Option Nat) : Option Nat :=
  if modifyBearerNeeded then info else none

/-! ## Prioritisation (clause 12.3.9) -/

/-- The reduction is revised periodically from the current utilisation. -/
@[req "REQ-29274-12.3.9.2.1-004"]
def adjust (current offered capacity : Nat) : Nat :=
  if offered ≤ capacity then current / 2 else max current (reductionFor offered capacity)

/-- Session and procedure priority combined: higher session priority is
throttled later, ties are broken by the category of the procedure. -/
@[req "REQ-29274-12.3.9.3.1-002" "REQ-29274-12.3.9.3.1-003" "REQ-29274-12.3.9.3.3-001"
  "REQ-29274-12.3.9.3.3-002"]
def throttleFirst (session₁ : Nat) (c₁ : LoadControl.Category) (session₂ : Nat)
    (c₂ : LoadControl.Category) : Bool :=
  decide (session₁ < session₂) || (session₁ == session₂ && decide (c₂.rank < c₁.rank))

/-- The category refines the session group and the other way round. -/
@[req "REQ-29274-12.3.9.3.3-003" "REQ-29274-12.3.9.3.2-001" "REQ-29274-12.3.9.3.2-002"
  "REQ-29274-12.3.9.3.1-004"]
theorem throttleFirst_irrefl (s : Nat) (c : LoadControl.Category) :
    throttleFirst s c s c = false := by
  simp [throttleFirst]

/-- Message priority in the header: used under operator policy, derived from
the procedure or session, and possibly rewritten at a PLMN boundary. -/
@[req "REQ-29274-12.3.9.3.4-002" "REQ-29274-12.3.9.3.4-004" "REQ-29274-12.3.9.3.4-007"
  "REQ-29274-12.3.9.3.4-008"]
def atBoundary (policy : Nat → Option Nat) (crossing : Bool) (priority : Option Nat) :
    Option Nat :=
  if crossing then priority.bind policy else priority

theorem atBoundary_inside (f : Nat → Option Nat) (p : Option Nat) : atBoundary f false p = p := rfl

/-- A message from a node that sends no priority gets the default one. -/
@[req "REQ-29274-12.3.9.3.4-001" "REQ-29274-12.3.9.3.4-003" "REQ-29274-12.3.9.3.4-011"]
def effectivePriority (default : Nat) (p : Option Nat) : Nat := p.getD default

end FiveGLean.TS29274.ControlPolicy
