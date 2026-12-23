/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Messaging

/-!
# TS 23.228 clauses 5.19 to 5.22: IMS transit, GRUU procedures, priority services and overload

Transit Functions routing and CDRs, the GRUU procedures of UE, S-CSCF, I-CSCF and other
elements, IMS Multimedia Priority Services and next-hop overload control.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 5.19: transit -/

/-- Where the Transit Functions can send a session. -/
inductive TransitTarget where
  | mgcf | bgcf | ownNetwork | otherIms | csOrPstn
  deriving DecidableEq, Repr

/-- The data used in the address analysis: public (DNS, ENUM), private databases and local
configuration. -/
@[req "REQ-23228-5.19.1-001" "REQ-23228-5.19.1-002" "REQ-23228-5.19.1-003"]
def transitRoute (local_ : List (String × TransitTarget)) (privateDb enum : String →
    Option TransitTarget) (number : String) : Option TransitTarget :=
  (local_.lookup number).or ((privateDb number).or (enum number))

theorem local_configuration_first (l : List (String × TransitTarget))
    (p e : String → Option TransitTarget) (n : String) (t : TransitTarget)
    (h : l.lookup n = some t) : transitRoute l p e n = some t := by
  simp [transitRoute, h]

/-- SIP messages arrive at the transit entity directly or after an IBCF. -/
@[req "REQ-23228-5.19.1-004"]
def transitIngress (viaIbcf : Bool) : List String :=
  (if viaIbcf then ["IBCF"] else []) ++ ["Transit Functions"]

/-- A stand-alone Transit Function entity generates CDRs. -/
@[req "REQ-23228-5.19.1-005" "REQ-23228-5.19.1-012" "REQ-23228-5.19.1-019"]
structure TransitEntity where
  standalone : Bool
  cdrs : List Nat := []
  deriving DecidableEq, Repr

def TransitEntity.handle (t : TransitEntity) (session : Nat) : TransitEntity :=
  if t.standalone then { t with cdrs := t.cdrs ++ [session] } else t

theorem standalone_charges (t : TransitEntity) (s : Nat) (h : t.standalone = true) :
    s ∈ (t.handle s).cdrs := by
  simp [TransitEntity.handle, h]

/-- The entry choice of a terminating network: analyse the number first, or route everything to
the I-CSCF and find non-IMS sessions from the HSS. It adds delay to one population or the
other, and depends on which dominates. -/
inductive EntryStrategy where
  | analyseFirst | icscfFirst
  deriving DecidableEq, Repr

/-- The extra delay for a session: the direct entry delays the sessions it was not destined
for. -/
@[req "REQ-23228-5.19.1-006" "REQ-23228-5.19.1-007" "REQ-23228-5.19.1-008"
  "REQ-23228-5.19.1-009"]
def extraDelay (s : EntryStrategy) (destinedToIms : Bool) : Bool :=
  match s with
  | .analyseFirst => destinedToIms
  | .icscfFirst => !destinedToIms

theorem strategies_trade_off (d : Bool) :
    extraDelay .analyseFirst d = !extraDelay .icscfFirst d := by
  cases d <;> rfl

@[req "REQ-23228-5.19.1-010" "REQ-23228-5.19.1-011" "REQ-23228-5.19.1-016"
  "REQ-23228-5.19.1-017"]
def preferredStrategy (imsShare csShare : Nat) : EntryStrategy :=
  if imsShare ≤ csShare then .analyseFirst else .icscfFirst

theorem cheaper_for_majority (i c : Nat) (h : c < i) : preferredStrategy i c = .icscfFirst := by
  simp [preferredStrategy, Nat.not_le.2 h]

/-- The same choice for a succeeding network, which may be implemented in an entry function such
as an IBCF. -/
@[req "REQ-23228-5.19.1-013" "REQ-23228-5.19.1-014" "REQ-23228-5.19.1-015"
  "REQ-23228-5.19.1-018"]
def ibcfEntry (s : EntryStrategy) (ownNetwork : Bool) : Bool := extraDelay s ownNetwork

/-! ## 5.20: GRUU procedures -/

/-- What a UE includes in every registration and keeps from the response. -/
structure UeGruuState where
  instanceId : String
  pgruu : Option Gruu := none
  tgruus : List Gruu := []
  deriving DecidableEq, Repr

/-- The UE indicates GRUU support with a unique instance ID in every registration, and keeps the
GRUU set of the response. -/
structure RegisterGruu where
  supported : Bool := true
  instanceId : String
  deriving DecidableEq, Repr

@[req "REQ-23228-5.20.1.1-001" "REQ-23228-5.20.1.1-003" "REQ-23228-5.20.1.1-004"]
def UeGruuState.register (u : UeGruuState) : RegisterGruu := { instanceId := u.instanceId }

theorem instance_always_sent (u : UeGruuState) : u.register.instanceId = u.instanceId := rfl

@[req "REQ-23228-5.20.1.1-002"]
def UeGruuState.receive (u : UeGruuState) (p t : Gruu) (keep : Bool) : UeGruuState :=
  { u with pgruu := some p, tgruus := renewTemps u.tgruus t keep }

theorem new_tgruu_kept (u : UeGruuState) (p t : Gruu) (k : Bool) :
    t ∈ (u.receive p t k).tgruus :=
  renewTemps_has_new _ _ _

/-- The instance identifier is a `urn` as RFC 5626 and RFC 5627 require. -/
@[req "REQ-23228-5.20.1.1-005"]
def validInstanceId (s : String) : Bool := s.startsWith "urn:"

/-- With implicit registration the UE gets and keeps the GRUU set of every implicitly registered
SIP URI, as notified (RFC 5628). -/
@[req "REQ-23228-5.20.1.1-006" "REQ-23228-5.20.1.2-005"]
def receiveImplicit (kept notified : List (PublicId × Gruu × Gruu)) :
    List (PublicId × Gruu × Gruu) :=
  kept ++ notified.filter (fun n => n.1.scheme == .sip)

theorem sip_identities_retained (k n : List (PublicId × Gruu × Gruu)) (x : PublicId × Gruu × Gruu)
    (hx : x ∈ n) (h : x.1.scheme = .sip) : x ∈ receiveImplicit k n :=
  List.mem_append_right _ (List.mem_filter.2 ⟨hx, by simp [h]⟩)

/-- The Contact of a request or response of an identity with GRUUs: the P-GRUU when privacy is not
required, else a T-GRUU. -/
@[req "REQ-23228-5.20.1.2-001" "REQ-23228-5.20.1.2-002" "REQ-23228-5.20.1.2-003"
  "REQ-23228-5.20.1.3-001"]
def contactFor (privacy : Bool) (u : UeGruuState) : Option Gruu :=
  if privacy then u.tgruus.getLast? else u.pgruu.or u.tgruus.getLast?

theorem privacy_uses_tgruu (u : UeGruuState) (p t : Gruu) (k : Bool) :
    contactFor true (u.receive p t k) = some t := by
  cases k <;> simp [contactFor, UeGruuState.receive, renewTemps]

theorem public_uses_pgruu (u : UeGruuState) (p t : Gruu) (k : Bool) :
    contactFor false (u.receive p t k) = some p := rfl

/-- A UE may learn another UE's GRUU from a Contact header, presence or other means. -/
@[req "REQ-23228-5.20.1.2-004"]
inductive GruuSource where
  | contactHeader | presence | other
  deriving DecidableEq, Repr

/-- The S-CSCF allocates a GRUU set for a registration with an instance ID, returns it and binds
it to the contact when GRUU support is indicated, and does the same for every implicitly
registered identity, in the notification. -/
@[req "REQ-23228-5.20.2.1-001" "REQ-23228-5.20.2.1-002" "REQ-23228-5.20.2.1-003"]
def scscfGruus (r : Registrar) (ids : List PublicId) (inst : Option String) (supports : Bool)
    (contact : String) : Registrar × List (PublicId × Gruu × Gruu) :=
  match inst with
  | some i =>
    let out := r.registerSet ids i contact
    if supports then out else (out.1, [])
  | none => (r, [])

theorem no_instance_no_gruu (r : Registrar) (ids : List PublicId) (s : Bool) (c : String) :
    scscfGruus r ids none s c = (r, []) := rfl

/-- Filter criteria may test for a GRUU; for originations the S-CSCF validates the GRUU of the
Contact, for terminations it may validate the Request-URI one, and passes the request to the
matching AS. -/
@[req "REQ-23228-5.20.2.2-001" "REQ-23228-5.20.2.2-002" "REQ-23228-5.20.2.2-003"
  "REQ-23228-5.20.2.2-004"]
def validatedForAs (r : Registrar) (g : Gruu) (criteria : Gruu → Option String) : Option String :=
  if (r.route g).isSome then criteria g else none

theorem invalid_gruu_not_passed (r : Registrar) (g : Gruu) (c : Gruu → Option String)
    (h : r.route g = none) : validatedForAs r g c = none := by
  simp [validatedForAs, h]

/-- A request to a GRUU is associated with its Public User Identity, and the UE is told the
request was addressed to the GRUU. -/
@[req "REQ-23228-5.20.2.2-005" "REQ-23228-5.20.2.2-006"]
def onGruuTarget (g : Gruu) : PublicId × Bool := (g.identity, true)

theorem gruu_identity_associated (i : PublicId) (n : String) : (onGruuTarget (pGruu i n)).1 = i :=
  rfl

/-- The HSS removes the GRUU part of a P-GRUU when canonicalizing the SIP URI for identity
look-up (TS 29.228). -/
@[req "REQ-23228-5.20.3-001"]
def canonicalize (g : Gruu) : PublicId := g.identity

/-- Other elements acting as User Agents (MGCF, AS) may use a GRUU for themselves; a B2BUA
replacing a GRUU contact should put a GRUU; an element using one handles requests outside the
dialog that gave it. -/
@[req "REQ-23228-5.20.4.1-001" "REQ-23228-5.20.4.1-002"]
def replaceContact (incomingIsGruu : Bool) (ownGruu ownUri : String) : String :=
  if incomingIsGruu then ownGruu else ownUri

theorem gruu_replaced_by_gruu (g u : String) : replaceContact true g u = g := rfl

/-- Their GRUUs are provisioned or otherwise obtained, stay valid while the features they
address are meaningful, and requests outside the session are still handled. -/
@[req "REQ-23228-5.20.4.2-001" "REQ-23228-5.20.4.2-002" "REQ-23228-5.20.4.1-003"]
structure ElementGruu where
  gruu : String
  provisioned : Bool := true
  validUntil : Nat
  deriving DecidableEq, Repr

def ElementGruu.accepts (e : ElementGruu) (now : Nat) : Bool := decide (now ≤ e.validUntil)

/-! ## 5.21: IMS Multimedia Priority Services -/

/-- The subscription data for priority: the IMS priority indication, level and the MPS for
Messaging indication, stored in the HSS. -/
@[req "REQ-23228-5.21-007"]
structure MpsProfile where
  priorityUser : Bool := false
  level : Option Nat := none
  messaging : Bool := false
  deriving DecidableEq, Repr

/-- The priority signalled in a request, with the level when known. -/
structure PriorityHeader where
  value : Bool
  level : Option Nat := none
  deriving DecidableEq, Repr

/-- The P-CSCF handles the registration of an MPS subscriber with priority and adds
Resource-Priority to the registration signalling, by regional requirements and operator
policy. -/
@[req "REQ-23228-5.21-001" "REQ-23228-5.21-002"]
def mpsRegistration (policy : Bool) (p : MpsProfile) : Option PriorityHeader :=
  if policy && p.priorityUser then some { value := true, level := p.level } else none

/-- Policy and charging control is enabled in every network with MPS. -/
@[req "REQ-23228-5.21-006"]
def pccEnabled (mpsSupported pccConfigured : Bool) : Bool := pccConfigured || mpsSupported

theorem mps_forces_pcc (c : Bool) : pccEnabled true c = true := by
  simp [pccEnabled]

/-- The originating P-CSCF decides from the profile of registration (or its update) and from the
MPS code of the INVITE, and for session based messaging from the MPS for Messaging
indication. -/
@[req "REQ-23228-5.21-008" "REQ-23228-5.21-009" "REQ-23228-5.21-004"]
def originatingPriority (p : MpsProfile) (mpsCode messagingSession : Bool) : Bool :=
  if messagingSession then p.messaging else p.priorityUser || mpsCode

theorem service_user_may_originate (p : MpsProfile) (h : p.priorityUser = true) :
    originatingPriority p false false = true := by
  simp [originatingPriority, h]

/-- With priority the P-CSCF inserts or replaces the indication, with the level if known, forwards
to the S-CSCF, and the AS or S-CSCF may assert the authorization. -/
@[req "REQ-23228-5.21-010" "REQ-23228-5.21-011"]
def markInvite (priority : Bool) (level : Option Nat) (existing : Option PriorityHeader) :
    Option PriorityHeader :=
  if priority then some { value := true, level } else existing

theorem priority_replaces (l : Option Nat) (e : Option PriorityHeader) :
    markInvite true l e = some { value := true, level := l } := rfl

/-- The session information for policy control says the priority of the MPS session, which depends
on whether the level is known. -/
@[req "REQ-23228-5.21-012" "REQ-23228-5.21-013" "REQ-23228-5.21-015"
  "REQ-23228-5.21-003"]
def sessionInfo (priority : Bool) (level : Option Nat) : Option (Option Nat) :=
  if priority then some level else none

/-- The terminating P-CSCF decides from the MPS indication and originating level received. -/
@[req "REQ-23228-5.21-014"]
def terminatingPriority (received : Option PriorityHeader) : Bool := received.any (·.value)

/-- An immediate message gets Resource-Priority and priority handling when the MPS for Messaging
indication of the sender is set. -/
@[req "REQ-23228-5.21-016"]
def originatingMessage (p : MpsProfile) : Option PriorityHeader :=
  if p.messaging then some { value := true, level := p.level } else none

/-- The terminating side gives priority to a MESSAGE when the recipient has the indication,
whether or not the request has Resource-Priority. -/
@[req "REQ-23228-5.21-017"]
def terminatingMessage (recipient : MpsProfile) (_received : Option PriorityHeader) : Bool :=
  recipient.messaging

theorem message_priority_ignores_header (p : MpsProfile) (a b : Option PriorityHeader) :
    terminatingMessage p a = terminatingMessage p b := rfl

/-- The priority of a dialog or transaction follows the most recent authorized indication. -/
@[req "REQ-23228-5.21-018"]
def currentPriority (indications : List PriorityHeader) : Bool :=
  indications.getLast?.any (·.value)

theorem latest_indication_wins (l : List PriorityHeader) (h : PriorityHeader) :
    currentPriority (l ++ [h]) = h.value := by
  simp [currentPriority]

/-- The signalling bearer of a Service User gets priority when operator policy and MPS
subscription say so, on sessions from normal users and on non-priority ones it originates. -/
@[req "REQ-23228-5.21-019" "REQ-23228-5.21-020"]
def signallingPriority (operatorPolicy : Bool) (p : MpsProfile) : Bool :=
  operatorPolicy && p.priorityUser

/-- An operator may forbid ECN negotiation and invocation for MPS sessions at the P-CSCF or
IBCF. -/
@[req "REQ-23228-5.21-021"]
def mpsEcn (operatorForbids mps negotiated : Bool) : Bool := negotiated && !(operatorForbids && mps)

theorem mps_ecn_forbidden (n : Bool) : mpsEcn true true n = false := by
  simp [mpsEcn]

/-- A conferencing AS lets an authenticated and authorized MPS host upgrade itself, some or all
participants, subscribers or not. -/
@[req "REQ-23228-5.21-022" "REQ-23228-5.21-023" "REQ-23228-5.21-005"]
def upgradeConference (localPolicy authenticated : Bool) (host : MpsProfile)
    (participants : List (String × Bool)) (which : String → Bool) : List (String × Bool) :=
  if localPolicy && authenticated && host.priorityUser then
    participants.map fun p => (p.1, p.2 || which p.1)
  else participants

theorem unauthenticated_no_upgrade (h : MpsProfile) (p : List (String × Bool))
    (w : String → Bool) : upgradeConference true false h p w = p := rfl

/-! ## 5.22: next-hop overload monitoring -/

/-- The load reduction obtained from each next hop during earlier requests. -/
structure NextHopLoad where
  reductions : List (String × Nat) := []
  deriving DecidableEq, Repr

@[req "REQ-23228-5.22.1-001" "REQ-23228-5.22.1-002"]
def NextHopLoad.learn (n : NextHopLoad) (hop : String) (percent : Nat) : NextHopLoad :=
  { reductions := (hop, percent) :: n.reductions.filter (·.1 != hop) }

def NextHopLoad.reductionFor (n : NextHopLoad) (hop : String) : Nat :=
  (n.reductions.lookup hop).getD 0

theorem learnt_reduction_applies (n : NextHopLoad) (h : String) (p : Nat) :
    (n.learn h p).reductionFor h = p := by
  simp [NextHopLoad.learn, NextHopLoad.reductionFor]

end FiveGLean.TS23228
