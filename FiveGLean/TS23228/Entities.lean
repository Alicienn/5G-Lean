/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Routing

/-!
# TS 23.228 clauses 4.6 to 4.12: CSCF roles, BGCF, resource functions, groups and NAT

The behaviour each CSCF and the BGCF may or must exhibit, group identifiers, the use of the
Generic User Profile and the traversal of NATs.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 4.6.1: the P-CSCF -/

/-- The fields of a request that matter at the P-CSCF. -/
structure PcscfRequest where
  method : String
  requestUri : String
  accessType : Option String := none
  deriving DecidableEq, Repr

/-- The P-CSCF never rewrites the Request-URI of an INVITE; by operator policy it may add the
access network type, when the access network tells it. -/
@[req "REQ-23228-4.6.1-001" "REQ-23228-4.6.1-004"]
def pcscfForward (insertAccessType : Bool) (fromAccess : Option String) (r : PcscfRequest) :
    PcscfRequest :=
  if insertAccessType then { r with accessType := fromAccess.or r.accessType } else r

theorem request_uri_unchanged (b : Bool) (a : Option String) (r : PcscfRequest) :
    (pcscfForward b a r).requestUri = r.requestUri := by
  unfold pcscfForward
  split <;> rfl

/-- The interface the P-CSCF uses towards policy control: Rx with a PCRF (TS 23.203), Rx or N5
(Npcf_PolicyAuthorization) with a PCF (TS 23.503). -/
inductive PolicyArchitecture where
  | ts23203 | ts23503
  deriving DecidableEq, Repr

@[req "REQ-23228-4.6.1-003"]
def PolicyArchitecture.interfaces : PolicyArchitecture → List String
  | .ts23203 => ["Rx"]
  | .ts23503 => ["Rx", "N5"]

theorem n5_only_with_pcf (a : PolicyArchitecture) (h : "N5" ∈ a.interfaces) : a = .ts23503 := by
  cases a
  · simp [PolicyArchitecture.interfaces] at h
  · rfl

/-- The CSCF takes on the roles of a proxy, serving or interrogating CSCF, possibly several. -/
@[req "REQ-23228-4.6.0-001"]
inductive CscfRole where
  | proxy | interrogating | serving
  deriving DecidableEq, Repr

/-- The optional P-CSCF functions, and the ones it may only do in abnormal conditions: acting as a
User Agent to terminate and generate transactions, SIP compression, paging policy
differentiation and subscription to access type changes. -/
@[req "REQ-23228-4.6.1-002" "REQ-23228-4.6.1-005" "REQ-23228-4.6.1-006"
  "REQ-23228-4.6.1-007"]
structure PcscfOptions where
  sipCompression : Bool := true
  pagingPolicyDifferentiation : Bool := false
  accessTypeSubscription : Bool := false
  deriving DecidableEq, Repr

/-- The P-CSCF behaves as a proxy, and as a User Agent only in abnormal conditions. -/
def pcscfRole (abnormal : Bool) : Behaviour := if abnormal then .userAgent else .statefulProxy

/-! ## 4.6.2: the I-CSCF -/

/-- An operator may have several I-CSCFs. -/
@[req "REQ-23228-4.6.2.0-001"]
def icscfPool (names : List String) (selector : Nat) : Option String :=
  names[selector % names.length]?

theorem pool_member (n : List String) (s : Nat) (h : n ≠ []) :
    ∃ x ∈ n, icscfPool n s = some x := by
  have hl : s % n.length < n.length := Nat.mod_lt _ (List.length_pos_iff.2 h)
  exact ⟨n[s % n.length], List.getElem_mem hl, List.getElem?_eq_getElem hl⟩

/-- A destination that the HSS does not place inside IMS is forwarded or refused. -/
inductive OutsideImsAction where
  | forward | refuse (code : Nat)
  deriving DecidableEq, Repr

@[req "REQ-23228-4.6.2.0-004"]
def icscfOutsideIms (forwarding : Bool) : OutsideImsAction :=
  if forwarding then .forward else .refuse 404

/-! ## 4.6.3: the S-CSCF -/

/-- What an S-CSCF of an operator supports; different S-CSCFs may differ. -/
@[req "REQ-23228-4.6.3-001" "REQ-23228-4.6.3-014" "REQ-23228-4.6.3-015"]
structure ScscfProfile where
  name : String
  capabilities : List String
  /-- It acts as a registrar, making its information available through the location server. -/
  registrar : Bool := true
  /-- It acts as a proxy, serving requests itself or forwarding them, possibly translated. -/
  proxy : Bool := true
  /-- It may act as a User Agent, terminating and generating transactions. -/
  userAgent : Bool := false
  deriving DecidableEq, Repr

/-- What the S-CSCF does with identities and policy during registration. -/
structure ServedIdentity where
  id : PublicId
  policyInfo : Option String := none
  deriving DecidableEq, Repr

/-- The policy information of the HSS for an identity reaches the P-CSCF and UE. -/
@[req "REQ-23228-4.6.3-005"]
def policyForUe (s : ServedIdentity) : Option String := s.policyInfo

/-- After registration, IMS communication to and from a barred identity is refused. -/
@[req "REQ-23228-4.6.3-006"]
def admitIms (s : ServedIdentity) : Bool := !s.id.barred

theorem barred_refused (s : ServedIdentity) (h : s.id.barred = true) : admitIms s = false := by
  simp [admitIms, h]

/-- The optional attestation and verification services, each configured by operator policy. -/
structure IdentityServices where
  attestIdentity : Bool := false
  attestRcd : Bool := false
  verifyRcd : Bool := false
  deriving DecidableEq, Repr

/-- The AS invocations for an originating or terminating request. -/
inductive TrustStep where
  | attestIdentity | attestRcd | verifyRcd
  deriving DecidableEq, Repr

@[req "REQ-23228-4.6.3-007" "REQ-23228-4.6.3-008" "REQ-23228-4.6.3-009"
  "REQ-23228-4.6.3-011"]
def trustSteps (cfg : IdentityServices) (originating signature : Bool) : List TrustStep :=
  if originating then
    (if cfg.attestIdentity then [.attestIdentity] else []) ++
    (if cfg.attestRcd then [.attestRcd] else [])
  else if cfg.verifyRcd && signature then [.verifyRcd] else []

theorem no_attestation_unless_configured (o s : Bool) : trustSteps {} o s = [] := by
  cases o <;> rfl

theorem verification_needs_signature (c : IdentityServices) :
    trustSteps c false false = [] := by
  simp [trustSteps]

/-- A request from an AS for an unregistered served user first gets the unregistered origination
service logic, then is forwarded. -/
@[req "REQ-23228-4.6.3-010"]
def originationFromAs (registered : Bool) (logic : List String) : List String :=
  if registered then ["forward"] else logic ++ ["forward"]

theorem unregistered_logic_before_forward (logic : List String) :
    originationFromAs false logic = logic ++ ["forward"] := rfl

/-- The S-CSCF can be the transit contact point of an operator network. -/
@[req "REQ-23228-4.6.3-013"]
def scscfTransit (provisioned served : Bool) : Treatment :=
  if !served && provisioned then .transit else .terminating

/-! ## 4.6.4: the BGCF -/

/-- A BGCF of an operator. There may be several of them. -/
@[req "REQ-23228-4.6.4-004"]
structure Bgcf where
  name : String
  transitContactPoint : Bool := false
  /-- MGCFs of the network. -/
  mgcfs : List String
  deriving Repr

/-- Where the breakout takes place. -/
inductive Breakout where
  | local_ (mgcf : String)
  | otherNetwork (bgcf : String)
  | none_
  deriving DecidableEq, Repr

/-- The BGCF decides from protocol information, administrative data or database access; a
breakout in its own network selects an MGCF, one in another network is passed on. -/
@[req "REQ-23228-4.6.4-002" "REQ-23228-4.6.4-003" "REQ-23228-4.6.4-005"
  "REQ-23228-4.6.4-006"]
def Bgcf.route (b : Bgcf) (network : Option String) (selector : Nat) : Breakout :=
  match network with
  | some n => .otherNetwork n
  | none =>
    match b.mgcfs[selector % b.mgcfs.length]? with
    | some m => .local_ m
    | none => .none_

theorem local_breakout_selects_mgcf (b : Bgcf) (s : Nat) (h : b.mgcfs ≠ []) :
    ∃ m ∈ b.mgcfs, b.route none s = .local_ m := by
  obtain ⟨m, hm, e⟩ := pool_member b.mgcfs s h
  refine ⟨m, hm, ?_⟩
  unfold Bgcf.route
  rw [show b.mgcfs[s % b.mgcfs.length]? = some m from e]

/-- The BGCF may be the transit contact point of an operator network. -/
@[req "REQ-23228-4.6.4-001"]
def Bgcf.acceptsTransit (b : Bgcf) : Bool := b.transitContactPoint

/-! ## 4.7, 4.10, 4.11 -/

/-- The MRF interface is open to extension packages. -/
@[req "REQ-23228-4.7-001"]
structure MrfInterface where
  packages : List String := []
  deriving DecidableEq, Repr

def MrfInterface.extend (i : MrfInterface) (p : String) : MrfInterface :=
  { packages := i.packages ++ [p] }

theorem package_added (i : MrfInterface) (p : String) : p ∈ (i.extend p).packages :=
  List.mem_append_right _ List.mem_cons_self

/-- A group has a globally unique identifier in Public Service Identity form, and one AS can
create it over Ut for use by several services hosted on other AS. -/
@[req "REQ-23228-4.10.1-001" "REQ-23228-4.10.2-001" "REQ-23228-4.10.2-002"]
structure Group where
  id : Psi
  services : List String
  deriving Repr

def createGroup (groups : List Group) (g : Group) : List Group :=
  if groups.any (·.id.uri == g.id.uri) then groups else groups ++ [g]

theorem group_ids_unique (gs : List Group) (g : Group)
    (h : (gs.map (·.id.uri)).Nodup) : ((createGroup gs g).map (·.id.uri)).Nodup := by
  unfold createGroup
  split
  · exact h
  · rename_i hn
    rw [List.map_append, List.nodup_append]
    refine ⟨h, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    subst hb
    intro e
    exact hn (List.any_eq_true.2 ⟨x, hx, by simpa using e⟩)

/-- IM CN subsystem user data can be held in Generic User Profile format. -/
@[req "REQ-23228-4.11-001"]
structure GupComponent where
  componentType : String
  data : List (String × String)
  deriving DecidableEq, Repr

def toGup (u : PublicEntry) : GupComponent :=
  { componentType := "IMS", data := [("publicIdentity", u.id.value),
    ("serviceProfile", u.profile.name)] }

/-! ## 4.12: NAT traversal -/

/-- The behaviour of a NAT (RFC 4787). -/
inductive NatDependence where
  | endpointIndependent | addressDependent | addressAndPortDependent
  deriving DecidableEq, Repr

structure Nat_ where
  mapping : NatDependence
  filtering : NatDependence
  deriving DecidableEq, Repr

/-- A UE behind any NAT or NAPT reaches the P-CSCF: outbound traffic opens the mapping, and the
P-CSCF answers the source it saw, which every filtering behaviour lets through. -/
@[req "REQ-23228-4.12-001" "REQ-23228-4.12-002"]
def natLetsReply (_n : Nat_) (outbound reply : String × Nat) : Bool := reply == outbound

theorem symmetric_nat_traversed (dest : String × Nat) :
    natLetsReply { mapping := .addressAndPortDependent, filtering := .addressAndPortDependent }
      dest dest = true := by
  simp [natLetsReply]

end FiveGLean.TS23228
