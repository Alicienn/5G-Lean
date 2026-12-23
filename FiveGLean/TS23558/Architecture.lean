/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23558.Federation

/-!
# TS 23.558 clauses 5.2 and 6: the architecture

The functional entities, the reference points between them, how many partners each may have
(clause 6.6), and the security requirements of clause 5.2.6.

`Links.connect` builds a deployment one association at a time; `Links.connect_wf` shows that an
AC keeps one EEC, an EAS one EES and a CAS one CES.
-/

namespace FiveGLean.TS23558

open FiveGLean.TS29122.Procs (Store)
open FiveGLean.Spec

/-! ## Entities and reference points -/

/-- The entities of the architecture. -/
inductive Entity where
  | ac
  | eec
  | ecs
  | ees
  | eas
  | ces
  | cas
  | core
  deriving Repr, DecidableEq

/-- The entities of the Edge Enabler Layer. -/
def Entity.isEel : Entity → Bool
  | .eec | .ecs | .ees | .ces => true
  | _ => false

/-- The reference points (clauses 6.5 and 6.6.3). -/
inductive RefPoint where
  | edge1
  | edge3
  | edge4
  | edge5
  | edge6
  | edge9
  | edge10
  | eci1
  | eci2
  | eci3
  | eci4
  | cloud1
  | cloud2
  deriving Repr, DecidableEq

/-- The two ends of a reference point. -/
def RefPoint.ends : RefPoint → Entity × Entity
  | .edge1 => (.eec, .ees)
  | .edge3 => (.eas, .ees)
  | .edge4 => (.eec, .ecs)
  | .edge5 => (.ac, .eec)
  | .edge6 => (.ees, .ecs)
  | .edge9 => (.ees, .ees)
  | .edge10 => (.ecs, .ecs)
  | .eci1 => (.cas, .ees)
  | .eci2 => (.cas, .ecs)
  | .eci3 => (.ces, .ecs)
  | .eci4 => (.ces, .ees)
  | .cloud1 => (.cas, .ces)
  | .cloud2 => (.ces, .ces)

/-- On these reference points the first end has one partner only. -/
def RefPoint.singlePartner : RefPoint → Bool
  | .edge3 | .edge5 | .cloud1 => true
  | _ => false

/-- One association over a reference point. -/
structure Link where
  point : RefPoint
  first : String
  second : String
  deriving Repr, DecidableEq

/-- A new association is refused only when the first end already has its single partner. -/
def mayConnect (links : List Link) (l : Link) : Bool :=
  !(l.point.singlePartner &&
    links.any fun m => m.point == l.point && m.first == l.first && m.second != l.second)

/-- Add an association when it is allowed. -/
def Links.connect (links : List Link) (l : Link) : List Link :=
  if mayConnect links l then l :: links else links

/-- On a single partner reference point the first end has one partner. -/
def Links.WF (links : List Link) : Prop :=
  ∀ a ∈ links, ∀ b ∈ links, a.point = b.point → a.first = b.first →
    a.point.singlePartner = true → a.second = b.second

/-- An AC communicates with only one EEC, an EAS with only one EES of its EDN and a CAS with
only one CES of its cloud DN. -/
@[req "REQ-23558-6.6.3.5-001" "REQ-23558-6.6.3.3-001" "REQ-23558-6.6.3.13-001"]
theorem Links.connect_wf (links : List Link) (l : Link) (h : Links.WF links) :
    Links.WF (Links.connect links l) := by
  unfold Links.connect
  split
  · rename_i hm
    have key : ∀ m ∈ links, m.point = l.point → m.first = l.first →
        l.point.singlePartner = true → m.second = l.second := by
      intro m hmem hp hf hs
      by_cases hne : m.second = l.second
      · exact hne
      · have : links.any (fun m => m.point == l.point && m.first == l.first &&
            m.second != l.second) = true :=
          List.any_eq_true.mpr ⟨m, hmem, by simp [hp, hf, hne]⟩
        simp [mayConnect, hs, this] at hm
    intro a ha b hb hp hf hs
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [ha, hb]
    · rw [ha] at hp hf hs ⊢
      exact (key b hb hp.symm hf.symm hs).symm
    · rw [hb] at hp hf ⊢
      exact key a ha hp hf (hp ▸ hs)
    · exact h a ha b hb hp hf hs
  · exact h

/-- The reference points with several partners accept every new association. -/
theorem mayConnect_many (links : List Link) (l : Link) (h : l.point.singlePartner = false) :
    mayConnect links l = true := by
  simp [mayConnect, h]

/-- One EEC communicates with several EESs, and one EES with several EECs. -/
@[req "REQ-23558-6.6.3.2-001" "REQ-23558-6.6.3.2-002"]
theorem edge1_many (links : List Link) (eec ees : String) :
    mayConnect links ⟨.edge1, eec, ees⟩ = true := mayConnect_many _ _ rfl

/-- The second end of a single partner reference point has several partners: one EES serves
several EASs, one EEC several ACs and one CES several CASs. -/
@[req "REQ-23558-6.6.3.3-002" "REQ-23558-6.6.3.5-002" "REQ-23558-6.6.3.13-002"]
theorem second_end_many (p : RefPoint) (a b s : String) :
    mayConnect [⟨p, a, s⟩] ⟨p, b, s⟩ = true := by
  simp [mayConnect]

/-- One EEC communicates with several ECSs, and one ECS with several EECs. -/
@[req "REQ-23558-6.6.3.4-001" "REQ-23558-6.6.3.4-002"]
theorem edge4_many (links : List Link) (eec ecs : String) :
    mayConnect links ⟨.edge4, eec, ecs⟩ = true := mayConnect_many _ _ rfl

/-- EES and ECS, EES and EES, ECS and ECS: several partners. -/
@[req "REQ-23558-6.6.3.6-001" "REQ-23558-6.6.3.6-002" "REQ-23558-6.6.3.7-001"
  "REQ-23558-6.6.3.8-001"]
theorem edge6_9_10_many (links : List Link) (a b : String) :
    mayConnect links ⟨.edge6, a, b⟩ = true ∧ mayConnect links ⟨.edge9, a, b⟩ = true ∧
      mayConnect links ⟨.edge10, a, b⟩ = true :=
  ⟨mayConnect_many _ _ rfl, mayConnect_many _ _ rfl, mayConnect_many _ _ rfl⟩

/-- CAS with EESs and with ECSs: several partners in both directions. -/
@[req "REQ-23558-6.6.3.9-001" "REQ-23558-6.6.3.9-002" "REQ-23558-6.6.3.10-001"
  "REQ-23558-6.6.3.10-002"]
theorem eci1_2_many (links : List Link) (a b : String) :
    mayConnect links ⟨.eci1, a, b⟩ = true ∧ mayConnect links ⟨.eci2, a, b⟩ = true :=
  ⟨mayConnect_many _ _ rfl, mayConnect_many _ _ rfl⟩

/-- CES with ECSs and with EESs: several partners in both directions. -/
@[req "REQ-23558-6.6.3.11-001" "REQ-23558-6.6.3.11-002" "REQ-23558-6.6.3.12-001"
  "REQ-23558-6.6.3.12-002"]
theorem eci3_4_many (links : List Link) (a b : String) :
    mayConnect links ⟨.eci3, a, b⟩ = true ∧ mayConnect links ⟨.eci4, a, b⟩ = true :=
  ⟨mayConnect_many _ _ rfl, mayConnect_many _ _ rfl⟩

/-- One CES communicates with several CESs. -/
@[req "REQ-23558-6.6.3.14-001"]
theorem cloud2_many (links : List Link) (a b : String) :
    mayConnect links ⟨.cloud2, a, b⟩ = true := mayConnect_many _ _ rfl

/-- EDGE-9 may link EESs of the same EDN or of different ones. -/
@[req "REQ-23558-6.5.10-001"]
def edge9Allowed (_firstEdn _secondEdn : String) : Bool := true

/-- A CAS outside the EDN, in a cloud DN, may interact with the entities of the layer, with the
CES in particular, for example for service continuity. -/
@[req "REQ-23558-6.2-002" "REQ-23558-6.2-003" "REQ-23558-6.9.1-001"]
def casPeers : List Entity :=
  [RefPoint.eci1, .eci2, .cloud1].map fun p => p.ends.2

example : casPeers = [.ees, .ecs, .ces] := by decide

/-- The CES exposes capabilities that the CAS uses. -/
@[req "REQ-23558-6.8.1-001"]
def cesExposes : Entity × Entity := RefPoint.cloud1.ends

/-- How two entities interact in a representation of the architecture. -/
inductive Interface where
  | serviceBased
  | referencePoint
  deriving Repr, DecidableEq

/-- In the service-based representation the functions of the layer interact only through
service-based interfaces. -/
@[req "REQ-23558-6.2-001"]
def interactionAllowed (serviceBasedView : Bool) (source : Entity) (i : Interface) : Bool :=
  !(serviceBasedView && source.isEel) || i == .serviceBased

/-! ## Where the entities are deployed (clause 6.6.2) -/

/-- A deployment of the layer. -/
structure Deployment where
  /-- ACs and EECs by UE. -/
  acs : List (String × String) := []
  eecs : List (String × String) := []
  /-- ECSs with the EDNs that they support, and who deploys them. -/
  ecss : List (String × List String × String) := []
  /-- ECS-ERs and who deploys them. -/
  ecsErs : List (String × String) := []
  /-- EESs, EASs by EDN, with the ECSP of the EES. -/
  eess : List (String × String × String) := []
  eass : List (String × String) := []
  /-- CESs and CASs by cloud DN. -/
  cess : List (String × String × String) := []
  cass : List (String × String) := []
  deriving Repr, DecidableEq

/-- The ECSs that support an EDN. -/
def Deployment.ecsOf (d : Deployment) (edn : String) : List String :=
  (d.ecss.filter (·.2.1.contains edn)).map (·.1)

/-- The entities of a kind that are located at one place. -/
def locatedAt (l : List (String × String)) (place : String) : List String :=
  (l.filter (·.2 == place)).map (·.1)

/-- A UE may host several ACs and several EECs. -/
@[req "REQ-23558-6.6.2.2-001" "REQ-23558-6.6.2.3-001"]
def Deployment.clientsOf (d : Deployment) (ue : String) : List String × List String :=
  (locatedAt d.acs ue, locatedAt d.eecs ue)

/-- An EDN may have several ECSs, an ECS several EDNs, and both PLMN operators and ECSPs may
deploy ECSs and an ECS-ER. -/
@[req "REQ-23558-6.6.2.4-001" "REQ-23558-6.6.2.4-002" "REQ-23558-6.6.2.4-003"
  "REQ-23558-6.6.2.4-004"]
def Deployment.ecsDeployers (d : Deployment) : List (String × String) :=
  d.ecss.map fun e => (e.1, e.2.2)

@[req "REQ-23558-6.6.2.4-005" "REQ-23558-6.6.2.4-006"]
def Deployment.ecsErOf (d : Deployment) (deployer : String) : List String :=
  locatedAt d.ecsErs deployer

/-- An EDN may host several EESs, also several per ECSP, and several EASs. -/
@[req "REQ-23558-6.6.2.5-001" "REQ-23558-6.6.2.5-002" "REQ-23558-6.6.2.6-001"]
def Deployment.serversOf (d : Deployment) (edn ecsp : String) : List String × List String :=
  ((d.eess.filter fun e => e.2.1 == edn && e.2.2 == ecsp).map (·.1), locatedAt d.eass edn)

/-- A cloud DN may host a CES per ECSP and several CASs. -/
@[req "REQ-23558-6.6.2.7-001" "REQ-23558-6.6.2.8-001"]
def Deployment.cloudOf (d : Deployment) (dn ecsp : String) : Option String × List String :=
  (((d.cess.find? fun e => e.2.1 == dn && e.2.2 == ecsp).map (·.1)), locatedAt d.cass dn)

/-- One ECS can support two EDNs while another ECS supports one of them too. -/
example : ({ ecss := [("a", ["1", "2"], "op"), ("b", ["1"], "ecsp")] } : Deployment).ecsOf "1" =
    ["a", "b"] := by decide

/-! ## Security and privacy (clause 5.2.6) -/

/-- The credentials with which the UE and the edge functional entities can authenticate. -/
inductive Credential where
  | threeGpp (subscriber : String)
  | application (id : String)
  deriving Repr, DecidableEq

/-- Which credentials a deployment accepts. -/
structure SecurityPolicy where
  accepts3gpp : Bool := true
  acceptsApplication : Bool := true
  valid : Credential → Bool

/-- Either 3GPP or application specific credentials, or both, may be used. -/
@[req "REQ-23558-5.2.6.2-005"]
def SecurityPolicy.accepts (p : SecurityPolicy) : Credential → Bool
  | .threeGpp s => p.accepts3gpp && p.valid (.threeGpp s)
  | .application i => p.acceptsApplication && p.valid (.application i)

/-- One side of a communication: what it presents and whether the other authorizes it. -/
structure Peer where
  credential : Credential
  authorized : Bool

/-- A protected session exists only when both sides authenticate and are authorized, whether
they are a client and a server or two servers, and whether or not they are in the trust domain
of the 3GPP system. -/
@[req "REQ-23558-5.2.6.2-006" "REQ-23558-5.2.6.2-003" "REQ-23558-5.2.6.2-004"]
def establish (p : SecurityPolicy) (a b : Peer) (_sameTrustDomain : Bool) : Bool :=
  p.accepts a.credential && a.authorized && p.accepts b.credential && b.authorized

/-- Authentication and authorization are mutual, in every trust domain. -/
theorem establish_mutual (p : SecurityPolicy) (a b : Peer) (d : Bool)
    (h : establish p a b d = true) :
    a.authorized = true ∧ b.authorized = true ∧ p.accepts a.credential = true ∧
      p.accepts b.credential = true := by
  simp only [establish, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.2, h.1.1.1, h.1.2⟩

/-- An EAS obtains sensitive information of a user, such as the location, only with the
authorization of the user, and receives the identifier that protects privacy. -/
@[req "REQ-23558-5.2.6.2-007" "REQ-23558-5.2.6.2-008"]
def userInfo (userAuthorized : Bool) (location : Location) (edgeUeId : String) :
    Option (String × Location) :=
  if userAuthorized then some (edgeUeId, location) else none

theorem userInfo_authorized (b : Bool) (l : Location) (u : String) (r : String × Location)
    (h : userInfo b l u = some r) : b = true := by
  unfold userInfo at h
  split at h
  · assumption
  · simp at h

/-! ## Traffic routing over N6 (clause 5.2.8) -/

/-- The traffic of a UE is routed to the EAS that the AF influence names. -/
@[req "REQ-23558-5.2.8.2-001"]
def influenceRoute (routes : Store String) (ue eas : String) : Store String := routes.put ue eas

theorem influenceRoute_get (r : Store String) (u e : String) :
    (influenceRoute r u e).get u = some e := Store.get_put r u e

end FiveGLean.TS23558
