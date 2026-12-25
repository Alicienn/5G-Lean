/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Ie.Part1

/-!
# TS 29.244 clause 5.22: PFCP sessions controlled by an SMF set

One association per SMF set (SSET) or one per SMF of the set (MPAS), takeover and
redirection of sessions, and restoration with FQ-CSIDs and Group Ids.
-/

namespace FiveGLean.TS29244.SmfSet

/-- The two ways an SMF set controls sessions. -/
inductive Model where
  | sset
  | mpas
  deriving DecidableEq, Repr

/-- A UPF that supports SMF sets supports MPAS and may support SSET; it
allocates UE addresses with either of them. -/
def upfValid (smfSetSupport mpas ueip : Bool) : Bool :=
  (!smfSetSupport || mpas) && (!mpas || ueip)

/-- The SSET and MPAS support that a UPF advertises: one that can be controlled by an SMF set
supports MPAS, and supports SSET only if it chooses to. -/
@[req "REQ-29244-5.22.1-002"]
def upfSetFeatures (controlledBySet sset mpas : Bool) : Bool × Bool :=
  (sset, mpas || controlledBySet)

theorem upfSetFeatures_mpas (sset mpas : Bool) :
    upfSetFeatures true sset mpas = (sset, true) := by
  cases mpas <;> rfl

/-- The nodes the requirements also apply to. -/
inductive NodeKind where
  | smfUpf
  | combinedPgw
  | multicast
  | combinedMulticast
  deriving DecidableEq, Repr

/-- A PFCP entity: an SMF instance and one of its addresses. -/
structure Entity where
  smf : Nat
  address : Nat
  preferred : Bool := false
  alive : Bool := true
  deriving DecidableEq, Repr

/-- A PFCP association of the UPF. -/
structure Association where
  nodeId : Nat
  smfSet : Nat
  model : Model
  alternatives : List Entity
  deriving DecidableEq, Repr

/-- SSET uses one association per set, the Node ID being the set's FQDN. -/
def ssetAssociation (setFqdn : Nat) (alternatives : List Entity) : Association :=
  ⟨setFqdn, setFqdn, .sset, alternatives⟩

/-- MPAS uses one association per SMF, which gives its own Node ID and the SMF
Set ID, also when the UPF initiates the setup. -/
def mpasAssociation (nodeId setId : Nat) (alternatives : List Entity) : Association :=
  ⟨nodeId, setId, .mpas, alternatives⟩

/-- All SMFs of one set indicate the same SMF Set ID. -/
def sameSetId (l : List Association) (setId : Nat) : Bool := l.all (·.smfSet == setId)

/-- A PFCP session as the SMF set and the UPF see it. -/
structure Session where
  cpSeid : Nat
  cpAddress : Nat
  smfSet : Nat
  owner : Nat
  alternatives : List Entity := []
  groupId : Option Nat := none
  fqCsid : Option Nat := none
  deriving DecidableEq, Repr

/-- The CP F-SEID is unique within the SMF set. -/
@[req "REQ-29244-5.22.2-006" "REQ-29244-5.22.3-015"]
def fSeidUnique (sessions : List Session) : Bool :=
  decide (sessions.map fun s => (s.smfSet, s.cpAddress, s.cpSeid)).Nodup

/-- A CP SEID that no session of the list uses. -/
def freshCpSeid (sessions : List Session) : Nat :=
  (sessions.map (·.cpSeid)).foldr max 0 + 1

theorem cpSeid_lt_freshCpSeid (sessions : List Session) (s : Session) (h : s ∈ sessions) :
    s.cpSeid < freshCpSeid sessions := by
  induction sessions with
  | nil => cases h
  | cons x xs ih =>
    simp only [freshCpSeid, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

/-- A session that the SMF set adds with a fresh CP SEID keeps the CP F-SEID unique within the
set. -/
@[req "REQ-29244-5.22.2-007" "REQ-29244-5.22.3-016"]
theorem fSeidUnique_cons_fresh (sessions : List Session) (s : Session)
    (h : fSeidUnique sessions = true) :
    fSeidUnique ({ s with cpSeid := freshCpSeid sessions } :: sessions) = true := by
  simp only [fSeidUnique, decide_eq_true_eq] at h ⊢
  rw [List.map_cons, List.nodup_cons]
  refine ⟨fun hmem => ?_, h⟩
  obtain ⟨y, hy, he⟩ := List.mem_map.1 hmem
  have hlt := cpSeid_lt_freshCpSeid sessions y hy
  simp only [Prod.mk.injEq] at he
  omega

/-- Which SMFs may send requests for a session: any SMF of the same set. -/
@[req "REQ-29244-5.22.3-017"]
def mayRequest (requesterSet : Nat) (s : Session) : Bool := requesterSet == s.smfSet

/-- Session level alternative addresses replace those of the association, if the UP function
supports them. -/
@[req "REQ-29244-5.22.2-005" "REQ-29244-5.22.3-007"]
def alternatives (upSupports : Bool) (a : Association) (s : Session) : List Entity :=
  if upSupports && !s.alternatives.isEmpty then s.alternatives else a.alternatives

/-- Preferred entities first, then the others. -/
@[req "REQ-29244-5.22.2-004" "REQ-29244-5.22.2-011" "REQ-29244-5.22.3-006"
  "REQ-29244-5.22.3-026"]
def selectAlternative (l : List Entity) : Option Entity :=
  (l.filter (fun e => e.preferred && e.alive) ++ l.filter (·.alive)).head?

theorem selectAlternative_alive (l : List Entity) (e : Entity)
    (h : selectAlternative l = some e) : e.alive = true := by
  unfold selectAlternative at h
  have := List.mem_of_head? h
  simp at this
  rcases this with ⟨_, _, h2⟩ | ⟨_, h2⟩ <;> exact h2

theorem selectAlternative_preferred (l : List Entity) (e : Entity)
    (h : ∃ p ∈ l, p.preferred = true ∧ p.alive = true) (hs : selectAlternative l = some e) :
    e.preferred = true := by
  obtain ⟨p, hp, h1, h2⟩ := h
  unfold selectAlternative at hs
  have hne : l.filter (fun e => e.preferred && e.alive) ≠ [] := by
    intro hnil
    have := List.filter_eq_nil_iff.1 hnil p hp
    simp [h1, h2] at this
  cases hf : l.filter (fun e => e.preferred && e.alive) with
  | nil => exact absurd hf hne
  | cons x xs =>
    rw [hf] at hs
    simp at hs
    subst hs
    have := List.mem_filter.1 (hf ▸ List.mem_cons_self : x ∈ l.filter _)
    simp at this
    exact this.2.1

/-- How the UPF finds an alternative SMF: the alternative addresses, else the SMF
set FQDN through DNS or NRF. -/
def discover (alts : List Entity) (dns : List Entity) : Option Entity :=
  (selectAlternative alts).orElse fun _ => selectAlternative dns

/-- The UPF sends to another entity when the current one does not answer or sent a
GTP-U Error Indication. -/
def mustMove (unresponsive errorIndication : Bool) : Bool := unresponsive || errorIndication

/-- A session related request from the UPF. -/
structure UpfRequest where
  seid : Nat
  cpFSeid : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- Request to a new entity: SEID zero in the header and the previous CP
F-SEID. -/
@[req "REQ-29244-5.22.2-013" "REQ-29244-5.22.2-016" "REQ-29244-5.22.3-023"
  "REQ-29244-5.22.3-027"]
def requestToNewEntity (s : Session) : UpfRequest := ⟨0, some (s.cpAddress, s.cpSeid)⟩

theorem requestToNewEntity_seid (s : Session) : (requestToNewEntity s).seid = 0 := rfl

/-- When the CP F-SEID address does not answer, or the SMF sent a GTP-U Error Indication, the
UPF sends the request to another PFCP entity. -/
@[req "REQ-29244-5.22.2-010"]
def moveRequest (s : Session) (alts dns : List Entity) (unresponsive errorIndication : Bool) :
    Option (Entity × UpfRequest) :=
  if mustMove unresponsive errorIndication then
    (discover (alts.filter (·.address != s.cpAddress))
      (dns.filter (·.address != s.cpAddress))).map (·, requestToNewEntity s)
  else none

/-- The SMF's answer to such a request. -/
inductive Answer where
  | takeOver (s : Session)
  | redirect (cause : Nat) (newAddress : Nat)
  | forwarded (s : Session)
  deriving Repr

/-- The SMF takes over, or rejects the request with the cause "Redirection Requested" and the
address of the entity to contact. -/
@[req "REQ-29244-5.22.2-014" "REQ-29244-5.22.2-015" "REQ-29244-5.22.3-021"
  "REQ-29244-5.22.3-022"]
def answer (me : Entity) (s : Session) (r : UpfRequest) (overloaded : Bool)
    (other : Nat) : Option Answer :=
  if r.seid != 0 || r.cpFSeid != some (s.cpAddress, s.cpSeid) then none
  else if overloaded then some (.redirect (Ie.causeFor .redirection) other)
  else some (.takeOver { s with owner := me.smf, cpAddress := me.address })

/-- A forwarded request is answered by the new entity, which gives its CP
F-SEID. -/
def forward (s : Session) (new : Entity) (seid : Option Nat) : Answer :=
  .forwarded { s with owner := new.smf, cpAddress := new.address, cpSeid := seid.getD s.cpSeid }

/-- An SMF updates the CP F-SEID in a modification; the new one provides its own
Node ID. -/
def updateFSeid (s : Session) (address : Nat) (seid : Option Nat) (nodeId : Nat) : Session :=
  { s with cpAddress := address, cpSeid := seid.getD s.cpSeid, owner := nodeId }

/-- Report types of the move report. -/
inductive Report where
  | uisr
  | other (type : Nat)
  deriving DecidableEq, Repr

/-- The report that moves a session: UISR if nothing else is to be reported or
uplink packets wait, with the pending flag in the latter case. -/
@[req "REQ-29244-5.22.2-021" "REQ-29244-5.22.2-022" "REQ-29244-5.22.2-023"
  "REQ-29244-5.22.2-024"]
def moveReport (other : Option Nat) (pendingUplink : Bool) : Report × Bool :=
  if pendingUplink then (.uisr, true)
  else match other with
    | none => (.uisr, false)
    | some t => (.other t, false)

/-- The same rules under MPAS. -/
theorem moveReport_pending (o : Option Nat) : moveReport o true = (.uisr, true) := rfl

/-- With another report the report type follows its content. -/
theorem moveReport_other (t : Nat) : moveReport (some t) false = (.other t, false) := rfl

/-- Reasons in the SMF Change Reason IE. -/
inductive ChangeReason where
  | notResponding
  | failure
  | setModification
  deriving DecidableEq, Repr

/-! ## MPAS association management (5.22.3) -/

/-- The UPF state: associations and sessions. -/
structure Upf where
  associations : List Association
  sessions : List Session
  deriving Repr

/-- Associations are identified by the Node ID. -/
def find (u : Upf) (nodeId : Nat) : Option Association :=
  u.associations.find? (·.nodeId == nodeId)

/-- A procedure the UPF triggers. -/
inductive UpfEvent where
  /-- SMF restoration procedures (TS 23.527 clause 4.4). -/
  | smfRestoration (s : Session)
  deriving Repr

/-- On a heartbeat failure towards `address`, the UPF triggers SMF restoration for every session
with that CP F-SEID address that the SMFs of a set can control. -/
@[req "REQ-29244-5.22.2-019" "REQ-29244-5.22.3-028"]
def onHeartbeatFailure (u : Upf) (address : Nat) : List UpfEvent :=
  (u.sessions.filter fun s =>
    s.cpAddress == address && u.associations.any (·.smfSet == s.smfSet)).map .smfRestoration

/-- An SMF added to the set establishes its association. -/
def addSmf (u : Upf) (a : Association) : Upf := { u with associations := a :: u.associations }

/-- Release or failure of an association: sessions stay while another association
of the set remains, and move to it; otherwise they are deleted. -/
def release (u : Upf) (nodeId setId : Nat) : Upf :=
  let rest := u.associations.filter (·.nodeId != nodeId)
  match rest.find? (·.smfSet == setId) with
  | some a =>
    ⟨rest, u.sessions.map fun s =>
      if s.owner == nodeId && s.smfSet == setId then { s with owner := a.nodeId } else s⟩
  | none => ⟨rest, u.sessions.filter (·.smfSet != setId)⟩

theorem release_last_deletes (u : Upf) (n s : Nat)
    (h : (u.associations.filter (·.nodeId != n)).find? (·.smfSet == s) = none) :
    ∀ x ∈ (release u n s).sessions, x.smfSet ≠ s := by
  intro x hx
  simp [release, h] at hx
  exact hx.2

/-- The peer detecting a failure removes the association locally. -/
def onFailure (u : Upf) (a : Association) : Upf := release u a.nodeId a.smfSet

/-- Updating the SMF Set ID moves the SMF with its sessions, which stay. -/
@[req "REQ-29244-5.22.3-014"]
def changeSet (u : Upf) (nodeId newSet : Nat) : Upf :=
  ⟨u.associations.map fun a => if a.nodeId == nodeId then { a with smfSet := newSet } else a,
   u.sessions.map fun s => if s.owner == nodeId then { s with smfSet := newSet } else s⟩

theorem changeSet_keeps_sessions (u : Upf) (n s : Nat) :
    (changeSet u n s).sessions.length = u.sessions.length := by simp [changeSet]

/-- A UPF initiated session request may go to any SMF of the set, ready to take
over. -/
def readyToTakeOver (s : Session) (mySet : Nat) : Bool := s.smfSet == mySet

/-! ## Restoration with FQ-CSIDs and Group Ids (5.22.4) -/

/-- A feature combination for this restoration: RESPS and one of the set
models. -/
def respsSupported (resps sset mpas : Bool) : Bool := resps && (sset || mpas)

/-- The Group Id is stored, at most one per session. -/
@[req "REQ-29244-5.22.4-005" "REQ-29244-5.22.4-006"]
def setGroupId (s : Session) (g : Nat) : Session := { s with groupId := some g }

/-- Partial failure handling assigns an FQ-CSID instead. -/
def setFqCsid (s : Session) (c : Nat) : Session := { s with fqCsid := some c }

/-- A session is selected by a set modification through its FQ-CSID, Group Id or
CP address, and moved to a new address. -/
def setModification (csids groups addresses : List Nat) (newAddress : Nat)
    (ss : List Session) : List Session :=
  ss.map fun s =>
    if s.fqCsid.any csids.contains || s.groupId.any groups.contains ||
        addresses.contains s.cpAddress then
      { s with cpAddress := newAddress }
    else s

theorem setModification_length (c g a : List Nat) (n : Nat) (ss : List Session) :
    (setModification c g a n ss).length = ss.length := by simp [setModification]

/-- A report response of the new CP function may bring a new FQ-CSID or Group
Id. -/
@[req "REQ-29244-5.22.4-010"]
def onReportResponse (s : Session) (csid group : Option Nat) : Session :=
  { s with fqCsid := csid.orElse fun _ => s.fqCsid, groupId := group.orElse fun _ => s.groupId }

/-- Clause 5.22.3: the same report rule moves a session between the SMFs of a set. -/
@[req "REQ-29244-5.22.3-031" "REQ-29244-5.22.3-032" "REQ-29244-5.22.3-033"]
def setMoveReport (other : Option Nat) (pendingUplink : Bool) : Report × Bool :=
  moveReport other pendingUplink

end FiveGLean.TS29244.SmfSet
