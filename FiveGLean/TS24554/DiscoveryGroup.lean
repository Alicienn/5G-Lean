/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.BroadcastGroupcast
import FiveGLean.TS24554.DiscoveryPc5

/-!
# TS 24.554 clause 6.2.15: group member discovery

Models A (announcement) and B (solicitation and response) over PC5 for UEs of a discovery
group. Keys are configured or derived from the PSDK; the MIC is a parameter.
-/

namespace FiveGLean.TS24554.Discovery

/-- PC5 message types of tables 10.2.1.5 to 10.2.1.7. -/
inductive GroupType where
  | announcement | solicitation | response
  deriving Repr, DecidableEq

structure GroupMessage where
  type : GroupType
  /-- Announcer, discoverer or discoveree user info. -/
  userInfo : Nat
  groupId : List UInt8
  target : Option Nat := none
  mic : List UInt8
  counterLsb : BitVec 4
  metadata : Option (List UInt8) := none
  deriving Repr, DecidableEq

structure GroupSend where
  message : GroupMessage
  sourceL2 : Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

structure Member where
  userInfo : Nat
  groupId : List UInt8
  /-- A layer-2 group ID configured for the application layer group. -/
  configuredL2 : Option Nat := none
  sourceL2 : Nat

/-- The configured layer-2 group ID, or the 24 least significant bits of the SHA-256 of the
application layer group ID. -/
@[req "REQ-24554-6.2.15.2.1.2-011" "REQ-24554-6.2.15.2.1.2-012" "REQ-24554-6.2.15.2.1.2-013"
  "REQ-24554-6.2.15.2.1.4-002"]
def groupDestination (m : Member) : Nat :=
  m.configuredL2.getD (Broadcast.groupL2Id m.groupId)

@[req "REQ-24554-6.2.15.2.1.4-003" "REQ-24554-6.2.15.2.1.4-004" "REQ-24554-6.2.15.2.1.4-005"
  "REQ-24554-6.2.15.2.1.4-006"]
theorem unconfigured_hashes (m : Member) (h : m.configuredL2 = none) :
    groupDestination m = Broadcast.groupL2Id m.groupId := by simp [groupDestination, h]

@[req "REQ-24554-6.2.15.2.2.2-011" "REQ-24554-6.2.15.2.2.2-012" "REQ-24554-6.2.15.2.2.2-013"]
theorem configured_used (m : Member) (l : Nat) (h : m.configuredL2 = some l) :
    groupDestination m = l := by simp [groupDestination, h]

def buildGroup (sec : Pc5Security) (s : Sender) (m : Member) (type : GroupType)
    (target : Option Nat) (metadata : Option (List UInt8)) : GroupMessage :=
  { type, userInfo := m.userInfo, groupId := m.groupId, target,
    mic := sec.mic (sec.protect s.counter m.groupId) s.counter,
    counterLsb := s.counter.extractLsb' 0 4, metadata }

/-! ## Model A -/

@[req "REQ-24554-6.2.15.2.1.2-001" "REQ-24554-6.2.15.2.1.2-002" "REQ-24554-6.2.15.2.1.2-003"
  "REQ-24554-6.2.15.2.1.2-004"]
def announceGroup (sec : Pc5Security) (s : Sender) (m : Member)
    (metadata : Option (List UInt8)) : Option GroupSend :=
  if maySend s then
    some { message := buildGroup sec s m .announcement none metadata,
           sourceL2 := m.sourceL2, destinationL2 := groupDestination m }
  else none

@[req "REQ-24554-6.2.15.2.1.2-005" "REQ-24554-6.2.15.2.1.2-006" "REQ-24554-6.2.15.2.1.2-007"
  "REQ-24554-6.2.15.2.1.2-008"]
theorem announceGroup_fields (sec : Pc5Security) (s : Sender) (m : Member)
    (md : Option (List UInt8)) (p : GroupSend) (h : announceGroup sec s m md = some p) :
    p.message.type = .announcement ∧ p.message.groupId = m.groupId ∧
    p.message.userInfo = m.userInfo ∧ p.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold announceGroup at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-6.2.15.2.1.2-009" "REQ-24554-6.2.15.2.1.2-010" "REQ-24554-6.2.15.2.1.2-014"
  "REQ-24554-6.2.15.2.1.2-015"]
theorem announceGroup_sent (sec : Pc5Security) (s : Sender) (m : Member)
    (md : Option (List UInt8)) (p : GroupSend) (h : announceGroup sec s m md = some p) :
    p.message.metadata = md ∧ p.sourceL2 = m.sourceL2 ∧
    p.destinationL2 = groupDestination m := by
  unfold announceGroup at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- Announcing and responding stop on request or when the UE leaves the group. -/
@[req "REQ-24554-6.2.15.2.1.2-016" "REQ-24554-6.2.15.2.1.3-001" "REQ-24554-6.2.15.2.1.3-002"]
def groupActive (requested memberOfGroup : Bool) : Bool := requested && memberOfGroup

@[req "REQ-24554-6.2.15.2.1.4-001"]
def monitorsGroup (triggered authorised : Bool) : Bool := triggered && authorised

/-- A received message: unprotect with the DUSK and DUCK, verify with the DUIK, and accept
only the monitored group. -/
@[req "REQ-24554-6.2.15.2.1.4-007" "REQ-24554-6.2.15.2.1.4-008" "REQ-24554-6.2.15.2.1.4-009"
  "REQ-24554-6.2.15.2.1.4-010"]
def acceptsGroup (verify : GroupMessage → Bool) (m : Member) (expected : GroupType)
    (msg : GroupMessage) : Bool :=
  verify msg && msg.type == expected && msg.groupId == m.groupId

theorem accepts_own_group (v : GroupMessage → Bool) (m : Member) (t : GroupType)
    (msg : GroupMessage) (h : acceptsGroup v m t msg = true) : msg.groupId = m.groupId := by
  simp [acceptsGroup] at h
  exact h.2

@[req "REQ-24554-6.2.15.2.1.5-001" "REQ-24554-6.2.15.2.1.5-002"]
def stopsGroupMonitoring (requested memberOfGroup : Bool) : Bool :=
  !groupActive requested memberOfGroup

/-! ## Model B -/

@[req "REQ-24554-6.2.15.2.2.2-001" "REQ-24554-6.2.15.2.2.2-002" "REQ-24554-6.2.15.2.2.2-003"
  "REQ-24554-6.2.15.2.2.2-004"]
def solicitGroup (sec : Pc5Security) (s : Sender) (m : Member) (target : Option Nat) :
    Option GroupSend :=
  if maySend s then
    some { message := buildGroup sec s m .solicitation target none,
           sourceL2 := m.sourceL2, destinationL2 := groupDestination m }
  else none

@[req "REQ-24554-6.2.15.2.2.2-005" "REQ-24554-6.2.15.2.2.2-006" "REQ-24554-6.2.15.2.2.2-007"
  "REQ-24554-6.2.15.2.2.2-008"]
theorem solicitGroup_fields (sec : Pc5Security) (s : Sender) (m : Member) (t : Option Nat)
    (p : GroupSend) (h : solicitGroup sec s m t = some p) :
    p.message.groupId = m.groupId ∧ p.message.target = t ∧
    p.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold solicitGroup at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-6.2.15.2.2.2-009" "REQ-24554-6.2.15.2.2.2-010" "REQ-24554-6.2.15.2.2.2-014"
  "REQ-24554-6.2.15.2.2.2-015"]
theorem solicitGroup_sent (sec : Pc5Security) (s : Sender) (m : Member) (t : Option Nat)
    (p : GroupSend) (h : solicitGroup sec s m t = some p) :
    p.message.type = .solicitation ∧ p.sourceL2 = m.sourceL2 ∧
    p.destinationL2 = groupDestination m := by
  unfold solicitGroup at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- The discoverer accepts responses of its group and then considers the other UE
discovered. -/
@[req "REQ-24554-6.2.15.2.2.2-016" "REQ-24554-6.2.15.2.2.2-017" "REQ-24554-6.2.15.2.2.2-018"
  "REQ-24554-6.2.15.2.2.2-019"]
def onGroupResponse (verify : GroupMessage → Bool) (m : Member) (msg : GroupMessage) :
    Option Nat :=
  if acceptsGroup verify m .response msg then some msg.userInfo else none

@[req "REQ-24554-6.2.15.2.2.2-020"]
theorem discovered_same_group (v : GroupMessage → Bool) (m : Member) (msg : GroupMessage)
    (u : Nat) (h : onGroupResponse v m msg = some u) : msg.groupId = m.groupId := by
  unfold onGroupResponse at h
  split at h
  · exact accepts_own_group v m .response msg (by assumption)
  · cases h

@[req "REQ-24554-6.2.15.2.2.3-001" "REQ-24554-6.2.15.2.2.3-002"]
def stopsSolicitingGroup (requested memberOfGroup : Bool) : Bool :=
  stopsGroupMonitoring requested memberOfGroup

/-- A discoveree answers a solicitation of its group, addressed to it or to nobody. -/
@[req "REQ-24554-6.2.15.2.2.4-001" "REQ-24554-6.2.15.2.2.4-002" "REQ-24554-6.2.15.2.2.4-003"
  "REQ-24554-6.2.15.2.2.4-004"]
def answersGroup (verify : GroupMessage → Bool) (m : Member) (msg : GroupMessage) : Bool :=
  acceptsGroup verify m .solicitation msg && msg.target.all (· == m.userInfo)

@[req "REQ-24554-6.2.15.2.2.4-005"]
theorem answers_verified (v : GroupMessage → Bool) (m : Member) (msg : GroupMessage)
    (h : answersGroup v m msg = true) : v msg = true := by
  simp [answersGroup, acceptsGroup] at h
  exact h.1.1.1

/-- The response returns to the discoverer's source layer-2 ID. -/
@[req "REQ-24554-6.2.15.2.2.4-006" "REQ-24554-6.2.15.2.2.4-007" "REQ-24554-6.2.15.2.2.4-008"
  "REQ-24554-6.2.15.2.2.4-009"]
def respondGroup (sec : Pc5Security) (s : Sender) (m : Member)
    (metadata : Option (List UInt8)) (solicitationSource : Nat) : Option GroupSend :=
  if maySend s then
    some { message := buildGroup sec s m .response none metadata,
           sourceL2 := m.sourceL2, destinationL2 := solicitationSource }
  else none

@[req "REQ-24554-6.2.15.2.2.4-010" "REQ-24554-6.2.15.2.2.4-011" "REQ-24554-6.2.15.2.2.4-012"
  "REQ-24554-6.2.15.2.2.4-013"]
theorem respondGroup_fields (sec : Pc5Security) (s : Sender) (m : Member)
    (md : Option (List UInt8)) (src : Nat) (p : GroupSend)
    (h : respondGroup sec s m md src = some p) :
    p.message.type = .response ∧ p.message.metadata = md ∧
    p.message.counterLsb = s.counter.extractLsb' 0 4 ∧ p.message.userInfo = m.userInfo := by
  unfold respondGroup at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-6.2.15.2.2.4-014" "REQ-24554-6.2.15.2.2.4-015" "REQ-24554-6.2.15.2.2.4-016"]
theorem respondGroup_to_source (sec : Pc5Security) (s : Sender) (m : Member)
    (md : Option (List UInt8)) (src : Nat) (p : GroupSend)
    (h : respondGroup sec s m md src = some p) :
    p.destinationL2 = src ∧ p.sourceL2 = m.sourceL2 := by
  unfold respondGroup at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

@[req "REQ-24554-6.2.15.2.2.5-001" "REQ-24554-6.2.15.2.2.5-002"]
def stopsResponding (requested memberOfGroup : Bool) : Bool :=
  stopsGroupMonitoring requested memberOfGroup

end FiveGLean.TS24554.Discovery
