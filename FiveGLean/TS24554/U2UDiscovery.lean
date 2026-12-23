/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.RelayDiscovery

/-!
# TS 24.554 clause 8a.2.1: UE-to-UE relay discovery over PC5

The extractor numbers clause 8a under `8.2.15.3`. Model A: a relay or source end UE
announces a set of protected user infos; model B: the discoverer end UE solicits through
the relay, which asks the discoveree and returns its answer. MIC and encryption are
parameters.
-/

namespace FiveGLean.TS24554.U2U

open Discovery

inductive MessageType where
  | announcement | solicitation | response
  deriving Repr, DecidableEq

/-- A protected user info with the validity timer derived from the counter LSB length. -/
structure ProtectedInfo where
  userId : Nat
  rsc : Nat
  validity : Nat
  deriving Repr, DecidableEq

structure Message where
  type : MessageType
  relayInfo : Option Nat := none
  rsc : Nat
  plmn : Nat
  /-- The direct discovery set. -/
  userSet : List ProtectedInfo := []
  mic : List UInt8 := []
  counterLsb : BitVec 4 := 0
  hasResources : Bool := true
  announceProhibited : Bool := false
  deriving Repr, DecidableEq

structure Send where
  message : Message
  sourceL2 : Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

/-! ## Security materials and the stored user infos -/

/-- The direct discovery set and the messages are protected with the materials of the
procedure that provisioned them. -/
@[req "REQ-24554-8.2.15.3-001" "REQ-24554-8.2.15.3-002"]
def protectSet (protect : ProtectedInfo → ProtectedInfo) (set : List ProtectedInfo) :
    List ProtectedInfo := set.map protect

@[req "REQ-24554-8.2.15.3-003"]
def mayUseDrx (servedByNgRan : Bool) : Bool := !servedByNgRan

inductive Role where
  | announcing | monitoring
  deriving Repr, DecidableEq

structure Store where
  role : Role
  infos : List ProtectedInfo := []
  deriving Repr, DecidableEq

/-- Protected user infos come from an earlier response or communication and are kept with
their validity. -/
@[req "REQ-24554-8.2.15.3-004" "REQ-24554-8.2.15.3-005" "REQ-24554-8.2.15.3-006"
  "REQ-24554-8.2.15.3-007"]
def remember (s : Store) (i : ProtectedInfo) : Store :=
  { s with infos := i :: s.infos.filter (·.userId != i.userId) }

@[req "REQ-24554-8.2.15.3-008"]
def expire (s : Store) (now : Nat) : Store :=
  { s with infos := s.infos.filter (fun i => decide (now < i.validity)) }

theorem expired_removed (s : Store) (now : Nat) :
    ∀ i ∈ (expire s now).infos, now < i.validity := by
  intro i hi
  simp [expire] at hi
  exact hi.2

/-! ## Model A: announcement -/

structure Announcer where
  relayInfo : Option Nat
  plmn : Nat
  rsc : Nat
  /-- The RSC is associated with security without network assistance. -/
  networkAssisted : Bool := false
  hasResources : Bool := true
  sourceL2 : Nat

/-- The set a relay announces: the stored infos of this relay service code. A source end UE
announces only its own. -/
@[req "REQ-24554-8.2.15.3-015" "REQ-24554-8.2.15.3-016"]
def announcedSet (s : Store) (rsc : Nat) (ownInfo : Option ProtectedInfo) :
    List ProtectedInfo :=
  match ownInfo with
  | some i => [i]
  | none => s.infos.filter (·.rsc == rsc)

@[req "REQ-24554-8.2.15.3-009" "REQ-24554-8.2.15.3-010" "REQ-24554-8.2.15.3-011"
  "REQ-24554-8.2.15.3-012"]
def announce (sec : Pc5Security) (s : Sender) (a : Announcer) (set : List ProtectedInfo) :
    Option Send :=
  if maySend s then
    some { message :=
             { type := .announcement, relayInfo := a.relayInfo, rsc := a.rsc, plmn := a.plmn,
               userSet := set, mic := sec.mic [UInt8.ofNat a.rsc] s.counter,
               counterLsb := s.counter.extractLsb' 0 4, hasResources := a.hasResources },
           sourceL2 := a.sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.15.3-013" "REQ-24554-8.2.15.3-014" "REQ-24554-8.2.15.3-017"
  "REQ-24554-8.2.15.3-018"]
theorem announce_fields (sec : Pc5Security) (s : Sender) (a : Announcer)
    (set : List ProtectedInfo) (x : Send) (h : announce sec s a set = some x) :
    x.message.rsc = a.rsc ∧ x.message.userSet = set ∧
    x.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold announce at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-019" "REQ-24554-8.2.15.3-020" "REQ-24554-8.2.15.3-021"
  "REQ-24554-8.2.15.3-022"]
theorem announce_header (sec : Pc5Security) (s : Sender) (a : Announcer)
    (set : List ProtectedInfo) (x : Send) (h : announce sec s a set = some x) :
    x.message.hasResources = a.hasResources ∧ x.message.type = .announcement ∧
    x.message.plmn = a.plmn := by
  unfold announce at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-023" "REQ-24554-8.2.15.3-024"]
theorem announce_passed_down (sec : Pc5Security) (s : Sender) (a : Announcer)
    (set : List ProtectedInfo) (x : Send) (h : announce sec s a set = some x) :
    x.sourceL2 = a.sourceL2 ∧ x.destinationL2 = s.defaultDestinationL2 := by
  unfold announce at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

/-- The same message is kept while the set is unchanged; a changed set or changed own info
gives a new one. -/
@[req "REQ-24554-8.2.15.3-025" "REQ-24554-8.2.15.3-026" "REQ-24554-8.2.15.3-027"]
def mustRegenerate (old new : List ProtectedInfo) : Bool := old != new

theorem unchanged_set_keeps_message (l : List ProtectedInfo) : mustRegenerate l l = false := by
  simp [mustRegenerate]

@[req "REQ-24554-8.2.15.3-028" "REQ-24554-8.2.15.3-029"]
def stopsAnnouncing (requested authorised : Bool) (set : List ProtectedInfo) : Bool :=
  !requested || !authorised || set.isEmpty

/-! ## Model A: monitoring -/

structure Listener where
  targetRsc : Nat
  plmns : List Nat
  duskReceived : Bool := false
  duikReceived : Bool := false

/-- The relay announcement is for the target service when its PLMN and RSC match; the
direct discovery set is then decrypted and its MIC verified. -/
@[req "REQ-24554-8.2.15.3-030" "REQ-24554-8.2.15.3-031" "REQ-24554-8.2.15.3-032"
  "REQ-24554-8.2.15.3-033"]
def discovers (l : Listener) (verify : Message → Bool) (x : Message) : Bool :=
  x.rsc == l.targetRsc && l.plmns.contains x.plmn && (!l.duikReceived || verify x)

@[req "REQ-24554-8.2.15.3-034" "REQ-24554-8.2.15.3-035" "REQ-24554-8.2.15.3-036"
  "REQ-24554-8.2.15.3-037"]
theorem discovers_target (l : Listener) (v : Message → Bool) (x : Message)
    (h : discovers l v x = true) : x.rsc = l.targetRsc ∧ x.plmn ∈ l.plmns := by
  simp [discovers] at h
  exact ⟨h.1.1, h.1.2⟩

@[req "REQ-24554-8.2.15.3-038"]
theorem discovers_verified (l : Listener) (v : Message → Bool) (x : Message)
    (h : discovers l v x = true) (k : l.duikReceived = true) : v x = true := by
  simp [discovers, k] at h
  exact h.2

/-- A monitoring end UE has discovered the service when, in addition, the direct discovery
set names the target end UE. -/
@[req "REQ-24554-8.2.15.3-039"]
def discoversAnnouncement (l : Listener) (target : Nat) (verify : Message → Bool)
    (x : Message) : Bool :=
  x.type == .announcement && discovers l verify x && x.userSet.any (·.userId == target)

theorem announcement_names_target (l : Listener) (t : Nat) (v : Message → Bool) (x : Message)
    (h : discoversAnnouncement l t v x = true) : ∃ i ∈ x.userSet, i.userId = t := by
  simp only [discoversAnnouncement, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
  exact h.2

/-- A relay monitoring a source end UE's announcement keeps its protected info. -/
@[req "REQ-24554-8.2.15.3-040"]
def relayLearns (s : Store) (x : Message) : Store := x.userSet.foldl remember s

@[req "REQ-24554-8.2.15.3-041" "REQ-24554-8.2.15.3-042"]
def stopsMonitoring (requested authorised : Bool) : Bool := !requested || !authorised

/-! ## Model B: discoverer end UE -/

structure Solicitor where
  plmn : Nat
  rsc : Nat
  discovereeInfo : ProtectedInfo
  discovererInfo : ProtectedInfo
  relayInfo : Option Nat := none
  announceProhibited : Bool := false
  sourceL2 : Nat

/-- The direct discovery set of a solicitation: the discoveree's info, then the
discoverer's. -/
@[req "REQ-24554-8.2.15.3-046" "REQ-24554-8.2.15.3-047" "REQ-24554-8.2.15.3-048"
  "REQ-24554-8.2.15.3-049"]
def solicitSet (q : Solicitor) : List ProtectedInfo := [q.discovereeInfo, q.discovererInfo]

@[req "REQ-24554-8.2.15.3-043" "REQ-24554-8.2.15.3-044" "REQ-24554-8.2.15.3-045"
  "REQ-24554-8.2.15.3-050"]
def solicit (sec : Pc5Security) (s : Sender) (q : Solicitor) : Option Send :=
  if maySend s then
    some { message :=
             { type := .solicitation, relayInfo := q.relayInfo, rsc := q.rsc, plmn := q.plmn,
               userSet := solicitSet q, mic := sec.mic [UInt8.ofNat q.rsc] s.counter,
               counterLsb := s.counter.extractLsb' 0 4,
               announceProhibited := q.announceProhibited },
           sourceL2 := q.sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.15.3-051" "REQ-24554-8.2.15.3-052" "REQ-24554-8.2.15.3-053"
  "REQ-24554-8.2.15.3-054"]
theorem solicit_fields (sec : Pc5Security) (s : Sender) (q : Solicitor) (x : Send)
    (h : solicit sec s q = some x) :
    x.message.type = .solicitation ∧ x.message.relayInfo = q.relayInfo ∧
    x.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold solicit at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-055" "REQ-24554-8.2.15.3-056" "REQ-24554-8.2.15.3-057"
  "REQ-24554-8.2.15.3-058"]
theorem solicit_header (sec : Pc5Security) (s : Sender) (q : Solicitor) (x : Send)
    (h : solicit sec s q = some x) :
    x.message.announceProhibited = q.announceProhibited ∧ x.message.plmn = q.plmn ∧
    x.sourceL2 = q.sourceL2 ∧ x.destinationL2 = s.defaultDestinationL2 := by
  unfold solicit at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-059" "REQ-24554-8.2.15.3-060"]
def keepSoliciting (requested authorised : Bool) : Bool := requested && authorised

/-! ### Signal strength measurement (T5110, T5112) -/

structure Measurement where
  retransmissions : Nat := 0
  maximum : Nat
  running : Bool := true
  periodic : Bool := false
  deriving Repr, DecidableEq

inductive Action where
  | retransmit | giveUp | idle
  deriving Repr, DecidableEq

/-- On expiry the solicitation is retransmitted up to the maximum; then the caller starts
relay reselection (T5110) or link release (T5112). -/
@[req "REQ-24554-8.2.15.3-061" "REQ-24554-8.2.15.3-062" "REQ-24554-8.2.15.3-063"]
def onExpiry (m : Measurement) : Measurement × Action :=
  if !m.running then (m, .idle)
  else if m.retransmissions < m.maximum then
    ({ m with retransmissions := m.retransmissions + 1 }, .retransmit)
  else ({ m with running := false }, .giveUp)

theorem measurement_bounded (m : Measurement) (h : m.retransmissions ≤ m.maximum) :
    (onExpiry m).1.retransmissions ≤ m.maximum := by
  unfold onExpiry
  split
  · exact h
  · split
    · simp; omega
    · exact h

/-- A response from the linked relay stops the timer and starts the periodic one. -/
@[req "REQ-24554-8.2.15.3-074"]
def onLinkedResponse (m : Measurement) : Measurement :=
  { m with running := false, periodic := true }

/-- The discoverer accepts a response for the target service whose set names the target
end UE. -/
@[req "REQ-24554-8.2.15.3-064" "REQ-24554-8.2.15.3-065" "REQ-24554-8.2.15.3-066"
  "REQ-24554-8.2.15.3-067"]
def acceptsResponse (l : Listener) (target : Nat) (verify : Message → Bool) (x : Message) :
    Bool :=
  x.type == .response && discovers l verify x && x.userSet.any (·.userId == target)

@[req "REQ-24554-8.2.15.3-068" "REQ-24554-8.2.15.3-069" "REQ-24554-8.2.15.3-070"
  "REQ-24554-8.2.15.3-071"]
theorem accepted_names_target (l : Listener) (t : Nat) (v : Message → Bool) (x : Message)
    (h : acceptsResponse l t v x = true) : ∃ i ∈ x.userSet, i.userId = t := by
  simp [acceptsResponse] at h
  exact h.2

@[req "REQ-24554-8.2.15.3-072" "REQ-24554-8.2.15.3-073"]
theorem accepted_is_discovered (l : Listener) (t : Nat) (v : Message → Bool) (x : Message)
    (h : acceptsResponse l t v x = true) : discovers l v x = true := by
  simp [acceptsResponse] at h
  exact h.1.2

@[req "REQ-24554-8.2.15.3-075" "REQ-24554-8.2.15.3-076"]
def stopsSoliciting (requested authorised : Bool) : Bool := stopsMonitoring requested authorised

/-! ## Model B: relay UE -/

structure RelayUe where
  userInfo : Nat
  plmn : Nat
  served : Bool := true
  hasResources : Bool := true
  /-- The relay service codes the relay is authorised to respond to. -/
  rscs : List Nat
  sourceL2 : Nat

/-- A relay handles solicitations for its own codes; not served by NG-RAN, it ignores solicitations for codes needing network
assistance. -/
@[req "REQ-24554-8.2.15.3-077" "REQ-24554-8.2.15.3-078" "REQ-24554-8.2.15.3-079"
  "REQ-24554-8.2.15.3-082"]
def relayAccepts (r : RelayUe) (networkAssisted : Bool) (verify : Message → Bool)
    (x : Message) : Bool :=
  x.type == .solicitation && r.rscs.contains x.rsc && (r.served || !networkAssisted) &&
    verify x

theorem unserved_relay_ignores_assisted (r : RelayUe) (v : Message → Bool) (x : Message)
    (h : r.served = false) : relayAccepts r true v x = false := by
  simp [relayAccepts, h]

/-- The discoverer's info is stored unless its announcement is prohibited. -/
@[req "REQ-24554-8.2.15.3-080" "REQ-24554-8.2.15.3-081" "REQ-24554-8.2.15.3-083"]
def relayStores (s : Store) (x : Message) (info : ProtectedInfo) : Store :=
  if x.announceProhibited then s else remember s info

theorem prohibited_not_stored (s : Store) (x : Message) (i : ProtectedInfo)
    (h : x.announceProhibited = true) : relayStores s x i = s := by simp [relayStores, h]

/-- The relay forwards the solicitation to the discoveree with the same set. -/
@[req "REQ-24554-8.2.15.3-084" "REQ-24554-8.2.15.3-085" "REQ-24554-8.2.15.3-086"
  "REQ-24554-8.2.15.3-087"]
def forwardSolicitation (sec : Pc5Security) (s : Sender) (r : RelayUe) (x : Message) :
    Option Send :=
  if maySend s then
    some { message :=
             { x with relayInfo := some r.userInfo, plmn := r.plmn,
                      hasResources := r.hasResources,
                      mic := sec.mic [UInt8.ofNat x.rsc] s.counter,
                      counterLsb := s.counter.extractLsb' 0 4 },
           sourceL2 := r.sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.15.3-088" "REQ-24554-8.2.15.3-089" "REQ-24554-8.2.15.3-090"
  "REQ-24554-8.2.15.3-091"]
theorem forward_keeps_set (sec : Pc5Security) (s : Sender) (r : RelayUe) (x : Message)
    (y : Send) (h : forwardSolicitation sec s r x = some y) :
    y.message.userSet = x.userSet ∧ y.message.rsc = x.rsc ∧
    y.message.relayInfo = some r.userInfo := by
  unfold forwardSolicitation at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-092" "REQ-24554-8.2.15.3-093" "REQ-24554-8.2.15.3-094"
  "REQ-24554-8.2.15.3-095"]
theorem forward_header (sec : Pc5Security) (s : Sender) (r : RelayUe) (x : Message)
    (y : Send) (h : forwardSolicitation sec s r x = some y) :
    y.message.plmn = r.plmn ∧ y.sourceL2 = r.sourceL2 ∧
    y.destinationL2 = s.defaultDestinationL2 := by
  unfold forwardSolicitation at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- The relay then listens for the discoveree's answer; T5112 supervises a measurement. -/
@[req "REQ-24554-8.2.15.3-096" "REQ-24554-8.2.15.3-097" "REQ-24554-8.2.15.3-100"]
def awaitResponse (maximum : Nat) : Measurement := { maximum }

@[req "REQ-24554-8.2.15.3-098" "REQ-24554-8.2.15.3-099"]
theorem expiry_after_maximum (m : Measurement) (r : m.running = true)
    (h : m.retransmissions = m.maximum) : (onExpiry m).2 = .giveUp := by
  simp [onExpiry, r, h]

@[req "REQ-24554-8.2.15.3-101" "REQ-24554-8.2.15.3-102" "REQ-24554-8.2.15.3-103"
  "REQ-24554-8.2.15.3-104"]
def relayAcceptsResponse (s : Store) (solicited : Nat) (verify : Message → Bool)
    (x : Message) (info : ProtectedInfo) : Store :=
  if x.rsc == solicited && verify x then relayStores s x info else s

theorem other_code_not_stored (s : Store) (c : Nat) (v : Message → Bool) (x : Message)
    (i : ProtectedInfo) (h : x.rsc ≠ c) : relayAcceptsResponse s c v x i = s := by
  simp [relayAcceptsResponse, h]

/-- The relay's response to the discoverer carries the set of the discoveree's response. -/
@[req "REQ-24554-8.2.15.3-105" "REQ-24554-8.2.15.3-106" "REQ-24554-8.2.15.3-107"
  "REQ-24554-8.2.15.3-108"]
def forwardResponse (sec : Pc5Security) (s : Sender) (r : RelayUe) (solicited : Nat)
    (x : Message) (discovererL2 : Nat) : Option Send :=
  if x.rsc == solicited && maySend s then
    some { message :=
             { x with type := .response, relayInfo := some r.userInfo, plmn := r.plmn,
                      hasResources := r.hasResources,
                      mic := sec.mic [UInt8.ofNat x.rsc] s.counter,
                      counterLsb := s.counter.extractLsb' 0 4 },
           sourceL2 := r.sourceL2, destinationL2 := discovererL2 }
  else none

@[req "REQ-24554-8.2.15.3-109" "REQ-24554-8.2.15.3-110" "REQ-24554-8.2.15.3-111"
  "REQ-24554-8.2.15.3-112"]
theorem forwarded_response_fields (sec : Pc5Security) (s : Sender) (r : RelayUe)
    (c : Nat) (x : Message) (l : Nat) (y : Send) (h : forwardResponse sec s r c x l = some y) :
    y.message.rsc = c ∧ y.message.userSet = x.userSet ∧
    y.message.hasResources = r.hasResources ∧ y.message.type = .response := by
  unfold forwardResponse at h
  split at h
  · rename_i g
    simp at g
    cases h; exact ⟨g.1, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-113" "REQ-24554-8.2.15.3-114" "REQ-24554-8.2.15.3-115"
  "REQ-24554-8.2.15.3-116"]
theorem forwarded_response_addressing (sec : Pc5Security) (s : Sender) (r : RelayUe)
    (c : Nat) (x : Message) (l : Nat) (y : Send) (h : forwardResponse sec s r c x l = some y) :
    y.destinationL2 = l ∧ y.message.plmn = r.plmn := by
  unfold forwardResponse at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-117" "REQ-24554-8.2.15.3-118" "REQ-24554-8.2.15.3-119"]
def relayStops (requested authorised : Bool) : Bool := stopsMonitoring requested authorised

/-! ## Model B: discoveree end UE -/

structure DiscovereeUe where
  info : ProtectedInfo
  plmn : Nat
  served : Bool := true
  announceProhibited : Bool := false
  sourceL2 : Nat

/-- The discoveree answers a solicitation of its service whose set names it. -/
@[req "REQ-24554-8.2.15.3-120" "REQ-24554-8.2.15.3-121" "REQ-24554-8.2.15.3-122"
  "REQ-24554-8.2.15.3-123"]
def discovereeAnswers (d : DiscovereeUe) (l : Listener) (verify : Message → Bool)
    (x : Message) : Bool :=
  x.type == .solicitation && discovers l verify x && x.userSet.any (·.userId == d.info.userId)

@[req "REQ-24554-8.2.15.3-124" "REQ-24554-8.2.15.3-125" "REQ-24554-8.2.15.3-126"
  "REQ-24554-8.2.15.3-127"]
theorem discoveree_named (d : DiscovereeUe) (l : Listener) (v : Message → Bool)
    (x : Message) (h : discovereeAnswers d l v x = true) :
    ∃ i ∈ x.userSet, i.userId = d.info.userId := by
  simp [discovereeAnswers] at h
  exact h.2

@[req "REQ-24554-8.2.15.3-128" "REQ-24554-8.2.15.3-129" "REQ-24554-8.2.15.3-130"
  "REQ-24554-8.2.15.3-131"]
theorem discoveree_verified (d : DiscovereeUe) (l : Listener) (v : Message → Bool)
    (x : Message) (h : discovereeAnswers d l v x = true) : discovers l v x = true := by
  simp [discovereeAnswers] at h
  exact h.1.2

/-- The response set names the discoveree and the discoverer. -/
@[req "REQ-24554-8.2.15.3-133" "REQ-24554-8.2.15.3-134" "REQ-24554-8.2.15.3-135"
  "REQ-24554-8.2.15.3-136"]
def responseSet (d : DiscovereeUe) (discoverer : ProtectedInfo) : List ProtectedInfo :=
  [d.info, discoverer]

@[req "REQ-24554-8.2.15.3-132" "REQ-24554-8.2.15.3-137" "REQ-24554-8.2.15.3-138"
  "REQ-24554-8.2.15.3-139"]
def respond (sec : Pc5Security) (s : Sender) (d : DiscovereeUe) (rsc : Nat)
    (discoverer : ProtectedInfo) (relayL2 : Nat) : Option Send :=
  if maySend s then
    some { message :=
             { type := .response, rsc, plmn := d.plmn, userSet := responseSet d discoverer,
               mic := sec.mic [UInt8.ofNat rsc] s.counter,
               counterLsb := s.counter.extractLsb' 0 4,
               announceProhibited := d.announceProhibited },
           sourceL2 := d.sourceL2, destinationL2 := relayL2 }
  else none

@[req "REQ-24554-8.2.15.3-140" "REQ-24554-8.2.15.3-141" "REQ-24554-8.2.15.3-142"
  "REQ-24554-8.2.15.3-143"]
theorem respond_fields (sec : Pc5Security) (s : Sender) (d : DiscovereeUe) (rsc : Nat)
    (i : ProtectedInfo) (l : Nat) (y : Send) (h : respond sec s d rsc i l = some y) :
    y.message.type = .response ∧ y.message.announceProhibited = d.announceProhibited ∧
    y.message.plmn = d.plmn := by
  unfold respond at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-144" "REQ-24554-8.2.15.3-145"]
theorem respond_to_relay (sec : Pc5Security) (s : Sender) (d : DiscovereeUe) (rsc : Nat)
    (i : ProtectedInfo) (l : Nat) (y : Send) (h : respond sec s d rsc i l = some y) :
    y.destinationL2 = l ∧ y.sourceL2 = d.sourceL2 := by
  unfold respond at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-146" "REQ-24554-8.2.15.3-147"]
def discovereeStops (requested authorised : Bool) : Bool := stopsMonitoring requested authorised

end FiveGLean.TS24554.U2U
