/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.DiscoveryGroup
import FiveGLean.TS24554.DiscoveryResources

/-!
# TS 24.554 clause 8.2.1: UE-to-network relay discovery over PC5

Announcement, monitoring, additional information, solicitation and response of layer-3 and
layer-2 relays, and the provisioned radio resources. MIC and scrambling are parameters.
-/

namespace FiveGLean.TS24554.Relay

open Discovery

/-- PC5 message types of tables 10.2.1.8 to 10.2.1.11. -/
inductive MessageType where
  | announcement | solicitation | response | additionalInfo
  deriving Repr, DecidableEq

structure RelayMessage where
  type : MessageType
  userInfo : Nat
  rsc : Nat
  plmn : Nat
  nid : Option Nat := none
  mic : List UInt8 := []
  counterLsb : BitVec 4 := 0
  /-- Resource Status Indicator. -/
  hasResources : Bool := true
  ncgi : Option Nat := none
  tai : Option Nat := none
  rrcContainer : Option (List UInt8) := none
  target : Option Nat := none
  deriving Repr, DecidableEq

structure RelaySend where
  message : RelayMessage
  sourceL2 : Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

/-! ## Conditions on the relay -/

structure RscPolicy where
  rsc : Nat
  emergency : Bool := false
  highPriority : Bool := false
  snssaiAllowed : Bool := true
  /-- The indicated security procedure is supported by the UE. -/
  securitySupported : Bool := true
  /-- The PDU session parameters for relayed traffic are configured (layer-3). -/
  pduSessionConfigured : Bool := true
  deriving Repr, DecidableEq

structure RelayState where
  layer3 : Bool
  layer2 : Bool := false
  userInfo : Nat
  hplmn : Nat
  nid : Option Nat := none
  servingNcgi : Nat := 0
  servingTai : Nat := 0
  inNonAllowedArea : Bool := false
  /-- The NAS congestion control back-off timer T3346. -/
  t3346Running : Bool := false
  /-- The relay uses its own emergency service. -/
  ownEmergency : Bool := false
  /-- The relay already relays the emergency service of a remote UE. -/
  relayingEmergency : Bool := false
  /-- The network did not answer "emergency services not supported". -/
  emergencySupported : Bool := true
  /-- A layer-2 relay: the cell supports emergency bearers in limited service. -/
  cellEmergency : Bool := true
  rrcContainer : Option (List UInt8) := none
  hasResources : Bool := true
  sourceL2 : Nat
  deriving Repr, DecidableEq

/-- Whether an emergency code may be served: a layer-3 relay needs the network to support
emergency services and must not be busy with an emergency of its own or of a remote UE; a
layer-2 relay needs the support of the cell. -/
@[req "REQ-24554-8.2.1.1-001"]
def emergencyAllowed (s : RelayState) : Bool :=
  if s.layer3 then s.emergencySupported && !s.ownEmergency && !s.relayingEmergency
  else s.cellEmergency

/-- Whether the relay may announce or answer for this relay service code. The security
procedure must be supported and T3346 not running. A layer-3 relay needs the slice to be
allowed and, in a non-allowed area, a high priority code. -/
@[req "REQ-24554-8.2.1.2.2.2-001" "REQ-24554-8.2.1.2.2.2-002"]
def mayServe (s : RelayState) (p : RscPolicy) : Bool :=
  p.securitySupported && !s.t3346Running && (!p.emergency || emergencyAllowed s) &&
    (!s.layer3 || (p.snssaiAllowed && (!s.inNonAllowedArea || p.highPriority)))

/-- An idle UE served by NG-RAN that needs radio resources performs a service request
first. -/
@[req "REQ-24554-8.2.1.2.2.2-003" "REQ-24554-8.2.1.3.2.2-003"]
def mustRequestService (servedByNgRan idle needsResources : Bool) : Bool :=
  servedByNgRan && idle && needsResources

theorem no_emergency_while_in_own (s : RelayState) (p : RscPolicy) (h : s.layer3 = true)
    (own : s.ownEmergency = true) (e : p.emergency = true) : mayServe s p = false := by
  simp [mayServe, emergencyAllowed, h, own, e]

@[req "REQ-24554-8.2.1.3.2.2-001"]
theorem slice_needed (s : RelayState) (p : RscPolicy) (l : s.layer3 = true)
    (n : p.snssaiAllowed = false) : mayServe s p = false := by simp [mayServe, l, n]

@[req "REQ-24554-8.2.1.3.2.2-002"]
theorem nonAllowed_needs_priority (s : RelayState) (p : RscPolicy) (l : s.layer3 = true)
    (h : s.inNonAllowedArea = true) (n : p.highPriority = false) : mayServe s p = false := by
  simp [mayServe, l, h, n]

/-- A layer-2 remote UE does not use a relay camped in one of its forbidden tracking areas,
except for emergency service. -/
@[req "REQ-24554-8.2.1.1-002"]
def layer2AccessAllowed (relayTai : Nat) (forbidden : List Nat) (emergency : Bool) : Bool :=
  emergency || !forbidden.contains relayTai

@[req "REQ-24554-8.2.1.1-003"]
def mayUseDrx (servedByNgRan : Bool) : Bool := !servedByNgRan

/-! ## Model A: announcement -/

def buildRelay (sec : Pc5Security) (s : Sender) (r : RelayState) (type : MessageType)
    (rsc : Nat) (target : Option Nat) : RelayMessage :=
  { type, userInfo := r.userInfo, rsc, plmn := r.hplmn, nid := r.nid,
    mic := sec.mic (sec.protect s.counter [UInt8.ofNat rsc]) s.counter,
    counterLsb := s.counter.extractLsb' 0 4, hasResources := r.hasResources,
    ncgi := if r.layer2 then some r.servingNcgi else none,
    rrcContainer := if r.layer2 then r.rrcContainer else none, target }

/-- The announcement of a relay service code. -/
@[req "REQ-24554-8.2.1.2.2.2-004" "REQ-24554-8.2.1.2.2.2-005" "REQ-24554-8.2.1.2.2.2-006"
  "REQ-24554-8.2.1.2.2.2-007"]
def announceRelay (sec : Pc5Security) (s : Sender) (r : RelayState) (p : RscPolicy) :
    Option RelaySend :=
  if mayServe r p && (!r.layer3 || p.pduSessionConfigured) && maySend s then
    some { message := buildRelay sec s r .announcement p.rsc none, sourceL2 := r.sourceL2,
           destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.1.2.2.2-008" "REQ-24554-8.2.1.2.2.2-009" "REQ-24554-8.2.1.2.2.2-010"
  "REQ-24554-8.2.1.2.2.2-011"]
theorem announce_fields (sec : Pc5Security) (s : Sender) (r : RelayState) (p : RscPolicy)
    (x : RelaySend) (h : announceRelay sec s r p = some x) :
    x.message.userInfo = r.userInfo ∧ x.message.rsc = p.rsc ∧
    x.message.counterLsb = s.counter.extractLsb' 0 4 ∧
    x.message.hasResources = r.hasResources := by
  unfold announceRelay at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-- A layer-2 relay includes its NCGI and RRC container, others do not. -/
@[req "REQ-24554-8.2.1.2.2.2-012" "REQ-24554-8.2.1.2.2.2-013" "REQ-24554-8.2.1.2.2.2-014"
  "REQ-24554-8.2.1.2.2.2-015"]
theorem announce_layer2 (sec : Pc5Security) (s : Sender) (r : RelayState) (p : RscPolicy)
    (x : RelaySend) (h : announceRelay sec s r p = some x) :
    x.message.plmn = r.hplmn ∧
    (r.layer2 = true → x.message.ncgi = some r.servingNcgi ∧
      x.message.rrcContainer = r.rrcContainer) ∧
    (r.layer2 = false → x.message.ncgi = none ∧ x.message.rrcContainer = none) := by
  unfold announceRelay at h
  split at h
  · cases h
    refine ⟨rfl, ?_, ?_⟩ <;> intro l <;> simp [buildRelay, l]
  · cases h

/-- The association of the source layer-2 ID with the relay service code. -/
@[req "REQ-24554-8.2.1.2.2.2-016" "REQ-24554-8.2.1.2.2.2-017" "REQ-24554-8.2.1.2.2.2-018"]
def associate (table : List (Nat × Nat)) (x : RelaySend) : List (Nat × Nat) :=
  (x.sourceL2, x.message.rsc) :: table

theorem associated (t : List (Nat × Nat)) (x : RelaySend) :
    (x.sourceL2, x.message.rsc) ∈ associate t x := List.mem_cons_self

@[req "REQ-24554-8.2.1.2.2.2-019" "REQ-24554-8.2.1.2.2.3-001" "REQ-24554-8.2.1.2.2.3-002"]
def keepAnnouncing (requested memberOrAuthorised : Bool) : Bool :=
  requested && memberOrAuthorised

/-! ## Model A: monitoring and RSC selection -/

structure Candidate where
  rsc : Nat
  emergency : Bool := false
  /-- The traffic has to be relayed through N3IWF access. -/
  n3iwf : Bool := false
  deriving Repr, DecidableEq

/-- Of the RSCs mapped to the application, one without N3IWF access is preferred for an
emergency; otherwise the choice is the implementation's (here the first). -/
@[req "REQ-24554-8.2.1.2.3.2-002" "REQ-24554-8.2.1.2.3.2-003" "REQ-24554-8.2.1.2.3.2-004"
  "REQ-24554-8.2.1.2.3.2-006"]
def selectRsc (needEmergency : Bool) (cs : List Candidate) : Option Candidate :=
  if needEmergency then (cs.find? (!·.n3iwf)).or cs.head? else cs.head?

theorem selectRsc_emergency (cs : List Candidate) (c : Candidate)
    (h : selectRsc true cs = some c) (e : ∃ d ∈ cs, d.n3iwf = false) : c.n3iwf = false := by
  obtain ⟨d, hd, hn⟩ := e
  simp only [selectRsc, ite_true] at h
  cases f : cs.find? (!·.n3iwf) with
  | none =>
    have := List.find?_eq_none.1 f d hd
    simp [hn] at this
  | some x =>
    rw [f] at h
    cases h
    simpa using List.find?_some f

/-- When the traffic descriptor maps to nothing, the next one is tried. -/
@[req "REQ-24554-8.2.1.2.3.2-005"]
def selectFrom (needEmergency : Bool) : List (List Candidate) → Option Candidate
  | [] => none
  | d :: ds => (selectRsc needEmergency d).or (selectFrom needEmergency ds)

theorem selectFrom_skips (e : Bool) (ds : List (List Candidate)) :
    selectFrom e ([] :: ds) = selectFrom e ds := by
  cases e <;> rfl

structure RelayMonitor where
  authorised : Bool := true
  targetRsc : Nat
  /-- PLMNs associated with the target relay service code. -/
  plmns : List Nat
  duskReceived : Bool := false
  duikReceived : Bool := false
  forbiddenTais : List Nat := []

@[req "REQ-24554-8.2.1.2.3.2-001"]
def startsMonitoring (m : RelayMonitor) : Bool := m.authorised

/-- A message is for the target service when its RSC and PLMN match and its MIC (with a
DUIK) verifies. -/
@[req "REQ-24554-8.2.1.2.3.2-007" "REQ-24554-8.2.1.2.3.2-008" "REQ-24554-8.2.1.2.3.2-009"
  "REQ-24554-8.2.1.2.3.2-010"]
def discoveredBy (m : RelayMonitor) (verify : RelayMessage → Bool) (x : RelayMessage) : Bool :=
  x.rsc == m.targetRsc && m.plmns.contains x.plmn && (!m.duikReceived || verify x)

@[req "REQ-24554-8.2.1.2.3.2-011"]
theorem discovered_service (m : RelayMonitor) (v : RelayMessage → Bool) (x : RelayMessage)
    (h : discoveredBy m v x = true) : x.rsc = m.targetRsc ∧ x.plmn ∈ m.plmns := by
  simp [discoveredBy] at h
  exact ⟨h.1.1, h.1.2⟩

@[req "REQ-24554-8.2.1.2.3.3-001" "REQ-24554-8.2.1.2.3.3-002"]
def stopsMonitoringRelay (requested authorised : Bool) : Bool := !requested || !authorised

/-! ## Relay discovery additional information -/

structure AdditionalInfoState where
  servedByNgRan : Bool
  authorisedAnnouncing : Bool
  /-- Additional parameters were requested and answered, and T5107 has not expired. -/
  t5107Running : Bool
  deriving Repr, DecidableEq

/-- The relay may announce additional information. The three triggers of the clause
(periodic, new serving cell, new tracking area) all require T5107 to be running. -/
@[req "REQ-24554-8.2.1.2.4.2-001" "REQ-24554-8.2.1.2.4.2-002" "REQ-24554-8.2.1.2.4.2-003"
  "REQ-24554-8.2.1.2.4.2-004"]
def mayAnnounceAdditional (a : AdditionalInfoState) : Bool :=
  (!a.servedByNgRan || a.authorisedAnnouncing) && a.t5107Running

@[req "REQ-24554-8.2.1.2.4.2-005"]
theorem additional_needs_t5107 (a : AdditionalInfoState) (h : a.t5107Running = false) :
    mayAnnounceAdditional a = false := by simp [mayAnnounceAdditional, h]

/-- The additional information carries the RSC, the announcer info, and for a layer-3 relay
the serving NCGI and TAI. -/
@[req "REQ-24554-8.2.1.2.4.2-006" "REQ-24554-8.2.1.2.4.2-007" "REQ-24554-8.2.1.2.4.2-008"
  "REQ-24554-8.2.1.2.4.2-009"]
def additionalInfo (sec : Pc5Security) (s : Sender) (r : RelayState) (rsc : Nat) :
    Option RelaySend :=
  if maySend s then
    some { message :=
             { buildRelay sec s r .additionalInfo rsc none with
               ncgi := if r.layer3 then some r.servingNcgi else none,
               tai := if r.layer3 then some r.servingTai else none,
               nid := if r.layer3 then r.nid else none },
           sourceL2 := r.sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.1.2.4.2-010" "REQ-24554-8.2.1.2.4.2-011" "REQ-24554-8.2.1.2.4.2-012"
  "REQ-24554-8.2.1.2.4.2-013"]
theorem additional_fields (sec : Pc5Security) (s : Sender) (r : RelayState) (rsc : Nat)
    (x : RelaySend) (h : additionalInfo sec s r rsc = some x) :
    x.message.rsc = rsc ∧ x.message.userInfo = r.userInfo ∧
    (r.layer3 = true → x.message.ncgi = some r.servingNcgi ∧ x.message.tai = some r.servingTai) := by
  unfold additionalInfo at h
  split at h
  · cases h
    exact ⟨rfl, rfl, fun l => ⟨by simp [l], by simp [l]⟩⟩
  · cases h

@[req "REQ-24554-8.2.1.2.4.2-014" "REQ-24554-8.2.1.2.4.2-015" "REQ-24554-8.2.1.2.4.2-016"
  "REQ-24554-8.2.1.2.4.2-017"]
theorem additional_header (sec : Pc5Security) (s : Sender) (r : RelayState) (rsc : Nat)
    (x : RelaySend) (h : additionalInfo sec s r rsc = some x) :
    x.message.type = .additionalInfo ∧ x.message.plmn = r.hplmn ∧
    x.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold additionalInfo at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.1.2.4.2-018" "REQ-24554-8.2.1.2.4.2-019" "REQ-24554-8.2.1.2.4.2-020"
  "REQ-24554-8.2.1.2.4.2-021"]
theorem additional_sent (sec : Pc5Security) (s : Sender) (r : RelayState) (rsc : Nat)
    (x : RelaySend) (h : additionalInfo sec s r rsc = some x) :
    x.sourceL2 = r.sourceL2 ∧ x.destinationL2 = s.defaultDestinationL2 ∧
    (r.layer3 = true → x.message.nid = r.nid) := by
  unfold additionalInfo at h
  split at h
  · cases h
    exact ⟨rfl, rfl, fun l => by simp [l]⟩
  · cases h

@[req "REQ-24554-8.2.1.2.4.2-022" "REQ-24554-8.2.1.2.4.2-023"]
def keepAnnouncingAdditional (a : AdditionalInfoState) : Bool := mayAnnounceAdditional a

@[req "REQ-24554-8.2.1.2.5.2-001" "REQ-24554-8.2.1.2.5.2-002" "REQ-24554-8.2.1.2.5.2-003"]
def mayMonitorAdditional (authorised : Bool) : Bool := authorised

@[req "REQ-24554-8.2.1.2.5.2-004" "REQ-24554-8.2.1.2.5.2-005" "REQ-24554-8.2.1.2.5.2-006"]
def lowerLayerIndication (connected : Bool) : Bool := connected

@[req "REQ-24554-8.2.1.2.5.2-007" "REQ-24554-8.2.1.2.5.2-008" "REQ-24554-8.2.1.2.5.2-009"
  "REQ-24554-8.2.1.2.5.2-010"]
def acceptsAdditional (m : RelayMonitor) (verify : RelayMessage → Bool) (x : RelayMessage) :
    Bool :=
  x.type == .additionalInfo && discoveredBy m verify x

@[req "REQ-24554-8.2.1.2.5.2-011"]
theorem accepted_additional_is_target (m : RelayMonitor) (v : RelayMessage → Bool)
    (x : RelayMessage) (h : acceptsAdditional m v x = true) : x.rsc = m.targetRsc := by
  simp [acceptsAdditional] at h
  exact (discovered_service m v x h.2).1

/-! ## Model B: discoverer -/

@[req "REQ-24554-8.2.1.3.1.2-001" "REQ-24554-8.2.1.3.1.2-002" "REQ-24554-8.2.1.3.1.2-003"
  "REQ-24554-8.2.1.3.1.2-004"]
def solicitRelay (sec : Pc5Security) (s : Sender) (userInfo rsc hplmn sourceL2 : Nat)
    (target : Option Nat) : Option RelaySend :=
  if maySend s then
    some { message :=
             { type := .solicitation, userInfo, rsc, plmn := hplmn,
               mic := sec.mic (sec.protect s.counter [UInt8.ofNat rsc]) s.counter,
               counterLsb := s.counter.extractLsb' 0 4, target },
           sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.1.3.1.2-005" "REQ-24554-8.2.1.3.1.2-011" "REQ-24554-8.2.1.3.1.2-012"
  "REQ-24554-8.2.1.3.1.2-013"]
theorem solicit_fields (sec : Pc5Security) (s : Sender) (u rsc plmn l2 : Nat)
    (t : Option Nat) (x : RelaySend) (h : solicitRelay sec s u rsc plmn l2 t = some x) :
    x.message.rsc = rsc ∧ x.message.userInfo = u ∧ x.message.target = t ∧
    x.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold solicitRelay at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-- The solicited RSC is chosen from the traffic descriptor as for monitoring. -/
@[req "REQ-24554-8.2.1.3.1.2-006" "REQ-24554-8.2.1.3.1.2-007" "REQ-24554-8.2.1.3.1.2-008"
  "REQ-24554-8.2.1.3.1.2-009"]
def solicitedRsc (needEmergency : Bool) (descriptors : List (List Candidate)) : Option Nat :=
  (selectFrom needEmergency descriptors).map (·.rsc)

@[req "REQ-24554-8.2.1.3.1.2-010"]
theorem solicited_from_first (e : Bool) (c : Candidate) (ds : List (List Candidate))
    (h : c.n3iwf = false) : solicitedRsc e ([c] :: ds) = some c.rsc := by
  cases e <;> simp [solicitedRsc, selectFrom, selectRsc, h]

@[req "REQ-24554-8.2.1.3.1.2-014" "REQ-24554-8.2.1.3.1.2-015" "REQ-24554-8.2.1.3.1.2-016"
  "REQ-24554-8.2.1.3.1.2-017"]
theorem solicit_sent (sec : Pc5Security) (s : Sender) (u rsc plmn l2 : Nat) (t : Option Nat)
    (x : RelaySend) (h : solicitRelay sec s u rsc plmn l2 t = some x) :
    x.sourceL2 = l2 ∧ x.destinationL2 = s.defaultDestinationL2 ∧ x.message.plmn = plmn ∧
    x.message.target = t := by
  unfold solicitRelay at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-! ### Measurement with an existing link (T5108, T5109) -/

structure Measurement where
  /-- T5108 retransmissions already done. -/
  retransmissions : Nat := 0
  maximum : Nat
  running : Bool := true
  periodic : Bool := false
  deriving Repr, DecidableEq

inductive MeasurementAction where
  | retransmit | reselect | none
  deriving Repr, DecidableEq

/-- On expiry of T5108 the solicitation is retransmitted until the maximum, then relay
reselection is triggered. -/
@[req "REQ-24554-8.2.1.3.1.2-018" "REQ-24554-8.2.1.3.1.2-019" "REQ-24554-8.2.1.3.1.2-020"
  "REQ-24554-8.2.1.3.1.2-021"]
def onT5108Expiry (m : Measurement) : Measurement × MeasurementAction :=
  if !m.running then (m, .none)
  else if m.retransmissions < m.maximum then
    ({ m with retransmissions := m.retransmissions + 1 }, .retransmit)
  else ({ m with running := false }, .reselect)

theorem retransmissions_bounded (m : Measurement) (h : m.retransmissions ≤ m.maximum) :
    (onT5108Expiry m).1.retransmissions ≤ m.maximum := by
  unfold onT5108Expiry
  split
  · exact h
  · split
    · simp; omega
    · exact h

/-- A response from the linked relay stops T5108 and starts T5109. -/
@[req "REQ-24554-8.2.1.3.1.2-022" "REQ-24554-8.2.1.3.1.2-023" "REQ-24554-8.2.1.3.1.2-027"]
def onLinkedResponse (m : Measurement) : Measurement :=
  { m with running := false, periodic := true }

@[req "REQ-24554-8.2.1.3.1.2-024" "REQ-24554-8.2.1.3.1.2-025" "REQ-24554-8.2.1.3.1.2-026"]
def acceptsResponse (m : RelayMonitor) (verify : RelayMessage → Bool) (x : RelayMessage) :
    Bool :=
  x.type == .response && discoveredBy m verify x

@[req "REQ-24554-8.2.1.3.1.3-001" "REQ-24554-8.2.1.3.1.3-002"]
def stopsSolicitingRelay (requested authorised : Bool) : Bool :=
  stopsMonitoringRelay requested authorised

/-! ## Model B: discoveree relay -/

/-- A solicitation is answered for a code the relay may serve, if it names no other
discoveree. -/
@[req "REQ-24554-8.2.1.3.2.2-004" "REQ-24554-8.2.1.3.2.2-005" "REQ-24554-8.2.1.3.2.2-006"
  "REQ-24554-8.2.1.3.2.2-007"]
def answersSolicitation (r : RelayState) (p : RscPolicy) (verify : RelayMessage → Bool)
    (x : RelayMessage) : Bool :=
  x.type == .solicitation && x.rsc == p.rsc && mayServe r p && verify x &&
  x.target.all (· == r.userInfo)

@[req "REQ-24554-8.2.1.3.2.2-008" "REQ-24554-8.2.1.3.2.2-009" "REQ-24554-8.2.1.3.2.2-010"
  "REQ-24554-8.2.1.3.2.2-011"]
def respondRelay (sec : Pc5Security) (s : Sender) (r : RelayState) (rsc source : Nat) :
    Option RelaySend :=
  if maySend s then
    some { message := buildRelay sec s r .response rsc none, sourceL2 := r.sourceL2,
           destinationL2 := source }
  else none

@[req "REQ-24554-8.2.1.3.2.2-012" "REQ-24554-8.2.1.3.2.2-013" "REQ-24554-8.2.1.3.2.2-014"
  "REQ-24554-8.2.1.3.2.2-015"]
theorem response_fields (sec : Pc5Security) (s : Sender) (r : RelayState) (rsc src : Nat)
    (x : RelaySend) (h : respondRelay sec s r rsc src = some x) :
    x.message.rsc = rsc ∧ x.message.type = .response ∧
    x.message.hasResources = r.hasResources ∧
    x.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold respondRelay at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.1.3.2.2-016" "REQ-24554-8.2.1.3.2.2-017" "REQ-24554-8.2.1.3.2.2-018"
  "REQ-24554-8.2.1.3.2.2-019"]
theorem response_layer2 (sec : Pc5Security) (s : Sender) (r : RelayState) (rsc src : Nat)
    (x : RelaySend) (h : respondRelay sec s r rsc src = some x) :
    x.message.plmn = r.hplmn ∧ (r.layer2 = true → x.message.ncgi = some r.servingNcgi ∧
      x.message.rrcContainer = r.rrcContainer) := by
  unfold respondRelay at h
  split at h
  · cases h
    exact ⟨rfl, fun l => by simp [buildRelay, l]⟩
  · cases h

@[req "REQ-24554-8.2.1.3.2.2-020" "REQ-24554-8.2.1.3.2.2-021" "REQ-24554-8.2.1.3.2.2-022"]
theorem response_to_source (sec : Pc5Security) (s : Sender) (r : RelayState) (rsc src : Nat)
    (x : RelaySend) (h : respondRelay sec s r rsc src = some x) :
    x.destinationL2 = src ∧ (x.sourceL2, x.message.rsc) ∈ associate [] x := by
  unfold respondRelay at h
  split at h
  · cases h; exact ⟨rfl, List.mem_cons_self⟩
  · cases h

@[req "REQ-24554-8.2.1.3.2.3-001" "REQ-24554-8.2.1.3.2.3-002"]
def stopsRespondingRelay (requested authorised : Bool) : Bool :=
  stopsMonitoringRelay requested authorised

/-! ## Provisioned radio resources -/

/-- The selection of clause 8.2.1.4 follows that of clause 6.2.16. -/
@[req "REQ-24554-8.2.1.4-001" "REQ-24554-8.2.1.4-002" "REQ-24554-8.2.1.4-003"
  "REQ-24554-8.2.1.4-004"]
def radioDecision (s : RadioSituation) : RadioDecision := decide6216 s

@[req "REQ-24554-8.2.1.4-005" "REQ-24554-8.2.1.4-006" "REQ-24554-8.2.1.4-007"
  "REQ-24554-8.2.1.4-008"]
theorem interference_free_starts (s : RadioSituation) (a : parametersSelected s = true)
    (n : s.noInterference = true) : radioDecision s = .start := by
  simp [radioDecision, decide6216, a, n]

@[req "REQ-24554-8.2.1.4-009" "REQ-24554-8.2.1.4-010"]
def radioOnAreaChange (s : RadioSituation) (area : Option Nat) : RadioDecision :=
  onAreaChange s area

end FiveGLean.TS24554.Relay
