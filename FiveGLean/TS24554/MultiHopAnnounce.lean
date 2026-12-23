/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.RelayDiscovery

/-!
# TS 24.554 clause 8b.2.1, model A: multi-hop UE-to-network relay discovery

The multi-hop relay announces with hop count 1; intermediate relays keep a discovery entry,
increment the hop count and announce again; the remote UE discovers. The requirement
extractor numbers clause 8b under `8.2.15.3`.
-/

namespace FiveGLean.TS24554.MultiHop

open Discovery

inductive MessageType where
  | announcement | additionalInfo
  deriving Repr, DecidableEq

structure Message where
  type : MessageType := .announcement
  userInfo : Nat
  rsc : Nat
  plmn : Nat
  hopCount : Nat
  hopLimit : Option Nat := none
  rootRelay : Option Nat := none
  accumulatedQos : Option Nat := none
  ncgi : Option Nat := none
  tai : Option Nat := none
  nid : Option Nat := none
  /-- NCGI and user info of the intermediate relays' cells. -/
  intermediateNcgi : List (Nat × Nat) := []
  rrcContainer : Option (List UInt8) := none
  hasResources : Bool := true
  mic : List UInt8 := []
  counterLsb : BitVec 4 := 0
  deriving Repr, DecidableEq

structure Send where
  message : Message
  sourceL2 : Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

/-! ## Conditions of the relays -/

structure RscPolicy where
  rsc : Nat
  emergency : Bool := false
  highPriority : Bool := false
  snssaiAllowed : Bool := true
  /-- The configured maximum number of hops. -/
  maxHops : Nat
  /-- Multi-hop relaying is allowed for the relay service code. -/
  multiHopAllowed : Bool := true
  securitySupported : Bool := true
  /-- The PDU session parameters for relayed traffic are configured (layer-3). -/
  pduSessionConfigured : Bool := true
  deriving Repr, DecidableEq

structure RelayUe where
  layer3 : Bool
  layer2 : Bool := false
  userInfo : Nat
  hplmn : Nat
  servingNcgi : Nat := 0
  servingTai : Nat := 0
  inNonAllowedArea : Bool := false
  t3346Running : Bool := false
  /-- The relay uses its own emergency service. -/
  ownEmergency : Bool := false
  /-- The relay already relays the emergency service of a remote UE. -/
  relayingEmergency : Bool := false
  /-- The network did not answer "emergency services not supported". -/
  emergencySupported : Bool := true
  /-- A layer-2 relay: the cell supports emergency bearers in limited service. -/
  cellEmergency : Bool := true
  served : Bool := true
  rrcContainer : Option (List UInt8) := none
  hasResources : Bool := true
  sourceL2 : Nat
  deriving Repr, DecidableEq

/-- Whether an emergency code may be served: a layer-3 relay needs the network to support
emergency services and must not be busy with an emergency of its own or of a remote UE; a
layer-2 relay needs the support of the cell. -/
@[req "REQ-24554-8.2.15.3-372"]
def emergencyAllowed (r : RelayUe) : Bool :=
  if r.layer3 then r.emergencySupported && !r.ownEmergency && !r.relayingEmergency
  else r.cellEmergency

@[req "REQ-24554-8.2.15.3-375" "REQ-24554-8.2.15.3-376"]
def mayServe (r : RelayUe) (p : RscPolicy) : Bool :=
  p.securitySupported && !r.t3346Running && (!p.emergency || emergencyAllowed r) &&
    (!r.layer3 || (p.multiHopAllowed && p.snssaiAllowed &&
      (!r.inNonAllowedArea || p.highPriority)))

theorem no_emergency_while_in_own (r : RelayUe) (p : RscPolicy) (h : r.layer3 = true)
    (own : r.ownEmergency = true) (e : p.emergency = true) : mayServe r p = false := by
  simp [mayServe, emergencyAllowed, h, own, e]

@[req "REQ-24554-8.2.15.3-373"]
def layer2AccessAllowed (relayTai : Nat) (forbidden : List Nat) (emergency : Bool) : Bool :=
  emergency || !forbidden.contains relayTai

@[req "REQ-24554-8.2.15.3-374"]
def mayUseDrx (served : Bool) : Bool := !served

/-- A hop limit is sent only when it is below the maximum of the relay service code. -/
@[req "REQ-24554-8.2.15.3-382"]
def chosenHopLimit (upper : Option Nat) (maximum : Nat) : Option Nat :=
  upper.filter (· < maximum)

theorem chosen_limit_below_maximum (u : Option Nat) (m l : Nat)
    (h : chosenHopLimit u m = some l) : l < m := by
  unfold chosenHopLimit at h
  rw [Option.filter_eq_some_iff] at h
  simpa using h.2

/-- An idle UE served by NG-RAN that needs radio resources performs a service request
first. -/
@[req "REQ-24554-8.2.15.3-377"]
def mustRequestService (servedByNgRan idle needsResources : Bool) : Bool :=
  servedByNgRan && idle && needsResources

/-! ## Announcement by the multi-hop relay -/

def build (sec : Pc5Security) (s : Sender) (r : RelayUe) (rsc : Nat) : Message :=
  { userInfo := r.userInfo, rsc, plmn := r.hplmn, hopCount := 1,
    ncgi := if r.layer2 then some r.servingNcgi else none,
    rrcContainer := if r.layer2 then r.rrcContainer else none,
    hasResources := r.hasResources, mic := sec.mic [UInt8.ofNat rsc] s.counter,
    counterLsb := s.counter.extractLsb' 0 4 }

@[req "REQ-24554-8.2.15.3-378" "REQ-24554-8.2.15.3-379" "REQ-24554-8.2.15.3-380"]
def announce (sec : Pc5Security) (s : Sender) (r : RelayUe) (p : RscPolicy)
    (upperLimit : Option Nat) (rootRelay : Bool) : Option Send :=
  if mayServe r p && (!r.layer3 || p.pduSessionConfigured) && maySend s then
    some { message :=
             { build sec s r p.rsc with
               hopLimit := chosenHopLimit upperLimit p.maxHops,
               rootRelay := if rootRelay then some r.userInfo else none },
           sourceL2 := r.sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.15.3-381" "REQ-24554-8.2.15.3-383" "REQ-24554-8.2.15.3-384"
  "REQ-24554-8.2.15.3-385"]
theorem announce_first_hop (sec : Pc5Security) (s : Sender) (r : RelayUe) (p : RscPolicy)
    (u : Option Nat) (b : Bool) (x : Send) (h : announce sec s r p u b = some x) :
    x.message.hopCount = 1 ∧ x.message.rsc = p.rsc ∧
    x.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold announce at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-386" "REQ-24554-8.2.15.3-387" "REQ-24554-8.2.15.3-390"
  "REQ-24554-8.2.15.3-391"]
theorem announce_header (sec : Pc5Security) (s : Sender) (r : RelayUe) (p : RscPolicy)
    (u : Option Nat) (b : Bool) (x : Send) (h : announce sec s r p u b = some x) :
    x.message.hasResources = r.hasResources ∧ x.message.type = .announcement ∧
    x.message.plmn = r.hplmn := by
  unfold announce at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-388" "REQ-24554-8.2.15.3-389" "REQ-24554-8.2.15.3-392"
  "REQ-24554-8.2.15.3-393"]
theorem announce_layer2 (sec : Pc5Security) (s : Sender) (r : RelayUe) (p : RscPolicy)
    (u : Option Nat) (b : Bool) (x : Send) (h : announce sec s r p u b = some x)
    (l : r.layer2 = true) :
    x.message.ncgi = some r.servingNcgi ∧ x.message.rrcContainer = r.rrcContainer := by
  unfold announce at h
  split at h
  · cases h; simp [build, l]
  · cases h

@[req "REQ-24554-8.2.15.3-394" "REQ-24554-8.2.15.3-395" "REQ-24554-8.2.15.3-396"]
def associate (table : List (Nat × Nat)) (x : Send) : List (Nat × Nat) :=
  (x.sourceL2, x.message.rsc) :: table

/-! ## Intermediate relay: the discovery entry and the next announcement -/

structure Entry where
  rsc : Nat
  rootRelay : Option Nat
  announcer : Nat
  hopCount : Nat
  hopLimit : Option Nat
  accumulatedQos : Option Nat := none
  ncgi : Option Nat := none
  deriving Repr, DecidableEq

/-- An announcement that already used up the maximum hops or its own hop limit is
discarded. -/
@[req "REQ-24554-8.2.15.3-442"]
def exhausted (m : Message) (maxHops : Nat) : Bool :=
  decide (maxHops ≤ m.hopCount) || m.hopLimit.any (fun l => decide (l ≤ m.hopCount))

def sameRoute (e : Entry) (m : Message) : Bool := e.rsc == m.rsc && e.rootRelay == m.rootRelay

def toEntry (m : Message) : Entry :=
  { rsc := m.rsc, rootRelay := m.rootRelay, announcer := m.userInfo, hopCount := m.hopCount,
    hopLimit := m.hopLimit, accumulatedQos := m.accumulatedQos, ncgi := m.ncgi }

/-- An existing entry takes the announcer and hop count of a shorter route, and the hop
limit of any accepted announcement that carries one. -/
def update (e : Entry) (m : Message) : Entry :=
  let e' := if m.hopCount < e.hopCount then
    { e with announcer := m.userInfo, hopCount := m.hopCount } else e
  if m.hopLimit.isSome then { e' with hopLimit := m.hopLimit } else e'

/-- A first announcement creates an entry; later ones of the same route update it. -/
@[req "REQ-24554-8.2.15.3-427" "REQ-24554-8.2.15.3-428" "REQ-24554-8.2.15.3-429"
  "REQ-24554-8.2.15.3-430"]
def learn (table : List Entry) (m : Message) (maxHops : Nat) : List Entry :=
  if exhausted m maxHops then table
  else if table.any (sameRoute · m) then
    table.map (fun e => if sameRoute e m then update e m else e)
  else toEntry m :: table

@[req "REQ-24554-8.2.15.3-431" "REQ-24554-8.2.15.3-432" "REQ-24554-8.2.15.3-433"
  "REQ-24554-8.2.15.3-434"]
theorem entry_copies_message (m : Message) :
    (toEntry m).rootRelay = m.rootRelay ∧ (toEntry m).accumulatedQos = m.accumulatedQos ∧
    (toEntry m).ncgi = m.ncgi ∧ (toEntry m).hopCount = m.hopCount := ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-435" "REQ-24554-8.2.15.3-436" "REQ-24554-8.2.15.3-437"
  "REQ-24554-8.2.15.3-438"]
theorem exhausted_not_learned (t : List Entry) (m : Message) (k : Nat)
    (h : exhausted m k = true) : learn t m k = t := by
  unfold learn
  rw [ite_eq_left h]

@[req "REQ-24554-8.2.15.3-439" "REQ-24554-8.2.15.3-440" "REQ-24554-8.2.15.3-441"]
theorem longer_route_keeps_announcer (e : Entry) (m : Message) (k : Nat)
    (h : exhausted m k = false) (same : sameRoute e m = true) (longer : e.hopCount ≤ m.hopCount)
    (nolimit : m.hopLimit = none) : learn [e] m k = [e] := by
  have n : ¬ m.hopCount < e.hopCount := by omega
  simp [learn, update, h, same, n, nolimit]

/-- The intermediate relay announces the stored route one hop further, keeping the root
relay, the hop limit and the accumulated QoS. -/
@[req "REQ-24554-8.2.15.3-397" "REQ-24554-8.2.15.3-398" "REQ-24554-8.2.15.3-399"
  "REQ-24554-8.2.15.3-400"]
def forward (sec : Pc5Security) (s : Sender) (r : RelayUe) (p : RscPolicy) (e : Entry)
    (plmn : Nat) : Option Send :=
  if mayServe r p && maySend s then
    some { message :=
             { build sec s r e.rsc with
               plmn, hopCount := e.hopCount + 1, hopLimit := e.hopLimit,
               rootRelay := e.rootRelay, accumulatedQos := e.accumulatedQos },
           sourceL2 := r.sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.15.3-401" "REQ-24554-8.2.15.3-402" "REQ-24554-8.2.15.3-403"
  "REQ-24554-8.2.15.3-404"]
theorem forward_route (sec : Pc5Security) (s : Sender) (r : RelayUe) (p : RscPolicy)
    (e : Entry) (l : Nat) (x : Send) (h : forward sec s r p e l = some x) :
    x.message.hopCount = e.hopCount + 1 ∧ x.message.rsc = e.rsc ∧
    x.message.rootRelay = e.rootRelay ∧ x.message.userInfo = r.userInfo := by
  unfold forward at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-405" "REQ-24554-8.2.15.3-406" "REQ-24554-8.2.15.3-407"
  "REQ-24554-8.2.15.3-408"]
theorem forward_keeps_limit (sec : Pc5Security) (s : Sender) (r : RelayUe) (p : RscPolicy)
    (e : Entry) (l : Nat) (x : Send) (h : forward sec s r p e l = some x) :
    x.message.accumulatedQos = e.accumulatedQos ∧ x.message.hopLimit = e.hopLimit ∧
    x.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold forward at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-409" "REQ-24554-8.2.15.3-410" "REQ-24554-8.2.15.3-413"
  "REQ-24554-8.2.15.3-414"]
theorem forward_header (sec : Pc5Security) (s : Sender) (r : RelayUe) (p : RscPolicy)
    (e : Entry) (l : Nat) (x : Send) (h : forward sec s r p e l = some x) :
    x.message.hasResources = r.hasResources ∧ x.message.type = .announcement ∧
    x.message.plmn = l := by
  unfold forward at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-411" "REQ-24554-8.2.15.3-412" "REQ-24554-8.2.15.3-415"
  "REQ-24554-8.2.15.3-416"]
theorem forward_layer2 (sec : Pc5Security) (s : Sender) (r : RelayUe) (p : RscPolicy)
    (e : Entry) (l : Nat) (x : Send) (h : forward sec s r p e l = some x)
    (two : r.layer2 = true) :
    x.message.ncgi = some r.servingNcgi ∧ x.message.rrcContainer = r.rrcContainer := by
  unfold forward at h
  split at h
  · cases h; simp [build, two]
  · cases h

@[req "REQ-24554-8.2.15.3-417" "REQ-24554-8.2.15.3-418" "REQ-24554-8.2.15.3-419"
  "REQ-24554-8.2.15.3-420"]
def keepAnnouncing (requested authorised : Bool) : Bool := requested && authorised

/-! ## Monitoring by intermediate relays and remote UEs -/

structure Monitor where
  authorised : Bool := true
  targetRsc : Nat
  plmns : List Nat
  duikReceived : Bool := false
  maxHops : Nat

@[req "REQ-24554-8.2.15.3-421" "REQ-24554-8.2.15.3-443"]
def startsMonitoring (m : Monitor) : Bool := m.authorised

@[req "REQ-24554-8.2.15.3-422" "REQ-24554-8.2.15.3-423" "REQ-24554-8.2.15.3-424"
  "REQ-24554-8.2.15.3-425"]
def accepts (m : Monitor) (verify : Message → Bool) (x : Message) : Bool :=
  x.rsc == m.targetRsc && m.plmns.contains x.plmn && (!m.duikReceived || verify x) &&
  !exhausted x m.maxHops

/-- The intermediate relay may measure the signal before storing the route. -/
@[req "REQ-24554-8.2.15.3-426"]
def signalGoodEnough (signal threshold : Nat) : Bool := decide (threshold ≤ signal)

@[req "REQ-24554-8.2.15.3-449" "REQ-24554-8.2.15.3-450" "REQ-24554-8.2.15.3-451"
  "REQ-24554-8.2.15.3-452"]
theorem accepted_within_hops (m : Monitor) (v : Message → Bool) (x : Message)
    (h : accepts m v x = true) : x.rsc = m.targetRsc ∧ x.hopCount < m.maxHops := by
  simp [accepts, exhausted] at h
  exact ⟨h.1.1.1, h.2.1⟩

/-- The remote UE chooses the monitored RSC from the traffic descriptor as in clause 8.2.1. -/
@[req "REQ-24554-8.2.15.3-444" "REQ-24554-8.2.15.3-445" "REQ-24554-8.2.15.3-446"
  "REQ-24554-8.2.15.3-447"]
def monitoredRsc (needEmergency : Bool) (descriptors : List (List Relay.Candidate)) :
    Option Nat := Relay.solicitedRsc needEmergency descriptors

@[req "REQ-24554-8.2.15.3-448" "REQ-24554-8.2.15.3-453"]
theorem monitored_rsc_first (e : Bool) (c : Relay.Candidate) (ds : List (List Relay.Candidate))
    (h : c.n3iwf = false) : monitoredRsc e ([c] :: ds) = some c.rsc :=
  Relay.solicited_from_first e c ds h

@[req "REQ-24554-8.2.15.3-454" "REQ-24554-8.2.15.3-455"]
def stopsMonitoring (requested authorised : Bool) : Bool := !requested || !authorised

/-! ## Additional information -/

structure AdditionalState where
  authorised : Bool
  /-- Additional parameters were requested and the announcement timer runs. -/
  requestTimerRunning : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-456" "REQ-24554-8.2.15.3-457" "REQ-24554-8.2.15.3-458"
  "REQ-24554-8.2.15.3-459"]
def mayAnnounceAdditional (a : AdditionalState) : Bool := a.authorised && a.requestTimerRunning

/-- The multi-hop relay's additional information: hop count 1, and the NCGI, TAI and NID of
a layer-3 relay. -/
@[req "REQ-24554-8.2.15.3-460" "REQ-24554-8.2.15.3-461" "REQ-24554-8.2.15.3-462"
  "REQ-24554-8.2.15.3-463"]
def additionalInfo (sec : Pc5Security) (s : Sender) (r : RelayUe) (rsc : Nat)
    (nid upperLimit : Option Nat) (maxHops : Nat) : Option Send :=
  if maySend s then
    some { message :=
             { build sec s r rsc with
               type := .additionalInfo,
               ncgi := if r.layer3 then some r.servingNcgi else none,
               tai := if r.layer3 then some r.servingTai else none,
               nid := if r.layer3 then nid else none,
               hopLimit := chosenHopLimit upperLimit maxHops },
           sourceL2 := r.sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.15.3-464" "REQ-24554-8.2.15.3-465" "REQ-24554-8.2.15.3-466"
  "REQ-24554-8.2.15.3-467"]
theorem additional_fields (sec : Pc5Security) (s : Sender) (r : RelayUe) (rsc : Nat)
    (n u : Option Nat) (k : Nat) (x : Send) (h : additionalInfo sec s r rsc n u k = some x) :
    x.message.type = .additionalInfo ∧ x.message.rsc = rsc ∧
    x.message.userInfo = r.userInfo := by
  unfold additionalInfo at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-468" "REQ-24554-8.2.15.3-469" "REQ-24554-8.2.15.3-470"
  "REQ-24554-8.2.15.3-471"]
theorem additional_first_hop (sec : Pc5Security) (s : Sender) (r : RelayUe) (rsc : Nat)
    (n u : Option Nat) (k : Nat) (x : Send) (h : additionalInfo sec s r rsc n u k = some x) :
    x.message.hopCount = 1 ∧ (r.layer3 = true → x.message.tai = some r.servingTai) := by
  unfold additionalInfo at h
  split at h
  · cases h
    exact ⟨rfl, fun l => by simp [l]⟩
  · cases h

@[req "REQ-24554-8.2.15.3-472" "REQ-24554-8.2.15.3-473" "REQ-24554-8.2.15.3-474"
  "REQ-24554-8.2.15.3-475"]
theorem additional_header (sec : Pc5Security) (s : Sender) (r : RelayUe) (rsc : Nat)
    (n u : Option Nat) (k : Nat) (x : Send) (h : additionalInfo sec s r rsc n u k = some x) :
    x.message.plmn = r.hplmn ∧ x.message.counterLsb = s.counter.extractLsb' 0 4 ∧
    (r.layer3 = true → x.message.nid = n) := by
  unfold additionalInfo at h
  split at h
  · cases h
    exact ⟨rfl, rfl, fun l => by simp [l]⟩
  · cases h

@[req "REQ-24554-8.2.15.3-476" "REQ-24554-8.2.15.3-477" "REQ-24554-8.2.15.3-478"
  "REQ-24554-8.2.15.3-479"]
theorem additional_sent (sec : Pc5Security) (s : Sender) (r : RelayUe) (rsc : Nat)
    (n u : Option Nat) (k : Nat) (x : Send) (h : additionalInfo sec s r rsc n u k = some x) :
    x.sourceL2 = r.sourceL2 ∧ x.destinationL2 = s.defaultDestinationL2 := by
  unfold additionalInfo at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-480"]
def stopsAdditional (a : AdditionalState) : Bool := !mayAnnounceAdditional a

@[req "REQ-24554-8.2.15.3-481" "REQ-24554-8.2.15.3-482" "REQ-24554-8.2.15.3-483"
  "REQ-24554-8.2.15.3-484"]
def intermediateMayAnnounce (authorisedAsIntermediate authorisedDiscovery : Bool)
    (received : Option Message) : Bool :=
  authorisedAsIntermediate && authorisedDiscovery && received.isSome

/-- The NCGI set of intermediate relays: started at hop count 1, then carried. -/
@[req "REQ-24554-8.2.15.3-494" "REQ-24554-8.2.15.3-495"]
def ncgiSet (m : Message) (ownNcgi : Option Nat) (ownInfo : Nat) : List (Nat × Nat) :=
  if m.hopCount = 1 then (ownNcgi.map (fun c => (c, ownInfo))).toList else m.intermediateNcgi

/-- The additional information forwarded by an intermediate relay: values of the received
message, the hop count incremented and the root relay fixed. A message that used up the
allowed hops or its hop limit is not forwarded. -/
@[req "REQ-24554-8.2.15.3-485" "REQ-24554-8.2.15.3-486" "REQ-24554-8.2.15.3-487"
  "REQ-24554-8.2.15.3-488"]
def forwardAdditional (sec : Pc5Security) (s : Sender) (r : RelayUe) (m : Message)
    (maxHops : Nat) : Option Send :=
  if maySend s && !exhausted m maxHops then
    some { message :=
             { m with userInfo := r.userInfo, hopCount := m.hopCount + 1,
                      intermediateNcgi := ncgiSet m (some r.servingNcgi) r.userInfo,
                      rootRelay := m.rootRelay.or (some m.userInfo),
                      mic := sec.mic [UInt8.ofNat m.rsc] s.counter,
                      counterLsb := s.counter.extractLsb' 0 4 },
           sourceL2 := r.sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.15.3-489" "REQ-24554-8.2.15.3-490" "REQ-24554-8.2.15.3-491"
  "REQ-24554-8.2.15.3-492"]
theorem forwardAdditional_values (sec : Pc5Security) (s : Sender) (r : RelayUe)
    (m : Message) (k : Nat) (x : Send) (h : forwardAdditional sec s r m k = some x) :
    x.message.type = m.type ∧ x.message.rsc = m.rsc ∧ x.message.userInfo = r.userInfo ∧
    x.message.ncgi = m.ncgi := by
  unfold forwardAdditional at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-493" "REQ-24554-8.2.15.3-496" "REQ-24554-8.2.15.3-497"
  "REQ-24554-8.2.15.3-498"]
theorem forwardAdditional_hop (sec : Pc5Security) (s : Sender) (r : RelayUe)
    (m : Message) (k : Nat) (x : Send) (h : forwardAdditional sec s r m k = some x) :
    x.message.tai = m.tai ∧ x.message.hopCount = m.hopCount + 1 ∧
    x.message.hopLimit = m.hopLimit := by
  unfold forwardAdditional at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-499" "REQ-24554-8.2.15.3-500" "REQ-24554-8.2.15.3-501"
  "REQ-24554-8.2.15.3-502"]
theorem forwardAdditional_root (sec : Pc5Security) (s : Sender) (r : RelayUe)
    (m : Message) (k : Nat) (x : Send) (h : forwardAdditional sec s r m k = some x) :
    x.message.rootRelay = m.rootRelay.or (some m.userInfo) := by
  unfold forwardAdditional at h
  split at h
  · cases h; rfl
  · cases h

@[req "REQ-24554-8.2.15.3-503" "REQ-24554-8.2.15.3-504" "REQ-24554-8.2.15.3-505"
  "REQ-24554-8.2.15.3-506"]
theorem forwardAdditional_sent (sec : Pc5Security) (s : Sender) (r : RelayUe)
    (m : Message) (k : Nat) (x : Send) (h : forwardAdditional sec s r m k = some x) :
    x.message.plmn = m.plmn ∧ x.sourceL2 = r.sourceL2 ∧
    x.destinationL2 = s.defaultDestinationL2 := by
  unfold forwardAdditional at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

theorem forwardAdditional_bounded (sec : Pc5Security) (s : Sender) (r : RelayUe)
    (m : Message) (k : Nat) (x : Send) (h : forwardAdditional sec s r m k = some x) :
    x.message.hopCount ≤ k := by
  unfold forwardAdditional at h
  split at h
  · next c =>
    cases h
    simp [exhausted] at c
    show m.hopCount + 1 ≤ k
    omega
  · cases h

@[req "REQ-24554-8.2.15.3-507" "REQ-24554-8.2.15.3-508"]
def keepForwarding (requested authorised : Bool) : Bool := keepAnnouncing requested authorised

/-- A change of serving cell is announced with the updated intermediate NCGI set, the
relay's own NCGI and TAI unchanged. -/
@[req "REQ-24554-8.2.15.3-509"]
def updateNcgi (m : Message) (user ncgi : Nat) : Message :=
  { m with intermediateNcgi :=
      m.intermediateNcgi.map (fun p => if p.2 = user then (ncgi, user) else p) }

theorem updateNcgi_keeps_root (m : Message) (u c : Nat) :
    (updateNcgi m u c).ncgi = m.ncgi ∧ (updateNcgi m u c).tai = m.tai := ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-510" "REQ-24554-8.2.15.3-511" "REQ-24554-8.2.15.3-512"]
def mayMonitorAdditional (authorised : Bool) : Bool := authorised

@[req "REQ-24554-8.2.15.3-513" "REQ-24554-8.2.15.3-518" "REQ-24554-8.2.15.3-519"]
def lowerLayerIndication (connected : Bool) : Bool := connected

@[req "REQ-24554-8.2.15.3-514" "REQ-24554-8.2.15.3-515" "REQ-24554-8.2.15.3-516"
  "REQ-24554-8.2.15.3-517"]
def acceptsAdditional (m : Monitor) (verify : Message → Bool) (x : Message) : Bool :=
  x.type == .additionalInfo && x.rsc == m.targetRsc && m.plmns.contains x.plmn &&
  (!m.duikReceived || verify x)

@[req "REQ-24554-8.2.15.3-520"]
theorem accepted_additional_target (m : Monitor) (v : Message → Bool) (x : Message)
    (h : acceptsAdditional m v x = true) : x.rsc = m.targetRsc := by
  simp [acceptsAdditional] at h
  exact h.1.1.2

end FiveGLean.TS24554.MultiHop
