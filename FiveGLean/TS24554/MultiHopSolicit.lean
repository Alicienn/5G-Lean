/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.MultiHopAnnounce

/-!
# TS 24.554 clause 8b.2.1, model B: multi-hop relay solicitation and response

The remote UE solicits, intermediate relays forward the solicitation and record the path,
the multi-hop relay answers along the recorded path. Numbered `8.2.15.3` by the extractor.
-/

namespace FiveGLean.TS24554.MultiHop.ModelB

open Discovery

/-- A hop of the Multi-hop U2N path info IE. -/
structure Hop where
  userInfo : Nat
  layer2 : Nat
  deriving Repr, DecidableEq

structure Solicitation where
  userInfo : Nat
  rsc : Nat
  plmn : Nat
  path : List Hop := []
  target : Option Nat := none
  intermediates : List Nat := []
  hopCount : Option Nat := none
  hopLimit : Option Nat := none
  accumulatedQos : Option Nat := none
  mic : List UInt8 := []
  counterLsb : BitVec 4 := 0
  deriving Repr, DecidableEq

structure Response where
  userInfo : Nat
  rsc : Nat
  plmn : Nat
  path : List Hop
  hopCount : Option Nat := none
  accumulatedQos : Option Nat := none
  rrcContainer : Option (List UInt8) := none
  hasResources : Bool := true
  mic : List UInt8 := []
  counterLsb : BitVec 4 := 0
  deriving Repr, DecidableEq

structure Send (α : Type) where
  message : α
  sourceL2 : Nat
  destinationL2 : Nat

/-! ## Discoverer remote UE -/

@[req "REQ-24554-8.2.15.3-521" "REQ-24554-8.2.15.3-522" "REQ-24554-8.2.15.3-523"
  "REQ-24554-8.2.15.3-524"]
def solicit (sec : Pc5Security) (s : Sender) (user rsc plmn : Nat) (target : Option Nat)
    (intermediates : List Nat) (upperLimit : Option Nat) (maxHops sourceL2 : Nat) :
    Option (Send Solicitation) :=
  if maySend s then
    some { message :=
             { userInfo := user, rsc, plmn, target, intermediates, hopCount := some 1,
               hopLimit := chosenHopLimit upperLimit maxHops,
               mic := sec.mic [UInt8.ofNat rsc] s.counter,
               counterLsb := s.counter.extractLsb' 0 4 },
           sourceL2, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.15.3-525" "REQ-24554-8.2.15.3-531" "REQ-24554-8.2.15.3-532"
  "REQ-24554-8.2.15.3-533"]
theorem solicit_fields (sec : Pc5Security) (s : Sender) (u r p : Nat) (t : Option Nat)
    (i : List Nat) (l : Option Nat) (k l2 : Nat) (x : Send Solicitation)
    (h : solicit sec s u r p t i l k l2 = some x) :
    x.message.rsc = r ∧ x.message.userInfo = u ∧
    x.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold solicit at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

/-- The RSC is chosen from the traffic descriptor as for monitoring. -/
@[req "REQ-24554-8.2.15.3-526" "REQ-24554-8.2.15.3-527" "REQ-24554-8.2.15.3-528"
  "REQ-24554-8.2.15.3-529"]
def solicitedRsc (needEmergency : Bool) (descriptors : List (List Relay.Candidate)) :
    Option Nat := Relay.solicitedRsc needEmergency descriptors

@[req "REQ-24554-8.2.15.3-530"]
theorem solicited_first (e : Bool) (c : Relay.Candidate) (ds : List (List Relay.Candidate))
    (h : c.n3iwf = false) : solicitedRsc e ([c] :: ds) = some c.rsc :=
  Relay.solicited_from_first e c ds h

@[req "REQ-24554-8.2.15.3-534" "REQ-24554-8.2.15.3-535" "REQ-24554-8.2.15.3-536"
  "REQ-24554-8.2.15.3-537"]
theorem solicit_options (sec : Pc5Security) (s : Sender) (u r p : Nat) (t : Option Nat)
    (i : List Nat) (l : Option Nat) (k l2 : Nat) (x : Send Solicitation)
    (h : solicit sec s u r p t i l k l2 = some x) :
    x.message.target = t ∧ x.message.intermediates = i ∧ x.message.hopCount = some 1 ∧
    x.message.hopLimit = chosenHopLimit l k := by
  unfold solicit at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-538" "REQ-24554-8.2.15.3-539" "REQ-24554-8.2.15.3-540"
  "REQ-24554-8.2.15.3-541"]
theorem solicit_sent (sec : Pc5Security) (s : Sender) (u r p : Nat) (t : Option Nat)
    (i : List Nat) (l : Option Nat) (k l2 : Nat) (x : Send Solicitation)
    (h : solicit sec s u r p t i l k l2 = some x) :
    x.message.plmn = p ∧ x.sourceL2 = l2 ∧ x.destinationL2 = s.defaultDestinationL2 ∧
    x.message.path = [] := by
  unfold solicit at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-! ### Signal strength measurement (T5125) -/

structure Measurement where
  retransmissions : Nat := 0
  maximum : Nat
  running : Bool := true
  periodic : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-542" "REQ-24554-8.2.15.3-543"]
def startMeasurement (maximum : Nat) : Measurement := { maximum }

/-- On expiry of T5125 the solicitation is retransmitted up to the maximum, then relay
reselection. -/
@[req "REQ-24554-8.2.15.3-544" "REQ-24554-8.2.15.3-545"]
def onT5125 (m : Measurement) : Measurement × Bool :=
  if m.retransmissions < m.maximum then
    ({ m with retransmissions := m.retransmissions + 1 }, false)
  else ({ m with running := false }, true)

theorem reselects_after_maximum (m : Measurement) (h : m.retransmissions = m.maximum) :
    (onT5125 m).2 = true := by simp [onT5125, h]

@[req "REQ-24554-8.2.15.3-546" "REQ-24554-8.2.15.3-547" "REQ-24554-8.2.15.3-548"
  "REQ-24554-8.2.15.3-549"]
def acceptsResponse (m : MultiHop.Monitor) (verify : Response → Bool) (x : Response) : Bool :=
  x.rsc == m.targetRsc && m.plmns.contains x.plmn && (!m.duikReceived || verify x)

@[req "REQ-24554-8.2.15.3-550" "REQ-24554-8.2.15.3-551"]
def onLinkedResponse (m : Measurement) : Measurement :=
  { m with running := false, periodic := true }

/-! ## Intermediate relay forwarding the solicitation -/

structure Intermediate where
  userInfo : Nat
  layer2 : Bool
  layer2Id : Nat
  /-- A link with a parent or multi-hop relay for the same service is established. -/
  hasParentLink : Bool
  inNonAllowedArea : Bool := false
  maxHops : Nat
  deriving Repr, DecidableEq

structure Policy where
  snssaiAllowed : Bool := true
  highPriority : Bool := false
  /-- Multi-hop relaying is allowed for the relay service code. -/
  multiHopAllowed : Bool := true
  securitySupported : Bool := true
  deriving Repr, DecidableEq

inductive Handling where
  /-- Answer at once over the existing link. -/
  | respond
  | forward
  | ignore
  deriving Repr, DecidableEq

/-- The security procedure is supported and multi-hop relaying allowed; the slice and area
conditions are those of a layer-3 relay only. -/
@[req "REQ-24554-8.2.15.3-552" "REQ-24554-8.2.15.3-553"]
def mayHandle (r : Intermediate) (p : Policy) : Bool :=
  p.securitySupported && p.multiHopAllowed &&
    (r.layer2 || (p.snssaiAllowed && (!r.inNonAllowedArea || p.highPriority)))

/-- The hop count must be below the hop limit of the message, or below the configured
maximum when there is no limit (see AMB-2455406). -/
@[req "REQ-24554-8.2.15.3-557"]
def hopsLeft (x : Solicitation) (maxHops : Nat) : Bool :=
  decide (x.hopCount.getD 0 < x.hopLimit.getD maxHops)

/-- With an established link for the service a layer-2 relay answers itself; a layer-3
relay may answer or forward; otherwise the solicitation is forwarded while hops remain. -/
@[req "REQ-24554-8.2.15.3-554" "REQ-24554-8.2.15.3-555" "REQ-24554-8.2.15.3-556"]
def handle (r : Intermediate) (p : Policy) (layer3Forwards : Bool) (x : Solicitation) :
    Handling :=
  if !mayHandle r p then .ignore
  else if r.hasParentLink && (r.layer2 || !layer3Forwards) then .respond
  else if hopsLeft x r.maxHops then .forward
  else .ignore

theorem layer2_with_link_responds (r : Intermediate) (p : Policy) (b : Bool) (x : Solicitation)
    (m : mayHandle r p = true) (l : r.hasParentLink = true) (two : r.layer2 = true) :
    handle r p b x = .respond := by simp [handle, m, l, two]

/-- The forwarded solicitation records this hop in the path and increments the hop count. -/
@[req "REQ-24554-8.2.15.3-558" "REQ-24554-8.2.15.3-559" "REQ-24554-8.2.15.3-560"
  "REQ-24554-8.2.15.3-561"]
def forwardSolicitation (sec : Pc5Security) (s : Sender) (r : Intermediate)
    (x : Solicitation) : Option (Send Solicitation) :=
  if maySend s then
    some { message :=
             { x with path := x.path ++ [⟨r.userInfo, r.layer2Id⟩],
                      hopCount := x.hopCount.map (· + 1),
                      mic := sec.mic [UInt8.ofNat x.rsc] s.counter,
                      counterLsb := s.counter.extractLsb' 0 4 },
           sourceL2 := r.layer2Id, destinationL2 := s.defaultDestinationL2 }
  else none

@[req "REQ-24554-8.2.15.3-562" "REQ-24554-8.2.15.3-563" "REQ-24554-8.2.15.3-564"
  "REQ-24554-8.2.15.3-565"]
theorem forward_keeps_request (sec : Pc5Security) (s : Sender) (r : Intermediate)
    (x : Solicitation) (y : Send Solicitation)
    (h : forwardSolicitation sec s r x = some y) :
    y.message.rsc = x.rsc ∧ y.message.userInfo = x.userInfo ∧
    y.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold forwardSolicitation at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-566" "REQ-24554-8.2.15.3-567" "REQ-24554-8.2.15.3-568"
  "REQ-24554-8.2.15.3-569"]
theorem forward_path (sec : Pc5Security) (s : Sender) (r : Intermediate)
    (x : Solicitation) (y : Send Solicitation)
    (h : forwardSolicitation sec s r x = some y) :
    y.message.path = x.path ++ [⟨r.userInfo, r.layer2Id⟩] ∧ y.message.target = x.target ∧
    y.message.intermediates = x.intermediates ∧
    y.message.hopCount = x.hopCount.map (· + 1) := by
  unfold forwardSolicitation at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-570" "REQ-24554-8.2.15.3-571" "REQ-24554-8.2.15.3-572"
  "REQ-24554-8.2.15.3-573"]
theorem forward_limits (sec : Pc5Security) (s : Sender) (r : Intermediate)
    (x : Solicitation) (y : Send Solicitation)
    (h : forwardSolicitation sec s r x = some y) :
    y.message.hopLimit = x.hopLimit ∧ y.message.accumulatedQos = x.accumulatedQos ∧
    y.message.plmn = x.plmn := by
  unfold forwardSolicitation at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-574" "REQ-24554-8.2.15.3-575" "REQ-24554-8.2.15.3-576"
  "REQ-24554-8.2.15.3-577"]
theorem forward_sent (sec : Pc5Security) (s : Sender) (r : Intermediate)
    (x : Solicitation) (y : Send Solicitation)
    (h : forwardSolicitation sec s r x = some y) :
    y.sourceL2 = r.layer2Id ∧ y.destinationL2 = s.defaultDestinationL2 := by
  unfold forwardSolicitation at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-578" "REQ-24554-8.2.15.3-579"]
def intermediateT5125 (m : Measurement) : Measurement × Bool := onT5125 m

/-- An accepted response makes the intermediate relay answer towards the discoverer. -/
@[req "REQ-24554-8.2.15.3-580" "REQ-24554-8.2.15.3-581" "REQ-24554-8.2.15.3-582"
  "REQ-24554-8.2.15.3-583"]
def intermediateAccepts (m : MultiHop.Monitor) (verify : Response → Bool) (x : Response) :
    Bool := acceptsResponse m verify x

@[req "REQ-24554-8.2.15.3-584" "REQ-24554-8.2.15.3-585"]
theorem accepted_for_target (m : MultiHop.Monitor) (v : Response → Bool) (x : Response)
    (h : intermediateAccepts m v x = true) : x.rsc = m.targetRsc ∧ x.plmn ∈ m.plmns := by
  simp [intermediateAccepts, acceptsResponse] at h
  exact ⟨h.1.1, h.1.2⟩

@[req "REQ-24554-8.2.15.3-586" "REQ-24554-8.2.15.3-587"]
def stopsSoliciting (requested authorised : Bool) : Bool := !requested || !authorised

/-! ## Discoveree multi-hop relay -/

structure Discoveree where
  userInfo : Nat
  layer2 : Bool
  plmn : Nat
  inNonAllowedArea : Bool := false
  hasResources : Bool := true
  rrcContainer : Option (List UInt8) := none
  sourceL2 : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-588" "REQ-24554-8.2.15.3-589" "REQ-24554-8.2.15.3-590"
  "REQ-24554-8.2.15.3-591"]
def discovereeListens (d : Discoveree) (p : Policy) : Bool :=
  p.securitySupported && p.multiHopAllowed &&
    (d.layer2 || (p.snssaiAllowed && (!d.inNonAllowedArea || p.highPriority)))

/-- A solicitation of the served code is answered unless it names another discoveree. -/
@[req "REQ-24554-8.2.15.3-592" "REQ-24554-8.2.15.3-593" "REQ-24554-8.2.15.3-594"
  "REQ-24554-8.2.15.3-595"]
def discovereeAnswers (d : Discoveree) (rsc : Nat) (verify : Solicitation → Bool)
    (x : Solicitation) : Bool :=
  x.rsc == rsc && x.plmn == d.plmn && verify x && x.target.all (· == d.userInfo)

/-- The response returns to the sender of the solicitation with the selected path, from the
remote UE to the last intermediate relay; the discoveree info names this relay. -/
@[req "REQ-24554-8.2.15.3-596" "REQ-24554-8.2.15.3-597" "REQ-24554-8.2.15.3-598"
  "REQ-24554-8.2.15.3-599"]
def respond (sec : Pc5Security) (s : Sender) (d : Discoveree) (from_ remoteL2 : Nat)
    (x : Solicitation) : Option (Send Response) :=
  if maySend s then
    some { message :=
             { userInfo := d.userInfo, rsc := x.rsc, plmn := d.plmn,
               path := ⟨x.userInfo, remoteL2⟩ :: x.path,
               hopCount := x.hopCount, accumulatedQos := x.accumulatedQos,
               rrcContainer := if d.layer2 then d.rrcContainer else none,
               hasResources := d.hasResources, mic := sec.mic [UInt8.ofNat x.rsc] s.counter,
               counterLsb := s.counter.extractLsb' 0 4 },
           sourceL2 := d.sourceL2, destinationL2 := from_ }
  else none

@[req "REQ-24554-8.2.15.3-600" "REQ-24554-8.2.15.3-601" "REQ-24554-8.2.15.3-602"
  "REQ-24554-8.2.15.3-603"]
theorem respond_fields (sec : Pc5Security) (s : Sender) (d : Discoveree) (f r : Nat)
    (x : Solicitation) (y : Send Response) (h : respond sec s d f r x = some y) :
    y.message.hasResources = d.hasResources ∧ y.message.rsc = x.rsc ∧
    y.message.counterLsb = s.counter.extractLsb' 0 4 := by
  unfold respond at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-604" "REQ-24554-8.2.15.3-605" "REQ-24554-8.2.15.3-606"
  "REQ-24554-8.2.15.3-607"]
theorem respond_path (sec : Pc5Security) (s : Sender) (d : Discoveree) (f r : Nat)
    (x : Solicitation) (y : Send Response) (h : respond sec s d f r x = some y) :
    y.message.path = ⟨x.userInfo, r⟩ :: x.path ∧ y.message.userInfo = d.userInfo ∧
    y.message.hopCount = x.hopCount ∧ y.message.accumulatedQos = x.accumulatedQos ∧
    y.message.plmn = d.plmn := by
  unfold respond at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-608" "REQ-24554-8.2.15.3-609" "REQ-24554-8.2.15.3-610"
  "REQ-24554-8.2.15.3-611"]
theorem respond_addressing (sec : Pc5Security) (s : Sender) (d : Discoveree) (f r : Nat)
    (x : Solicitation) (y : Send Response) (h : respond sec s d f r x = some y) :
    y.destinationL2 = f ∧ y.sourceL2 = d.sourceL2 ∧
    (d.layer2 = false → y.message.rrcContainer = none) := by
  unfold respond at h
  split at h
  · cases h
    exact ⟨rfl, rfl, fun l => by simp [l]⟩
  · cases h

@[req "REQ-24554-8.2.15.3-612"]
def associate (table : List (Nat × Nat)) (x : Send Response) : List (Nat × Nat) :=
  (x.sourceL2, x.message.rsc) :: table

/-! ## Intermediate relay forwarding the response -/

@[req "REQ-24554-8.2.15.3-613" "REQ-24554-8.2.15.3-614" "REQ-24554-8.2.15.3-615"
  "REQ-24554-8.2.15.3-616"]
def relayListens (r : Intermediate) (p : Policy) : Bool := mayHandle r p

@[req "REQ-24554-8.2.15.3-617" "REQ-24554-8.2.15.3-618" "REQ-24554-8.2.15.3-619"
  "REQ-24554-8.2.15.3-620"]
def relayAccepts (own rsc plmn : Nat) (verify : Response → Bool) (x : Response) : Bool :=
  x.rsc == rsc && x.plmn == plmn && x.path.any (·.userInfo == own) && verify x

theorem relay_off_path_ignores (own rsc plmn : Nat) (v : Response → Bool) (x : Response)
    (h : ∀ q ∈ x.path, q.userInfo ≠ own) : relayAccepts own rsc plmn v x = false := by
  have n : x.path.any (·.userInfo == own) = false := by
    rw [List.any_eq_false]
    intro q hq
    simpa using h q hq
  simp [relayAccepts, n]

@[req "REQ-24554-8.2.15.3-621" "REQ-24554-8.2.15.3-622" "REQ-24554-8.2.15.3-623"
  "REQ-24554-8.2.15.3-624"]
def forwardResponse (sec : Pc5Security) (s : Sender) (r : Intermediate) (discovererL2 : Nat)
    (x : Response) : Option (Send Response) :=
  if maySend s then
    some { message :=
             { x with mic := sec.mic [UInt8.ofNat x.rsc] s.counter,
                      counterLsb := s.counter.extractLsb' 0 4 },
           sourceL2 := r.layer2Id, destinationL2 := discovererL2 }
  else none

@[req "REQ-24554-8.2.15.3-625" "REQ-24554-8.2.15.3-626" "REQ-24554-8.2.15.3-627"
  "REQ-24554-8.2.15.3-628"]
theorem forwardResponse_keeps (sec : Pc5Security) (s : Sender) (r : Intermediate) (l : Nat)
    (x : Response) (y : Send Response) (h : forwardResponse sec s r l x = some y) :
    y.message.rsc = x.rsc ∧ y.message.userInfo = x.userInfo ∧
    y.message.hasResources = x.hasResources := by
  unfold forwardResponse at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-629" "REQ-24554-8.2.15.3-630" "REQ-24554-8.2.15.3-631"
  "REQ-24554-8.2.15.3-632"]
theorem forwardResponse_path (sec : Pc5Security) (s : Sender) (r : Intermediate) (l : Nat)
    (x : Response) (y : Send Response) (h : forwardResponse sec s r l x = some y) :
    y.message.path = x.path ∧ y.message.hopCount = x.hopCount ∧
    y.message.accumulatedQos = x.accumulatedQos ∧ y.message.plmn = x.plmn := by
  unfold forwardResponse at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-633" "REQ-24554-8.2.15.3-634" "REQ-24554-8.2.15.3-635"
  "REQ-24554-8.2.15.3-636"]
theorem forwardResponse_sent (sec : Pc5Security) (s : Sender) (r : Intermediate) (l : Nat)
    (x : Response) (y : Send Response) (h : forwardResponse sec s r l x = some y) :
    y.destinationL2 = l ∧ y.sourceL2 = r.layer2Id := by
  unfold forwardResponse at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

@[req "REQ-24554-8.2.15.3-637" "REQ-24554-8.2.15.3-638" "REQ-24554-8.2.15.3-639"]
def stopsResponding (requested authorised : Bool) : Bool := stopsSoliciting requested authorised

end FiveGLean.TS24554.MultiHop.ModelB
