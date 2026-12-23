/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.MultiHopProcedures

/-!
# TS 24.554 clause 8c.2.1: multi-hop UE-to-UE relay discovery

Announcement, monitoring, solicitation and response for IP data, and the variants for
Ethernet and unstructured data that carry a list of relay paths. Numbered `8.2.15.3` by the
extractor. Cryptography (TS 33.503) is abstract.
-/

namespace FiveGLean.TS24554.MultiHop.EndToEnd

/-! ## Security (8c.2.1.2) -/

inductive Interface where
  | pc8 | pc3a
  deriving Repr, DecidableEq

structure Protection where
  integrity : Bool
  confidentiality : Bool
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-800" "REQ-24554-8.2.15.3-801" "REQ-24554-8.2.15.3-802"
  "REQ-24554-8.2.15.3-803"]
def protectionOf (_i : Interface) : Protection := ⟨true, true⟩

@[req "REQ-24554-8.2.15.3-804"]
def mayUseDrx (servedByNgRan : Bool) : Bool := !servedByNgRan

/-! ## Messages and security sets -/

/-- Which of the discovery security keys are provided (DUSK, DUCK, DUIK). -/
structure Keys where
  dusk : Option Nat := none
  duck : Option Nat := none
  duik : Option Nat := none
  deriving Repr, DecidableEq

structure ProtectedUser where
  userInfo : Nat
  rsc : Nat
  deriving Repr, DecidableEq

structure Message where
  rsc : Nat
  plmn : Nat
  announcer : Nat
  counterLsb : Nat
  mic : Bool := false
  discoverySet : List ProtectedUser := []
  targetRelay : Option Nat := none
  deriving Repr, DecidableEq

structure Sender where
  servedByNgRan : Bool
  idle : Bool
  utc : Nat
  userInfo : Nat
  rsc : Nat
  hplmn : Nat
  keys : Keys
  defaultDestination : Nat
  sourceL2 : Nat
  deriving Repr, DecidableEq

structure Sent where
  message : Message
  sourceL2 : Nat
  destinationL2 : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-805" "REQ-24554-8.2.15.3-806" "REQ-24554-8.2.15.3-831"
  "REQ-24554-8.2.15.3-853"]
def needsServiceRequest (s : Sender) : Bool := s.servedByNgRan && s.idle

@[req "REQ-24554-8.2.15.3-807" "REQ-24554-8.2.15.3-812" "REQ-24554-8.2.15.3-832"
  "REQ-24554-8.2.15.3-836"]
def counterLsb (utc : Nat) : Nat := utc % 16

theorem counterLsb_four_bits (u : Nat) : counterLsb u < 16 := by
  unfold counterLsb; omega

/-- The announcement: HPLMN in clear, MIC when a DUIK is held, default destination. -/
@[req "REQ-24554-8.2.15.3-808" "REQ-24554-8.2.15.3-809" "REQ-24554-8.2.15.3-810"
  "REQ-24554-8.2.15.3-811"]
def announce (s : Sender) : Sent :=
  { message := { rsc := s.rsc, plmn := s.hplmn, announcer := s.userInfo,
                 counterLsb := counterLsb s.utc, mic := s.keys.duik.isSome },
    sourceL2 := s.sourceL2, destinationL2 := s.defaultDestination }

@[req "REQ-24554-8.2.15.3-813" "REQ-24554-8.2.15.3-814" "REQ-24554-8.2.15.3-815"
  "REQ-24554-8.2.15.3-816"]
theorem announce_fields (s : Sender) :
    (announce s).message.plmn = s.hplmn ∧ (announce s).message.rsc = s.rsc ∧
    (announce s).destinationL2 = s.defaultDestination := ⟨rfl, rfl, rfl⟩

/-- Once generated, the same message keeps being passed down until the UE is told to stop. -/
@[req "REQ-24554-8.2.15.3-817" "REQ-24554-8.2.15.3-818" "REQ-24554-8.2.15.3-819"]
def repeats (first : Sent) (stopped : Bool) : Option Sent :=
  if stopped then none else some first

@[req "REQ-24554-8.2.15.3-820" "REQ-24554-8.2.15.3-821"]
theorem stop_announcing (m : Sent) : repeats m true = none := rfl

/-! ## Monitoring (8c.2.1.3.2) -/

structure Monitor where
  plmnsOfTargetRsc : List Nat
  targetRsc : Nat
  utc : Nat
  keys : Keys
  micValid : Bool := true
  stopped : Bool := false
  deriving Repr, DecidableEq

/-- A message of a PLMN not tied to the target code is ignored; with a DUIK the MIC must
verify, and only the target relay service code is reported. -/
@[req "REQ-24554-8.2.15.3-822" "REQ-24554-8.2.15.3-823" "REQ-24554-8.2.15.3-824"
  "REQ-24554-8.2.15.3-825"]
def monitors (m : Monitor) (x : Message) : Bool :=
  !m.stopped && m.plmnsOfTargetRsc.contains x.plmn &&
  (m.keys.duik.isNone || (x.mic && m.micValid)) && x.rsc == m.targetRsc

@[req "REQ-24554-8.2.15.3-826" "REQ-24554-8.2.15.3-827" "REQ-24554-8.2.15.3-828"]
theorem monitored_code (m : Monitor) (x : Message) (h : monitors m x = true) :
    x.rsc = m.targetRsc ∧ m.plmnsOfTargetRsc.contains x.plmn = true := by
  simp [monitors] at h
  exact ⟨h.2, by simpa using h.1.1.2⟩

@[req "REQ-24554-8.2.15.3-829" "REQ-24554-8.2.15.3-830"]
theorem stopped_monitor (m : Monitor) (x : Message) (h : m.stopped = true) :
    monitors m x = false := by simp [monitors, h]

/-! ## Solicitation (8c.2.1.3.3) -/

@[req "REQ-24554-8.2.15.3-833" "REQ-24554-8.2.15.3-834" "REQ-24554-8.2.15.3-835"
  "REQ-24554-8.2.15.3-837"]
def solicit (s : Sender) (discoverer : ProtectedUser) (targetRelay : Option Nat) : Sent :=
  { message := { rsc := s.rsc, plmn := s.hplmn, announcer := s.userInfo,
                 counterLsb := counterLsb s.utc, mic := s.keys.duik.isSome,
                 discoverySet := [discoverer], targetRelay },
    sourceL2 := s.sourceL2, destinationL2 := s.defaultDestination }

@[req "REQ-24554-8.2.15.3-838" "REQ-24554-8.2.15.3-839" "REQ-24554-8.2.15.3-840"
  "REQ-24554-8.2.15.3-841"]
theorem solicit_set (s : Sender) (d : ProtectedUser) (r : Option Nat) :
    (solicit s d r).message.discoverySet = [d] ∧ (solicit s d r).message.plmn = s.hplmn :=
  ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-842" "REQ-24554-8.2.15.3-843" "REQ-24554-8.2.15.3-844"
  "REQ-24554-8.2.15.3-845"]
theorem solicit_target (s : Sender) (d : ProtectedUser) (r : Option Nat) :
    (solicit s d r).message.targetRelay = r ∧
    (solicit s d r).destinationL2 = s.defaultDestination := ⟨rfl, rfl⟩

inductive Purpose where
  | serviceProximity | signalMeasurement
  deriving Repr, DecidableEq

structure Retransmission where
  purpose : Purpose
  count : Nat
  maxCount : Nat
  answered : Bool
  deriving Repr, DecidableEq

inductive TimerAction where
  | keepSending | resendAndRestart | reselect | stop
  deriving Repr, DecidableEq

/-- On expiry of T5211 the solicitation is sent again, up to the maximum; then the linked
relay that never answered triggers a relay reselection. -/
@[req "REQ-24554-8.2.15.3-846" "REQ-24554-8.2.15.3-847" "REQ-24554-8.2.15.3-848"
  "REQ-24554-8.2.15.3-849"]
def onT5211 (r : Retransmission) (linked : Bool) : TimerAction :=
  if r.answered then .stop
  else if r.count < r.maxCount then .resendAndRestart
  else if linked then .reselect else .stop

theorem exhausted_linked_reselects (r : Retransmission) (h1 : r.answered = false)
    (h2 : r.maxCount ≤ r.count) : onT5211 r true = .reselect := by
  have n : ¬ r.count < r.maxCount := by omega
  simp [onT5211, h1, n]

@[req "REQ-24554-8.2.15.3-850" "REQ-24554-8.2.15.3-851" "REQ-24554-8.2.15.3-852"]
def acceptsResponse (solicitation response : Message) (stopped : Bool) : Bool :=
  !stopped && response.rsc == solicitation.rsc

/-! ## Discoveree (8c.2.1.3.4) -/

structure Discoveree where
  plmnsOfRsc : List Nat
  appLayerId : Nat
  userInfo : Nat
  keys : Keys
  sourceL2 : Nat
  rsc : Nat
  stopped : Bool := false
  deriving Repr, DecidableEq

/-- A discoveree relay answers a solicitation for its relay service code whose direct
discovery set names its application layer ID, and which names this relay or no relay at
all; in the latter case the relay chooses whether to answer. -/
@[req "REQ-24554-8.2.15.3-854" "REQ-24554-8.2.15.3-855" "REQ-24554-8.2.15.3-856"
  "REQ-24554-8.2.15.3-857"]
def concerns (d : Discoveree) (x : Message) (wanted : Nat) (willing : Bool) : Bool :=
  !d.stopped && d.plmnsOfRsc.contains x.plmn && x.rsc == d.rsc && wanted == d.appLayerId &&
  (match x.targetRelay with
    | some u => u == d.userInfo
    | none => willing)

theorem other_relay_discards (d : Discoveree) (x : Message) (w u : Nat) (b : Bool)
    (t : x.targetRelay = some u) (h : u ≠ d.userInfo) : concerns d x w b = false := by
  simp [concerns, t, h]

@[req "REQ-24554-8.2.15.3-858" "REQ-24554-8.2.15.3-859" "REQ-24554-8.2.15.3-860"
  "REQ-24554-8.2.15.3-861"]
theorem other_target_discarded (d : Discoveree) (x : Message) (w : Nat) (b : Bool)
    (h : w ≠ d.appLayerId) : concerns d x w b = false := by
  simp [concerns, h]

@[req "REQ-24554-8.2.15.3-862" "REQ-24554-8.2.15.3-863" "REQ-24554-8.2.15.3-864"
  "REQ-24554-8.2.15.3-865"]
def respond (d : Discoveree) (utc : Nat) (x : Sent) (discoverer : ProtectedUser) : Sent :=
  { message := { rsc := x.message.rsc, plmn := x.message.plmn, announcer := d.userInfo,
                 counterLsb := counterLsb utc, mic := d.keys.duik.isSome,
                 discoverySet := [discoverer] },
    sourceL2 := d.sourceL2, destinationL2 := x.sourceL2 }

@[req "REQ-24554-8.2.15.3-866" "REQ-24554-8.2.15.3-867" "REQ-24554-8.2.15.3-868"
  "REQ-24554-8.2.15.3-869"]
theorem respond_fields (d : Discoveree) (u : Nat) (x : Sent) (p : ProtectedUser) :
    (respond d u x p).message.rsc = x.message.rsc ∧
    (respond d u x p).message.announcer = d.userInfo ∧
    (respond d u x p).message.discoverySet = [p] := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-870" "REQ-24554-8.2.15.3-871" "REQ-24554-8.2.15.3-872"
  "REQ-24554-8.2.15.3-873"]
theorem respond_plmn_mic (d : Discoveree) (u : Nat) (x : Sent) (p : ProtectedUser) :
    (respond d u x p).message.plmn = x.message.plmn ∧
    (respond d u x p).message.mic = d.keys.duik.isSome := ⟨rfl, rfl⟩

/-- The response goes back to the layer-2 ID the solicitation came from. -/
@[req "REQ-24554-8.2.15.3-874" "REQ-24554-8.2.15.3-875" "REQ-24554-8.2.15.3-876"
  "REQ-24554-8.2.15.3-877"]
theorem respond_back (d : Discoveree) (u : Nat) (x : Sent) (p : ProtectedUser) :
    (respond d u x p).destinationL2 = x.sourceL2 ∧ (respond d u x p).sourceL2 = d.sourceL2 :=
  ⟨rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-878" "REQ-24554-8.2.15.3-879"]
theorem stopped_discoveree (d : Discoveree) (x : Message) (w : Nat) (b : Bool)
    (h : d.stopped = true) : concerns d x w b = false := by simp [concerns, h]

/-! ## Relay paths for Ethernet and unstructured data (8c.2.1.4) -/

structure PathInfo where
  users : List Nat
  /-- Relays to cross to reach the users, nearest first. -/
  relays : List Nat
  hopCount : Nat
  hopLimit : Nat
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-880" "REQ-24554-8.2.15.3-881" "REQ-24554-8.2.15.3-882"
  "REQ-24554-8.2.15.3-883"]
def usesEndUeKeys (directDiscoverySet : Bool) : Bool := directDiscoverySet

@[req "REQ-24554-8.2.15.3-884" "REQ-24554-8.2.15.3-885" "REQ-24554-8.2.15.3-886"
  "REQ-24554-8.2.15.3-887"]
def buildPath (users relays : List Nat) (maxHops : Nat) (limit : Option Nat) : PathInfo :=
  { users, relays, hopCount := relays.length,
    hopLimit := match limit with | some l => min l maxHops | none => maxHops }

@[req "REQ-24554-8.2.15.3-888"]
theorem hopLimit_at_most_max (u r : List Nat) (m : Nat) (l : Option Nat) :
    (buildPath u r m l).hopLimit ≤ m := by
  unfold buildPath
  cases l <;> simp [Nat.min_le_right]

@[req "REQ-24554-8.2.15.3-889"]
def keepsAnnouncing (paths : List PathInfo) : Bool := !paths.isEmpty

/-- The relay adds itself to a path and counts a hop, unless it already is on the path or
the hop limit is spent. -/
def extend (self : Nat) (p : PathInfo) : Option PathInfo :=
  if p.relays.contains self then none
  else if p.hopCount < p.hopLimit then
    some { p with relays := self :: p.relays, hopCount := p.hopCount + 1 }
  else none

/-- Update of one received path info field by a relay. A path through the relay itself is
discarded; a stored path for the same users that is not longer is used instead of the
received one (the specification says it may be). -/
@[req "REQ-24554-8.2.15.3-890" "REQ-24554-8.2.15.3-891" "REQ-24554-8.2.15.3-892"
  "REQ-24554-8.2.15.3-893"]
def relayPath (self : Nat) (stored : Option PathInfo) (p : PathInfo) : Option PathInfo :=
  if p.relays.contains self then none
  else match stored with
    | some q => if q.hopCount ≤ p.hopCount then extend self q else extend self p
    | none => extend self p

theorem extend_some (self : Nat) (p q : PathInfo) (h : extend self p = some q) :
    self ∉ p.relays ∧ p.hopCount < p.hopLimit ∧
    q = { p with relays := self :: p.relays, hopCount := p.hopCount + 1 } := by
  unfold extend at h
  split at h
  · cases h
  · next n =>
    split at h
    · next l => cases h; exact ⟨by simpa using n, l, rfl⟩
    · cases h

theorem relayPath_some (self : Nat) (s : Option PathInfo) (p q : PathInfo)
    (h : relayPath self s p = some q) :
    self ∉ p.relays ∧ ∃ b, (b = p ∨ s = some b) ∧ b.hopCount ≤ p.hopCount ∧
      extend self b = some q := by
  unfold relayPath at h
  split at h
  · cases h
  · next n =>
    refine ⟨by simpa using n, ?_⟩
    split at h
    · next t =>
      split at h
      · next le => exact ⟨t, Or.inr rfl, le, h⟩
      · exact ⟨p, Or.inl rfl, Nat.le_refl _, h⟩
    · exact ⟨p, Or.inl rfl, Nat.le_refl _, h⟩

theorem relayPath_loop_free (self : Nat) (s : Option PathInfo) (p q : PathInfo)
    (h : relayPath self s p = some q) (nd : p.relays.Nodup)
    (ns : ∀ b, s = some b → b.relays.Nodup) : q.relays.Nodup := by
  obtain ⟨_, b, hb, _, he⟩ := relayPath_some self s p q h
  obtain ⟨hn, _, rfl⟩ := extend_some self b q he
  refine List.nodup_cons.mpr ⟨hn, ?_⟩
  rcases hb with rfl | hb
  · exact nd
  · exact ns b hb

/-- The path sent on respects its hop limit and is never longer than the received one plus
this relay. -/
theorem relayPath_within_limit (self : Nat) (s : Option PathInfo) (p q : PathInfo)
    (h : relayPath self s p = some q) :
    q.hopCount ≤ q.hopLimit ∧ q.hopCount ≤ p.hopCount + 1 := by
  obtain ⟨_, b, _, le, he⟩ := relayPath_some self s p q h
  obtain ⟨_, hl, rfl⟩ := extend_some self b q he
  exact ⟨Nat.succ_le_of_lt hl, Nat.succ_le_succ le⟩

@[req "REQ-24554-8.2.15.3-894" "REQ-24554-8.2.15.3-895"]
def relayPaths (self : Nat) (stored : PathInfo → Option PathInfo) (ps : List PathInfo) :
    List PathInfo :=
  ps.filterMap (fun p => relayPath self (stored p) p)

/-! ### Solicitation and response -/

structure PathMessage where
  rsc : Nat
  plmn : Nat
  discoverer : Nat
  discoveree : Option Nat := none
  paths : List PathInfo
  sourceEndL2 : Option Nat := none
  deriving Repr, DecidableEq

@[req "REQ-24554-8.2.15.3-896" "REQ-24554-8.2.15.3-897" "REQ-24554-8.2.15.3-904"
  "REQ-24554-8.2.15.3-905"]
def matchesCode (solicitation response : PathMessage) : Bool :=
  response.rsc == solicitation.rsc

/-- A relay passes a solicitation on only for its relay service code, when no path has
spent its hop limit or already holds the relay; otherwise the message is dropped. -/
def mayForward (self rsc : Nat) (m : PathMessage) : Bool :=
  m.rsc == rsc &&
    m.paths.all (fun p => decide (p.hopCount < p.hopLimit) && !p.relays.contains self)

/-- A relay passes a solicitation on with its hop count increased and itself added; from the
source end UE it also carries that UE's layer-2 ID. -/
@[req "REQ-24554-8.2.15.3-898" "REQ-24554-8.2.15.3-899" "REQ-24554-8.2.15.3-900"
  "REQ-24554-8.2.15.3-901"]
def forwardSolicitation (self rsc sourceL2 : Nat) (fromSource : Bool) (m : PathMessage) :
    Option PathMessage :=
  if mayForward self rsc m then
    some { m with
      paths := m.paths.map (fun p => { p with relays := p.relays ++ [self],
                                              hopCount := p.hopCount + 1 }),
      sourceEndL2 := if fromSource then some sourceL2 else m.sourceEndL2 }
  else none

theorem forward_some (self rsc l : Nat) (b : Bool) (m n : PathMessage)
    (h : forwardSolicitation self rsc l b m = some n) :
    mayForward self rsc m = true ∧
    n.paths = m.paths.map (fun p => { p with relays := p.relays ++ [self],
                                             hopCount := p.hopCount + 1 }) := by
  unfold forwardSolicitation at h
  split at h
  · next c => cases h; exact ⟨c, rfl⟩
  · cases h

theorem forward_loop_free (self rsc l : Nat) (b : Bool) (m n : PathMessage)
    (h : forwardSolicitation self rsc l b m = some n) (nd : ∀ p ∈ m.paths, p.relays.Nodup) :
    ∀ q ∈ n.paths, q.relays.Nodup ∧ q.hopCount ≤ q.hopLimit := by
  obtain ⟨c, e⟩ := forward_some self rsc l b m n h
  intro q hq
  rw [e] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  simp [mayForward] at c
  obtain ⟨_, c⟩ := c
  obtain ⟨hl, hn⟩ := c p hp
  refine ⟨?_, hl⟩
  exact List.nodup_append.mpr ⟨nd p hp, List.pairwise_singleton _ _,
    fun a ha x hx => by
      rw [List.mem_singleton] at hx
      subst hx
      exact fun e => hn (e ▸ ha)⟩

/-! ### A chain of relays of any length -/

/-- The solicitation after crossing the relays in order; `none` once one of them drops it. -/
def forwardChain (rsc l : Nat) : List Nat → PathMessage → Option PathMessage
  | [], m => some m
  | r :: rs, m => (forwardSolicitation r rsc l false m).bind (forwardChain rsc l rs)

/-- Whatever the number of relays, a solicitation that gets through holds them all in order,
counts one hop each, repeats none of them and respects its hop limit. -/
theorem chain_loop_free_and_bounded (rsc l : Nat) (rs : List Nat) (m n : PathMessage)
    (h : forwardChain rsc l rs m = some n)
    (ok : ∀ p ∈ m.paths, p.relays.Nodup ∧ p.hopCount ≤ p.hopLimit) :
    ∀ q ∈ n.paths, q.relays.Nodup ∧ q.hopCount ≤ q.hopLimit ∧
      ∃ p ∈ m.paths, q.relays = p.relays ++ rs ∧ q.hopCount = p.hopCount + rs.length := by
  induction rs generalizing m with
  | nil =>
    cases h
    intro q hq
    exact ⟨(ok q hq).1, (ok q hq).2, q, hq, by simp, by simp⟩
  | cons r rs ih =>
    obtain ⟨k, hk, hn⟩ := Option.bind_eq_some_iff.mp h
    have step := forward_loop_free r rsc l false m k hk (fun p hp => (ok p hp).1)
    intro q hq
    obtain ⟨nd, hl, p, hp, er, ec⟩ := ih k hn step q hq
    obtain ⟨_, e⟩ := forward_some r rsc l false m k hk
    rw [e] at hp
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hp
    refine ⟨nd, hl, o, ho, by simp [er], ?_⟩
    simp only [List.length_cons] at ec ⊢
    omega

@[req "REQ-24554-8.2.15.3-906" "REQ-24554-8.2.15.3-907" "REQ-24554-8.2.15.3-908"
  "REQ-24554-8.2.15.3-909"]
def accepts (rsc : Nat) (k : Keys) (micValid : Bool) (m : PathMessage) : Bool :=
  m.rsc == rsc && (k.duik.isNone || micValid)

/-- From the source end UE the passed message carries that UE's layer-2 ID; a later relay
keeps the one it received. -/
@[req "REQ-24554-8.2.15.3-902" "REQ-24554-8.2.15.3-903"]
theorem forward_source_l2 (self rsc l : Nat) (b : Bool) (m n : PathMessage)
    (h : forwardSolicitation self rsc l b m = some n) :
    n.sourceEndL2 = if b then some l else m.sourceEndL2 := by
  unfold forwardSolicitation at h
  split at h
  · cases h; rfl
  · cases h

/-- A relay on the path passes a response for its relay service code on: it keeps the
paths, the discoverer and the code, and puts its own user info as discoveree info. -/
@[req "REQ-24554-8.2.15.3-910" "REQ-24554-8.2.15.3-911" "REQ-24554-8.2.15.3-912"
  "REQ-24554-8.2.15.3-913"]
def forwardResponse (userInfo rsc hplmn : Nat) (m : PathMessage) : Option PathMessage :=
  if m.rsc == rsc && m.paths.any (fun p => p.relays.contains userInfo) then
    some { m with discoveree := some userInfo, plmn := hplmn }
  else none

theorem off_path_response_dropped (u r h : Nat) (m : PathMessage)
    (off : ∀ p ∈ m.paths, u ∉ p.relays) : forwardResponse u r h m = none := by
  have : m.paths.any (fun p => p.relays.contains u) = false := by
    simpa [List.any_eq_false] using off
  simp only [forwardResponse, this, Bool.and_false, Bool.false_eq_true, ite_false]

@[req "REQ-24554-8.2.15.3-914" "REQ-24554-8.2.15.3-915" "REQ-24554-8.2.15.3-916"
  "REQ-24554-8.2.15.3-917"]
theorem response_keeps (u r h : Nat) (m n : PathMessage)
    (f : forwardResponse u r h m = some n) :
    n.discoverer = m.discoverer ∧ n.rsc = m.rsc ∧ n.paths = m.paths ∧ n.plmn = h := by
  unfold forwardResponse at f
  split at f
  · cases f; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases f

@[req "REQ-24554-8.2.15.3-918" "REQ-24554-8.2.15.3-919" "REQ-24554-8.2.15.3-920"
  "REQ-24554-8.2.15.3-921"]
theorem response_hplmn (u r h : Nat) (m n : PathMessage)
    (f : forwardResponse u r h m = some n) : n.plmn = h :=
  (response_keeps u r h m n f).2.2.2

@[req "REQ-24554-8.2.15.3-922" "REQ-24554-8.2.15.3-923" "REQ-24554-8.2.15.3-924"
  "REQ-24554-8.2.15.3-925"]
def discovereeListens (plmns : List Nat) (m : PathMessage) : Bool := plmns.contains m.plmn

@[req "REQ-24554-8.2.15.3-926" "REQ-24554-8.2.15.3-927" "REQ-24554-8.2.15.3-928"
  "REQ-24554-8.2.15.3-929"]
def discovereeAccepts (plmns : List Nat) (own rsc : Nat) (k : Keys) (micValid : Bool)
    (m : PathMessage) : Bool :=
  discovereeListens plmns m && accepts rsc k micValid m && m.discoveree == some own

/-- The discoveree answers with the received paths and the discoverer. -/
@[req "REQ-24554-8.2.15.3-930" "REQ-24554-8.2.15.3-931" "REQ-24554-8.2.15.3-932"
  "REQ-24554-8.2.15.3-933"]
def discovereeResponse (userInfo plmn : Nat) (m : PathMessage) : PathMessage :=
  { m with discoveree := some userInfo, plmn }

@[req "REQ-24554-8.2.15.3-934" "REQ-24554-8.2.15.3-935" "REQ-24554-8.2.15.3-936"
  "REQ-24554-8.2.15.3-937"]
theorem discovereeResponse_fields (u p : Nat) (m : PathMessage) :
    (discovereeResponse u p m).paths = m.paths ∧
    (discovereeResponse u p m).discoverer = m.discoverer ∧
    (discovereeResponse u p m).discoveree = some u := ⟨rfl, rfl, rfl⟩

@[req "REQ-24554-8.2.15.3-938" "REQ-24554-8.2.15.3-939" "REQ-24554-8.2.15.3-940"]
def responseAddresses (solicitationSource ownSource : Nat) : Nat × Nat :=
  (ownSource, solicitationSource)

@[req "REQ-24554-8.2.15.3-941" "REQ-24554-8.2.15.3-942"]
def mayRespond (triggered authorised : Bool) : Bool := triggered && authorised

end FiveGLean.TS24554.MultiHop.EndToEnd
