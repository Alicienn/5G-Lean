/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.RelayDiscovery
import FiveGLean.TS24554.RelaySecurity
import FiveGLean.TS24554.TwoUe

/-!
# Remote UE, UE-to-network relay UE and 5G PKMF: from discovery to release

Three actors composed with the functions of the clause modules, security procedure over
user plane. The remote UE gets its discovery parameters from the 5G PKMF (8.2.10.2.2),
discovers the relay announcing a relay service code (8.2.1), asks for a direct link (7.2.2);
the relay asks the 5G PKMF for the key (8.2.10.2.4), runs security mode control (7.2.10),
the link is kept alive (7.2.5) and released (7.2.6). The PC5 side of the two UEs is that of
`FiveGLean.TS24554.TwoUe`.

PC5 packets can be lost, duplicated, reordered and forged without the keys. PC8 messages go
through TLS: they can be lost, delayed and duplicated, not forged. Theorems hold for every
sequence of events.
-/

namespace FiveGLean.TS24554.RelayExchange

open FiveGLean.TS24554.Link FiveGLean.TS24554.Discovery FiveGLean.TS24554.Relay
open FiveGLean.TS24554.IE (Cause Policy)
open FiveGLean.TS24554.TwoUe (A B Waiting GoodA GoodB Protects)

/-- The configuration of a run. -/
structure Config where
  base : TwoUe.Config := {}
  server : KeyServer
  /-- The UE that a SUCI or UP-PRUK ID designates, as the 5G PKMF resolves it. -/
  identify : Nat → Option Nat
  material : KeyMaterial := ⟨1, [1], [2], [3], false⟩
  remoteId : Nat := 10
  relayId : Nat := 20
  rsc : Nat := 1

/-- The 5G PKMF lets the relay serve the code and the identified UE use it. -/
def Authorised (cfg : Config) (identity : Nat) : Prop :=
  cfg.server.relayRsc cfg.relayId cfg.rsc = true ∧
    (cfg.identify identity).any (cfg.server.remoteRsc · cfg.rsc) = true

/-! ## Messages and states -/

/-- The content of a direct link establishment request that matters here. -/
structure LinkReq where
  identity : Nat
  policy : Policy
  capabilities : Nat
  deriving Repr, DecidableEq

inductive Packet where
  /-- Relay announcement over PC5. -/
  | announcement (authentic : Bool) (x : RelaySend)
  /-- Establishment request of the remote UE, not yet protected. -/
  | request (r : LinkReq)
  | toRelay (authentic : Bool) (m : TwoUe.Msg)
  | toRemote (authentic : Bool) (m : TwoUe.Msg)
  | paramRequest (r : ParamRequest)
  | paramAnswer (a : ParamAnswer)
  | keyRequest (r : KeyRequest)
  | keyAnswer (a : KeyAnswer)
  deriving Repr, DecidableEq

structure Remote where
  link : A := {}
  keys : UeKeys := {}
  next : Nat := 0
  deriving Repr, DecidableEq

structure RelayUe where
  link : B := {}
  /-- The establishment request being served. -/
  request : Option LinkReq := none
  /-- Transaction of the key request awaiting its answer. -/
  pending : Option Nat := none
  next : Nat := 0
  deriving Repr, DecidableEq

structure System where
  remote : Remote := {}
  relay : RelayUe := {}
  net : List Packet := []
  deriving Repr, DecidableEq

/-! ## The remote UE -/

def paramRequestOf (cfg : Config) (t : Nat) : ParamRequest :=
  makeRequest t .remote [cfg.base.capabilities] [] none cfg.rsc

/-- A request when the UE holds no parameters and none is pending. -/
def requestParams (cfg : Config) (s : Remote) : Remote × List Packet :=
  if s.keys.pending.isNone && shouldRequest true (!s.keys.remote.isEmpty) false true then
    ({ s with keys := { s.keys with pending := some s.next }, next := s.next + 1 },
      [.paramRequest (paramRequestOf cfg s.next)])
  else (s, [])

/-- An unanswered request is retransmitted. -/
def retryParams (cfg : Config) (s : Remote) : Remote × List Packet :=
  match s.keys.pending with
  | some t => (s, [.paramRequest (paramRequestOf cfg t)])
  | none => (s, [])

def onParamAnswer (s : Remote) : ParamAnswer → Remote
  | .accept x => { s with keys := onParamAccept s.keys x }
  | .reject t _ => { s with keys := onParamReject s.keys t }

/-- What the remote UE monitors: the code, in the PLMNs of its parameters. -/
def monitorOf (cfg : Config) (s : Remote) : RelayMonitor :=
  { targetRsc := cfg.rsc, plmns := s.keys.remote.map (·.plmn), duikReceived := true }

/-- An announcement is taken into account only with discovery parameters. -/
def onAnnouncement (cfg : Config) (s : Remote) (authentic : Bool) (x : RelaySend) : Remote :=
  if !s.link.released && !s.keys.remote.isEmpty &&
      discoveredBy (monitorOf cfg s) (fun _ => authentic) x.message then
    { s with link := { s.link with peer := some x.sourceL2 } }
  else s

/-- The establishment request goes unprotected with the identity of the UE. -/
def wrap (cfg : Config) : TwoUe.Msg → Packet
  | .estRequest policy capabilities _ => .request ⟨cfg.remoteId, policy, capabilities⟩
  | m => .toRelay true m

/-- A step of the PC5 side of the remote UE. -/
def onLink (cfg : Config) (s : Remote) (r : A × List TwoUe.Msg) : Remote × List Packet :=
  ({ s with link := r.1 }, r.2.map (wrap cfg))

/-- PC5 messages of the relay; model B discovery is not part of this exchange. -/
def recvRemote (cfg : Config) (s : Remote) (authentic : Bool) : TwoUe.Msg →
    A × List TwoUe.Msg
  | .discoveryResponse _ => (s.link, [])
  | m => TwoUe.recvA cfg.base s.link authentic m

/-! ## The relay UE -/

/-- The relay's answers verify at the remote UE only under that UE's keys. -/
def verifiable (cfg : Config) (s : RelayUe) : Bool :=
  s.request.any (·.identity == cfg.remoteId)

def sendRelay (cfg : Config) (s : RelayUe) (ms : List TwoUe.Msg) : List Packet :=
  ms.map (.toRemote (verifiable cfg s))

def onLinkR (cfg : Config) (s : RelayUe) (r : B × List TwoUe.Msg) : RelayUe × List Packet :=
  ({ s with link := r.1 }, sendRelay cfg s r.2)

def keyRequestOf (cfg : Config) (t identity : Nat) : KeyRequest :=
  Relay.keyRequest t cfg.rsc identity [] none none

/-- A request is served when no other is in progress and there is no link: the relay asks
the 5G PKMF for the key. -/
@[req "REQ-24554-7.2.2.3-017"]
def onRequest (cfg : Config) (s : RelayUe) (q : LinkReq) : RelayUe × List Packet :=
  if s.link.released || s.pending.isSome || s.link.t5089.isRunning || s.link.ctx.isSome then
    (s, [])
  else
    ({ s with request := some q, pending := some s.next, next := s.next + 1 },
      [.keyRequest (keyRequestOf cfg s.next q.identity)])

def retryKey (cfg : Config) (s : RelayUe) : RelayUe × List Packet :=
  match s.pending, s.request with
  | some t, some q => (s, [.keyRequest (keyRequestOf cfg t q.identity)])
  | _, _ => (s, [])

/-- With the key the relay starts security mode control; without it the establishment is
rejected with cause #15. -/
@[req "REQ-24554-7.2.2.5-029"]
def onKey (cfg : Config) (s : RelayUe) (a : KeyAnswer) : RelayUe × List Packet :=
  match onKeyAnswer s.pending a, s.request with
  | .use _, some q =>
    match sendCommand s.link.t5089 false with
    | some (t, _) =>
      ({ s with link := { s.link with t5089 := t }, pending := none },
        sendRelay cfg s [TwoUe.commandMsg cfg.base q.policy q.capabilities])
    | none => ({ s with pending := none }, [])
  | .rejected, _ =>
    ({ s with request := none, pending := none },
      sendRelay cfg s [.estReject { cause := .u2nSecurityFailure }])
  | _, _ => (s, [])

/-- PC5 messages of an established or half established link; requests and discovery have
their own packets. -/
def recvRelay (cfg : Config) (s : RelayUe) (authentic : Bool) : TwoUe.Msg →
    B × List TwoUe.Msg
  | .estRequest .. => (s.link, [])
  | .solicitation _ => (s.link, [])
  | m => TwoUe.recvB cfg.base s.link (authentic && verifiable cfg s) m

/-! ## The 5G PKMF -/

def serveParams (cfg : Config) (r : ParamRequest) : Packet :=
  .paramAnswer (handleRequest cfg.server cfg.remoteId r)

def serveKey (cfg : Config) (r : KeyRequest) : Packet :=
  .keyAnswer (handleKey cfg.server cfg.relayId (fun r => cfg.identify r.suciOrPrukId)
    cfg.material r)

/-! ## The composed system -/

def relayState (cfg : Config) : RelayState :=
  { layer3 := true, userInfo := cfg.relayId, hplmn := cfg.server.ownPlmn,
    sourceL2 := cfg.base.l2B }

inductive Event where
  | requestParams | retryParams
  /-- The relay announces the relay service code. -/
  | announce
  /-- The upper layers of the remote UE ask for a link. -/
  | connect
  | expire5080
  | retryKey
  | expire5089
  | keepalive | expire5085
  | releaseRemote | releaseRelay
  | expire5087Remote | expire5087Relay
  | deliver (i : Nat)
  | drop (i : Nat)
  | duplicate (i : Nat)
  /-- Packets built on PC5 without the keys. -/
  | forgeRequest (r : LinkReq)
  | forgeToRelay (m : TwoUe.Msg)
  | forgeToRemote (m : TwoUe.Msg)
  | forgeAnnouncement (x : RelaySend)
  deriving Repr, DecidableEq

def System.updRemote (s : System) (r : Remote × List Packet) : System :=
  { s with remote := r.1, net := s.net ++ r.2 }

def System.updRelay (s : System) (r : RelayUe × List Packet) : System :=
  { s with relay := r.1, net := s.net ++ r.2 }

def System.send (s : System) (p : Packet) : System := { s with net := s.net ++ [p] }

def receive (cfg : Config) (s : System) : Packet → System
  | .announcement au x => { s with remote := onAnnouncement cfg s.remote au x }
  | .request q => s.updRelay (onRequest cfg s.relay q)
  | .toRelay au m => s.updRelay (onLinkR cfg s.relay (recvRelay cfg s.relay au m))
  | .toRemote au m => s.updRemote (onLink cfg s.remote (recvRemote cfg s.remote au m))
  | .paramRequest r => s.send (serveParams cfg r)
  | .paramAnswer a => { s with remote := onParamAnswer s.remote a }
  | .keyRequest r => s.send (serveKey cfg r)
  | .keyAnswer a => s.updRelay (onKey cfg s.relay a)

def step (cfg : Config) (s : System) : Event → System
  | .requestParams => s.updRemote (requestParams cfg s.remote)
  | .retryParams => s.updRemote (retryParams cfg s.remote)
  | .announce =>
    match announceRelay TwoUe.security (TwoUe.sender cfg.base.l2B) (relayState cfg)
        { rsc := cfg.rsc } with
    | some x => s.send (.announcement true x)
    | none => s
  | .connect =>
    s.updRemote (onLink cfg s.remote (TwoUe.connectA cfg.base s.remote.link))
  | .expire5080 =>
    s.updRemote (onLink cfg s.remote (TwoUe.expire5080A cfg.base s.remote.link))
  | .retryKey => s.updRelay (retryKey cfg s.relay)
  | .expire5089 =>
    s.updRelay (onLinkR cfg s.relay (TwoUe.expire5089B cfg.base s.relay.link))
  | .keepalive =>
    s.updRemote (onLink cfg s.remote (TwoUe.keepaliveA cfg.base s.remote.link))
  | .expire5085 =>
    s.updRemote (onLink cfg s.remote (TwoUe.expire5085A cfg.base s.remote.link))
  | .releaseRemote =>
    s.updRemote (onLink cfg s.remote (TwoUe.releaseA cfg.base s.remote.link))
  | .releaseRelay =>
    s.updRelay (onLinkR cfg s.relay (TwoUe.releaseB cfg.base s.relay.link))
  | .expire5087Remote =>
    s.updRemote (onLink cfg s.remote (TwoUe.expire5087A cfg.base s.remote.link))
  | .expire5087Relay =>
    s.updRelay (onLinkR cfg s.relay (TwoUe.expire5087B cfg.base s.relay.link))
  | .deliver i =>
    match s.net[i]? with
    | none => s
    | some p => receive cfg { s with net := s.net.eraseIdx i } p
  | .drop i => { s with net := s.net.eraseIdx i }
  | .duplicate i =>
    match s.net[i]? with
    | none => s
    | some p => s.send p
  | .forgeRequest r => s.send (.request r)
  | .forgeToRelay m => s.send (.toRelay false m)
  | .forgeToRemote m => s.send (.toRemote false m)
  | .forgeAnnouncement x => s.send (.announcement false x)

def run (cfg : Config) (es : List Event) (s : System := {}) : System := es.foldl (step cfg) s

/-! ## Runs -/

/-- One remote UE (10) and one relay (20) authorised for code 1; UE 11 is not. -/
def demo : Config :=
  { server :=
      { remoteUe := fun u => u == 10 || u == 11, relayUe := fun u => u == 20,
        remoteRsc := fun u c => u == 10 && c == 1, relayRsc := fun u c => u == 20 && c == 1,
        ownPlmn := 1, potentialPlmns := [1], keys := fun _ _ _ => some ⟨[[7]], 2⟩ }
    identify := fun n => some n }

private def d0 : Event := .deliver 0

/-- Parameters, announcement, request, key, security mode control, accept. -/
def establishment : List Event :=
  [.requestParams, d0, d0, .announce, d0, .connect, d0, d0, d0, d0, d0, d0]

/-- The same with the parameter answer, the request, the key request, the key answer and
the command each lost once. -/
def lossyEstablishment : List Event :=
  [.requestParams, d0, .drop 0, .retryParams, d0, d0, .announce, .drop 0, .announce, d0,
   .connect, .drop 0, .expire5080, d0, .drop 0, .retryKey, d0, .drop 0, .retryKey, d0, d0,
   .drop 0, .expire5089, d0, d0, d0]

private def linkedBoth (s : System) : Bool := s.remote.link.linked && s.relay.link.ctx.isSome

#guard linkedBoth (run demo establishment)
#guard (run demo establishment).net.isEmpty
#guard linkedBoth (run demo lossyEstablishment)

/-- A keep-alive round, then a release by the remote UE. -/
def session : List Event :=
  establishment ++ [.keepalive, d0, d0, .releaseRemote, d0, d0]

#guard (run demo session).remote.link.released && (run demo session).relay.link.released
#guard (run demo session).net.isEmpty

#guard
  let s := run demo (establishment ++ [.releaseRelay, d0, d0])
  s.remote.link.released && s.relay.link.released

/-- A UE that is not authorised for the code is rejected by the 5G PKMF. -/
def refused : Config := { demo with remoteId := 11 }

#guard
  let s := run refused [.requestParams, d0, d0, .announce, d0, .connect, d0, d0, d0, d0]
  !s.remote.link.linked && s.relay.link.ctx.isNone && s.relay.request.isNone &&
    s.remote.link.ini.phase != .waiting 0

/-! ## Invariant -/

/-- The PC5 halves seen as the two-UE system, without packets. -/
def view (s : System) : TwoUe.System := ⟨s.remote.link, s.relay.link, []⟩

def PacketOk (cfg : Config) (r : RelayUe) : Packet → Prop
  | .toRemote au m =>
    TwoUe.PacketOk cfg.base r.link ⟨false, au, m⟩ ∧
      (au = true → ((∃ c, m = .smcCommand c) ∨ (∃ x, m = .estAccept x)) →
        Authorised cfg cfg.remoteId)
  | .paramAnswer (.accept x) => x.remote ≠ [] → cfg.server.remoteUe cfg.remoteId = true
  | .keyRequest k =>
    k.transaction < r.next ∧ (r.pending = some k.transaction →
      ∃ q, r.request = some q ∧ k.suciOrPrukId = q.identity ∧ k.rsc = cfg.rsc)
  | .keyAnswer (.accept x) =>
    x.transaction < r.next ∧ (r.pending = some x.transaction →
      ∃ q, r.request = some q ∧ Authorised cfg q.identity)
  | _ => True

structure Inv (cfg : Config) (s : System) : Prop where
  link : TwoUe.Inv cfg.base (view s)
  waiting : Waiting s.remote.link
  packets : ∀ p ∈ s.net, PacketOk cfg s.relay p
  fresh : ∀ t, s.relay.pending = some t → t < s.relay.next
  idle : s.relay.pending.isSome = true →
    s.relay.link.t5089.isRunning = false ∧ s.relay.link.ctx = none
  granted : s.relay.link.t5089.isRunning = true ∨ s.relay.link.ctx.isSome = true →
    ∃ q, s.relay.request = some q ∧ Authorised cfg q.identity
  linked : s.remote.link.linked = true → Authorised cfg cfg.remoteId
  params : s.remote.keys.remote ≠ [] → cfg.server.remoteUe cfg.remoteId = true

theorem inv_add {cfg : Config} {s : System} (h : Inv cfg s) {p : Packet}
    (ok : PacketOk cfg s.relay p) : Inv cfg (s.send p) :=
  { h with
    link := ⟨fun _ x => (nomatch x), h.link.secured, h.link.linked, h.link.noLinkAfterRelease,
      h.link.noContextAfterRelease⟩
    packets := fun q hq => by
      rcases List.mem_append.1 hq with hq | hq
      · exact h.packets q hq
      · rw [List.mem_singleton.1 hq]; exact ok }

theorem inv_sub {cfg : Config} {s : System} (h : Inv cfg s) {net : List Packet}
    (sub : ∀ p ∈ net, p ∈ s.net) : Inv cfg { s with net := net } :=
  { h with
    link := ⟨fun _ x => (nomatch x), h.link.secured, h.link.linked, h.link.noLinkAfterRelease,
      h.link.noContextAfterRelease⟩
    packets := fun p hp => h.packets p (sub p hp) }

/-! ### Steps of the remote UE -/

/-- A packet of the remote UE needs nothing. -/
theorem wrap_ok (cfg : Config) (r : RelayUe) (ms : List TwoUe.Msg) :
    ∀ p ∈ ms.map (wrap cfg), PacketOk cfg r p := by
  intro p hp
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hp
  cases m <;> exact True.intro

theorem inv_link {cfg : Config} {s : System} (h : Inv cfg s) {r : A × List TwoUe.Msg}
    (g : GoodA cfg.base s.relay.link s.remote.link r) (w : Waiting r.1)
    (l : r.1.linked = true → s.remote.link.linked = true ∨ Authorised cfg cfg.remoteId) :
    Inv cfg (s.updRemote (onLink cfg s.remote r)) :=
  { h with
    link := ⟨fun _ x => (nomatch x), g.secured, g.linked, g.noLink,
      h.link.noContextAfterRelease⟩
    waiting := w
    packets := fun p hp => by
      rcases List.mem_append.1 hp with hp | hp
      · exact h.packets p hp
      · exact wrap_ok cfg _ _ p hp
    linked := fun x => (l x).elim h.linked id }

theorem connectA_linked (cfg : TwoUe.Config) (a : A) :
    (TwoUe.connectA cfg a).1.linked = a.linked := by
  unfold TwoUe.connectA
  split
  · rfl
  · split <;> rfl

theorem expire5080A_linked (cfg : TwoUe.Config) (a : A) :
    (TwoUe.expire5080A cfg a).1.linked = a.linked := by
  unfold TwoUe.expire5080A
  split
  · rfl
  · dsimp only
    split <;> rfl

theorem keepaliveA_linked (cfg : TwoUe.Config) (a : A) :
    (TwoUe.keepaliveA cfg a).1.linked = a.linked := by
  unfold TwoUe.keepaliveA
  split
  · rfl
  · split <;> rfl

theorem expire5085A_linked (cfg : TwoUe.Config) (a : A)
    (h : (TwoUe.expire5085A cfg a).1.linked = true) : a.linked = true := by
  unfold TwoUe.expire5085A at h
  split at h
  · exact h
  · dsimp only at h
    split at h
    · exact h
    · simp [A.release] at h

theorem releaseA_linked (cfg : TwoUe.Config) (a : A) :
    (TwoUe.releaseA cfg a).1.linked = a.linked := by
  unfold TwoUe.releaseA
  split <;> rfl

theorem expire5087A_linked (cfg : TwoUe.Config) (a : A)
    (h : (TwoUe.expire5087A cfg a).1.linked = true) : a.linked = true := by
  unfold TwoUe.expire5087A at h
  split at h
  · exact h
  · split at h
    · simp [A.release] at h
    · exact h

/-- A new link comes from an authentic accept. -/
theorem recvRemote_linked (cfg : Config) (p : Protects cfg.base) (s : Remote)
    (sec : ∀ a, s.link.sec = some a → a = cfg.base.algorithms) (au : Bool) (m : TwoUe.Msg)
    (h : (recvRemote cfg s au m).1.linked = true) :
    s.link.linked = true ∨ (au = true ∧ ∃ x, m = .estAccept x) := by
  cases m <;> simp only [recvRemote, TwoUe.recvA] at h <;> try exact Or.inl h
  case smcCommand c =>
    split at h
    · exact Or.inl h
    · split at h <;> exact Or.inl h
  case estAccept x =>
    split at h
    · exact Or.inl h
    · split at h
      · rename_i a n ha _
        split at h
        · rename_i pass
          have e := sec a ha
          refine Or.inr ⟨?_, x, rfl⟩
          simpa [TwoUe.passes, e, p.nonNull] using pass
        · exact Or.inl h
      · exact Or.inl h
  case estReject r =>
    split at h <;> exact Or.inl h
  case keepaliveResponse r =>
    split at h
    · split at h <;> exact Or.inl h
    · exact Or.inl h
  case releaseRequest r =>
    split at h
    · split at h
      · simp [A.release] at h
      · exact Or.inl h
    · exact Or.inl h
  case releaseAccept r =>
    split at h
    · split at h
      · simp [A.release] at h
      · exact Or.inl h
    · exact Or.inl h

theorem recvRemote_good (cfg : Config) (p : Protects cfg.base) (s : System) (h : Inv cfg s)
    (au : Bool) (m : TwoUe.Msg) (ok : TwoUe.PacketOk cfg.base s.relay.link ⟨false, au, m⟩) :
    GoodA cfg.base s.relay.link s.remote.link (recvRemote cfg s.remote au m) ∧
      Waiting (recvRemote cfg s.remote au m).1 := by
  have g := TwoUe.recvA_good cfg.base p (view s) h.link ⟨false, au, m⟩ ok rfl h.waiting
  have w := TwoUe.waiting_recvA cfg.base s.remote.link au m h.waiting
  cases m <;> try exact ⟨g, w⟩
  exact ⟨TwoUe.goodA_keep h.link rfl rfl rfl (by simp [recvRemote]), h.waiting⟩

/-! ### Steps of the relay UE -/

/-- A step of the PC5 side of the relay that opens no new security mode control. -/
structure Shrinks (b b' : B) : Prop where
  timer : b'.t5089.isRunning = true → b.t5089.isRunning = true
  ctx : b'.ctx.isSome = true → b.ctx.isSome = true ∨ b.t5089.isRunning = true

theorem shrinks_refl (b : B) : Shrinks b b := ⟨id, Or.inl⟩

theorem recvRelay_shrinks (cfg : Config) (s : RelayUe) (au : Bool) (m : TwoUe.Msg) :
    Shrinks s.link (recvRelay cfg s au m).1 := by
  cases m <;> simp only [recvRelay, TwoUe.recvB] <;> try exact shrinks_refl _
  case smcComplete c w =>
    split
    · exact shrinks_refl _
    · rename_i g
      simp at g
      split
      · exact ⟨fun x => by simp [Supervision.isRunning] at x, fun _ => Or.inr g.2⟩
      · exact shrinks_refl _
  case smcReject r =>
    split
    · exact shrinks_refl _
    · rename_i g
      simp at g
      exact ⟨fun _ => g.2, Or.inl⟩
  case keepaliveRequest r =>
    split
    · exact ⟨id, Or.inl⟩
    · exact shrinks_refl _
  case releaseRequest r =>
    split
    · exact ⟨fun x => by simp [B.release, Supervision.isRunning] at x,
        fun x => by simp [B.release] at x⟩
    · exact shrinks_refl _
  case releaseAccept r =>
    split
    · exact ⟨fun x => by simp [B.release, Supervision.isRunning] at x,
        fun x => by simp [B.release] at x⟩
    · exact shrinks_refl _

theorem recvRelay_good (cfg : Config) (s : System) (h : Inv cfg s) (au : Bool)
    (m : TwoUe.Msg) : GoodB cfg.base s.relay.link (recvRelay cfg s.relay au m) := by
  have keep : GoodB cfg.base s.relay.link (s.relay.link, []) :=
    TwoUe.goodB_keep h.link rfl rfl (by simp) (by simp)
  have g := TwoUe.recvB_good cfg.base (view s) h.link (au && verifiable cfg s.relay) m
  cases m <;> first | exact keep | exact g

theorem expire5089B_shrinks (cfg : TwoUe.Config) (b : B) :
    Shrinks b (TwoUe.expire5089B cfg b).1 := by
  unfold TwoUe.expire5089B
  split
  · exact shrinks_refl _
  · rename_i g
    simp at g
    split <;> exact ⟨fun _ => g, Or.inl⟩

theorem releaseB_shrinks (cfg : TwoUe.Config) (b : B) :
    Shrinks b (TwoUe.releaseB cfg b).1 := by
  unfold TwoUe.releaseB
  split
  · exact shrinks_refl _
  · exact ⟨id, Or.inl⟩

theorem expire5087B_shrinks (cfg : TwoUe.Config) (b : B) :
    Shrinks b (TwoUe.expire5087B cfg b).1 := by
  unfold TwoUe.expire5087B
  split
  · exact shrinks_refl _
  · split
    · exact ⟨fun x => by simp [B.release, Supervision.isRunning] at x,
        fun x => by simp [B.release] at x⟩
    · exact ⟨id, Or.inl⟩

theorem packetOk_link {cfg : Config} {r : RelayUe} {b : B} {p : Packet}
    (g : r.link.ctx.isSome ∨ r.link.released → b.ctx.isSome ∨ b.released)
    (h : PacketOk cfg r p) : PacketOk cfg { r with link := b } p := by
  cases p with
  | toRemote au m => exact ⟨TwoUe.packetOk_mono g h.1, h.2⟩
  | paramAnswer a => cases a <;> exact h
  | keyAnswer a => cases a <;> exact h
  | _ => exact h

theorem inv_relayLink {cfg : Config} {s : System} (h : Inv cfg s) {r : B × List TwoUe.Msg}
    (g : GoodB cfg.base s.relay.link r) (k : Shrinks s.relay.link r.1)
    (sent : ∀ m ∈ r.2, ((∃ c, m = .smcCommand c) ∨ (∃ x, m = .estAccept x)) →
      s.relay.link.t5089.isRunning = true) :
    Inv cfg (s.updRelay (onLinkR cfg s.relay r)) := by
  refine
    { link := ⟨fun _ x => (nomatch x), h.link.secured, fun l => ?_, h.link.noLinkAfterRelease,
        g.noContext⟩
      waiting := h.waiting
      packets := fun p hp => ?_
      fresh := h.fresh
      idle := fun x => ?_
      granted := fun x => ?_
      linked := h.linked
      params := h.params }
  · have := h.link.linked l
    exact ⟨g.grows this.1, this.2⟩
  · rcases List.mem_append.1 hp with hp | hp
    · exact packetOk_link g.grows (h.packets p hp)
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
      refine ⟨⟨fun _ c e => ?_, fun _ x e _ => ?_⟩, fun au e => ?_⟩
      · simp at e
        subst e
        exact ⟨rfl, g.commands c hm⟩
      · simp at e
        subst e
        exact g.accepts x hm
      · obtain ⟨q, hq, ha⟩ := h.granted (Or.inl (sent m hm e))
        simp [verifiable, hq] at au
        exact au ▸ ha
  · have i := h.idle x
    constructor
    · exact Bool.eq_false_iff.2 fun t => by simp [k.timer t] at i
    · cases c : r.1.ctx with
      | none => exact c
      | some v =>
        rcases k.ctx (by simp [c]) with y | y
        · simp [i.2] at y
        · simp [i.1] at y
  · apply h.granted
    rcases x with x | x
    · exact Or.inl (k.timer x)
    · exact (k.ctx x).symm

theorem recvRelay_sent (cfg : Config) (s : RelayUe) (au : Bool) (m : TwoUe.Msg) :
    ∀ x ∈ (recvRelay cfg s au m).2,
      ((∃ c, x = .smcCommand c) ∨ (∃ a, x = .estAccept a)) → s.link.t5089.isRunning = true := by
  intro x hx e
  cases m <;> simp only [recvRelay, TwoUe.recvB] at hx <;> try (simp at hx; done)
  case smcComplete c w =>
    split at hx
    · simp at hx
    · rename_i g
      simp at g
      exact g.2
  case smcReject r =>
    split at hx <;> simp at hx
  case keepaliveRequest r =>
    split at hx
    · simp only [List.mem_map] at hx
      obtain ⟨_, _, rfl⟩ := hx
      simp at e
    · simp at hx
  case releaseRequest r =>
    split at hx
    · simp at hx
      subst hx
      simp at e
    · simp at hx
  case releaseAccept r =>
    split at hx <;> simp at hx

theorem expire5089B_sent (cfg : TwoUe.Config) (b : B) :
    (TwoUe.expire5089B cfg b).2 ≠ [] → b.t5089.isRunning = true := by
  unfold TwoUe.expire5089B
  split
  · simp
  · rename_i g
    simp at g
    exact fun _ => g

theorem releaseB_sent (cfg : TwoUe.Config) (b : B) :
    ∀ m ∈ (TwoUe.releaseB cfg b).2,
      ¬((∃ c, m = .smcCommand c) ∨ (∃ a, m = .estAccept a)) := by
  unfold TwoUe.releaseB
  split <;> simp [TwoUe.releaseMsg]

theorem expire5087B_sent (cfg : TwoUe.Config) (b : B) :
    ∀ m ∈ (TwoUe.expire5087B cfg b).2,
      ¬((∃ c, m = .smcCommand c) ∨ (∃ a, m = .estAccept a)) := by
  unfold TwoUe.expire5087B
  split
  · simp
  · split <;> simp [TwoUe.releaseMsg]

/-! ### The relay and the 5G PKMF -/

theorem onRequest_inv {cfg : Config} {s : System} (h : Inv cfg s) (q : LinkReq) :
    Inv cfg (s.updRelay (onRequest cfg s.relay q)) := by
  unfold onRequest
  split
  · simpa [System.updRelay] using h
  · rename_i c
    simp at c
    obtain ⟨⟨⟨_, _⟩, nt⟩, nc⟩ := c
    refine
      { link := ⟨fun _ x => (nomatch x), h.link.secured, h.link.linked,
          h.link.noLinkAfterRelease, h.link.noContextAfterRelease⟩
        waiting := h.waiting
        packets := fun p hp => ?_
        fresh := fun t e => ?_
        idle := fun _ => ⟨nt, nc⟩
        granted := fun x => ?_
        linked := h.linked
        params := h.params }
    · rcases List.mem_append.1 hp with hp | hp
      · have old := h.packets p hp
        cases p with
        | keyRequest k =>
          exact ⟨Nat.lt_succ_of_lt old.1, fun e => by
            have := old.1
            simp [System.updRelay] at e
            omega⟩
        | keyAnswer a =>
          cases a with
          | accept x =>
            exact ⟨Nat.lt_succ_of_lt old.1, fun e => by
              have := old.1
              simp [System.updRelay] at e
              omega⟩
          | reject t c => exact True.intro
        | toRemote au m => exact old
        | paramAnswer a => cases a <;> exact old
        | _ => exact True.intro
      · rw [List.mem_singleton.1 hp]
        exact ⟨Nat.lt_succ_self _, fun _ => ⟨q, rfl, rfl, rfl⟩⟩
    · simp [System.updRelay] at e ⊢
      omega
    · simp [System.updRelay, nt, nc] at x

theorem retryKey_inv {cfg : Config} {s : System} (h : Inv cfg s) :
    Inv cfg (s.updRelay (retryKey cfg s.relay)) := by
  unfold retryKey
  split
  · rename_i t q ht hq
    refine inv_add h ⟨h.fresh t ht, fun _ => ⟨q, hq, rfl, rfl⟩⟩
  · simpa [System.updRelay] using h

/-- After a step that ends the key procedure, key packets need only their age. -/
theorem packetOk_done {cfg : Config} {r : RelayUe} {p : Packet} (h : PacketOk cfg r p)
    {r' : RelayUe} (l : r'.link.ctx = r.link.ctx) (rel : r'.link.released = r.link.released)
    (n : r'.next = r.next) (d : r'.pending = none) : PacketOk cfg r' p := by
  cases p with
  | keyRequest k => exact ⟨n ▸ h.1, fun e => by simp [d] at e⟩
  | keyAnswer a =>
    cases a with
    | accept x => exact ⟨n ▸ h.1, fun e => by simp [d] at e⟩
    | reject t c => exact True.intro
  | toRemote au m => exact ⟨TwoUe.packetOk_mono (fun x => by rw [l, rel]; exact x) h.1, h.2⟩
  | paramAnswer a => cases a <;> exact h
  | _ => exact True.intro

theorem onKey_inv {cfg : Config} {s : System} (h : Inv cfg s) (a : KeyAnswer)
    (ok : PacketOk cfg s.relay (.keyAnswer a)) :
    Inv cfg (s.updRelay (onKey cfg s.relay a)) := by
  have linkInv : ∀ (r : RelayUe) (net : List Packet), r.link.ctx = s.relay.link.ctx →
      r.link.released = s.relay.link.released →
      TwoUe.Inv cfg.base (view { s with relay := r, net := net }) := fun r net c rel =>
    ⟨fun _ x => (nomatch x), h.link.secured,
      fun l => by simpa [view, c, rel] using h.link.linked l, h.link.noLinkAfterRelease,
      fun x => c ▸ h.link.noContextAfterRelease (rel ▸ x)⟩
  unfold onKey
  split
  · rename_i x q hx hq
    have m : ∃ y, a = .accept y ∧ s.relay.pending = some y.transaction := by
      cases a with
      | accept y =>
        simp only [onKeyAnswer] at hx
        split at hx
        · rename_i e; exact ⟨y, rfl, e⟩
        · cases hx
      | reject t c => simp only [onKeyAnswer] at hx; split at hx <;> cases hx
    obtain ⟨y, rfl, hp⟩ := m
    obtain ⟨q', hq', auth⟩ := ok.2 hp
    rw [hq] at hq'
    cases hq'
    have i := h.idle (by simp [hp])
    split
    · refine
        { link := linkInv _ _ rfl rfl
          waiting := h.waiting
          packets := fun p hpn => ?_
          fresh := fun _ e => by simp [System.updRelay] at e
          idle := fun e => by simp [System.updRelay] at e
          granted := fun _ => ⟨q, hq, auth⟩
          linked := h.linked
          params := h.params }
      rcases List.mem_append.1 hpn with hpn | hpn
      · exact packetOk_done (h.packets p hpn) rfl rfl rfl rfl
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hpn
        rw [List.mem_singleton.1 hm]
        refine ⟨⟨fun _ c e => ?_, fun _ z e _ => ?_⟩, fun au _ => ?_⟩
        · exact ⟨rfl, TwoUe.commandMsg_algorithms _ _ _ _ e⟩
        · simp [TwoUe.commandMsg] at e
        · simp [verifiable, hq] at au
          exact au ▸ auth
    · refine
        { link := linkInv _ _ rfl rfl
          waiting := h.waiting
          packets := fun p hpn => ?_
          fresh := fun _ e => by simp [System.updRelay] at e
          idle := fun e => by simp [System.updRelay] at e
          granted := h.granted
          linked := h.linked
          params := h.params }
      simp only [System.updRelay, List.append_nil] at hpn
      exact packetOk_done (h.packets p hpn) rfl rfl rfl rfl
  · rename_i hx
    have m : s.relay.pending.isSome = true := by
      cases a with
      | accept y => simp only [onKeyAnswer] at hx; split at hx <;> cases hx
      | reject t c =>
        simp only [onKeyAnswer] at hx
        split at hx
        · rename_i e; simp [e]
        · cases hx
    have i := h.idle m
    refine
      { link := linkInv _ _ rfl rfl
        waiting := h.waiting
        packets := fun p hpn => ?_
        fresh := fun _ e => by simp [System.updRelay] at e
        idle := fun e => by simp [System.updRelay] at e
        granted := fun x => by simp [System.updRelay, i.1, i.2] at x
        linked := h.linked
        params := h.params }
    rcases List.mem_append.1 hpn with hpn | hpn
    · exact packetOk_done (h.packets p hpn) rfl rfl rfl rfl
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hpn
      rw [List.mem_singleton.1 hz]
      exact ⟨⟨fun _ c e => (nomatch e), fun _ x e => (nomatch e)⟩,
        fun _ e => by rcases e with ⟨c, e⟩ | ⟨x, e⟩ <;> cases e⟩
  · simpa [System.updRelay] using h

theorem serveParams_ok (cfg : Config) (r : RelayUe) (q : ParamRequest) :
    PacketOk cfg r (serveParams cfg q) := by
  unfold serveParams
  cases e : handleRequest cfg.server cfg.remoteId q with
  | reject t c => exact True.intro
  | accept x =>
    intro ne
    have auth := Relay.accept_needs_authorisation _ _ _ _ e
    cases hr : q.roles.hasRemote with
    | true => exact auth.1 hr
    | false =>
      unfold handleRequest at e
      split at e
      · cases e; simp [hr] at ne
      · cases e

theorem serveKey_ok {cfg : Config} {s : System} (k : KeyRequest)
    (ok : PacketOk cfg s.relay (.keyRequest k)) : PacketOk cfg s.relay (serveKey cfg k) := by
  unfold serveKey
  cases e : handleKey cfg.server cfg.relayId (fun r => cfg.identify r.suciOrPrukId)
      cfg.material k with
  | reject t c => exact True.intro
  | accept x =>
    have a := Relay.accepted_key _ _ _ _ _ _ e
    refine ⟨a.2.2.1 ▸ ok.1, fun p => ?_⟩
    obtain ⟨q, hq, hi, hc⟩ := ok.2 (a.2.2.1 ▸ p)
    exact ⟨q, hq, hc ▸ a.1, by simpa [hi, hc] using a.2.1⟩

theorem onAnnouncement_inv {cfg : Config} {s : System} (h : Inv cfg s) (au : Bool)
    (x : RelaySend) : Inv cfg { s with remote := onAnnouncement cfg s.remote au x } := by
  unfold onAnnouncement
  split
  · exact
      { h with
        link := ⟨fun _ y => (nomatch y), h.link.secured, h.link.linked,
          h.link.noLinkAfterRelease, h.link.noContextAfterRelease⟩
        waiting := h.waiting }
  · exact h

theorem onParamAnswer_inv {cfg : Config} {s : System} (h : Inv cfg s) (a : ParamAnswer)
    (ok : PacketOk cfg s.relay (.paramAnswer a)) :
    Inv cfg { s with remote := onParamAnswer s.remote a } := by
  cases a with
  | accept x =>
    refine { h with link := ⟨fun _ y => (nomatch y), h.link.secured, h.link.linked,
      h.link.noLinkAfterRelease, h.link.noContextAfterRelease⟩, params := fun ne => ?_ }
    simp only [onParamAnswer, onParamAccept] at ne
    split at ne
    · simp only at ne
      split at ne
      · exact h.params ne
      · exact ok ne
    · exact h.params ne
  | reject t c =>
    refine { h with link := ⟨fun _ y => (nomatch y), h.link.secured, h.link.linked,
      h.link.noLinkAfterRelease, h.link.noContextAfterRelease⟩, params := fun ne => ?_ }
    exact h.params ((reject_keeps_keys s.remote.keys t).1 ▸ ne)

theorem receive_inv (cfg : Config) (p : Protects cfg.base) (s : System) (h : Inv cfg s)
    (pk : Packet) (ok : PacketOk cfg s.relay pk) : Inv cfg (receive cfg s pk) := by
  cases pk with
  | announcement au x => exact onAnnouncement_inv h au x
  | request q => exact onRequest_inv h q
  | toRelay au m =>
    exact inv_relayLink h (recvRelay_good cfg s h au m) (recvRelay_shrinks cfg _ au m)
      (recvRelay_sent cfg _ au m)
  | toRemote au m =>
    have g := recvRemote_good cfg p s h au m ok.1
    refine inv_link h g.1 g.2 fun l => ?_
    rcases recvRemote_linked cfg p _ h.link.secured au m l with l | ⟨a, x⟩
    · exact Or.inl l
    · exact Or.inr (ok.2 a (Or.inr x))
  | paramRequest r => exact inv_add h (serveParams_ok cfg _ r)
  | paramAnswer a => exact onParamAnswer_inv h a ok
  | keyRequest k => exact inv_add h (serveKey_ok k ok)
  | keyAnswer a => exact onKey_inv h a ok

theorem inv_step (cfg : Config) (p : Protects cfg.base) (s : System) (h : Inv cfg s)
    (e : Event) : Inv cfg (step cfg s e) := by
  have mem : ∀ i, ∀ q ∈ s.net.eraseIdx i, q ∈ s.net := fun i _ x =>
    (List.eraseIdx_sublist _ i).subset x
  cases e with
  | requestParams =>
    simp only [step, requestParams]
    split
    · exact
        { h with
          link := ⟨fun _ y => (nomatch y), h.link.secured, h.link.linked,
            h.link.noLinkAfterRelease, h.link.noContextAfterRelease⟩
          packets := fun q hq => by
            rcases List.mem_append.1 hq with hq | hq
            · exact h.packets q hq
            · rw [List.mem_singleton.1 hq]; exact True.intro }
    · simpa [System.updRemote] using h
  | retryParams =>
    simp only [step, retryParams]
    split
    · exact inv_add h True.intro
    · simpa [System.updRemote] using h
  | announce =>
    simp only [step]
    split
    · exact inv_add h True.intro
    · exact h
  | connect =>
    exact inv_link h (TwoUe.connectA_good cfg.base (view s) h.link)
      (TwoUe.waiting_connectA _ _ h.waiting)
      fun l => Or.inl (connectA_linked cfg.base s.remote.link ▸ l)
  | expire5080 =>
    exact inv_link h (TwoUe.expire5080A_good cfg.base (view s) h.link h.waiting)
      (TwoUe.waiting_expire5080A _ _ h.waiting)
      fun l => Or.inl (expire5080A_linked cfg.base s.remote.link ▸ l)
  | keepalive =>
    exact inv_link h (TwoUe.keepaliveA_good cfg.base (view s) h.link)
      (TwoUe.waiting_keepaliveA _ _ h.waiting)
      fun l => Or.inl (keepaliveA_linked cfg.base s.remote.link ▸ l)
  | expire5085 =>
    exact inv_link h (TwoUe.expire5085A_good cfg.base (view s) h.link)
      (TwoUe.waiting_expire5085A _ _ h.waiting) fun l => Or.inl (expire5085A_linked _ _ l)
  | releaseRemote =>
    exact inv_link h (TwoUe.releaseA_good cfg.base (view s) h.link)
      (TwoUe.waiting_releaseA _ _ h.waiting)
      fun l => Or.inl (releaseA_linked cfg.base s.remote.link ▸ l)
  | expire5087Remote =>
    exact inv_link h (TwoUe.expire5087A_good cfg.base (view s) h.link)
      (TwoUe.waiting_expire5087A _ _ h.waiting) fun l => Or.inl (expire5087A_linked _ _ l)
  | retryKey => exact retryKey_inv h
  | expire5089 =>
    exact inv_relayLink h (TwoUe.expire5089B_good cfg.base (view s) h.link)
      (expire5089B_shrinks _ _)
      fun m hm _ => expire5089B_sent _ _ (List.ne_nil_of_mem hm)
  | releaseRelay =>
    exact inv_relayLink h (TwoUe.releaseB_good cfg.base (view s) h.link)
      (releaseB_shrinks _ _) fun m hm x => absurd x (releaseB_sent _ _ m hm)
  | expire5087Relay =>
    exact inv_relayLink h (TwoUe.expire5087B_good cfg.base (view s) h.link)
      (expire5087B_shrinks _ _) fun m hm x => absurd x (expire5087B_sent _ _ m hm)
  | deliver i =>
    simp only [step]
    split
    · exact h
    · rename_i pk hpk
      exact receive_inv cfg p _ (inv_sub h (mem i)) pk
        (h.packets pk (List.mem_of_getElem? hpk))
  | drop i => exact inv_sub h (mem i)
  | duplicate i =>
    simp only [step]
    split
    · exact h
    · rename_i pk hpk
      exact inv_add h (h.packets pk (List.mem_of_getElem? hpk))
  | forgeRequest r => exact inv_add h True.intro
  | forgeToRelay m => exact inv_add h True.intro
  | forgeToRemote m =>
    exact inv_add h ⟨⟨fun a => (nomatch a), fun a => (nomatch a)⟩, fun a => (nomatch a)⟩
  | forgeAnnouncement x => exact inv_add h True.intro

theorem inv_init (cfg : Config) : Inv cfg {} where
  link := TwoUe.inv_init cfg.base
  waiting h := nomatch h
  packets _ h := nomatch h
  fresh _ h := nomatch h
  idle h := nomatch h
  granted h := by rcases h with h | h <;> cases h
  linked h := nomatch h
  params h := absurd rfl h

theorem inv_run (cfg : Config) (p : Protects cfg.base) (es : List Event) :
    Inv cfg (run cfg es) := by
  suffices ∀ s, Inv cfg s → Inv cfg (run cfg es s) from this {} (inv_init cfg)
  intro s h
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (inv_step cfg p s h e)

/-! ## Properties of every run -/

/-- The remote UE has a link only if the 5G PKMF authorises it and the relay for the code. -/
theorem link_needs_authorisation (cfg : Config) (p : Protects cfg.base) (es : List Event)
    (h : (run cfg es).remote.link.linked = true) : Authorised cfg cfg.remoteId :=
  (inv_run cfg p es).linked h

theorem unauthorised_never_linked (cfg : Config) (p : Protects cfg.base) (es : List Event)
    (h : (cfg.identify cfg.remoteId).any (cfg.server.remoteRsc · cfg.rsc) = false) :
    (run cfg es).remote.link.linked = false :=
  Bool.eq_false_iff.2 fun l => by
    have := (link_needs_authorisation cfg p es l).2
    simp [h] at this

/-- The relay has a link only with a UE that the 5G PKMF accepted. -/
theorem relay_link_needs_key (cfg : Config) (p : Protects cfg.base) (es : List Event)
    (h : (run cfg es).relay.link.ctx.isSome = true) :
    ∃ q, (run cfg es).relay.request = some q ∧ Authorised cfg q.identity :=
  (inv_run cfg p es).granted (Or.inr h)

/-- A linked remote UE is protected with the selected algorithms, and the relay created the
link or has since released it. -/
theorem link_protected (cfg : Config) (p : Protects cfg.base) (es : List Event)
    (h : (run cfg es).remote.link.linked = true) :
    ((run cfg es).relay.link.ctx.isSome ∨ (run cfg es).relay.link.released) ∧
      (run cfg es).remote.link.sec = some cfg.base.algorithms :=
  (inv_run cfg p es).link.linked h

/-- A released UE keeps no link and no context. -/
theorem released_keeps_nothing (cfg : Config) (p : Protects cfg.base) (es : List Event) :
    ((run cfg es).remote.link.released = true → (run cfg es).remote.link.linked = false) ∧
      ((run cfg es).relay.link.released = true → (run cfg es).relay.link.ctx = none) :=
  ⟨(inv_run cfg p es).link.noLinkAfterRelease, (inv_run cfg p es).link.noContextAfterRelease⟩

/-- Discovery parameters are only ever held by a UE authorised as a remote UE. -/
theorem parameters_need_authorisation (cfg : Config) (p : Protects cfg.base) (es : List Event)
    (h : (run cfg es).remote.keys.remote ≠ []) : cfg.server.remoteUe cfg.remoteId = true :=
  (inv_run cfg p es).params h

/-- Without discovery parameters an announcement changes nothing. -/
theorem discovery_needs_parameters (cfg : Config) (s : Remote) (au : Bool) (x : RelaySend)
    (h : s.keys.remote = []) : onAnnouncement cfg s au x = s := by
  simp [onAnnouncement, h]

end FiveGLean.TS24554.RelayExchange
