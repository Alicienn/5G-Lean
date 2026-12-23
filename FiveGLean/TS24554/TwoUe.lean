/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.DiscoveryPc5
import FiveGLean.TS24554.LinkKeepalive
import FiveGLean.TS24554.LinkRelease
import FiveGLean.TS24554.LinkSecurity

/-!
# Two UEs over PC5: discovery, link establishment, security, keep-alive, release

The two ends are composed with the functions of the clause modules: UE `A` discovers UE `B`
(clause 6.2.14, model B), establishes a unicast direct link (7.2.2), `B` runs security mode
control (7.2.10), `A` keeps the link alive (7.2.5) and either end releases it (7.2.6).

The radio in between is adversarial: every packet in flight can be delivered, lost,
duplicated or delivered in any order, and packets forged without the keys can be injected.
A forged packet is marked as not authentic: the lower layers drop it wherever integrity
protection applies (TS 33.536 is uninterpreted). Theorems hold for every sequence of events.
-/

namespace FiveGLean.TS24554.TwoUe

open FiveGLean.TS24554.Link FiveGLean.TS24554.Discovery
open FiveGLean.TS24554.IE (Cause Policy)

/-- The configuration of a run. -/
structure Config where
  /-- Signalling integrity policy of `A`; `B` uses `preferred`. -/
  policyA : Policy := .required
  /-- What `B` selects in security mode control. -/
  algorithms : Algorithms := ⟨2, 2⟩
  capabilities : Nat := 7
  /-- Maximum retransmissions of each supervised request. -/
  maxAttempts : Nat := 3
  /-- Maximum inactivity period announced in keep-alive requests. -/
  inactivity : Nat := 60
  l2A : Nat := 1
  l2B : Nat := 2
  msb : BitVec 8 := 5
  lsb : BitVec 8 := 9
  releaseMsb : BitVec 16 := 1
  releaseLsb : BitVec 16 := 2
  deriving Repr, DecidableEq

/-! ## Messages -/

inductive Msg where
  | solicitation (p : Pc5Send)
  | discoveryResponse (p : Pc5Send)
  | estRequest (policy : Policy) (capabilities : Nat) (msb : BitVec 8)
  | smcCommand (c : SmcCommand)
  | smcComplete (c : SmcComplete) (protectedWith : Nat)
  | smcReject (r : SmcReject)
  | estAccept (a : Accept)
  | estReject (r : Link.Reject)
  | keepaliveRequest (r : KeepaliveRequest)
  | keepaliveResponse (r : KeepaliveResponse)
  | releaseRequest (r : ReleaseRequest)
  | releaseAccept (r : ReleaseAccept)
  deriving Repr, DecidableEq

structure Packet where
  toB : Bool
  /-- Built by a UE that holds the keys. -/
  authentic : Bool
  msg : Msg
  deriving Repr, DecidableEq

/-! ## The two UEs -/

/-- UE `A`: discoverer and initiating UE of the link. -/
structure A where
  /-- Layer-2 ID of the discovered peer. -/
  peer : Option Nat := none
  ini : Initiating := {}
  /-- Algorithms of the security context, once the command of `B` was accepted. -/
  sec : Option Algorithms := none
  linked : Bool := false
  ka : Keepalive := { linkExists := false, t5084 := false }
  t5087 : Supervision := .idle
  released : Bool := false
  deriving Repr, DecidableEq

/-- UE `B`: discoveree and target UE of the link; it initiates security mode control. -/
structure B where
  t5089 : Supervision := .idle
  /-- Context of the established link. -/
  ctx : Option Link.Context := none
  timers : TargetTimers := {}
  t5087 : Supervision := .idle
  released : Bool := false
  deriving Repr, DecidableEq

/-! ## Discovery (clause 6.2.14, model B) -/

def queryCode : List UInt8 := [0xA0, 0x01]
def responseCode : List UInt8 := [0xB0, 0x02]

def security : Pc5Security := { mic := fun _ _ => [0xAA] }

def sender (l2 : Nat) : Sender :=
  { counter := 100, clock := 100, maxOffset := 5, defaultDestinationL2 := 0xFFFF,
    sourceL2 := l2 }

def monitor : Monitor := { duikReceived := true }

def filtersOf (code : List UInt8) : List DiscoveryMask := [⟨code, [List.replicate code.length 0xFF]⟩]

def discovereeB : Discoveree :=
  { applicationLayerId := 0xB, responseCode, queryFilters := filtersOf queryCode }

/-! ## The request and the answers -/

def initCtx (cfg : Config) : InitCtx := { configuredIntegrity := cfg.policyA }

/-- The establishment request as `buildRequest` creates it: its integrity policy. -/
def requestMsg (cfg : Config) : Msg :=
  .estRequest (buildRequest (initCtx cfg) { ownAppId := [0x0A] }).integrityPolicy
    cfg.capabilities cfg.msb

def commandMsg (cfg : Config) (peerPolicy : Policy) (peerCapabilities : Nat) : Msg :=
  .smcCommand (buildCommand
    { algorithms := cfg.algorithms, capabilities := peerCapabilities, policy := some peerPolicy,
      lsbSessId := cfg.lsb.toNat })

def completeMsg (a : Algorithms) : Msg := .smcComplete (buildComplete {}) a.integrity

def acceptMsg : Msg := .estAccept (buildAccept {} [0x0B] [] [])

def releaseMsg (msb : BitVec 16) : Msg :=
  .releaseRequest (sendRelease (releaseCause .upperLayers) msb none).1

/-- What `A` checks of a SECURITY MODE COMMAND. -/
def securityCheck (cfg : Config) (authentic : Bool) : TargetSec :=
  { requireIntegrity := cfg.policyA == .required, integrityCheckOk := authentic,
    sentCapabilities := cfg.capabilities, sentPolicy := some cfg.policyA }

/-- The lower layers accept a protected message only if it is authentic. -/
def passes (a : Algorithms) (authentic : Bool) : Bool := a.integrity == 0 || authentic

/-! ## `A` -/

def A.release (s : A) : A :=
  { s with linked := false, sec := none, ka := { s.ka with linkExists := false, t5085 := .idle },
           t5087 := .idle, released := true, ini := { s.ini with links := [], t5080 := false } }

def recvA (cfg : Config) (s : A) (authentic : Bool) : Msg → A × List Msg
  | .discoveryResponse p =>
    if s.released then (s, [])
    else match onResponse monitor (filtersOf responseCode) false id (fun _ _ => authentic)
        p.message with
    | .discovered _ _ => ({ s with peer := some p.sourceL2 }, [])
    | _ => (s, [])
  | .smcCommand c =>
    if s.released || !s.ini.t5080 then (s, [])
    else match checkCommand (securityCheck cfg authentic) c with
    | none => ({ s with sec := some c.algorithms }, [completeMsg c.algorithms])
    | some cause => (s, [.smcReject (rejectCommand cause true false).1])
  | .estAccept _ =>
    if s.released then (s, [])
    else match s.sec, s.ini.phase with
    | some a, .waiting _ =>
      if passes a authentic then
        ({ s with ini := onAccept s.ini cfg.l2A cfg.l2B false, linked := true,
                  ka := afterEstablishment }, [])
      else (s, [])
    | _, _ => (s, [])
  | .estReject r =>
    if s.released || !s.ini.t5080 then (s, [])
    else ({ s with sec := none, ini := abortOnReject s.ini cfg.l2B r.cause }, [])
  | .keepaliveResponse r =>
    match s.sec with
    | some a =>
      if s.linked && passes a authentic then
        ({ s with ka := onKeepaliveResponse s.ka r }, [])
      else (s, [])
    | none => (s, [])
  | .releaseRequest r =>
    match s.sec with
    | some a =>
      if s.linked && passes a authentic then
        (s.release, [.releaseAccept (onReleaseRequest {} r cfg.releaseLsb).2.2])
      else (s, [])
    | none => (s, [])
  | .releaseAccept _ =>
    match s.sec with
    | some a => if s.t5087.isRunning && passes a authentic then (s.release, []) else (s, [])
    | none => (s, [])
  | _ => (s, [])

/-! ## `B` -/

def B.release (s : B) : B :=
  { s with ctx := none, t5089 := .idle, t5087 := .idle, released := true, timers := {} }

def recvB (cfg : Config) (s : B) (authentic : Bool) : Msg → B × List Msg
  | .solicitation p =>
    if answers discovereeB monitor id (fun _ _ => authentic) p.message then
      match respond security (sender cfg.l2B) discovereeB none p.sourceL2 with
      | some r => (s, [.discoveryResponse r])
      | none => (s, [])
    else (s, [])
  | .estRequest policy capabilities _ =>
    if s.released then (s, [])
    else match rejectCause {} with
    | some cause => (s, [.estReject { cause }])
    | none =>
      match sendCommand s.t5089 false with
      | some (t, _) => ({ s with t5089 := t }, [commandMsg cfg policy capabilities])
      | none => (s, [])
  | .smcComplete _ protectedWith =>
    if s.released || !s.t5089.isRunning then (s, [])
    else if (onComplete cfg.algorithms
        (authentic && protectedWith == cfg.algorithms.integrity)).proceed then
      ({ s with t5089 := .idle, ctx := some ⟨1, cfg.l2B, cfg.l2A⟩ }, [acceptMsg])
    else (s, [])
  | .smcReject r =>
    if s.released || !s.t5089.isRunning then (s, [])
    else ({ s with t5089 := (onSmcReject r false).timer }, [])
  | .keepaliveRequest r =>
    if s.ctx.isSome && passes cfg.algorithms authentic then
      let (t, response) := onKeepaliveRequest s.timers r
      ({ s with timers := t }, response.toList.map .keepaliveResponse)
    else (s, [])
  | .releaseRequest r =>
    if s.ctx.isSome && passes cfg.algorithms authentic then
      (s.release, [.releaseAccept (onReleaseRequest {} r cfg.releaseLsb).2.2])
    else (s, [])
  | .releaseAccept _ =>
    if s.t5087.isRunning && passes cfg.algorithms authentic then (s.release, []) else (s, [])
  | _ => (s, [])

/-! ## The composed system -/

inductive Event where
  /-- `A` sends a discovery solicitation. -/
  | solicit
  /-- The upper layers of `A` ask for a link. -/
  | connect
  | expire5080
  /-- `B`'s T5089 expires. -/
  | expire5089
  /-- T5084 of `A` expires: keep-alive. -/
  | keepalive
  | expire5085
  | releaseA
  | releaseB
  | expire5087A
  | expire5087B
  | deliver (i : Nat)
  | drop (i : Nat)
  | duplicate (i : Nat)
  /-- A packet built without the keys. -/
  | forge (toB : Bool) (msg : Msg)
  deriving Repr, DecidableEq

structure System where
  a : A := {}
  b : B := {}
  net : List Packet := []
  deriving Repr, DecidableEq

def sendA (ms : List Msg) : List Packet := ms.map fun m => ⟨true, true, m⟩
def sendB (ms : List Msg) : List Packet := ms.map fun m => ⟨false, true, m⟩

def System.updA (s : System) (r : A × List Msg) : System :=
  { s with a := r.1, net := s.net ++ sendA r.2 }

def System.updB (s : System) (r : B × List Msg) : System :=
  { s with b := r.1, net := s.net ++ sendB r.2 }

def connectA (cfg : Config) (s : A) : A × List Msg :=
  if s.released || s.linked || s.peer != some cfg.l2B then (s, [])
  else match start { s.ini with maxAttempts := cfg.maxAttempts } cfg.l2B true with
  | some i => ({ s with ini := i, sec := none }, [requestMsg cfg])
  | none => (s, [])

def expire5080A (cfg : Config) (s : A) : A × List Msg :=
  if s.released || !s.ini.t5080 then (s, [])
  else
    let i := onT5080Expiry s.ini true
    if i.t5080 then ({ s with ini := i }, [requestMsg cfg])
    else ({ s with ini := i, sec := none }, [])

def keepaliveA (cfg : Config) (s : A) : A × List Msg :=
  if !s.linked then (s, [])
  else match sendKeepalive s.ka (some cfg.inactivity) with
  | some (k, m) => ({ s with ka := k }, [.keepaliveRequest m])
  | none => (s, [])

def expire5085A (cfg : Config) (s : A) : A × List Msg :=
  if !s.linked then (s, [])
  else
    let r := onT5085 cfg.maxAttempts s.ka
    if r.1.linkExists then ({ s with ka := r.1 }, r.2.toList.map .keepaliveRequest)
    else (s.release, [])

def releaseA (cfg : Config) (s : A) : A × List Msg :=
  if !s.linked || s.t5087.isRunning then (s, [])
  else ({ s with t5087 := .start }, [releaseMsg cfg.releaseMsb])

def releaseB (cfg : Config) (s : B) : B × List Msg :=
  if s.ctx.isNone || s.t5087.isRunning then (s, [])
  else ({ s with t5087 := .start }, [releaseMsg cfg.releaseMsb])

def expire5087A (cfg : Config) (s : A) : A × List Msg :=
  if !s.t5087.isRunning then (s, [])
  else match s.t5087.expire cfg.maxAttempts with
  | .aborted => (s.release, [])
  | t => ({ s with t5087 := t }, [releaseMsg cfg.releaseMsb])

def expire5087B (cfg : Config) (s : B) : B × List Msg :=
  if !s.t5087.isRunning then (s, [])
  else match s.t5087.expire cfg.maxAttempts with
  | .aborted => (s.release, [])
  | t => ({ s with t5087 := t }, [releaseMsg cfg.releaseMsb])

def expire5089B (cfg : Config) (s : B) : B × List Msg :=
  if !s.t5089.isRunning then (s, [])
  else match onT5089 cfg.maxAttempts s.t5089 with
  | .aborted => ({ s with t5089 := .aborted }, [])
  | t => ({ s with t5089 := t }, [commandMsg cfg cfg.policyA cfg.capabilities])

def step (cfg : Config) (s : System) : Event → System
  | .solicit =>
    match Discovery.solicit security (sender cfg.l2A) queryCode none with
    | some p => { s with net := s.net ++ sendA [.solicitation p] }
    | none => s
  | .connect => s.updA (connectA cfg s.a)
  | .expire5080 => s.updA (expire5080A cfg s.a)
  | .expire5089 => s.updB (expire5089B cfg s.b)
  | .keepalive => s.updA (keepaliveA cfg s.a)
  | .expire5085 => s.updA (expire5085A cfg s.a)
  | .releaseA => s.updA (releaseA cfg s.a)
  | .releaseB => s.updB (releaseB cfg s.b)
  | .expire5087A => s.updA (expire5087A cfg s.a)
  | .expire5087B => s.updB (expire5087B cfg s.b)
  | .deliver i =>
    match s.net[i]? with
    | none => s
    | some p =>
      let s' := { s with net := s.net.eraseIdx i }
      if p.toB then s'.updB (recvB cfg s.b p.authentic p.msg)
      else s'.updA (recvA cfg s.a p.authentic p.msg)
  | .drop i => { s with net := s.net.eraseIdx i }
  | .duplicate i =>
    match s.net[i]? with
    | none => s
    | some p => { s with net := s.net ++ [p] }
  | .forge toB msg => { s with net := s.net ++ [⟨toB, false, msg⟩] }

def run (cfg : Config) (es : List Event) (s : System := {}) : System := es.foldl (step cfg) s

/-! ## Runs -/

/-- Discovery, then establishment with security mode control, without losses. -/
def establishment : List Event :=
  [.solicit, .deliver 0, .deliver 0, .connect, .deliver 0, .deliver 0, .deliver 0, .deliver 0]

/-- The same with the request, the command and the accept each lost once. -/
def lossyEstablishment : List Event :=
  [.solicit, .deliver 0, .deliver 0, .connect, .drop 0, .expire5080, .deliver 0, .drop 0,
   .expire5089, .deliver 0, .deliver 0, .drop 0, .expire5080, .deliver 0, .deliver 0, .deliver 0,
   .deliver 0]

private def linkedBoth (s : System) : Bool := s.a.linked && s.b.ctx.isSome

#guard linkedBoth (run {} establishment)
#guard linkedBoth (run {} lossyEstablishment)
#guard (run {} establishment).net.isEmpty

/-- A keep-alive round, then a release by `A`. -/
def session : List Event :=
  establishment ++ [.keepalive, .deliver 0, .deliver 0, .releaseA, .deliver 0, .deliver 0]

#guard (run {} (establishment ++ [.keepalive, .deliver 0, .deliver 0])).a.ka.counter == 1
#guard (run {} session).a.released && (run {} session).b.released
#guard (run {} session).net.isEmpty

/-- A release by `B`. -/
def releasedByB : List Event := establishment ++ [.releaseB, .deliver 0, .deliver 0]

#guard (run {} releasedByB).a.released && (run {} releasedByB).b.released

/-- A forged downgrade to null algorithms does not reach the link: `A` requires integrity. -/
def downgrade : List Event :=
  [.solicit, .deliver 0, .deliver 0, .connect, .deliver 0, .drop 0,
   .forge false (commandMsg { algorithms := ⟨0, 0⟩ } .required 7), .deliver 0, .deliver 0]

#guard !(run {} downgrade).a.linked && (run {} downgrade).b.ctx.isNone
#guard (run {} downgrade).a.sec.isNone

/-- If every accept is lost, `A` gives up after the maximum number of retransmissions and `B`
keeps a half-open link: it goes with `B`'s own release, even when nothing is answered. -/
def halfOpen : List Event :=
  [.solicit, .deliver 0, .deliver 0, .connect, .deliver 0, .deliver 0, .deliver 0, .drop 0,
   .expire5080, .drop 0, .expire5080, .drop 0, .expire5080, .drop 0, .expire5080]

#guard (run {} halfOpen).b.ctx.isSome && !(run {} halfOpen).a.linked &&
  (run {} halfOpen).a.ini.phase == .aborted
#guard (run {} (halfOpen ++ [.releaseB, .expire5087B, .expire5087B, .expire5087B,
  .expire5087B])).b.released

/-! ## Properties of every run

The security theorems assume that `A` requires signalling integrity and that `B` selects a
non-null integrity algorithm. -/

structure Protects (cfg : Config) : Prop where
  required : cfg.policyA = .required
  nonNull : cfg.algorithms.integrity ≠ 0

/-- What holds of an authentic packet in flight: a command comes from `B` with `B`'s
algorithms, and `B` had created a context when it sent an accept. -/
structure PacketOk (cfg : Config) (b : B) (p : Packet) : Prop where
  command : p.authentic = true → ∀ c, p.msg = .smcCommand c →
    p.toB = false ∧ c.algorithms = cfg.algorithms
  accept : p.authentic = true → ∀ x, p.msg = .estAccept x → p.toB = false →
    b.ctx.isSome ∨ b.released

structure Inv (cfg : Config) (s : System) : Prop where
  packets : ∀ p ∈ s.net, PacketOk cfg s.b p
  secured : ∀ a, s.a.sec = some a → a = cfg.algorithms
  linked : s.a.linked = true → (s.b.ctx.isSome ∨ s.b.released) ∧ s.a.sec = some cfg.algorithms
  noLinkAfterRelease : s.a.released = true → s.a.linked = false
  noContextAfterRelease : s.b.released = true → s.b.ctx = none

theorem packetOk_mono {cfg : Config} {b b' : B} {p : Packet}
    (g : b.ctx.isSome ∨ b.released → b'.ctx.isSome ∨ b'.released) (h : PacketOk cfg b p) :
    PacketOk cfg b' p :=
  ⟨h.command, fun au x e to => g (h.accept au x e to)⟩

/-- What a step of `A` must guarantee. -/
structure GoodA (cfg : Config) (b : B) (old : A) (r : A × List Msg) : Prop where
  secured : ∀ a, r.1.sec = some a → a = cfg.algorithms
  linked : r.1.linked = true → (b.ctx.isSome ∨ b.released) ∧ r.1.sec = some cfg.algorithms
  noLink : r.1.released = true → r.1.linked = false
  stays : old.released = true → r.1.released = true
  sent : ∀ m ∈ r.2, (∀ c, m ≠ .smcCommand c) ∧ (∀ x, m ≠ .estAccept x)

/-- What a step of `B` must guarantee. -/
structure GoodB (cfg : Config) (old : B) (r : B × List Msg) : Prop where
  grows : old.ctx.isSome ∨ old.released → r.1.ctx.isSome ∨ r.1.released
  noContext : r.1.released = true → r.1.ctx = none
  commands : ∀ c, Msg.smcCommand c ∈ r.2 → c.algorithms = cfg.algorithms
  accepts : ∀ x, Msg.estAccept x ∈ r.2 → r.1.ctx.isSome ∨ r.1.released

theorem inv_updA {cfg : Config} {s : System} {net : List Packet} (h : Inv cfg s)
    (sub : ∀ p ∈ net, p ∈ s.net) {r : A × List Msg} (g : GoodA cfg s.b s.a r) :
    Inv cfg (System.updA { s with net := net } r) := by
  refine ⟨?_, g.secured, g.linked, g.noLink, h.noContextAfterRelease⟩
  intro p hp
  simp only [System.updA, List.mem_append] at hp
  rcases hp with hp | hp
  · exact h.packets p (sub p hp)
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
    have := g.sent m hm
    exact ⟨fun _ c e => absurd e (this.1 c), fun _ x e => absurd e (this.2 x)⟩

theorem inv_updB {cfg : Config} {s : System} {net : List Packet} (h : Inv cfg s)
    (sub : ∀ p ∈ net, p ∈ s.net) {r : B × List Msg} (g : GoodB cfg s.b r) :
    Inv cfg (System.updB { s with net := net } r) := by
  refine ⟨?_, h.secured, ?_, h.noLinkAfterRelease, g.noContext⟩
  · intro p hp
    simp only [System.updB, List.mem_append] at hp
    rcases hp with hp | hp
    · exact packetOk_mono g.grows (h.packets p (sub p hp))
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
      refine ⟨fun _ c e => ?_, fun _ x e _ => ?_⟩
      · simp at e
        subst e
        exact ⟨rfl, g.commands c hm⟩
      · simp at e
        subst e
        exact g.accepts x hm
  · intro hl
    have := h.linked hl
    exact ⟨g.grows this.1, this.2⟩

/-- A step of `A` that keeps its security context, link and release state. -/
theorem goodA_keep {cfg : Config} {s : System} (h : Inv cfg s) {r : A × List Msg}
    (hsec : r.1.sec = s.a.sec) (hl : r.1.linked = s.a.linked) (hr : r.1.released = s.a.released)
    (sent : ∀ m ∈ r.2, (∀ c, m ≠ .smcCommand c) ∧ (∀ x, m ≠ .estAccept x)) :
    GoodA cfg s.b s.a r :=
  ⟨fun a e => h.secured a (hsec ▸ e), fun e => hsec ▸ h.linked (hl ▸ e),
    fun e => hl ▸ h.noLinkAfterRelease (hr ▸ e), fun e => hr ▸ e, sent⟩

/-- A release of `A`. -/
theorem goodA_release {cfg : Config} {b : B} {old : A} {ms : List Msg}
    (sent : ∀ m ∈ ms, (∀ c, m ≠ .smcCommand c) ∧ (∀ x, m ≠ .estAccept x)) :
    GoodA cfg b old (old.release, ms) :=
  ⟨fun _ e => by simp [A.release] at e, fun e => by simp [A.release] at e, fun _ => rfl,
    fun _ => rfl, sent⟩

/-- A step of `A` that drops its security context while it has no link. -/
theorem goodA_dropSec {cfg : Config} {s : System} (h : Inv cfg s) {r : A × List Msg}
    (nl : s.a.linked = false) (hsec : r.1.sec = none) (hl : r.1.linked = s.a.linked)
    (hr : r.1.released = s.a.released)
    (sent : ∀ m ∈ r.2, (∀ c, m ≠ .smcCommand c) ∧ (∀ x, m ≠ .estAccept x)) :
    GoodA cfg s.b s.a r :=
  ⟨fun a e => by simp [hsec] at e, fun e => by simp [hl, nl] at e,
    fun e => hl ▸ h.noLinkAfterRelease (hr ▸ e), fun e => hr ▸ e, sent⟩

/-- A step of `B` that keeps its context and release state. -/
theorem goodB_keep {cfg : Config} {s : System} (h : Inv cfg s) {r : B × List Msg}
    (hc : r.1.ctx = s.b.ctx) (hr : r.1.released = s.b.released)
    (commands : ∀ c, Msg.smcCommand c ∈ r.2 → c.algorithms = cfg.algorithms)
    (accepts : ∀ x, Msg.estAccept x ∉ r.2) : GoodB cfg s.b r :=
  ⟨fun e => by rw [hc, hr]; exact e, fun e => hc ▸ h.noContextAfterRelease (hr ▸ e), commands,
    fun x e => absurd e (accepts x)⟩

theorem goodB_release {cfg : Config} {old : B} {ms : List Msg}
    (commands : ∀ c, Msg.smcCommand c ∉ ms) (accepts : ∀ x, Msg.estAccept x ∉ ms) :
    GoodB cfg old (old.release, ms) :=
  ⟨fun _ => Or.inr rfl, fun _ => rfl, fun c e => absurd e (commands c),
    fun x e => absurd e (accepts x)⟩

theorem commandMsg_algorithms (cfg : Config) (p : Policy) (n : Nat) (c : SmcCommand)
    (h : commandMsg cfg p n = .smcCommand c) : c.algorithms = cfg.algorithms := by
  simp [commandMsg, buildCommand, commandAlgorithms] at h
  rw [← h]

theorem mem_sent_releaseMsg (b : BitVec 16) :
    ∀ m ∈ [releaseMsg b], (∀ c, m ≠ .smcCommand c) ∧ (∀ x, m ≠ .estAccept x) := by
  intro m hm
  simp at hm
  subst hm
  simp [releaseMsg]

theorem connectA_good (cfg : Config) (s : System) (h : Inv cfg s) :
    GoodA cfg s.b s.a (connectA cfg s.a) := by
  unfold connectA
  split
  · exact goodA_keep h rfl rfl rfl (by simp)
  · rename_i c
    simp at c
    split
    · exact goodA_dropSec h c.1.2 rfl rfl rfl (by simp [requestMsg])
    · exact goodA_keep h rfl rfl rfl (by simp)

theorem expire5080A_good (cfg : Config) (s : System) (h : Inv cfg s)
    (nl : s.a.ini.t5080 = true → s.a.linked = false) :
    GoodA cfg s.b s.a (expire5080A cfg s.a) := by
  unfold expire5080A
  split
  · exact goodA_keep h rfl rfl rfl (by simp)
  · rename_i c
    simp at c
    dsimp only
    split
    · exact goodA_keep h rfl rfl rfl (by simp [requestMsg])
    · exact goodA_dropSec h (nl c.2) rfl rfl rfl (by simp)

theorem keepaliveA_good (cfg : Config) (s : System) (h : Inv cfg s) :
    GoodA cfg s.b s.a (keepaliveA cfg s.a) := by
  unfold keepaliveA
  split
  · exact goodA_keep h rfl rfl rfl (by simp)
  · split
    · exact goodA_keep h rfl rfl rfl (by simp)
    · exact goodA_keep h rfl rfl rfl (by simp)

theorem expire5085A_good (cfg : Config) (s : System) (h : Inv cfg s) :
    GoodA cfg s.b s.a (expire5085A cfg s.a) := by
  unfold expire5085A
  split
  · exact goodA_keep h rfl rfl rfl (by simp)
  · dsimp only
    split
    · exact goodA_keep h rfl rfl rfl (by simp)
    · exact goodA_release (by simp)

theorem releaseA_good (cfg : Config) (s : System) (h : Inv cfg s) :
    GoodA cfg s.b s.a (releaseA cfg s.a) := by
  unfold releaseA
  split
  · exact goodA_keep h rfl rfl rfl (by simp)
  · exact goodA_keep h rfl rfl rfl (mem_sent_releaseMsg _)

theorem expire5087A_good (cfg : Config) (s : System) (h : Inv cfg s) :
    GoodA cfg s.b s.a (expire5087A cfg s.a) := by
  unfold expire5087A
  split
  · exact goodA_keep h rfl rfl rfl (by simp)
  · split
    · exact goodA_release (by simp)
    · exact goodA_keep h rfl rfl rfl (mem_sent_releaseMsg _)

theorem releaseB_good (cfg : Config) (s : System) (h : Inv cfg s) :
    GoodB cfg s.b (releaseB cfg s.b) := by
  unfold releaseB
  split
  · exact goodB_keep h rfl rfl (by simp) (by simp)
  · exact goodB_keep h rfl rfl (by simp [releaseMsg]) (by simp [releaseMsg])

theorem expire5087B_good (cfg : Config) (s : System) (h : Inv cfg s) :
    GoodB cfg s.b (expire5087B cfg s.b) := by
  unfold expire5087B
  split
  · exact goodB_keep h rfl rfl (by simp) (by simp)
  · split
    · exact goodB_release (by simp) (by simp)
    · exact goodB_keep h rfl rfl (by simp [releaseMsg]) (by simp [releaseMsg])

theorem expire5089B_good (cfg : Config) (s : System) (h : Inv cfg s) :
    GoodB cfg s.b (expire5089B cfg s.b) := by
  unfold expire5089B
  split
  · exact goodB_keep h rfl rfl (by simp) (by simp)
  · split
    · exact goodB_keep h rfl rfl (by simp) (by simp)
    · refine goodB_keep h rfl rfl (fun c hc => ?_) (by simp [commandMsg])
      simp at hc
      exact commandMsg_algorithms _ _ _ _ hc.symm

theorem recvB_good (cfg : Config) (s : System) (h : Inv cfg s) (auth : Bool) (m : Msg) :
    GoodB cfg s.b (recvB cfg s.b auth m) := by
  have keep : GoodB cfg s.b (s.b, []) := goodB_keep h rfl rfl (by simp) (by simp)
  cases m <;> simp only [recvB] <;> try exact keep
  case solicitation p =>
    split
    · split
      · exact goodB_keep h rfl rfl (by simp) (by simp)
      · exact keep
    · exact keep
  case estRequest policy caps msb =>
    split
    · exact keep
    · split
      · exact goodB_keep h rfl rfl (by simp) (by simp)
      · split
        · refine goodB_keep h rfl rfl (fun c hc => ?_) (by simp [commandMsg])
          simp at hc
          exact commandMsg_algorithms _ _ _ _ hc.symm
        · exact keep
  case smcComplete c w =>
    split
    · exact keep
    · rename_i hr
      simp at hr
      split
      · exact ⟨fun _ => Or.inl rfl, fun e => by simp [hr.1] at e, by simp [acceptMsg],
          fun _ _ => Or.inl rfl⟩
      · exact keep
  case smcReject r =>
    split
    · exact keep
    · exact goodB_keep h rfl rfl (by simp) (by simp)
  case keepaliveRequest r =>
    split
    · refine goodB_keep h rfl rfl (by simp) (by simp)
    · exact keep
  case releaseRequest r =>
    split
    · exact goodB_release (by simp) (by simp)
    · exact keep
  case releaseAccept r =>
    split
    · exact goodB_release (by simp) (by simp)
    · exact keep

/-- `A` accepts a command only if it is authentic and carries `B`'s algorithms. -/
theorem accepted_command_is_B's (cfg : Config) (p : Protects cfg) (s : System)
    (pk : Packet) (hp : PacketOk cfg s.b pk) (c : SmcCommand) (hm : pk.msg = .smcCommand c)
    (ok : checkCommand (securityCheck cfg pk.authentic) c = none) :
    c.algorithms = cfg.algorithms := by
  have nn : c.algorithms.integrity ≠ 0 := by
    intro e
    simp [checkCommand, securityCheck, p.required, e] at ok
  have au : pk.authentic = true := by
    have := (accepted_command _ _ ok).2.2 nn
    simpa [securityCheck] using this
  exact (hp.command au c hm).2

theorem recvA_good (cfg : Config) (p : Protects cfg) (s : System) (h : Inv cfg s)
    (pk : Packet) (hp : PacketOk cfg s.b pk) (toA : pk.toB = false)
    (nl : s.a.ini.t5080 = true → s.a.linked = false) :
    GoodA cfg s.b s.a (recvA cfg s.a pk.authentic pk.msg) := by
  have keep : GoodA cfg s.b s.a (s.a, []) := goodA_keep h rfl rfl rfl (by simp)
  cases hm : pk.msg <;> simp only [recvA] <;> try exact keep
  case discoveryResponse d =>
    split
    · exact keep
    · split
      · exact goodA_keep h rfl rfl rfl (by simp)
      · exact keep
  case smcCommand c =>
    split
    · exact keep
    · rename_i g
      simp at g
      split
      · rename_i ok
        have e := accepted_command_is_B's cfg p s pk hp c hm ok
        refine ⟨fun a ha => ?_, fun l => ?_, h.noLinkAfterRelease, fun x => x, by simp [completeMsg]⟩
        · simp at ha
          rw [← ha, e]
        · simp [nl g.2] at l
      · exact goodA_keep h rfl rfl rfl (by simp)
  case estAccept x =>
    split
    · exact keep
    · rename_i nr
      split
      · rename_i a n hsec hphase
        split
        · rename_i pass
          have ea := h.secured a hsec
          have au : pk.authentic = true := by
            simpa [passes, ea, p.nonNull] using pass
          have ctx := hp.accept au x hm toA
          refine ⟨fun a' ha => h.secured a' ha, fun _ => ⟨ctx, ?_⟩, fun r => absurd r nr,
            fun r => r, by simp⟩
          simp [hsec, ea]
        · exact keep
      · exact keep
  case estReject r =>
    split
    · exact keep
    · rename_i g
      simp at g
      exact goodA_dropSec h (nl g.2) rfl rfl rfl (by simp)
  case keepaliveResponse r =>
    split
    · split
      · exact goodA_keep h rfl rfl rfl (by simp)
      · exact keep
    · exact keep
  case releaseRequest r =>
    split
    · split
      · exact goodA_release (by simp)
      · exact keep
    · exact keep
  case releaseAccept r =>
    split
    · split
      · exact goodA_release (by simp)
      · exact keep
    · exact keep

/-- While T5080 runs `A` has no link: the request and its first accept are exclusive. -/
def Waiting (s : A) : Prop := s.ini.t5080 = true → s.linked = false

theorem waiting_recvA (cfg : Config) (s : A) (auth : Bool) (m : Msg) (w : Waiting s) :
    Waiting (recvA cfg s auth m).1 := by
  cases m <;> simp only [recvA] <;> try exact w
  case discoveryResponse d =>
    split
    · exact w
    · split <;> exact w
  case smcCommand c =>
    split
    · exact w
    · split <;> exact w
  case estAccept x =>
    split
    · exact w
    · split
      · rename_i a n _ hphase
        split
        · intro t
          simp [onAccept, hphase, addLink] at t
        · exact w
      · exact w
  case estReject r =>
    split
    · exact w
    · intro t
      simp [abortOnReject] at t
  case keepaliveResponse r =>
    split
    · split <;> exact w
    · exact w
  case releaseRequest r =>
    split
    · split
      · intro _; rfl
      · exact w
    · exact w
  case releaseAccept r =>
    split
    · split
      · intro _; rfl
      · exact w
    · exact w

theorem waiting_connectA (cfg : Config) (s : A) (w : Waiting s) : Waiting (connectA cfg s).1 := by
  unfold connectA
  split
  · exact w
  · rename_i c
    simp at c
    split
    · intro _; exact c.1.2
    · exact w

theorem waiting_expire5080A (cfg : Config) (s : A) (w : Waiting s) :
    Waiting (expire5080A cfg s).1 := by
  unfold expire5080A
  split
  · exact w
  · rename_i c
    simp at c
    dsimp only
    split <;> intro _ <;> exact w c.2

theorem waiting_keepaliveA (cfg : Config) (s : A) (w : Waiting s) :
    Waiting (keepaliveA cfg s).1 := by
  unfold keepaliveA
  split
  · exact w
  · split <;> exact w

theorem waiting_expire5085A (cfg : Config) (s : A) (w : Waiting s) :
    Waiting (expire5085A cfg s).1 := by
  unfold expire5085A
  split
  · exact w
  · dsimp only
    split
    · exact w
    · intro _; rfl

theorem waiting_releaseA (cfg : Config) (s : A) (w : Waiting s) : Waiting (releaseA cfg s).1 := by
  unfold releaseA
  split <;> exact w

theorem waiting_expire5087A (cfg : Config) (s : A) (w : Waiting s) :
    Waiting (expire5087A cfg s).1 := by
  unfold expire5087A
  split
  · exact w
  · split
    · intro _; rfl
    · exact w

theorem mem_of_mem_eraseIdx' {l : List Packet} {i : Nat} {p : Packet} (h : p ∈ l.eraseIdx i) :
    p ∈ l := (List.eraseIdx_sublist l i).subset h

/-- The invariant is preserved by every event. -/
theorem inv_step (cfg : Config) (p : Protects cfg) (s : System) (h : Inv cfg s)
    (w : Waiting s.a) (e : Event) : Inv cfg (step cfg s e) ∧ Waiting (step cfg s e).a := by
  have eta : s = { s with net := s.net } := rfl
  have add : ∀ pk, PacketOk cfg s.b pk → Inv cfg { s with net := s.net ++ [pk] } := by
    intro pk hpk
    refine ⟨fun q hq => ?_, h.secured, h.linked, h.noLinkAfterRelease, h.noContextAfterRelease⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact h.packets q hq
    · rw [List.mem_singleton.1 hq]; exact hpk
  have erase : ∀ i, Inv cfg { s with net := s.net.eraseIdx i } := fun i =>
    ⟨fun q hq => h.packets q (mem_of_mem_eraseIdx' hq), h.secured, h.linked,
      h.noLinkAfterRelease, h.noContextAfterRelease⟩
  cases e with
  | solicit =>
    simp only [step]
    split
    · exact ⟨add _ ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩, w⟩
    · exact ⟨h, w⟩
  | connect => exact ⟨inv_updA h (fun _ x => x) (connectA_good cfg s h), waiting_connectA cfg _ w⟩
  | expire5080 =>
    exact ⟨inv_updA h (fun _ x => x) (expire5080A_good cfg s h w), waiting_expire5080A cfg _ w⟩
  | expire5089 => exact ⟨inv_updB h (fun _ x => x) (expire5089B_good cfg s h), w⟩
  | keepalive =>
    exact ⟨inv_updA h (fun _ x => x) (keepaliveA_good cfg s h), waiting_keepaliveA cfg _ w⟩
  | expire5085 =>
    exact ⟨inv_updA h (fun _ x => x) (expire5085A_good cfg s h), waiting_expire5085A cfg _ w⟩
  | releaseA =>
    exact ⟨inv_updA h (fun _ x => x) (releaseA_good cfg s h), waiting_releaseA cfg _ w⟩
  | releaseB => exact ⟨inv_updB h (fun _ x => x) (releaseB_good cfg s h), w⟩
  | expire5087A =>
    exact ⟨inv_updA h (fun _ x => x) (expire5087A_good cfg s h), waiting_expire5087A cfg _ w⟩
  | expire5087B => exact ⟨inv_updB h (fun _ x => x) (expire5087B_good cfg s h), w⟩
  | deliver i =>
    simp only [step]
    split
    · exact ⟨h, w⟩
    · rename_i pk hpk
      have hmem : pk ∈ s.net := List.mem_of_getElem? hpk
      split
      · exact ⟨inv_updB h (fun _ x => mem_of_mem_eraseIdx' x) (recvB_good cfg s h _ _), w⟩
      · rename_i t
        simp at t
        exact ⟨inv_updA h (fun _ x => mem_of_mem_eraseIdx' x)
          (recvA_good cfg p s h pk (h.packets pk hmem) t w), waiting_recvA cfg _ _ _ w⟩
  | drop i => exact ⟨erase i, w⟩
  | duplicate i =>
    simp only [step]
    split
    · exact ⟨h, w⟩
    · rename_i pk hpk
      exact ⟨add pk (h.packets pk (List.mem_of_getElem? hpk)), w⟩
  | forge toB msg => exact ⟨add _ ⟨fun au => (nomatch au), fun au => (nomatch au)⟩, w⟩

theorem inv_init (cfg : Config) : Inv cfg {} where
  packets _ h := nomatch h
  secured _ h := nomatch h
  linked h := nomatch h
  noLinkAfterRelease h := nomatch h
  noContextAfterRelease h := nomatch h

theorem inv_run (cfg : Config) (p : Protects cfg) (es : List Event) : Inv cfg (run cfg es) := by
  suffices ∀ s, Inv cfg s → Waiting s.a → Inv cfg (run cfg es s) from
    this {} (inv_init cfg) (fun h => nomatch h)
  intro s h w
  induction es generalizing s with
  | nil => exact h
  | cons e es ih =>
    have := inv_step cfg p s h w e
    exact ih _ this.1 this.2

/-- Whatever the radio does, `A` only has a link when `B` created a context for it (or has
since released it), and the link is protected with the non-null algorithms `B` selected. -/
theorem link_authenticated (cfg : Config) (p : Protects cfg) (es : List Event)
    (h : (run cfg es).a.linked = true) :
    ((run cfg es).b.ctx.isSome ∨ (run cfg es).b.released) ∧
      (run cfg es).a.sec = some cfg.algorithms ∧ cfg.algorithms.integrity ≠ 0 :=
  have := (inv_run cfg p es).linked h
  ⟨this.1, this.2, p.nonNull⟩

/-- A released UE keeps no link and no context. -/
theorem released_keeps_nothing (cfg : Config) (p : Protects cfg) (es : List Event) :
    ((run cfg es).a.released = true → (run cfg es).a.linked = false) ∧
      ((run cfg es).b.released = true → (run cfg es).b.ctx = none) :=
  ⟨(inv_run cfg p es).noLinkAfterRelease, (inv_run cfg p es).noContextAfterRelease⟩

/-! ## Giving up -/

/-- With every answer lost, `A` releases the link locally once the keep-alive retransmissions
are used up. -/
theorem keepalive_gives_up (cfg : Config) (s : A) (hl : s.linked = true)
    (hk : s.ka.t5085 = .running cfg.maxAttempts) :
    (expire5085A cfg s).1.released = true := by
  simp [expire5085A, hl, onT5085, hk, Supervision.isRunning, Supervision.expire, A.release]

/-- The same for an unanswered release request, at either end. -/
theorem release_gives_up (cfg : Config) (a : A) (b : B)
    (ha : a.t5087 = .running cfg.maxAttempts) (hb : b.t5087 = .running cfg.maxAttempts) :
    (expire5087A cfg a).1.released = true ∧ (expire5087B cfg b).1.released = true := by
  simp [expire5087A, expire5087B, ha, hb, Supervision.isRunning, Supervision.expire, A.release,
    B.release]

/-- An unanswered establishment request is abandoned. -/
theorem connect_gives_up (cfg : Config) (s : A) (hr : s.released = false)
    (ht : s.ini.t5080 = true) (n : Nat) (hp : s.ini.phase = .waiting n)
    (hn : s.ini.maxAttempts ≤ n) : (expire5080A cfg s).1.ini.phase = .aborted := by
  have e := onT5080Expiry_bounded s.ini true n hp hn
  unfold expire5080A
  simp [hr, ht]
  split <;> exact e

end FiveGLean.TS24554.TwoUe
