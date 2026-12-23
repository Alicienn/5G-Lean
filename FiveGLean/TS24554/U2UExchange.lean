/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24554.RelayExchange

/-!
# Source end UE, layer-3 UE-to-UE relay UE and target end UE

Three actors and two PC5 hops, each hop being the two-UE system of
`FiveGLean.TS24554.TwoUe`: the source end UE and the relay on the first, the relay and the
target end UE on the second. The relay follows the order of clause 7.2.2.4 for integrated
discovery: the source's establishment request is served only once the link to the target
exists; a request that arrives earlier starts that link, and the source retransmits. Each
hop keeps its own security context and the relay forwards user data between them.

Packets on both hops can be lost, duplicated, reordered and forged without the keys.
Theorems hold for every sequence of events. Modelling choices: user data is protected like
signalling; the layer-2 relay with its end-to-end link is not modelled here.
-/

namespace FiveGLean.TS24554.U2UExchange

open FiveGLean.TS24554.TwoUe
open FiveGLean.TS24554.Link
open FiveGLean.TS24554.RelayExchange (connectA_linked expire5080A_linked keepaliveA_linked
  releaseA_linked)

structure Config where
  /-- First hop: source end UE (`A`) and relay (`B`). -/
  h1 : TwoUe.Config := {}
  /-- Second hop: relay (`A`) and target end UE (`B`). -/
  h2 : TwoUe.Config := { l2A := 2, l2B := 3, msb := 7, lsb := 11 }

/-- User data in flight: whether it was protected by a holder of the keys, and its content. -/
abbrev Data := Bool × Nat

structure System where
  hop1 : TwoUe.System := {}
  hop2 : TwoUe.System := {}
  /-- What the source end UE has sent. -/
  sent : List Nat := []
  data1 : List Data := []
  data2 : List Data := []
  /-- What the target end UE has taken in. -/
  received : List Nat := []
  deriving Repr, DecidableEq

/-- At the start the relay knows the target from discovery. -/
def init (cfg : Config) : System := { hop2 := { a := { peer := some cfg.h2.l2B } } }

inductive Event where
  /-- Any event of the first hop. -/
  | first (e : TwoUe.Event)
  /-- Any event of the second hop. -/
  | second (e : TwoUe.Event)
  /-- The relay passes the release of one link on to the other. -/
  | propagate
  /-- The source end UE sends user data over its link. -/
  | send (d : Nat)
  /-- Data built without the keys, on the first or second hop. -/
  | forgeData (onFirst : Bool) (d : Nat)
  | relayData (i : Nat)
  | targetData (i : Nat)
  | dropData (onFirst : Bool) (i : Nat)
  | duplicateData (onFirst : Bool) (i : Nat)
  deriving Repr, DecidableEq

/-- Whether the packet of index `i` is an establishment request for the relay. -/
def isRequest (h : TwoUe.System) (i : Nat) : Bool :=
  match h.net[i]? with
  | some ⟨true, _, .estRequest ..⟩ => true
  | _ => false

/-- A request that arrives before the link to the target exists is not served: it starts
that link, or is rejected if the link has been given up. -/
@[req "REQ-24554-7.2.2.4-009"]
def holdRequest (cfg : Config) (s : System) (i : Nat) : System :=
  let h1 := { s.hop1 with net := s.hop1.net.eraseIdx i }
  if s.hop2.a.ini.phase = .aborted then
    { s with hop1 := { h1 with net := h1.net ++ sendB [.estReject { cause := .u2nSecurityFailure }] } }
  else
    { s with hop1 := h1, hop2 := TwoUe.step cfg.h2 s.hop2 .connect }

/-- The first hop: every event as on a single link, except the requests held back. -/
def onFirst (cfg : Config) (s : System) : TwoUe.Event → System
  | .deliver i =>
    if isRequest s.hop1 i && !s.hop2.a.linked then holdRequest cfg s i
    else { s with hop1 := TwoUe.step cfg.h1 s.hop1 (.deliver i) }
  | e => { s with hop1 := TwoUe.step cfg.h1 s.hop1 e }

/-- The release of one link is passed on to the other. -/
def propagate (cfg : Config) (s : System) : System :=
  if s.hop2.a.released && s.hop1.b.ctx.isSome then
    { s with hop1 := TwoUe.step cfg.h1 s.hop1 .releaseB }
  else if s.hop1.b.released && s.hop2.a.linked then
    { s with hop2 := TwoUe.step cfg.h2 s.hop2 .releaseA }
  else s

/-- The relay passes on data that verifies on the first hop while both links exist. -/
def relayData (cfg : Config) (s : System) (i : Nat) : System :=
  match s.data1[i]? with
  | none => s
  | some (authentic, d) =>
    let s' := { s with data1 := s.data1.eraseIdx i }
    if s.hop1.b.ctx.isSome && passes cfg.h1.algorithms authentic && s.hop2.a.linked then
      { s' with data2 := s'.data2 ++ [(true, d)] }
    else s'

def targetData (cfg : Config) (s : System) (i : Nat) : System :=
  match s.data2[i]? with
  | none => s
  | some (authentic, d) =>
    let s' := { s with data2 := s.data2.eraseIdx i }
    if s.hop2.b.ctx.isSome && passes cfg.h2.algorithms authentic then
      { s' with received := s'.received ++ [d] }
    else s'

def step (cfg : Config) (s : System) : Event → System
  | .first e => onFirst cfg s e
  | .second e => { s with hop2 := TwoUe.step cfg.h2 s.hop2 e }
  | .propagate => propagate cfg s
  | .send d =>
    if s.hop1.a.linked then { s with sent := s.sent ++ [d], data1 := s.data1 ++ [(true, d)] }
    else s
  | .forgeData true d => { s with data1 := s.data1 ++ [(false, d)] }
  | .forgeData false d => { s with data2 := s.data2 ++ [(false, d)] }
  | .relayData i => relayData cfg s i
  | .targetData i => targetData cfg s i
  | .dropData true i => { s with data1 := s.data1.eraseIdx i }
  | .dropData false i => { s with data2 := s.data2.eraseIdx i }
  | .duplicateData true i => { s with data1 := s.data1 ++ (s.data1[i]?).toList }
  | .duplicateData false i => { s with data2 := s.data2 ++ (s.data2[i]?).toList }

def run (cfg : Config) (es : List Event) : System := es.foldl (step cfg) (init cfg)

/-! ## Runs -/

private def d1 : Event := .first (.deliver 0)
private def d2 : Event := .second (.deliver 0)

/-- The source asks, the relay links to the target, the source retransmits and is served. -/
def establishment : List Event :=
  [.first .solicit, d1, d1, .first .connect, d1, d2, d2, d2, d2, .first .expire5080, d1, d1,
   d1, d1]

private def linkedAll (s : System) : Bool :=
  s.hop1.a.linked && s.hop1.b.ctx.isSome && s.hop2.a.linked && s.hop2.b.ctx.isSome

#guard linkedAll (run {} establishment)

/-- Data crosses both hops. -/
def delivery : List Event := establishment ++ [.send 42, .relayData 0, .targetData 0]

#guard (run {} delivery).received == [42]

/-- Data built without the keys does not reach the target. -/
def forged : List Event :=
  establishment ++ [.forgeData true 13, .relayData 0, .forgeData false 14, .targetData 0]

#guard (run {} forged).received == []

/-- The request to the target, its command and its accept are each lost once. -/
def lossyEstablishment : List Event :=
  [.first .solicit, d1, d1, .first .connect, d1, .second (.drop 0), .second .expire5080, d2,
   .second (.drop 0), .second .expire5089, d2, d2, .second (.drop 0), .second .expire5080, d2,
   d2, d2, d2, .first .expire5080, d1, d1, d1, d1]

#guard linkedAll (run {} lossyEstablishment)

/-- The target never answers: the relay gives up and rejects the source. -/
def unreachable : List Event :=
  [.first .solicit, d1, d1, .first .connect, d1, .second (.drop 0), .second .expire5080,
   .second (.drop 0), .second .expire5080, .second (.drop 0), .second .expire5080,
   .second (.drop 0), .second .expire5080, .first .expire5080, d1, d1]

#guard !(run {} unreachable).hop1.a.linked && (run {} unreachable).hop1.b.ctx.isNone &&
  (run {} unreachable).hop1.a.ini.t5080 == false

/-- The target releases its link; the relay passes the release on to the source. -/
def releasedByTarget : List Event :=
  establishment ++ [.second .releaseB, d2, d2, .propagate, d1, d1]

#guard (run {} releasedByTarget).hop1.a.released && (run {} releasedByTarget).hop1.b.released

/-! ## Invariant -/

/-- Both hops are protected. -/
structure Protected (cfg : Config) : Prop where
  first : Protects cfg.h1
  second : Protects cfg.h2

/-- The relay's link to the target exists, or has existed and was released. -/
def Onward (s : System) : Prop := s.hop2.a.linked = true ∨ s.hop2.a.released = true

/-- An accept of the relay in flight towards the source. -/
def Accepting (h : TwoUe.System) : Prop :=
  ∃ p ∈ h.net, p.authentic = true ∧ p.toB = false ∧ ∃ x, p.msg = .estAccept x

/-- Nothing has happened on the first hop beyond the source asking: the relay has started no
security procedure, holds no context and no accept of its own is on the way. -/
structure Untouched (h : TwoUe.System) : Prop where
  quiet : h.b.t5089.isRunning = false
  noContext : h.b.ctx = none
  unlinked : h.a.linked = false
  noAccept : ¬Accepting h

structure Inv (cfg : Config) (s : System) : Prop where
  first : TwoUe.Inv cfg.h1 s.hop1
  firstWaiting : Waiting s.hop1.a
  second : TwoUe.Inv cfg.h2 s.hop2
  secondWaiting : Waiting s.hop2.a
  ordered : Untouched s.hop1 ∨ Onward s
  data1 : ∀ d, (true, d) ∈ s.data1 → d ∈ s.sent
  data2 : ∀ d, (true, d) ∈ s.data2 → d ∈ s.sent
  delivered : ∀ d ∈ s.received, d ∈ s.sent

theorem inv_dropPacket {cfg : TwoUe.Config} {h : TwoUe.System} (i : TwoUe.Inv cfg h)
    (n : Nat) : TwoUe.Inv cfg { h with net := h.net.eraseIdx n } :=
  ⟨fun p hp => i.packets p (mem_of_mem_eraseIdx' hp), i.secured, i.linked,
    i.noLinkAfterRelease, i.noContextAfterRelease⟩

/-- A link of the initiating side stays established until it is released. -/
theorem recvA_keeps (cfg : TwoUe.Config) (a : A) (au : Bool) (m : Msg)
    (h : a.linked = true ∨ a.released = true) :
    (recvA cfg a au m).1.linked = true ∨ (recvA cfg a au m).1.released = true := by
  cases m <;> simp only [recvA] <;> repeat' split
  all_goals first
    | exact h
    | exact Or.inr rfl
    | exact Or.inl rfl

theorem step_keeps (cfg : TwoUe.Config) (s : TwoUe.System) (e : TwoUe.Event)
    (h : s.a.linked = true ∨ s.a.released = true) :
    (TwoUe.step cfg s e).a.linked = true ∨ (TwoUe.step cfg s e).a.released = true := by
  have connect : (connectA cfg s.a).1.linked = true ∨ (connectA cfg s.a).1.released = true := by
    unfold connectA; repeat' split
    all_goals exact h
  have t5080 : (expire5080A cfg s.a).1.linked = true ∨
      (expire5080A cfg s.a).1.released = true := by
    unfold expire5080A
    split
    · exact h
    · dsimp only
      split <;> exact h
  have ka : (keepaliveA cfg s.a).1.linked = true ∨ (keepaliveA cfg s.a).1.released = true := by
    unfold keepaliveA; repeat' split
    all_goals exact h
  have t5085 : (expire5085A cfg s.a).1.linked = true ∨
      (expire5085A cfg s.a).1.released = true := by
    unfold expire5085A
    split
    · exact h
    · dsimp only
      split
      · exact h
      · exact Or.inr rfl
  have rel : (releaseA cfg s.a).1.linked = true ∨ (releaseA cfg s.a).1.released = true := by
    unfold releaseA; repeat' split
    all_goals exact h
  have t5087 : (expire5087A cfg s.a).1.linked = true ∨
      (expire5087A cfg s.a).1.released = true := by
    unfold expire5087A; repeat' split
    all_goals first
      | exact h
      | exact Or.inr rfl
  cases e <;> simp only [TwoUe.step] <;> repeat' split
  all_goals first
    | exact h
    | exact connect
    | exact t5080
    | exact ka
    | exact t5085
    | exact rel
    | exact t5087
    | exact recvA_keeps cfg s.a _ _ h

/-! ### The first hop before the relay has served a request -/

theorem recvA_linkedBy (cfg : TwoUe.Config) (p : Protects cfg) (a : A)
    (sec : ∀ x, a.sec = some x → x = cfg.algorithms) (au : Bool) (m : Msg)
    (h : (recvA cfg a au m).1.linked = true) :
    a.linked = true ∨ (au = true ∧ ∃ x, m = .estAccept x) := by
  cases m <;> simp only [recvA] at h <;> try exact Or.inl h
  case estAccept x =>
    split at h
    · exact Or.inl h
    · split at h
      · rename_i al n ha _
        split at h
        · rename_i pass
          have e := sec al ha
          refine Or.inr ⟨?_, x, rfl⟩
          simpa [passes, e, p.nonNull] using pass
        · exact Or.inl h
      · exact Or.inl h
  all_goals
    repeat' split at h
    all_goals first
      | exact Or.inl h
      | exact Or.inl (by simp [A.release] at h)

theorem recvA_sends (cfg : TwoUe.Config) (a : A) (au : Bool) (m : Msg) :
    ∀ x ∈ sendA (recvA cfg a au m).2, x.toB = true := by
  intro x hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
  rfl

/-- Adding packets that are no accept of the relay keeps the hop untouched. -/
theorem untouched_add {h : TwoUe.System} (u : Untouched h) (a : A) (ha : a.linked = false)
    (new : List TwoUe.Packet)
    (ok : ∀ p ∈ new, p.authentic = true → p.toB = false → ∀ x, p.msg ≠ .estAccept x) :
    Untouched { h with a := a, net := h.net ++ new } := by
  refine ⟨u.quiet, u.noContext, ha, ?_⟩
  rintro ⟨p, hp, au, tb, x, hx⟩
  rcases List.mem_append.1 hp with hp | hp
  · exact u.noAccept ⟨p, hp, au, tb, x, hx⟩
  · exact ok p hp au tb x hx

theorem untouched_updA {h : TwoUe.System} (u : Untouched h) (r : A × List Msg)
    (ha : r.1.linked = false) : Untouched (h.updA r) :=
  untouched_add u r.1 ha (sendA r.2) (fun p hp _ tb => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp
    simp at tb)

theorem untouched_sub {h : TwoUe.System} (u : Untouched h) (net : List TwoUe.Packet)
    (sub : ∀ p ∈ net, p ∈ h.net) : Untouched { h with net := net } :=
  ⟨u.quiet, u.noContext, u.unlinked, fun ⟨p, hp, x⟩ => u.noAccept ⟨p, sub p hp, x⟩⟩

/-- Without a running security procedure and without a context, nothing but a request makes
the relay side start one, create a context or accept. -/
theorem recvB_quiet (cfg : TwoUe.Config) (b : B) (quiet : b.t5089.isRunning = false)
    (nc : b.ctx = none) (au : Bool) (m : Msg) (other : ∀ x y z, m ≠ .estRequest x y z) :
    (recvB cfg b au m).1.t5089.isRunning = false ∧ (recvB cfg b au m).1.ctx = none ∧
      ∀ r ∈ (recvB cfg b au m).2, ∀ x, r ≠ .estAccept x := by
  cases m with
  | estRequest x y z => exact absurd rfl (other x y z)
  | solicitation d =>
    simp only [recvB]
    repeat' split
    all_goals exact ⟨quiet, nc, by simp⟩
  | releaseAccept r =>
    simp only [recvB]
    split
    · exact ⟨rfl, rfl, by simp⟩
    · exact ⟨quiet, nc, by simp⟩
  | _ => simp [recvB, quiet, nc]

/-- Every event but the delivery of a request leaves an untouched hop untouched. -/
theorem untouched_step (cfg : TwoUe.Config) (p : Protects cfg) (h : TwoUe.System)
    (i : TwoUe.Inv cfg h) (u : Untouched h) (e : TwoUe.Event)
    (nr : ∀ n, e = .deliver n → isRequest h n = false) : Untouched (TwoUe.step cfg h e) := by
  have quiet : h.b.t5089.isRunning = false := u.quiet
  have nc : h.b.ctx = none := u.noContext
  have nl : h.a.linked = false := u.unlinked
  cases e with
  | solicit =>
    simp only [TwoUe.step]
    split
    · exact untouched_add u h.a nl _ (fun q hq _ tb => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hq
        simp at tb)
    · exact u
  | connect => exact untouched_updA u _ (by simp [connectA_linked, nl])
  | expire5080 => exact untouched_updA u _ (by simp [expire5080A_linked, nl])
  | keepalive => exact untouched_updA u _ (by simp [keepaliveA_linked, nl])
  | expire5085 => exact untouched_updA u _ (by simp [expire5085A, nl])
  | releaseA => exact untouched_updA u _ (by simp [releaseA_linked, nl])
  | expire5087A =>
    refine untouched_updA u _ ?_
    unfold expire5087A; repeat' split
    all_goals simp [A.release, nl]
  | expire5089 =>
    have : expire5089B cfg h.b = (h.b, []) := by simp [expire5089B, quiet]
    simpa [TwoUe.step, System.updB, this, sendB] using u
  | releaseB =>
    have : releaseB cfg h.b = (h.b, []) := by simp [releaseB, nc]
    simpa [TwoUe.step, System.updB, this, sendB] using u
  | expire5087B =>
    simp only [TwoUe.step]
    have gone : Untouched { h with b := h.b.release } :=
      ⟨by simp [B.release, Supervision.isRunning], by simp [B.release], nl, u.noAccept⟩
    unfold expire5087B
    split
    · simpa [System.updB, sendB] using u
    · split
      · simpa [System.updB, sendB] using gone
      · refine ⟨quiet, nc, nl, ?_⟩
        rintro ⟨q, hq, au, tb, x, hx⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact u.noAccept ⟨q, hq, au, tb, x, hx⟩
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hq
          simp [releaseMsg] at hm
          subst hm
          simp at hx
  | drop n => exact untouched_sub u _ (fun q hq => mem_of_mem_eraseIdx' hq)
  | duplicate n =>
    simp only [TwoUe.step]
    split
    · exact u
    · rename_i pk hpk
      refine ⟨quiet, nc, nl, ?_⟩
      rintro ⟨q, hq, x⟩
      rcases List.mem_append.1 hq with hq | hq
      · exact u.noAccept ⟨q, hq, x⟩
      · rw [List.mem_singleton.1 hq] at x
        exact u.noAccept ⟨pk, List.mem_of_getElem? hpk, x⟩
  | forge toB msg =>
    refine ⟨quiet, nc, nl, ?_⟩
    rintro ⟨q, hq, au, x⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact u.noAccept ⟨q, hq, au, x⟩
    · rw [List.mem_singleton.1 hq] at au
      cases au
  | deliver n =>
    have nrq := nr n rfl
    simp only [TwoUe.step]
    split
    · exact u
    · rename_i pk hpk
      have mem : pk ∈ h.net := List.mem_of_getElem? hpk
      have u' := untouched_sub u (h.net.eraseIdx n) (fun q hq => mem_of_mem_eraseIdx' hq)
      split
      · rename_i tb
        have other : ∀ x y z, pk.msg ≠ .estRequest x y z := by
          intro x y z hm
          obtain ⟨to, au, msg⟩ := pk
          simp only at tb hm
          subst tb hm
          simp [isRequest, hpk] at nrq
        have b := recvB_quiet cfg h.b quiet nc pk.authentic pk.msg other
        refine ⟨b.1, b.2.1, nl, ?_⟩
        rintro ⟨q, hq, au, tbq, x, hx⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact u'.noAccept ⟨q, hq, au, tbq, x, hx⟩
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hq
          exact b.2.2 m hm x hx
      · rename_i tb
        simp at tb
        have still : (recvA cfg h.a pk.authentic pk.msg).1.linked = false := by
          refine Bool.eq_false_iff.2 (fun c => ?_)
          rcases recvA_linkedBy cfg p h.a i.secured _ _ c with c | ⟨au, x, hx⟩
          · simp [nl] at c
          · exact u.noAccept ⟨pk, mem, au, tb, x, hx⟩
        exact untouched_updA u' _ still

theorem inv_first {cfg : Config} {s : System} (p : Protected cfg) (i : Inv cfg s)
    (e : TwoUe.Event) : Inv cfg (onFirst cfg s e) := by
  have normal : ∀ e, (Onward s ∨ ∀ n, e = TwoUe.Event.deliver n → isRequest s.hop1 n = false) →
      Inv cfg { s with hop1 := TwoUe.step cfg.h1 s.hop1 e } := by
    intro e c
    have t := TwoUe.inv_step cfg.h1 p.first s.hop1 i.first i.firstWaiting e
    refine { i with first := t.1, firstWaiting := t.2, ordered := ?_ }
    rcases i.ordered with u | o
    · rcases c with o | nr
      · exact Or.inr o
      · exact Or.inl (untouched_step cfg.h1 p.first s.hop1 i.first u e nr)
    · exact Or.inr o
  cases e with
  | deliver n =>
    simp only [onFirst]
    split
    · rename_i c
      simp at c
      have drop := inv_dropPacket i.first n
      have second := TwoUe.inv_step cfg.h2 p.second s.hop2 i.second i.secondWaiting .connect
      have keep : Onward s → Onward { s with hop2 := TwoUe.step cfg.h2 s.hop2 .connect } :=
        step_keeps cfg.h2 s.hop2 .connect
      unfold holdRequest
      dsimp only
      split
      · refine { i with first := ?_, ordered := ?_ }
        · refine ⟨fun q hq => ?_, drop.secured, drop.linked, drop.noLinkAfterRelease,
            drop.noContextAfterRelease⟩
          rcases List.mem_append.1 hq with hq | hq
          · exact drop.packets q hq
          · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hq
            rw [List.mem_singleton.1 hm]
            exact ⟨fun _ _ e => (nomatch e), fun _ _ e => (nomatch e)⟩
        · rcases i.ordered with u | o
          · have u' := untouched_sub u (s.hop1.net.eraseIdx n)
              (fun q hq => mem_of_mem_eraseIdx' hq)
            refine Or.inl (untouched_add u' s.hop1.a u.unlinked _ (fun q hq _ _ x e => ?_))
            obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hq
            rw [List.mem_singleton.1 hm] at e
            cases e
          · exact Or.inr o
      · refine { i with first := drop, second := second.1, secondWaiting := second.2,
                        ordered := ?_ }
        rcases i.ordered with u | o
        · exact Or.inl (untouched_sub u _ (fun q hq => mem_of_mem_eraseIdx' hq))
        · exact Or.inr (keep o)
    · rename_i c
      simp at c
      refine normal _ ?_
      cases r : isRequest s.hop1 n
      · exact Or.inr (fun m e => by cases e; exact r)
      · exact Or.inl (Or.inl (c r))
  | _ => exact normal _ (Or.inr (fun _ e => nomatch e))

theorem inv_step (cfg : Config) (p : Protected cfg) (s : System) (i : Inv cfg s) (e : Event) :
    Inv cfg (step cfg s e) := by
  cases e with
  | first e => exact inv_first p i e
  | second e =>
    have t := TwoUe.inv_step cfg.h2 p.second s.hop2 i.second i.secondWaiting e
    refine { i with second := t.1, secondWaiting := t.2, ordered := ?_ }
    exact i.ordered.imp id (step_keeps cfg.h2 s.hop2 e)
  | propagate =>
    simp only [step, propagate]
    split
    · rename_i c
      simp at c
      have t := TwoUe.inv_step cfg.h1 p.first s.hop1 i.first i.firstWaiting .releaseB
      refine { i with first := t.1, firstWaiting := t.2, ordered := Or.inr (Or.inr c.1) }
    · split
      · have t := TwoUe.inv_step cfg.h2 p.second s.hop2 i.second i.secondWaiting .releaseA
        refine { i with second := t.1, secondWaiting := t.2, ordered := ?_ }
        exact i.ordered.imp id (step_keeps cfg.h2 s.hop2 .releaseA)
      · exact i
  | send d =>
    simp only [step]
    split
    · refine { i with data1 := fun x hx => ?_,
                      data2 := fun x hx => List.mem_append_left _ (i.data2 x hx),
                      delivered := fun x hx => List.mem_append_left _ (i.delivered x hx) }
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ (i.data1 x hx)
      · simp at hx
        exact List.mem_append_right _ (by simp [hx])
    · exact i
  | forgeData f d =>
    cases f
    · refine { i with data2 := fun x hx => ?_ }
      rcases List.mem_append.1 hx with hx | hx
      · exact i.data2 x hx
      · simp at hx
    · refine { i with data1 := fun x hx => ?_ }
      rcases List.mem_append.1 hx with hx | hx
      · exact i.data1 x hx
      · simp at hx
  | relayData n =>
    simp only [step, relayData]
    split
    · exact i
    · rename_i au d h
      have old : ∀ x, (true, x) ∈ s.data1.eraseIdx n → x ∈ s.sent := fun x hx =>
        i.data1 x ((List.eraseIdx_sublist _ _).subset hx)
      split
      · rename_i c
        simp at c
        have a : au = true := by simpa [passes, p.first.nonNull] using c.1.2
        refine { i with data1 := old, data2 := fun x hx => ?_ }
        rcases List.mem_append.1 hx with hx | hx
        · exact i.data2 x hx
        · simp at hx
          subst hx
          exact i.data1 x (a ▸ List.mem_of_getElem? h)
      · exact { i with data1 := old }
  | targetData n =>
    simp only [step, targetData]
    split
    · exact i
    · rename_i au d h
      have old : ∀ x, (true, x) ∈ s.data2.eraseIdx n → x ∈ s.sent := fun x hx =>
        i.data2 x ((List.eraseIdx_sublist _ _).subset hx)
      split
      · rename_i c
        simp at c
        have a : au = true := by simpa [passes, p.second.nonNull] using c.2
        refine { i with data2 := old, delivered := fun x hx => ?_ }
        rcases List.mem_append.1 hx with hx | hx
        · exact i.delivered x hx
        · simp at hx
          subst hx
          exact i.data2 x (a ▸ List.mem_of_getElem? h)
      · exact { i with data2 := old }
  | dropData f n =>
    cases f
    · exact { i with data2 := fun x hx => i.data2 x ((List.eraseIdx_sublist _ _).subset hx) }
    · exact { i with data1 := fun x hx => i.data1 x ((List.eraseIdx_sublist _ _).subset hx) }
  | duplicateData f n =>
    cases f
    · refine { i with data2 := fun x hx => ?_ }
      rcases List.mem_append.1 hx with hx | hx
      · exact i.data2 x hx
      · exact i.data2 x (List.mem_of_getElem? (Option.mem_toList.1 hx))
    · refine { i with data1 := fun x hx => ?_ }
      rcases List.mem_append.1 hx with hx | hx
      · exact i.data1 x hx
      · exact i.data1 x (List.mem_of_getElem? (Option.mem_toList.1 hx))

theorem inv_init (cfg : Config) : Inv cfg (init cfg) where
  first := TwoUe.inv_init cfg.h1
  firstWaiting h := nomatch h
  second := ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun h => (nomatch h),
    fun h => (nomatch h), fun h => (nomatch h)⟩
  secondWaiting h := nomatch h
  ordered := Or.inl ⟨rfl, rfl, rfl, fun ⟨_, h, _⟩ => nomatch h⟩
  data1 _ h := nomatch h
  data2 _ h := nomatch h
  delivered _ h := nomatch h

theorem inv_run (cfg : Config) (p : Protected cfg) (es : List Event) : Inv cfg (run cfg es) := by
  suffices ∀ s, Inv cfg s → Inv cfg (es.foldl (step cfg) s) from this _ (inv_init cfg)
  intro s i
  induction es generalizing s with
  | nil => exact i
  | cons e es ih => exact ih _ (inv_step cfg p s i e)

/-! ## Properties of every run -/

/-- The source end UE has a link only if the relay's link to the target was established
before (it may since have been released), and each link is protected. -/
@[req "REQ-24554-7.2.2.4-009"]
theorem source_linked_after_target (cfg : Config) (p : Protected cfg) (es : List Event)
    (h : (run cfg es).hop1.a.linked = true) :
    Onward (run cfg es) ∧ (run cfg es).hop1.a.sec = some cfg.h1.algorithms ∧
      ((run cfg es).hop2.a.linked = true →
        (run cfg es).hop2.a.sec = some cfg.h2.algorithms ∧
          ((run cfg es).hop2.b.ctx.isSome = true ∨ (run cfg es).hop2.b.released = true)) := by
  have i := inv_run cfg p es
  refine ⟨?_, (i.first.linked h).2, fun l => ⟨(i.second.linked l).2, (i.second.linked l).1⟩⟩
  rcases i.ordered with u | o
  · simp [u.unlinked] at h
  · exact o

/-- The relay holds no context for the source before it has linked to the target. -/
theorem relay_context_after_target (cfg : Config) (p : Protected cfg) (es : List Event)
    (h : (run cfg es).hop1.b.ctx.isSome = true) : Onward (run cfg es) := by
  rcases (inv_run cfg p es).ordered with u | o
  · simp [u.noContext] at h
  · exact o

/-- Whatever is lost, repeated, reordered or forged on either hop, the target end UE takes in
only data that the source end UE sent. -/
theorem delivered_was_sent (cfg : Config) (p : Protected cfg) (es : List Event) :
    ∀ d ∈ (run cfg es).received, d ∈ (run cfg es).sent :=
  (inv_run cfg p es).delivered

end FiveGLean.TS24554.U2UExchange
