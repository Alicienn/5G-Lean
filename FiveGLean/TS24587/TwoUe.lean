/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.Presence

/-!
# TS 24.587: a complete exchange between two UEs over a hostile channel

UE A initiates a PC5 unicast link to UE B. The exchange is: establishment request, security
mode command (sent by B, the target of the establishment), security mode complete, accept,
then keep-alive and release. Every message goes through a channel that can lose, duplicate and
replay messages and can inject unprotected ones, and every timer of the procedures is an event.

The model reuses the procedures of the other modules: `Link.start`, `Link.rejectCause`,
`Link.startSmc`, `Link.smcRejectCause`, `Link.onSmComplete`, `Link.onAccept`,
`Link.onKeepaliveRequest`, `Link.onReleaseRequest`, `Link.processed` and the timer functions.

Limits: one link per world, the shared K NRP is a parameter (it is the result of the
authentication or of an existing K NRP ID), and modification, re-keying and identifier update
are composed in their own modules, not here.
-/

namespace FiveGLean.TS24587.Link.TwoUe

open FiveGLean.TS24554.IE (Policy)
open FiveGLean.TS24587.IE (Cause PolicyPair Algorithms)

inductive Side where
  | a | b
  deriving Repr, DecidableEq

inductive Body where
  | estReq (q : Request)
  | estReject (c : Cause)
  | smcCmd (m : SmCommand)
  | smcComplete (c : SmComplete)
  | smcReject (r : SmReject)
  | estAccept (a : Accept)
  | kaReq (r : KeepaliveRequest)
  | kaResp (r : KeepaliveResponse)
  | relReq (r : ReleaseRequest)
  | relAcc (a : ReleaseAccept)
  deriving Repr, DecidableEq

/-- What the lower layer delivers: the receiver, the message, the key that protects it, if any,
and the source layer-2 ID. -/
structure Wire where
  dest : Side
  body : Body
  mac : Option Nrpik
  l2 : L2Id
  deriving Repr, DecidableEq

def Body.kind : Body → MsgKind
  | .estReq _ => .establishmentRequest
  | .estReject _ => .establishmentReject
  | .smcCmd _ => .securityModeCommand
  | .smcReject _ => .securityModeReject
  | _ => .other

/-- The lower layer's check of a received message against the UE's security context. -/
def accepts (own : Option Keys) (x : Wire) : Bool :=
  processed ⟨(own.bind (·.nrpik)).isSome, false⟩
    ⟨x.body.kind, x.mac.isSome, false, x.mac == own.bind (·.nrpik)⟩

/-! ## The two UEs -/

structure UeA where
  cfg : InitiatorConfig
  init : Initiator := {}
  smt : SmTarget
  /-- The security context, once a security mode command was accepted. -/
  keys : Option Keys := none
  ka : Keepalive := { linkExists := false }
  rel : ReleaseInitiator := {}
  deriving Repr

structure UeB where
  tcfg : TargetConfig
  tgt : Target := {}
  req : Option Request := none
  smi : SmInitiator := {}
  ctx : Option SmContext := none
  link : Option LinkCtx := none
  ep : Endpoint := {}
  kat : KeepaliveTarget := {}
  deriving Repr

structure World where
  /-- The K NRP both UEs hold, from the authentication or from an existing K NRP ID. -/
  knrp : Nat
  preferred : Algorithms := ⟨2, 2⟩
  nonce2 : Nat := 77
  lsb : Nat := 5
  maxRetransmissions : Nat := 3
  A : UeA
  B : UeB
  chan : List Wire := []
  /-- Every message ever sent by a UE. -/
  sent : List Wire := []
  deriving Repr

def World.send (w : World) (outs : List Wire) : World :=
  { w with chan := w.chan ++ outs, sent := outs ++ w.sent }

/-! ## What each UE does with a received message -/

/-- UE A, the initiating UE of the establishment and target of security mode control. -/
def recvA (w : World) (x : Wire) : UeA × List Wire :=
  let A := w.A
  let mk := fun (b : Body) (m : Option Nrpik) => [Wire.mk .b b m A.cfg.ownL2]
  match x.body with
  | .smcCmd m =>
    let m' : SmCommand := { m with integrity := x.mac }
    match smcRejectCause A.smt m' A.cfg.policy with
    | some c => (A, mk (.smcReject ⟨c⟩) none)
    | none =>
      let comp := buildComplete A.smt m' ⟨[], false, false, 0, A.cfg.policy⟩
      ({ A with keys := some (A.smt.keys m') }, mk (.smcComplete comp) comp.integrity)
  | .estAccept a =>
    if A.keys.isSome && accepts A.keys x then
      let r := onAccept A.init a
      ({ A with init := r.1, ka := if r.2.isSome then afterEstablishment else A.ka }, [])
    else (A, [])
  | .estReject c => (if accepts A.keys x then { A with init := (onReject A.init c).1 } else A, [])
  | .kaResp r =>
    if accepts A.keys x then ({ A with ka := onKeepaliveResponse A.ka r }, []) else (A, [])
  | .relAcc a =>
    if accepts A.keys x then ({ A with rel := onReleaseAccept A.rel a }, []) else (A, [])
  | _ => (A, [])

/-- UE B, the target of the establishment and initiating UE of security mode control. -/
def recvB (w : World) (x : Wire) : UeB × List Wire :=
  let B := w.B
  let mk := fun (b : Body) (m : Option Nrpik) => [Wire.mk .a b m B.tcfg.linkL2]
  let own : Option Keys := B.ctx.map (·.keys)
  match x.body with
  | .estReq q =>
    match B.ctx, B.link with
    | some ctx, some l =>
      (B, mk (.estAccept ⟨B.tcfg.appId, l.ownL2, l.peerL2, l.services, none, none⟩)
        ctx.keys.nrpik)
    | some ctx, none => (B, mk (.smcCmd (buildCommand ctx)) ctx.keys.nrpik)
    | none, _ =>
      match rejectCause B.tcfg B.tgt.links q x.l2 false with
      | some c => (B, mk (.estReject c) none)
      | none =>
        match selectAlgorithms B.tcfg.policy q.policy w.preferred none with
        | none => (B, mk (.estReject .signallingPolicyMismatch) none)
        | some algs =>
          let ctx : SmContext :=
            { knrp := w.knrp, msbKnrpId := none, algorithms := algs,
              peerCapabilities := q.capabilities, peerPolicy := q.policy,
              peerNonce1 := q.nonce1.getD 0, nonce2 := w.nonce2, lsbSessId := w.lsb }
          match startSmc B.smi ctx with
          | some (smi, cmd) =>
            ({ B with smi := smi, ctx := some ctx, req := some q }, mk (.smcCmd cmd) cmd.integrity)
          | none => (B, [])
  | .smcComplete c =>
    match B.ctx, B.req with
    | some ctx, some q =>
      if B.smi.command.isSome then
        let r := onSmComplete B.smi ctx { c with integrity := x.mac }
        if r.2 then
          let t := establishTarget B.tcfg B.tgt q x.l2 false
          ({ B with smi := r.1, tgt := t.1, link := some t.2 },
            mk (.estAccept ⟨B.tcfg.appId, t.2.ownL2, t.2.peerL2, t.2.services, none, none⟩)
              ctx.keys.nrpik)
        else (B, [])
      else (B, [])
    | _, _ => (B, [])
  | .smcReject r =>
    match B.ctx with
    | some ctx =>
      if B.smi.command.isSome then
        let s := onSmReject B.smi ctx r (w.lsb + 1)
        ({ B with smi := s.1 }, match s.2 with
          | some cmd => mk (.smcCmd cmd) cmd.integrity
          | none => [])
      else (B, [])
    | none => (B, [])
  | .kaReq r =>
    if B.link.isSome && accepts own x then
      let s := onKeepaliveRequest B.kat r
      match s.2 with
      | .respond resp => ({ B with kat := s.1 }, mk (.kaResp resp) (own.bind (·.nrpik)))
      | _ => ({ B with kat := s.1 }, [])
    else (B, [])
  | .relReq r =>
    if B.link.isSome && accepts own x then
      let s := onReleaseRequest B.ep r (BitVec.ofNat 16 w.lsb)
      ({ B with ep := s.1 }, mk (.relAcc s.2) (own.bind (·.nrpik)))
    else (B, [])
  | _ => (B, [])

/-! ## Events -/

inductive Event where
  /-- The upper layers of A ask for a link to B. -/
  | startA (r : UpperRequest)
  /-- Delivery of the i-th message in the channel. -/
  | deliver (i : Nat)
  | lose (i : Nat)
  | duplicate (i : Nat)
  /-- The attacker injects a message without protection. -/
  | forge (dest : Side) (b : Body) (l2 : L2Id)
  /-- The attacker replays a message that a UE sent earlier. -/
  | replay (i : Nat)
  | t5000
  | t5004
  | t5002
  | keepalive
  | release (c : Cause)
  deriving Repr

def World.apply (w : World) (x : Wire) : World :=
  match x.dest with
  | .a => let r := recvA w x; { w with A := r.1 }.send r.2
  | .b => let r := recvB w x; { w with B := r.1 }.send r.2

def lacOf (A : UeA) : Option Nrpik := A.keys.bind (·.nrpik)

def World.step (w : World) : Event → World
  | .startA r =>
    match start w.A.cfg w.A.init r (some 0) with
    | some (i, q) =>
      { w with A := { w.A with init := i } }.send
        [Wire.mk .b (.estReq q) (none) (w.A.cfg.ownL2)]
    | none => w
  | .deliver i =>
    match w.chan[i]? with
    | some x => World.apply { w with chan := w.chan.eraseIdx i } x
    | none => w
  | .lose i => { w with chan := w.chan.eraseIdx i }
  | .duplicate i =>
    match w.chan[i]? with
    | some x => { w with chan := w.chan ++ [x] }
    | none => w
  | .forge dest b l2 => { w with chan := w.chan ++ [⟨dest, b, none, l2⟩] }
  | .replay i =>
    match w.sent[i]? with
    | some x => { w with chan := w.chan ++ [x] }
    | none => w
  | .t5000 =>
    let r := onT5000 w.A.cfg w.A.init
    let w' := { w with A := { w.A with init := r.1 } }
    match r.2 with
    | .retransmit q =>
      w'.send [Wire.mk .b (.estReq q) (none) (w.A.cfg.ownL2)]
    | _ => w'
  | .t5004 =>
    let r := onT5004 w.maxRetransmissions w.A.ka
    let w' := { w with A := { w.A with ka := r.1 } }
    match r.2 with
    | some q => w'.send [Wire.mk .b (.kaReq q) (lacOf w.A) (w.A.cfg.ownL2)]
    | none => w'
  | .t5002 =>
    let r := onT5002 w.maxRetransmissions w.A.rel
    let w' := { w with A := { w.A with rel := r.1 } }
    match r.2 with
    | some q => w'.send [Wire.mk .b (.relReq q) (lacOf w.A) (w.A.cfg.ownL2)]
    | none => w'
  | .keepalive =>
    match startKeepalive w.A.ka none .t5003Expiry with
    | some (k, q) =>
      { w with A := { w.A with ka := k } }.send
        [Wire.mk .b (.kaReq q) (lacOf w.A) (w.A.cfg.ownL2)]
    | none => w
  | .release c =>
    match startRelease w.A.rel c (3 : BitVec 16) with
    | some (s, q) =>
      { w with A := { w.A with rel := s } }.send
        [Wire.mk .b (.relReq q) (lacOf w.A) (w.A.cfg.ownL2)]
    | none => w

def World.run (w : World) (es : List Event) : World := es.foldl World.step w

/-! ## Authenticity: protected messages come from a UE -/

/-- Every protected message in the channel was sent by a UE: the attacker holds no key. -/
def Authentic (w : World) : Prop := ∀ x ∈ w.chan, x.mac.isSome = true → x ∈ w.sent

theorem send_authentic (w : World) (outs : List Wire) (h : Authentic w) :
    Authentic (w.send outs) := by
  intro x hx hm
  simp only [World.send, List.mem_append] at hx ⊢
  rcases hx with hx | hx
  · exact .inr (h x hx hm)
  · exact .inl hx

theorem apply_authentic (w : World) (x : Wire) (h : Authentic w) : Authentic (w.apply x) := by
  unfold World.apply
  split
  · exact send_authentic _ _ h
  · exact send_authentic _ _ h

theorem erase_authentic (w : World) (i : Nat) (h : Authentic w) :
    Authentic { w with chan := w.chan.eraseIdx i } :=
  fun x hx hm => h x (List.mem_of_mem_eraseIdx hx) hm

/-- No event lets a protected message appear that no UE sent. -/
theorem step_authentic (w : World) (e : Event) (h : Authentic w) : Authentic (w.step e) := by
  cases e with
  | startA r =>
    simp only [World.step]
    split
    · exact send_authentic _ _ h
    · exact h
  | deliver i =>
    simp only [World.step]
    split
    · exact apply_authentic _ _ (erase_authentic w i h)
    · exact h
  | lose i => exact erase_authentic w i h
  | duplicate i =>
    simp only [World.step]
    split
    · rename_i x hx
      intro y hy hm
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h y hy hm
      · exact h _ (List.mem_of_getElem? hx) hm
    · exact h
  | forge dest b l2 =>
    intro y hy hm
    simp only [World.step, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact h y hy hm
    · simp at hm
  | replay i =>
    simp only [World.step]
    split
    · rename_i x hx
      intro y hy hm
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact h y hy hm
      · exact List.mem_of_getElem? hx
    · exact h
  | t5000 =>
    simp only [World.step]
    split
    · exact send_authentic _ _ h
    · exact h
  | t5004 =>
    simp only [World.step]
    split
    · exact send_authentic _ _ h
    · exact h
  | t5002 =>
    simp only [World.step]
    split
    · exact send_authentic _ _ h
    · exact h
  | keepalive =>
    simp only [World.step]
    split
    · exact send_authentic _ _ h
    · exact h
  | release c =>
    simp only [World.step]
    split
    · exact send_authentic _ _ h
    · exact h

theorem run_authentic (w : World) (es : List Event) (h : Authentic w) :
    Authentic (w.run es) := by
  induction es generalizing w with
  | nil => exact h
  | cons e es ih => exact ih _ (step_authentic w e h)


/-! ## Setup -/


def cfgA : InitiatorConfig :=
  { appId := 1, ownL2 := 0x10, destL2 := some 0x20, destIsUnicast := true,
    policy := ⟨.required, .preferred⟩, capabilities := 7, nonce := 1234, msbSessId := 9,
    maxRetransmissions := 3 }

def tcfgB : TargetConfig :=
  { appId := 2, interests := [100], linkL2 := 0x20, policy := ⟨.preferred, .preferred⟩ }

/-- A world where the two UEs share a K NRP and nothing has happened yet. -/
def World.init (knrp : Nat) (cfg : InitiatorConfig := cfgA) (tcfg : TargetConfig := tcfgB) :
    World :=
  { knrp := knrp,
    A := { cfg := cfg,
           smt := { policy := cfg.policy, capabilities := cfg.capabilities,
                    msbSessId := cfg.msbSessId, nonce1 := cfg.nonce, knrp := knrp } },
    B := { tcfg := tcfg } }

/-! ## Key agreement and protection -/

set_option linter.unusedSimpArgs false

theorem recvA_const (w : World) (x : Wire) :
    (recvA w x).1.smt = w.A.smt ∧ (recvA w x).1.cfg = w.A.cfg := by
  unfold recvA
  rcases hb : x.body with q | c | m | c | r | a | r | r | r | a <;> simp only [hb] <;>
    (try split) <;> (try split) <;> simp_all

theorem recvA_out (w : World) (x : Wire) :
    ∀ y ∈ (recvA w x).2, ∀ m, y.body ≠ .smcCmd m := by
  unfold recvA
  rcases hb : x.body with q | c | m | c | r | a | r | r | r | a <;> simp only [hb] <;>
    (try split) <;> (try split) <;> simp_all

theorem recvA_keys (w : World) (x : Wire) :
    (recvA w x).1.keys = w.A.keys ∨ ∃ m, x.body = .smcCmd m ∧
      smcRejectCause w.A.smt { m with integrity := x.mac } w.A.cfg.policy = none ∧
      (recvA w x).1.keys = some (w.A.smt.keys { m with integrity := x.mac }) := by
  unfold recvA
  rcases hb : x.body with q | c | m | c | r | a | r | r | r | a <;> simp only [hb] <;>
    (try split) <;> (try split) <;> simp_all

theorem recvB_ctx (w : World) (x : Wire) (c : SmContext) (h : w.B.ctx = some c) :
    (recvB w x).1.ctx = some c := by
  unfold recvB
  rcases hb : x.body with q | c | m | c | r | a | r | r | r | a <;> simp only [hb] <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp_all

theorem startSmc_cmd (s s' : SmInitiator) (c : SmContext) (m : SmCommand)
    (h : startSmc s c = some (s', m)) : m = buildCommand c := by
  unfold startSmc at h
  split at h
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm

theorem onSmReject_cmd (s : SmInitiator) (c : SmContext) (r : SmReject) (l : Nat)
    (m : SmCommand) (h : (onSmReject s c r l).2 = some m) :
    m = buildCommand { c with lsbSessId := l } := by
  unfold onSmReject at h
  split at h
  · simp only [Option.some.injEq] at h
    exact h.symm
  · simp at h

theorem recvB_cmd (w : World) (x : Wire) :
    ∀ y ∈ (recvB w x).2, ∀ m, y.body = .smcCmd m →
      ∃ c l, (recvB w x).1.ctx = some c ∧ m = buildCommand { c with lsbSessId := l } ∧
        y.mac = m.integrity := by
  unfold recvB
  rcases hb : x.body with q | c | m | c | r | a | r | r | r | a <;> simp only [hb] <;>
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> simp_all
  all_goals first
    | exact ⟨⟨_, rfl⟩, rfl⟩
    | exact ⟨_, startSmc_cmd _ _ _ _ ‹_›⟩
    | exact ⟨_, onSmReject_cmd _ _ _ _ _ ‹_›⟩

theorem unprotected_command_refused (t : SmTarget) (m : SmCommand) (p : FiveGLean.TS24587.IE.PolicyPair)
    (hr : t.policy.integrity = .required) (he : t.duringEstablishment = true)
    (hm : m.integrity = none) : smcRejectCause t m p ≠ none := by
  intro h
  unfold smcRejectCause at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  rename_i n1 n2 n3 n4
  simp only [Bool.not_eq_true, he, hr, Bool.true_and, beq_self_eq_true] at n2
  by_cases h0 : m.algorithms.integrity = 0
  · simp [h0] at n2
  · unfold SmTarget.keys deriveKeys at n4
    split at n4 <;> simp_all

/-- The facts that make the key agreement theorem work. -/
structure Coherent (w : World) : Prop where
  auth : Authentic w
  cmds : ∀ x ∈ w.sent, ∀ m, x.body = .smcCmd m →
    ∃ c l, w.B.ctx = some c ∧ m = buildCommand { c with lsbSessId := l } ∧ x.mac = m.integrity
  keys : ∀ ks, w.A.keys = some ks → ∃ x ∈ w.sent, ∃ m, x.body = .smcCmd m ∧
    x.mac = m.integrity ∧ smcRejectCause w.A.smt m w.A.cfg.policy = none ∧
    ks = w.A.smt.keys m
  req : w.A.smt.policy.integrity = .required ∧ w.A.smt.duringEstablishment = true

theorem send_coherent (w : World) (outs : List Wire) (hi : Coherent w)
    (ho : ∀ y ∈ outs, ∀ m, y.body ≠ .smcCmd m) : Coherent (w.send outs) := by
  refine ⟨send_authentic _ _ hi.auth, ?_, ?_, hi.req⟩
  · intro x hx m hm
    simp only [World.send, List.mem_append] at hx
    rcases hx with hx | hx
    · exact absurd hm (ho x hx m)
    · exact hi.cmds x hx m hm
  · intro ks hk
    obtain ⟨x, hx, r⟩ := hi.keys ks hk
    exact ⟨x, by simp [World.send, hx], r⟩

theorem coherent_with_A (w : World) (A : UeA) (hk : A.keys = w.A.keys) (hs : A.smt = w.A.smt)
    (hc : A.cfg = w.A.cfg) (hi : Coherent w) : Coherent { w with A := A } := by
  refine ⟨hi.auth, hi.cmds, ?_, by simpa [hs] using hi.req⟩
  intro ks hk'
  obtain ⟨x, hx, m, r⟩ := hi.keys ks (by simpa [hk] using hk')
  exact ⟨x, hx, m, by simpa [hs, hc] using r⟩

theorem coherent_with_chan (w : World) (ch : List Wire) (hi : Coherent w)
    (ha : Authentic { w with chan := ch }) : Coherent { w with chan := ch } :=
  ⟨ha, hi.cmds, hi.keys, hi.req⟩

theorem apply_coherent (w : World) (x : Wire) (hi : Coherent w)
    (hx : x.mac.isSome = true → x ∈ w.sent) : Coherent (w.apply x) := by
  have ha := apply_authentic w x hi.auth
  unfold World.apply at ha ⊢
  cases hd : x.dest
  · -- delivery to A
    simp only [hd] at ha ⊢
    refine ⟨ha, ?_, ?_, ?_⟩
    · intro y hy m hm
      simp only [World.send, List.mem_append] at hy
      rcases hy with hy | hy
      · exact absurd hm (recvA_out w x y hy m)
      · exact hi.cmds y hy m hm
    · intro ks hk
      simp only [World.send] at hk
      rcases recvA_keys w x with h | ⟨m, hb, hr, hk2⟩
      · obtain ⟨y, hy, m, r⟩ := hi.keys ks (by rw [← h]; exact hk)
        have c := recvA_const w x
        exact ⟨y, by simp [World.send, hy], m, by simpa [World.send, c.1, c.2] using r⟩
      · have c := recvA_const w x
        have hk3 : ks = w.A.smt.keys { m with integrity := x.mac } := by
          rw [hk2] at hk; simpa using hk.symm
        by_cases hm : x.mac.isSome = true
        · obtain ⟨c0, l, hc, hmc, hmac⟩ := hi.cmds x (hx hm) m hb
          have e : { m with integrity := x.mac } = m := by
            cases m; simp_all
          refine ⟨x, by simp [World.send, hx hm], m, hb, hmac, ?_, ?_⟩
          · simpa [World.send, c.1, c.2, e] using hr
          · simpa [World.send, c.1, e] using hk3
        · exfalso
          have hn : x.mac = none := by simpa using hm
          exact unprotected_command_refused _ _ _ hi.req.1 hi.req.2 (by simp [hn]) hr
    · have c := recvA_const w x
      simpa [World.send, c.1] using hi.req
  · simp only [hd] at ha ⊢
    refine ⟨ha, ?_, ?_, ?_⟩
    · intro y hy m hm
      simp only [World.send, List.mem_append] at hy
      rcases hy with hy | hy
      · obtain ⟨c, l, hc, rest⟩ := recvB_cmd w x y hy m hm
        exact ⟨c, l, by simpa [World.send] using hc, rest⟩
      · obtain ⟨c, l, hc, rest⟩ := hi.cmds y hy m hm
        exact ⟨c, l, by simpa [World.send] using recvB_ctx w x c hc, rest⟩
    · intro ks hk
      obtain ⟨y, hy, r⟩ := hi.keys ks hk
      exact ⟨y, by simp [World.send, hy], r⟩
    · exact hi.req


theorem step_coherent (w : World) (e : Event) (hi : Coherent w) : Coherent (w.step e) := by
  cases e with
  | startA r =>
    simp only [World.step]
    split
    · exact send_coherent _ _ (coherent_with_A w _ rfl rfl rfl hi) (by simp)
    · exact hi
  | deliver i =>
    simp only [World.step]
    split
    · rename_i x hx
      have hxc : x ∈ w.chan := List.mem_of_getElem? hx
      exact apply_coherent _ x
        (coherent_with_chan w _ hi (erase_authentic w i hi.auth)) (hi.auth x hxc)
    · exact hi
  | lose i => exact coherent_with_chan w _ hi (erase_authentic w i hi.auth)
  | duplicate i =>
    simp only [World.step]
    split
    · rename_i x hx
      refine coherent_with_chan w _ hi (fun y hy hm => ?_)
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hi.auth y hy hm
      · exact hi.auth _ (List.mem_of_getElem? hx) hm
    · exact hi
  | forge d b l2 =>
    exact coherent_with_chan w _ hi (step_authentic w (.forge d b l2) hi.auth)
  | replay i =>
    simp only [World.step]
    split
    · rename_i x hx
      refine coherent_with_chan w _ hi (fun y hy hm => ?_)
      simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · exact hi.auth y hy hm
      · exact List.mem_of_getElem? hx
    · exact hi
  | t5000 =>
    simp only [World.step]
    split
    · exact send_coherent _ _ (coherent_with_A w _ rfl rfl rfl hi) (by simp)
    · exact coherent_with_A w _ rfl rfl rfl hi
  | t5004 =>
    simp only [World.step]
    split
    · exact send_coherent _ _ (coherent_with_A w _ rfl rfl rfl hi) (by simp)
    · exact coherent_with_A w _ rfl rfl rfl hi
  | t5002 =>
    simp only [World.step]
    split
    · exact send_coherent _ _ (coherent_with_A w _ rfl rfl rfl hi) (by simp)
    · exact coherent_with_A w _ rfl rfl rfl hi
  | keepalive =>
    simp only [World.step]
    split
    · exact send_coherent _ _ (coherent_with_A w _ rfl rfl rfl hi) (by simp)
    · exact hi
  | release c =>
    simp only [World.step]
    split
    · exact send_coherent _ _ (coherent_with_A w _ rfl rfl rfl hi) (by simp)
    · exact hi

theorem run_coherent (w : World) (es : List Event) (hi : Coherent w) : Coherent (w.run es) := by
  induction es generalizing w with
  | nil => exact hi
  | cons e es ih => exact ih _ (step_coherent w e hi)

theorem init_coherent (knrp : Nat) (cfg : InitiatorConfig) (tcfg : TargetConfig)
    (h : cfg.policy.integrity = .required) : Coherent (World.init knrp cfg tcfg) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; simp [World.init] at hx
  · intro x hx; simp [World.init] at hx
  · intro ks hk; simp [World.init] at hk
  · simpa [World.init] using h

/-- Key agreement: whenever both UEs hold a security context after any sequence of events,
losses, duplications, replays and forgeries included, they hold the same keys. This needs the
initiating UE to require signalling integrity protection: otherwise an attacker can make it
accept a null algorithm. -/
theorem key_agreement (knrp : Nat) (cfg : InitiatorConfig) (tcfg : TargetConfig)
    (h : cfg.policy.integrity = .required) (es : List Event)
    (ks : Keys) (c : SmContext)
    (hA : ((World.init knrp cfg tcfg).run es).A.keys = some ks)
    (hB : ((World.init knrp cfg tcfg).run es).B.ctx = some c) : ks = c.keys := by
  have hi := run_coherent _ es (init_coherent knrp cfg tcfg h)
  obtain ⟨x, hx, m, hb, hmac, hr, hk⟩ := hi.keys ks hA
  obtain ⟨c', l, hc', hm, _⟩ := hi.cmds x hx m hb
  rw [hB] at hc'
  cases hc'
  subst hm
  have ha : (buildCommand { c with lsbSessId := l }).algorithms = c.algorithms := rfl
  by_cases h0 : c.algorithms.integrity = 0
  · rw [hk]
    unfold SmTarget.keys SmContext.keys
    rw [ha]
    simp [deriveKeys, h0]
  · have hs := accepted_keys_agree _ { c with lsbSessId := l } _ hr h0
    rw [hk]
    unfold SmTarget.keys SmContext.keys
    rw [hs, ha]
    rfl

/-- Once the initiating UE holds a protected context, an unprotected answer is ignored
whatever it claims to be. -/
theorem unprotected_ignored (w : World) (x : Wire) (k : Nrpik)
    (hk : w.A.keys.bind (·.nrpik) = some k) (hm : x.mac = none)
    (hb : (∃ r, x.body = .kaResp r) ∨ (∃ r, x.body = .relAcc r) ∨ (∃ r, x.body = .estAccept r)) :
    recvA w x = (w.A, []) := by
  have hacc : accepts w.A.keys x = false := by
    simp [accepts, processed, hk, hm, Body.kind, MsgKind.unprotectedAllowed]
    rcases hb with ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ <;> simp [h, Body.kind, MsgKind.unprotectedAllowed]
  unfold recvA
  rcases hb with ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ <;> simp [h, hacc]

/-! ## Executable scenarios -/

def want : UpperRequest := { services := [100], targetApp := some 2 }

def establish : List Event :=
  [.startA want, .deliver 0, .deliver 0, .deliver 0, .deliver 0]

def w0 : World := World.init 4242

/-- Without losses the link is established, protected and known to both ends. -/
def established (w : World) : Bool :=
  w.A.init.links.length == 1 && w.B.link.isSome && w.A.init.pending.isNone &&
    (w.A.keys.bind (·.nrpik)).isSome && w.A.keys == w.B.ctx.map (·.keys) && w.chan.isEmpty

#guard established (w0.run establish)

/-- Keep-alive and release then work, and both ends end with the same new K NRP ID. -/
def releasedAgree (w : World) : Bool :=
  !w.A.rel.ep.alive && !w.B.ep.alive && w.A.rel.ep.knrpId.isSome &&
    w.A.rel.ep.knrpId == w.B.ep.knrpId

#guard (w0.run (establish ++ [.keepalive, .deliver 0, .deliver 0])).A.ka.counter == 1
#guard releasedAgree (w0.run (establish ++ [.release .noLongerNeeded, .deliver 0, .deliver 0]))

/- A lost request is sent again when T5000 expires. -/
#guard established (w0.run ([.startA want, .lose 0, .t5000] ++ [.deliver 0, .deliver 0, .deliver 0, .deliver 0]))

/- A lost security mode command: A retransmits the request, B sends the command again. -/
#guard established (w0.run ([.startA want, .deliver 0, .lose 0, .t5000, .deliver 0] ++
  [.deliver 0, .deliver 0, .deliver 0]))

/- A lost security mode complete: the request is repeated and the command is answered again. -/
#guard established (w0.run ([.startA want, .deliver 0, .deliver 0, .lose 0, .t5000, .deliver 0] ++
  [.deliver 0, .deliver 0, .deliver 0, .deliver 0]))

/- A lost accept: A repeats the request and B sends the accept again. -/
#guard established (w0.run ([.startA want, .deliver 0, .deliver 0, .deliver 0, .lose 0, .t5000,
  .deliver 0, .deliver 0]))

/- Duplicated messages do not create a second link. -/
#guard (w0.run ([.startA want, .duplicate 0, .deliver 0, .deliver 0, .deliver 0, .deliver 0,
  .deliver 0, .deliver 0, .deliver 0, .deliver 0, .deliver 0, .deliver 0])).A.init.links.length ≤ 1

/- The request of an establishment nobody answers is given up. -/
#guard (w0.run ([.startA want, .lose 0] ++ [.t5000, .lose 0, .t5000, .lose 0, .t5000, .lose 0,
  .t5000, .lose 0])).A.init.pending.isNone

/- A forged accept before any security mode control is ignored. -/
#guard (w0.run [.startA want, .forge .a (.estAccept ⟨2, 0x20, 0x10, [100], none, none⟩) 0x20,
  .deliver 1]).A.init.links.isEmpty

/- A forged security mode command without protection is rejected: A never takes its keys. -/
#guard (w0.run [.startA want, .forge .a
  (.smcCmd (buildCommand
    { knrp := 1, msbKnrpId := none, algorithms := ⟨2, 2⟩, peerCapabilities := 7,
      peerPolicy := ⟨.required, .preferred⟩, peerNonce1 := 1234, nonce2 := 1, lsbSessId := 1 }))
  0x20, .deliver 1]).A.keys.isNone

/- On an established link, a forged release request is ignored, and a forged keep-alive
response is not taken for an answer. -/
#guard (w0.run (establish ++ [.forge .b (.relReq ⟨.noLongerNeeded, 3⟩) 0x10, .deliver 0])).B.ep.alive
#guard (w0.run (establish ++ [.keepalive, .lose 0, .forge .a (.kaResp ⟨0⟩) 0x20, .deliver 0]
  )).A.ka.counter == 0

/- A keep-alive nobody answers ends with the link released locally at A. -/
#guard !(w0.run (establish ++ [.keepalive, .lose 0, .t5004, .lose 0, .t5004, .lose 0, .t5004,
  .lose 0, .t5004])).A.ka.linkExists

/- A release request nobody answers releases the link at A as well. -/
#guard !(w0.run (establish ++ [.release .noLongerNeeded, .lose 0, .t5002, .lose 0, .t5002,
  .lose 0, .t5002, .lose 0, .t5002])).A.rel.ep.alive

/- A target that requires integrity protection refuses a link whose peer wants none. -/
#guard (World.init 4242 { cfgA with policy := ⟨.notNeeded, .notNeeded⟩ }
  { tcfgB with policy := ⟨.required, .preferred⟩ }).run [.startA want, .deliver 0] |>.chan
  |>.any fun x => match x.body with | .estReject _ => true | _ => false

end FiveGLean.TS24587.Link.TwoUe
