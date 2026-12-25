/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.KeyUpdates

/-!
# TS 33.501 clauses 6.9.2 and 6.9.4.4: end-to-end AS key chaining

`NextHop.lean` models one handover at a time. This module composes the steps into
two executable state machines, one for the UE (`UeAs`) and one for the network
side (`NetAs`: the AMF's locally kept {NH, NCC}, the unused pair stored at the
gNB and the gNB's active K_gNB), and proves that they stay in step over any
sequence of Xn handovers with path switch, activations of a new K_AMF and AS
re-keying (context modification).

What this adds over `ue_catches_up` and `vertical_agree`:

* the pair stored by the target gNB at the path switch is the unused pair of the
  next handover, so the lag of the UE behind the AMF is at most one NH and the
  NCC test of clause 6.9.2.3.4 never confuses a vertical with a horizontal
  derivation (`Sync`);
* a new K_AMF that the AS keys do not use yet (NSCI, clause 6.9.2.3.2) is
  handled with the keySetChangeIndicator and the temporary K_gNB of clause
  6.9.4.4; without that indicator the NCC 0 of the new initial K_gNB would be
  taken for "same NCC, horizontal derivation";
* until the NSCI arrives, the UE must synchronise NH on the K_AMF that the AS keys
  are based on (`asKamf`), not on the newly activated NAS K_AMF. Clause 6.9.2.3.4
  says only "A.10" and A.10 says "K_AMF"; see finding F33501-K1.
-/

namespace FiveGLean.TS33501

open FiveGLean.Crypto.Kdf

/-- The UE's AS key state. `kamf` is the K_AMF of the active NAS security context,
`asKamf` the K_AMF on which the active K_gNB and the NH chain are based, `smcCount`
the uplink NAS COUNT of the last NAS Security Mode Complete, `current` the active
K_gNB with its NCC, and `nh` the UE's position in the NH chain (a virtual NH with
NCC 0 is the initial K_gNB). -/
structure UeAs where
  kamf : Octets
  asKamf : Octets
  smcCount : UInt32
  current : Chain
  nh : Chain
  deriving DecidableEq, Repr

/-- The network side. `amf` is the {NH, NCC} pair the AMF last computed, `unused` the
pair the serving gNB holds for its next handover, `pending` says that a new K_AMF
was activated that the AS keys do not use yet, `nsci` that the serving gNB received
the New Security Context Indicator and must set keySetChangeIndicator. -/
structure NetAs where
  kamf : Octets
  asKamf : Octets
  smcCount : UInt32
  current : Chain
  unused : Option Chain
  amf : Chain
  pending : Bool
  nsci : Bool
  deriving DecidableEq, Repr

/-- Initial AS security context: K_gNB with NCC 0, no NH at the gNB (clause
6.9.2.1.1: the AMF does not send an NH at initial set-up). -/
def UeAs.initial (kamf : Octets) (smcCount : UInt32) : UeAs :=
  let k := initialChain (kgnb kamf smcCount .threeGpp)
  { kamf, asKamf := kamf, smcCount, current := k, nh := k }

def NetAs.initial (kamf : Octets) (smcCount : UInt32) : NetAs :=
  let k := initialChain (kgnb kamf smcCount .threeGpp)
  { kamf, asKamf := kamf, smcCount, current := k, unused := none, amf := k, pending := false,
    nsci := false }

/-- What the Handover Command carries for the key handling. -/
structure HoCmd where
  ncc : Fin 8
  keySetChange : Bool
  deriving DecidableEq, Repr

/-- A new K_AMF becomes active in the NAS context (after a NAS SMC), with the
uplink COUNT of its Security Mode Complete. -/
def UeAs.activateKamf (u : UeAs) (k : Octets) (c : UInt32) : UeAs :=
  { u with kamf := k, smcCount := c }

def NetAs.activateKamf (n : NetAs) (k : Octets) (c : UInt32) : NetAs :=
  { n with kamf := k, smcCount := c, pending := true }

/-- UE handling of a Handover Command (clause 6.9.2.3.4). With
keySetChangeIndicator the UE derives the temporary K_gNB from the K_AMF of the active
NAS context and the uplink COUNT of the last NAS SMC Complete (clause 6.9.4.4); else
the NCC decides between horizontal derivation (same NCC) and vertical derivation
(NH synchronised up to the received NCC). -/
@[req "REQ-33501-6.9.2.3.4-017" "REQ-33501-6.9.2.3.4-019" "REQ-33501-6.9.2.3.4-020" "REQ-33501-6.9.2.3.4-018"]
def UeAs.handover (u : UeAs) (received : Fin 8) (ksci : Bool) (t : TargetCell) : UeAs :=
  if ksci then
    let tmp := kgnb u.kamf u.smcCount .threeGpp
    { u with asKamf := u.kamf, current := { key := kngStar tmp t, ncc := received },
             nh := initialChain tmp }
  else if received = u.current.ncc then
    { u with current := { key := kngStar u.current.key t, ncc := received } }
  else
    let nh' := ueSync u.asKamf u.nh received
    { u with current := { key := kngStar nh'.key t, ncc := received }, nh := nh' }

/-- The UE handles a Handover Command that carries a NASC. When the check of the NASC fails the
handover is aborted: the NAS security context derived for it is discarded, and the UE keeps
using its NAS and AS security contexts. After a successful check the AS keys follow from the
new NAS context; with keySetChangeIndicator and a new K_AMF the temporary K_gNB takes the
COUNT `2^32 - 1`. -/
@[req "REQ-33501-6.9.2.3.4-013"]
def ueOnHandoverWithNasc (valid : Octets → Nasc → Bool) (n : Nasc) (nas : UeNas) (u : UeAs)
    (received : Fin 8) (ksci : Bool) (t : TargetCell) : UeNas × UeAs :=
  match ueOnNasc valid n nas with
  | none => (nas, u)
  | some s =>
    let u' := { u with kamf := s.kamf }
    (s, if ksci && n.kamfChangeFlag then
          let tmp := kgnb s.kamf reservedCount .threeGpp
          { u' with asKamf := s.kamf, current := { key := kngStar tmp t, ncc := received },
                    nh := initialChain tmp }
        else u'.handover received ksci t)

/-- The AMF's answer to a Path Switch Request (clause 6.9.2.3.2): the next fresh NH
with NCC increased by one, or, when a new K_AMF is pending, the new initial K_gNB
at NCC 0 with the NSCI. The target gNB stores the pair as its unused pair. -/
@[req "REQ-33501-6.9.2.3.2-013"]
def NetAs.pathSwitch (n : NetAs) (targetKey : Chain) : NetAs :=
  if n.pending then
    let p := initialChain (kgnb n.kamf n.smcCount .threeGpp)
    { n with current := targetKey, unused := some p, amf := p, asKamf := n.kamf,
             pending := false, nsci := true }
  else
    let p := n.amf.next n.asKamf
    { n with current := targetKey, unused := some p, amf := p, nsci := false }

/-- Xn handover: the source gNB derives vertically when it holds an unused pair,
horizontally otherwise; the Handover Command carries the NCC and, when the source
gNB received the NSCI, the keySetChangeIndicator; the path switch follows. -/
def NetAs.xnHandover (n : NetAs) (t : TargetCell) : NetAs × HoCmd :=
  let d := sourceDerive n.current n.unused t
  (n.pathSwitch d, { ncc := d.ncc, keySetChange := n.nsci })

/-- AS re-keying by UE context modification (clauses 6.9.2.2 and 6.9.4.4): a new
K_gNB from the K_AMF of the active NAS context, NCC 0, all earlier NH values
deleted, and the intra-cell derivation for the serving cell `t`. -/
@[req "REQ-33501-6.9.4.4-012"]
def NetAs.contextModification (n : NetAs) (t : TargetCell) : NetAs :=
  let k := kgnb n.kamf n.smcCount .threeGpp
  { n with asKamf := n.kamf, current := { key := kngStar k t, ncc := 0 }, unused := none,
           amf := initialChain k, pending := false, nsci := false }

@[req "REQ-33501-6.9.4.4-010" "REQ-33501-6.9.4.4-011"]
def UeAs.contextModification (u : UeAs) (t : TargetCell) : UeAs :=
  let k := kgnb u.kamf u.smcCount .threeGpp
  { u with asKamf := u.kamf, current := { key := kngStar k t, ncc := 0 }, nh := initialChain k }

/-- A context modification leaves no old NH at the UE, the gNB or the AMF. -/
@[req "REQ-33501-6.9.4.4-015"]
theorem contextModification_deletes_old_nh (u : UeAs) (n : NetAs) (t : TargetCell) :
    (u.contextModification t).nh = initialChain (kgnb u.kamf u.smcCount .threeGpp) ∧
      (n.contextModification t).unused = none ∧
      (n.contextModification t).amf = initialChain (kgnb n.kamf n.smcCount .threeGpp) :=
  ⟨rfl, rfl, rfl⟩

/-- The invariant relating the two sides. In the normal regime the gNB's unused pair
is the AMF's latest pair (or absent, only before the first path switch), the AMF
is at most one NH ahead of the UE, and the NCC of the unused pair differs from the
NCC of the active K_gNB. In the NSCI regime the unused pair is the new initial
K_gNB at NCC 0, which the UE derives itself from its active K_AMF. -/
def Sync (u : UeAs) (n : NetAs) : Prop :=
  u.kamf = n.kamf ∧ u.smcCount = n.smcCount ∧ u.current = n.current ∧
  ((n.nsci = false ∧ u.asKamf = n.asKamf ∧ (n.pending = false → n.kamf = n.asKamf) ∧
      (∃ d, d ≤ 1 ∧ n.amf = u.nh.advance n.asKamf d ∧
        (n.unused = none → d = 0 ∧ n.amf.ncc = n.current.ncc)) ∧
      (n.unused = none ∨ n.unused = some n.amf) ∧
      (∀ p, n.unused = some p → p.ncc ≠ n.current.ncc))
   ∨
   (n.nsci = true ∧ n.pending = false ∧ n.asKamf = n.kamf ∧ n.unused = some n.amf ∧
      n.amf = initialChain (kgnb n.kamf n.smcCount .threeGpp)))

theorem sync_initial (k : Octets) (c : UInt32) : Sync (UeAs.initial k c) (NetAs.initial k c) := by
  refine ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, fun _ => rfl, ⟨0, by omega, rfl, fun _ => ⟨rfl, rfl⟩⟩,
    Or.inl rfl, fun p hp => by simp [NetAs.initial] at hp⟩⟩

theorem ncc_succ_ne (a : Fin 8) : a + 1 ≠ a := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add] at this
  have := a.isLt
  simp at *
  omega

theorem sync_activateKamf (u : UeAs) (n : NetAs) (k : Octets) (c : UInt32) (h : Sync u n)
    (hn : n.nsci = false) : Sync (u.activateKamf k c) (n.activateKamf k c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases h4 with ⟨a, b, _, d, e, f⟩ | ⟨a, _⟩
  · exact ⟨rfl, rfl, h3, Or.inl ⟨a, b, by simp [NetAs.activateKamf], d, e, f⟩⟩
  · simp [hn] at a

theorem sync_contextModification (u : UeAs) (n : NetAs) (t : TargetCell) (h : Sync u n) :
    Sync (u.contextModification t) (n.contextModification t) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [UeAs.contextModification, NetAs.contextModification, h1, h2]
  refine ⟨rfl, rfl, rfl, Or.inl ⟨rfl, rfl, fun _ => rfl, ⟨0, by omega, rfl, fun _ => ⟨rfl, rfl⟩⟩,
    Or.inl rfl, fun p hp => by simp at hp⟩⟩

/-- Normal regime: what the UE derives is what the target gNB uses, and the UE's new
NH position is the pair that was just used (vertical) or unchanged (horizontal). -/
theorem ue_agrees_normal (u : UeAs) (n : NetAs) (t : TargetCell) (h1 : u.current = n.current)
    (hs : u.asKamf = n.asKamf) (d : Nat) (hd : d ≤ 1) (hamf : n.amf = u.nh.advance n.asKamf d)
    (hun : n.unused = none ∨ n.unused = some n.amf)
    (_hz : n.unused = none → n.amf.ncc = n.current.ncc)
    (hp : ∀ p, n.unused = some p → p.ncc ≠ n.current.ncc) :
    (u.handover (sourceDerive n.current n.unused t).ncc false t).current =
        sourceDerive n.current n.unused t ∧
      (n.unused = none → (u.handover (sourceDerive n.current n.unused t).ncc false t).nh = u.nh) ∧
      (n.unused = some n.amf →
        (u.handover (sourceDerive n.current n.unused t).ncc false t).nh = n.amf) := by
  rcases hun with e | e
  · refine ⟨?_, fun _ => ?_, fun h => by simp [e] at h⟩
    · simp [UeAs.handover, sourceDerive, e, h1]
    · simp [UeAs.handover, sourceDerive, e, h1]
  · have hne := hp n.amf e
    have hd8 : d < 8 := by omega
    have hsync : ueSync n.asKamf u.nh n.amf.ncc = n.amf := by
      have := ue_catches_up n.asKamf u.nh d hd8
      rw [← hamf] at this; exact this
    have hne' : n.amf.ncc ≠ u.current.ncc := by rw [h1]; exact hne
    refine ⟨?_, fun h => by simp [e] at h, fun _ => ?_⟩
    · simp [UeAs.handover, sourceDerive, e, hne', hs, hsync]
    · simp [UeAs.handover, sourceDerive, e, hne', hs, hsync]

theorem UeAs.handover_kamf (u : UeAs) (r : Fin 8) (k : Bool) (t : TargetCell) :
    (u.handover r k t).kamf = u.kamf ∧ (u.handover r k t).smcCount = u.smcCount := by
  unfold UeAs.handover; (split <;> try split) <;> exact ⟨rfl, rfl⟩

theorem UeAs.handover_asKamf (u : UeAs) (r : Fin 8) (t : TargetCell) :
    (u.handover r false t).asKamf = u.asKamf := by
  unfold UeAs.handover; simp; split <;> simp

theorem Chain.advance_one (k : Octets) (c : Chain) : c.advance k 1 = c.next k := rfl

theorem Chain.next_ncc (k : Octets) (c : Chain) : (c.next k).ncc = c.ncc + 1 := rfl

/-- The UE and the network stay in step over an Xn handover with path switch. -/
theorem sync_xnHandover (u : UeAs) (n : NetAs) (t : TargetCell) (h : Sync u n) :
    Sync (u.handover (n.xnHandover t).2.ncc (n.xnHandover t).2.keySetChange t)
      (n.xnHandover t).1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases h4 with ⟨a, b, pend, ⟨d, hd, hamf, hz⟩, hu, hp⟩ | ⟨a, pend, ask, hu, hamf⟩
  · have key := ue_agrees_normal u n t h3 b d hd hamf hu (fun e => (hz e).2) hp
    have hx : (n.xnHandover t).2 = ⟨(sourceDerive n.current n.unused t).ncc, false⟩ := by
      simp [NetAs.xnHandover, a]
    have hy : (n.xnHandover t).1 = n.pathSwitch (sourceDerive n.current n.unused t) := rfl
    rw [hx, hy]
    obtain ⟨k1, k2⟩ := UeAs.handover_kamf u (sourceDerive n.current n.unused t).ncc false t
    have k3 := UeAs.handover_asKamf u (sourceDerive n.current n.unused t).ncc t
    have hncc : (n.amf.next n.asKamf).ncc ≠ (sourceDerive n.current n.unused t).ncc := by
      rw [Chain.next_ncc]
      rcases hu with e | e
      · have := (hz e).2
        simp [sourceDerive, e, ← this]
        exact ncc_succ_ne _
      · simp [sourceDerive, e]
        exact ncc_succ_ne _
    by_cases hpd : n.pending = true
    · simp only [NetAs.pathSwitch, hpd, ite_true]
      exact ⟨by simp [k1, h1], by simp [k2, h2], key.1.trans rfl,
        Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · have hpd' : n.pending = false := by simpa using hpd
      simp only [NetAs.pathSwitch, hpd', Bool.false_eq_true, ite_false]
      refine ⟨by simp [k1, h1], by simp [k2, h2], key.1, Or.inl ⟨rfl, ?_, ?_, ⟨1, by omega, ?_, ?_⟩, ?_, ?_⟩⟩
      · simp [k3, b]
      · intro _; exact pend hpd'
      · rcases hu with e | e
        · have := (hz e).1
          have hn := key.2.1 e
          simp only [hn, Chain.advance_one, ← b, hamf, this]
          rfl
        · have hn := key.2.2 e
          simp only [hn, Chain.advance_one]
      · intro e; simp at e
      · exact Or.inr rfl
      · intro q hq
        simp at hq; subst hq; exact hncc
  · have hx : (n.xnHandover t).2 = ⟨0, true⟩ := by
      simp [NetAs.xnHandover, a, sourceDerive, hu, hamf, initialChain]
    have hy : (n.xnHandover t).1 = n.pathSwitch (sourceDerive n.current n.unused t) := rfl
    rw [hx, hy]
    simp only [NetAs.pathSwitch, pend, Bool.false_eq_true, ite_false]
    have hk : (kgnb u.kamf u.smcCount AccessType.threeGpp) = n.amf.key := by
      rw [h1, h2, hamf]; rfl
    have hn0 : n.amf.ncc = 0 := by rw [hamf]; rfl
    refine ⟨by simp [UeAs.handover, h1], by simp [UeAs.handover, h2], ?_,
      Or.inl ⟨rfl, ?_, fun _ => ask.symm, ⟨1, by omega, ?_, fun e => by simp at e⟩,
        Or.inr rfl, ?_⟩⟩
    · simp [UeAs.handover, sourceDerive, hu, hk, hn0]
    · simp [UeAs.handover, h1, ask]
    · simp [UeAs.handover, Chain.advance_one, ask, h1, h2, hamf, initialChain]
    · intro q hq
      simp at hq; subst hq
      simp [sourceDerive, hu, Chain.next_ncc, ncc_succ_ne]

/-- Events of the joint run. -/
inductive AsEvent where
  | handover (t : TargetCell)
  | newKamf (k : Octets) (c : UInt32)
  | rekey (t : TargetCell)
  deriving DecidableEq, Repr

/-- One step of both sides. A new K_AMF is not activated between the NSCI and the
first handover that uses it: the clause has no rule for two new K_AMF in a row
(finding F33501-K1). -/
def asStep (s : UeAs × NetAs) : AsEvent → UeAs × NetAs
  | .handover t =>
    let r := s.2.xnHandover t
    (s.1.handover r.2.ncc r.2.keySetChange t, r.1)
  | .newKamf k c => if s.2.nsci then s else (s.1.activateKamf k c, s.2.activateKamf k c)
  | .rekey t => (s.1.contextModification t, s.2.contextModification t)

theorem sync_asStep (s : UeAs × NetAs) (e : AsEvent) (h : Sync s.1 s.2) : Sync (asStep s e).1 (asStep s e).2 := by
  cases e with
  | handover t => exact sync_xnHandover s.1 s.2 t h
  | newKamf k c =>
    by_cases hn : s.2.nsci = true
    · simp [asStep, hn, h]
    · have hn' : s.2.nsci = false := by simpa using hn
      simpa [asStep, hn] using sync_activateKamf s.1 s.2 k c h hn'
  | rekey t => exact sync_contextModification s.1 s.2 t h

/-- Over any sequence of handovers, key changes and re-keyings the UE and the
network hold the same active K_gNB and NCC. -/
theorem sync_run (evs : List AsEvent) (k : Octets) (c : UInt32) :
    let r := evs.foldl asStep (UeAs.initial k c, NetAs.initial k c)
    Sync r.1 r.2 ∧ r.1.current = r.2.current := by
  have : ∀ (l : List AsEvent) (s : UeAs × NetAs), Sync s.1 s.2 →
      Sync (l.foldl asStep s).1 (l.foldl asStep s).2 := by
    intro l
    induction l with
    | nil => intro s h; exact h
    | cons e l ih => intro s h; exact ih _ (sync_asStep s e h)
  intro r
  have h := this evs (UeAs.initial k c, NetAs.initial k c) (sync_initial k c)
  exact ⟨h, h.2.2.1⟩

end FiveGLean.TS33501
