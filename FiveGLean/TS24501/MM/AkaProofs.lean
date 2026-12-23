/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Aka
import FiveGLean.TS24501.MM.Ident

/-!
# Properties of the 5G AKA and identification procedures

* `TimedMachine.stable_of_handle`: a property of the protocol state kept by
  every handler call holds in every reachable state of the executable machine.
* `Aka.onRequest_replay`: a retransmitted challenge (same RAND as the stored
  one) is answered with the stored RES*, without the USIM.
* `Aka.ue_failures_le_two`: without an emergency PDU session, the UE never has
  more than two consecutive failed challenges pending: the third makes it deem
  that the network failed the authentication check.
* `Aka.amf_retx_le_four`, `Ident.amf_retx_le_four`: a request is retransmitted
  at most four times (five transmissions), then the procedure is aborted.
* `Aka.amf_request_ksi`: every challenge the AMF sends carries an ngKSI that is
  neither the one of the initial NAS message nor the ngKSI of a context it
  stores. With `Aka.ksiInUse` this means a UE holding the same contexts never
  answers with cause #71 to a fresh challenge.
* `Aka.agreement`: when the USIM and the AUSF agree on a challenge, the UE
  answers with RES*, the AMF accepts it, and both store the same new partial
  native context.
* `Ident.suci_while_t3519`: while T3519 runs, every SUCI request gets the
  stored SUCI.
-/

namespace FiveGLean.Core.TimedMachine

variable {σ ι ο τ : Type} [DecidableEq τ] [Enum τ]

/-- A property of the protocol state preserved by the handler holds in every
state reached by the executable machine. -/
theorem stable_of_handle {m : TimedMachine σ ι ο τ} {P : σ → Prop}
    (h : ∀ tc s e, P s → P (m.handle tc s e).1) (ord : ExpiryOrder τ) :
    (m.toMachine ord).Stable (fun s => P s.st) := by
  intro s i hs
  cases i with
  | input i => exact h _ _ _ hs
  | tick =>
    exact handleExpiries_preserve (P := fun (s : TState σ τ) => P s.st)
      (fun s t hs => h _ _ _ hs) _ _ hs

theorem invariant_of_handle {m : TimedMachine σ ι ο τ} {P : σ → Prop}
    (h : ∀ tc s e, P s → P (m.handle tc s e).1) (h0 : P m.init) (ord : ExpiryOrder τ)
    (is : List (TInput ι)) : P ((m.toMachine ord).run (m.toMachine ord).init is).1.st :=
  Machine.invariant (P := fun (s : TState σ τ) => P s.st) h0 (stable_of_handle h ord) is

end FiveGLean.Core.TimedMachine

namespace FiveGLean.TS24501.MM.Aka

open FiveGLean.Core FiveGLean.TS24501.Security

/-- A challenge with the stored RAND is answered with the stored RES*, and the
UE state is unchanged. -/
theorem onRequest_replay {cfg : UeConfig} {tc : TCtx UeTimer} {u : UeMm} {a : UeAka}
    {c : Challenge} {res : Bytes} (hs : a.stored = some (c.rand, res)) :
    onRequest cfg tc u a c = ((u, a), [.stop .t3520], [.inl (.response res)]) := by
  simp [onRequest, hs]

theorem networkFailed_failures (cfg : UeConfig) (u : UeMm) (a : UeAka) :
    (networkFailed cfg u a).1.2.failures = 0 := rfl

theorem onRequest_failures {cfg : UeConfig} (he : cfg.emergency = false) (tc : TCtx UeTimer)
    (u : UeMm) (a : UeAka) (c : Challenge) (ha : a.failures ≤ 2) :
    (onRequest cfg tc u a c).1.2.failures ≤ 2 := by
  have hf : ∀ st, (onRequest.fresh cfg tc u a c st).1.2.failures ≤ 2 := by
    intro st
    unfold onRequest.fresh networkFailed
    split
    · simp
    · simp only [he, Bool.not_false, and_true]
      by_cases h3 : tc.timers.isRunning .t3520 = true <;>
        simp only [h3, Bool.false_eq_true, ↓reduceIte] <;> split <;> simp <;> omega
  unfold onRequest
  split
  · split
    · exact ha
    · exact hf _
  · exact hf _

/-- Without an emergency PDU session, at most two consecutive failed
challenges are pending in the UE. -/
theorem ue_failures_le_two {cfg : UeConfig} (he : cfg.emergency = false) (tc : TCtx UeTimer)
    (s : UeMm × UeAka) (e : TEvent (Dl ⊕ UeIn) UeTimer) (hs : s.2.failures ≤ 2) :
    (ueHandle cfg tc s e).1.2.failures ≤ 2 := by
  unfold ueHandle
  split
  · split
    · exact onRequest_failures he _ _ _ _ hs
    · exact hs
  · dsimp only
    split
    · exact hs
    · split
      · exact hs
      · exact hs
  · dsimp only
    split
    · simp
    · split
      · exact hs
      · exact hs
  · simp
  · exact hs
  · exact hs
  · exact hs
  · simp only [he]
    simp [networkFailed]
  · exact hs

theorem ue_failures_run {cfg : UeConfig} (he : cfg.emergency = false) (u0 : UeMm)
    (ord : ExpiryOrder UeTimer) (is : List (TInput (Dl ⊕ UeIn))) :
    (((ue cfg u0).toMachine ord).run ((ue cfg u0).toMachine ord).init is).1.st.2.failures ≤ 2 :=
  TimedMachine.invariant_of_handle (P := fun s => s.2.failures ≤ 2)
    (fun tc s e hs => ue_failures_le_two he tc s e hs) (by simp [ue]) ord is

/-- The AMF never has a challenge with more than four retransmissions. -/
theorem amf_retx_le_four (t3560 : Nat) (tc : TCtx Timer) (s : AmfAka) (e : TEvent (Ul ⊕ AmfIn) Timer)
    (hs : ∀ p, s.pending = some p → p.retx ≤ 4) :
    ∀ p, (amfHandle t3560 tc s e).1.pending = some p → p.retx ≤ 4 := by
  intro p hp
  unfold amfHandle at hp
  split at hp
  · split at hp
    · simp at hp; subst hp; simp
    · exact hs p hp
  · simp at hp
  · split at hp
    · simp at hp
    · exact hs p hp
  · split at hp
    · split at hp <;> exact hs p hp
    · exact hs p hp
  · split at hp
    · split at hp <;> exact hs p hp
    · exact hs p hp
  · split at hp
    · rename_i q hq
      split at hp
      · simp at hp; subst hp; simp; omega
      · simp at hp
    · exact hs p hp
  · split at hp
    · split at hp <;> simp at hp
    · exact hs p hp
  · split at hp
    · simp at hp
    · exact hs p hp

/-- Every challenge sent by the AMF carries an allowed ngKSI. -/
theorem amf_request_ksi {t3560 : Nat} {tc : TCtx Timer} {s : AmfAka} {k : Ksi} {v : Vector}
    {c : Challenge} (h : .inl (.request c) ∈ (amfHandle t3560 tc s (.input (.inr (.start k v)))).2.2) :
    c.ksi = k ∧ s.initialKsi ≠ some k ∧ ksiInUse s.store k = false := by
  simp only [amfHandle] at h
  split at h
  · rename_i hk
    simp at h; subst h
    simp only [ksiAllowed, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hk
    exact ⟨rfl, hk.1, hk.2⟩
  · simp at h

/-- The UE's store after a challenge that the USIM accepts. -/
theorem onRequest_ok {cfg : UeConfig} {tc : TCtx UeTimer} {u : UeMm} {a : UeAka} {c : Challenge}
    {res k : Bytes} (hs : a.stored = none) (hv : verify cfg (u.acc cfg.access).store c = .inl (res, k)) :
    let r := onRequest cfg tc u a c
    (r.1.1.acc cfg.access).store = (u.acc cfg.access).store.afterAuthentication c.ksi.value k ∧
      .inl (.response res) ∈ r.2.2 := by
  simp only [onRequest, hs, onRequest.fresh, hv]
  refine ⟨?_, by simp⟩
  simp [UeMm.modAcc, UeMm.acc_setAcc]

/-- The AMF's store after a correct RES*. -/
theorem amf_response_ok {t3560 : Nat} {tc : TCtx Timer} {s : AmfAka} {p : Pending}
    (hp : s.pending = some p) :
    let r := amfHandle t3560 tc s (.input (.inl (.response p.vector.xresStar)))
    r.1.store = s.store.afterAuthentication p.challenge.ksi.value p.vector.kamf ∧
      .inr (.success p.challenge.ksi) ∈ r.2.2 := by
  simp [amfHandle, hp]

/-- Agreement: if the AMF has a challenge pending that it sent with a vector of
the AUSF, the UE has no stored RAND, and the USIM's answer to the challenge is
the RES* and K_AMF of that vector, then the UE answers with RES*, and after the
AMF receives it both sides store the same new partial native context
(non-current until the security mode control procedure takes it into use). -/
theorem agreement {cfg : UeConfig} {tcU : TCtx UeTimer} {tcA : TCtx Timer} {t3560 : Nat}
    {u : UeMm} {a : UeAka} {s : AmfAka} {p : Pending} (hp : s.pending = some p)
    (hs : a.stored = none)
    (hv : verify cfg (u.acc cfg.access).store p.challenge = .inl (p.vector.xresStar, p.vector.kamf)) :
    let ru := onRequest cfg tcU u a p.challenge
    let ra := amfHandle t3560 tcA s (.input (.inl (.response p.vector.xresStar)))
    .inl (.response p.vector.xresStar) ∈ ru.2.2 ∧
      (ru.1.1.acc cfg.access).store.nonCurrent = ra.1.store.nonCurrent ∧
      ra.1.store.nonCurrent = some (SecCtx.partialNative p.challenge.ksi.value p.vector.kamf) := by
  obtain ⟨hu1, hu2⟩ := onRequest_ok (tc := tcU) hs hv
  obtain ⟨ha1, -⟩ := amf_response_ok (t3560 := t3560) (tc := tcA) hp
  refine ⟨hu2, ?_, ?_⟩
  · rw [hu1, ha1]; rfl
  · rw [ha1]; rfl

end FiveGLean.TS24501.MM.Aka

namespace FiveGLean.TS24501.MM.Ident

open FiveGLean.Core

/-- While T3519 runs, a SUCI request is answered with the stored SUCI. -/
theorem suci_while_t3519 {cfg : UeConfig} {tc : TCtx UeTimer} {s : UeIdent} {x : Bytes}
    (hs : s.storedSuci = some x) (ht : tc.timers.isRunning .t3519 = true) :
    ueHandle cfg tc s (.input (.inl (.request .suci))) = (s, [], [.inl (.response .suci (some x))]) := by
  simp [ueHandle, hs, ht]

/-- The AMF never has a request with more than four retransmissions. -/
theorem amf_retx_le_four (t3570 : Nat) (tc : TCtx Timer) (s : AmfIdent)
    (e : TEvent (Ul ⊕ AmfIn) Timer) (hs : ∀ t n, s.pending = some (t, n) → n ≤ 4) :
    ∀ t n, (amfHandle t3570 tc s e).1.pending = some (t, n) → n ≤ 4 := by
  intro t n hp
  unfold amfHandle at hp
  split at hp
  · simp at hp; omega
  · split at hp
    · simp at hp
    · exact hs t n hp
  · split at hp
    · split at hp
      · simp at hp; omega
      · simp at hp
    · exact hs t n hp
  · split at hp
    · simp at hp
    · exact hs t n hp
  all_goals (split at hp <;> (try split at hp) <;> (try split at hp) <;> first
    | exact hs t n hp | simp at hp)

end FiveGLean.TS24501.MM.Ident
