/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.Security.Smc

/-!
# Agreement on the security context after security mode control (N3)

Theorem `smc_agreement`: in the system made of the AMF and the UE of
`Smc.lean`, connected over a reliable or a lossy link, both starting from the
same store of security contexts (for instance the partial native context of a
primary authentication), for every configuration, every order of simultaneous
expiries and every schedule (including every loss pattern): once the AMF has
completed the security mode control procedure, the UE and the AMF have the same
current 5G NAS security context, i.e. the same ngKSI, K_AMF and algorithms.

The proof needs no property of the cryptographic functions: it only uses that
messages are not forged (the link loses but does not invent messages) and that
the codec decodes what it encodes.
-/

namespace FiveGLean.TS24501.Security.Smc

open FiveGLean.Core FiveGLean.TS24501.Security

/-! ## Contexts up to their NAS COUNTs -/

abbrev Triple := Ksi × Bytes × Option Algs

/-- A store seen without its NAS COUNTs. -/
def tripleStore (st : Store) : Option Triple × Option Triple :=
  (st.current.map triple, st.nonCurrent.map triple)

/-- `Store.lookup` on a store seen without its NAS COUNTs. -/
def lookupT : Option Triple × Option Triple → Ksi → Option (Store.SmcTarget × Triple)
  | (cur, some n), k => if n.1 = k then some (.nonCurrent, n) else
      match cur with
      | some c => if c.1 = k then some (.current, c) else none
      | none => none
  | (some c, none), k => if c.1 = k then some (.current, c) else none
  | (none, none), _ => none

theorem lookup_map (st : Store) (k : Ksi) :
    (st.lookup k).map (fun p => (p.1, triple p.2)) = lookupT (tripleStore st) k := by
  obtain ⟨cur, nc⟩ := st
  rcases nc with _ | n <;> rcases cur with _ | c
  · rfl
  · by_cases h : c.ksi = k <;> simp [Store.lookup, lookupT, tripleStore, h, triple]
  · by_cases h : n.ksi = k <;> simp [Store.lookup, lookupT, tripleStore, h, triple]
  · by_cases h1 : n.ksi = k <;> by_cases h2 : c.ksi = k <;>
      simp [Store.lookup, lookupT, tripleStore, h1, h2, triple]

/-- The triple a command designates in a store. -/
def candT (lk : Bytes) (st : Store) (c : Command) : Option Triple :=
  if isNullLocal c then some (c.ksi, lk, some c.algs)
  else (lookupT (tripleStore st) c.ksi).map fun p => (p.2.1, p.2.2.1, some c.algs)

@[simp] theorem prepare_ksi (ctx : SecCtx) (c : Command) (fr : Bool) :
    (prepare ctx c fr).ksi = ctx.ksi := by unfold prepare; split <;> rfl
@[simp] theorem prepare_kamf (ctx : SecCtx) (c : Command) (fr : Bool) :
    (prepare ctx c fr).kamf = ctx.kamf := by unfold prepare; split <;> rfl
@[simp] theorem prepare_algs (ctx : SecCtx) (c : Command) (fr : Bool) :
    (prepare ctx c fr).algs = some c.algs := by unfold prepare; split <;> rfl

theorem triple_prepare (ctx : SecCtx) (c : Command) (fr : Bool) :
    triple (prepare ctx c fr) = (ctx.ksi, ctx.kamf, some c.algs) := by
  simp [triple]

theorem candidate_map (st : Store) (c : Command) (lk : Bytes) :
    (candidate st c lk).map (fun p => triple (prepare p.2.1 c p.2.2)) = candT lk st c := by
  unfold candidate candT
  split
  · simp [triple]
  · have := lookup_map st c.ksi
    cases h : st.lookup c.ksi with
    | none => rw [h] at this; simp at this; simp [← this]
    | some p =>
      rw [h] at this; simp at this; rw [← this]; simp [triple]

theorem lookup_spec {st : Store} {k : Ksi} {t : Store.SmcTarget} {c : SecCtx}
    (h : st.lookup k = some (t, c)) :
    c.ksi = k ∧ ((t = .nonCurrent ∧ st.nonCurrent = some c) ∨
      (t = .current ∧ st.current = some c ∧ ∀ n, st.nonCurrent = some n → n.ksi ≠ k)) := by
  obtain ⟨cur, nc⟩ := st
  rcases nc with _ | n <;> rcases cur with _ | c'
  · simp [Store.lookup] at h
  · by_cases h1 : c'.ksi = k <;> simp [Store.lookup, h1] at h
    obtain ⟨rfl, rfl⟩ := h; simp [h1]
  · by_cases h1 : n.ksi = k <;> simp [Store.lookup, h1] at h
    obtain ⟨rfl, rfl⟩ := h; simp [h1]
  · by_cases h1 : n.ksi = k
    · simp [Store.lookup, h1] at h; obtain ⟨rfl, rfl⟩ := h; simp [h1]
    · by_cases h2 : c'.ksi = k <;> simp [Store.lookup, h1, h2] at h
      obtain ⟨rfl, rfl⟩ := h; simp [h1, h2]

/-- What `candidate` returns. -/
theorem candidate_spec {st : Store} {c : Command} {lk : Bytes} {t ctx fr}
    (h : candidate st c lk = some (t, ctx, fr)) :
    (isNullLocal c = true ∧ t = none ∧ ctx.ksi = c.ksi ∧ ctx.kamf = lk) ∨
    (isNullLocal c = false ∧ ∃ t', t = some t' ∧ st.lookup c.ksi = some (t', ctx)) := by
  unfold candidate at h
  split at h
  · cases h; left; simp_all
  · rename_i hn
    split at h
    · rename_i t' c' hl
      cases h; right; exact ⟨by simpa using hn, t', rfl, hl⟩
    · cases h

theorem candidate_ksi {st : Store} {c : Command} {lk : Bytes} {t ctx fr}
    (h : candidate st c lk = some (t, ctx, fr)) : ctx.ksi = c.ksi := by
  rcases candidate_spec h with ⟨-, -, h, -⟩ | ⟨-, t', -, hl⟩
  · exact h
  · exact (lookup_spec hl).1

/-! ## Taking a context into use -/

/-- The slot a target designates is filled. -/
def SlotOk (st : Store) : Option Store.SmcTarget → Prop
  | some .nonCurrent => st.nonCurrent.isSome
  | some .current => st.current.isSome
  | none => True

theorem slotOk_of_tripleStore {st st' : Store} (h : tripleStore st = tripleStore st')
    {t : Option Store.SmcTarget} (hs : SlotOk st t) : SlotOk st' t := by
  simp only [tripleStore, Prod.mk.injEq] at h
  have e1 := congrArg Option.isSome h.1
  have e2 := congrArg Option.isSome h.2
  rw [Option.isSome_map, Option.isSome_map] at e1 e2
  rcases t with _ | _ | _ <;> simp only [SlotOk] at hs ⊢
  · rw [← e2]; exact hs
  · rw [← e1]; exact hs

theorem candidate_slotOk {st : Store} {c : Command} {lk : Bytes} {t ctx fr}
    (h : candidate st c lk = some (t, ctx, fr)) : SlotOk st t := by
  rcases candidate_spec h with ⟨-, rfl, -⟩ | ⟨-, t', rfl, hl⟩
  · trivial
  · rcases (lookup_spec hl).2 with ⟨rfl, hh⟩ | ⟨rfl, hh, -⟩ <;> simp only [SlotOk, hh, Option.isSome_some]

theorem install_current {st : Store} {t : Option Store.SmcTarget} {ctx : SecCtx}
    (hs : SlotOk st t) (ha : ctx.algs.isSome) (hn : t = none → ctx.algs = some Algs.null) :
    (install st t ctx).current = some ctx := by
  obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.mp ha
  unfold install
  rcases t with _ | _ | _
  · have := hn rfl
    obtain ⟨k, km, al, tx, rx, e⟩ := ctx
    simp_all [Store.takeNullContextIntoUse]
  · simp only [SlotOk] at hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    simp [ha', Store.takeIntoUse, hn]
  · simp only [SlotOk] at hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    simp [ha', Store.takeIntoUse, hn]

theorem isNullLocal_algs {c : Command} (h : isNullLocal c = true) : c.algs = Algs.null := by
  simp [isNullLocal] at h; exact h.2

/-- After taking into use the context a command designates, the command still
designates the same triple, which is now the current one. -/
theorem candT_install {st : Store} {c : Command} {lk : Bytes} {t ctx fr} {ctx' : SecCtx}
    (h : candidate st c lk = some (t, ctx, fr)) (h' : triple ctx' = triple (prepare ctx c fr)) :
    candT lk (install st t ctx') c = candT lk st c ∧
      (install st t ctx').current.map triple = candT lk st c := by
  have hm := candidate_map st c lk
  rw [h] at hm
  simp only [Option.map_some] at hm
  rw [triple_prepare] at h'
  simp only [triple, Prod.mk.injEq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  have hk := candidate_ksi h
  have hcur : (install st t ctx').current = some ctx' := by
    refine install_current (candidate_slotOk h) (by simp [h3]) ?_
    intro ht; rcases candidate_spec h with ⟨hn, -⟩ | ⟨-, t', rfl, -⟩
    · rw [h3, isNullLocal_algs hn]
    · cases ht
  refine ⟨?_, by rw [hcur, ← hm]; simp [triple, h1, h2, h3]⟩
  rw [← hm]
  rcases candidate_spec h with ⟨hn, rfl, -, hkm⟩ | ⟨hn, t', rfl, hl⟩
  · simp [candT, hn, triple, hk, hkm]
  · obtain ⟨-, hsl⟩ := lookup_spec hl
    obtain ⟨cur, nc⟩ := st
    rcases hsl with ⟨rfl, hnc⟩ | ⟨rfl, hcc, hne⟩
    · simp only at hnc; subst hnc
      simp [candT, hn, install, h3, Store.takeIntoUse, tripleStore, lookupT, triple, h1, h2, hk]
    · simp only at hcc hne; subst hcc
      rcases nc with _ | n
      · simp [candT, hn, install, h3, Store.takeIntoUse, tripleStore, lookupT, triple, h1, h2, hk]
      · have := hne n rfl
        simp [candT, hn, install, h3, Store.takeIntoUse, tripleStore, lookupT, triple, h1, h2, hk,
          this]

/-! ## Protection changes only the NAS COUNTs -/

theorem protect_triple {A : Algorithms} {ctx ctx' : SecCtx} {b : Fin 32} {d : Direction} {sht : Sht}
    {m : Bytes} {s : Sealed} (h : protect A ctx b d sht m = .ok s ctx') : triple ctx' = triple ctx := by
  unfold protect at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

theorem protect_sealed {A : Algorithms} {ctx ctx' : SecCtx} {b : Fin 32} {d : Direction} {sht : Sht}
    {m : Bytes} {s : Sealed} (h : protect A ctx b d sht m = .ok s ctx') :
    s.sht = sht ∧ (sht.ciphered = false → s.body = m) := by
  unfold protect at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; refine ⟨rfl, fun hc => ?_⟩; simp [hc]

theorem check_triple {A : Algorithms} {ctx ctx' : SecCtx} {b : Fin 32} {d : Direction} {g : Bool}
    {ch : Estimate} {s : Sealed} {m : Bytes} {e : NasCount}
    (h : check A ctx b d g ch s = .ok m e ctx') : triple ctx' = triple ctx := by
  unfold check at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl

theorem sendCommand_spec {cfg : Config} {c : Command} {ctx ctx' : SecCtx} {s : Sealed}
    (h : sendCommand cfg c ctx = some (s, ctx')) :
    s.sht = .integrityNew ∧ s.body = cfg.codec.enc (.command c) ∧ triple ctx' = triple ctx := by
  unfold sendCommand at h
  split at h
  · rename_i s0 c0 hp
    cases h
    obtain ⟨h1, h2⟩ := protect_sealed hp
    exact ⟨h1, h2 rfl, protect_triple hp⟩
  · cases h

theorem checkCurrent_tripleStore {A : Algorithms} {st st' : Store} {p : CheckParams} {d : Direction}
    {s : Sealed} {m : Bytes} (h : checkCurrent A st p d s = some (m, st')) :
    tripleStore st' = tripleStore st := by
  unfold checkCurrent at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · rename_i m0 e0 c' hck
      cases h
      simp [tripleStore, hc, check_triple hck]
    · cases h

theorem amfReceive_tripleStore (A : Algorithms) (cl : Bytes → MsgView) (p : CheckParams) (r : RxSide)
    (pdu : Pdu) : tripleStore (amfReceive A cl p r pdu).2.store = tripleStore r.store := by
  cases pdu with
  | plain m => simp only [amfReceive]; split <;> (try split) <;> rfl
  | sealed s =>
    simp only [amfReceive]
    split
    · rfl
    · split
      · rename_i m0 st' hc
        split
        · rfl
        · exact checkCurrent_tripleStore hc
      · split
        · rfl
        · split <;> rfl

theorem ueReceive_tripleStore (A : Algorithms) (cl : Bytes → MsgView) (p : CheckParams) (r : RxSide)
    (pdu : Pdu) : tripleStore (ueReceive A cl p r pdu).2.store = tripleStore r.store := by
  cases pdu with
  | plain m => simp only [ueReceive]; split <;> (try split) <;> rfl
  | sealed s =>
    simp only [ueReceive]
    split
    · rfl
    · split
      · rename_i m0 st' hc
        split
        · rfl
        · exact checkCurrent_tripleStore hc
      · split
        · rfl
        · split <;> rfl

theorem rejectPdu_spec (cfg : Config) (u : UeState) (cause : Nat) :
    tripleStore (rejectPdu cfg u cause).2 = tripleStore u.store ∧
      ∀ s, (rejectPdu cfg u cause).1 = .sealed s → s.sht.newContext = false := by
  unfold rejectPdu
  split
  · rename_i cur hcur
    generalize hsht : (if u.established then Sht.integrityCiphered else Sht.integrity) = sht
    have hsn : sht.newContext = false := by subst hsht; split <;> rfl
    cases hp : protect cfg.A cur cfg.bearer .uplink sht (cfg.codec.enc (.reject cause)) with
    | ok s0 cur' =>
      simp only [hp]
      refine ⟨by simp [tripleStore, hcur, protect_triple hp], ?_⟩
      intro s hs; cases hs; rw [(protect_sealed hp).1]; exact hsn
    | release => simp [hp]
  · exact ⟨rfl, by simp⟩

/-! ## AMF invariant -/

section Inv

variable (cfg : Config) (s0 : Store)

/-- The triple command `c` designates in the initial store. -/
def Tc (c : Command) : Option Triple := candT cfg.localKamf s0 c

/-- A message on the link from the AMF: the command `c`, integrity protected
with a new context and not ciphered. -/
def GoodCmd (c : Command) (x : Pdu) : Prop :=
  ∃ s, x = .sealed s ∧ s.sht = .integrityNew ∧ cfg.codec.dec s.body = some (.command c)

/-- Invariant of the AMF. -/
structure AmfInv (s : AmfState) : Prop where
  pre : s.cmd = none → tripleStore s.store = tripleStore s0 ∧ s.pending = none ∧ s.finished = false
  pend : ∀ p, s.pending = some p → ∃ c, s.cmd = some c ∧ some (triple p.ctx) = Tc cfg s0 c ∧
    SlotOk s.store p.target ∧ (p.target = none → p.ctx.algs = some Algs.null)
  fin : s.finished = true → ∃ c, s.cmd = some c ∧ s.store.current.map triple = Tc cfg s0 c ∧
    s.pending = none ∧ (Tc cfg s0 c).isSome

end Inv

theorem tripleStore_eq_slot {st st' : Store} (h : tripleStore st' = tripleStore st)
    {t : Option Store.SmcTarget} (hs : SlotOk st t) : SlotOk st' t :=
  slotOk_of_tripleStore h.symm hs

theorem abort_spec {cfg : Config} {s0 : Store} {s : AmfState} (h : AmfInv cfg s0 s) :
    AmfInv cfg s0 (abort s).1 ∧ peerMsgs (abort s).2.2 = [] ∧ (abort s).1.cmd = s.cmd ∧
      (abort s).1.finished = s.finished := by
  unfold abort
  split
  · rename_i p hp
    refine ⟨⟨fun hc => ?_, fun p' hp' => by simp at hp', fun hf => ?_⟩, rfl, rfl, rfl⟩
    · exact ⟨(h.pre hc).1, rfl, (h.pre hc).2.2⟩
    · obtain ⟨c, h1, h2, h3, h4⟩ := h.fin hf; simp_all
  · exact ⟨h, rfl, rfl, rfl⟩

/-- What one AMF step guarantees. `ueAcc` is the command the UE has accepted:
a SECURITY MODE COMPLETE can only arrive after the UE accepted the command. -/
def AmfStepOk (cfg : Config) (s0 : Store) (ueAcc : Option Command) (s s' : AmfState)
    (out : List (Pdu ⊕ AmfOut)) : Prop :=
  AmfInv cfg s0 s' ∧ (∀ x ∈ peerMsgs out, ∃ c, s'.cmd = some c ∧ GoodCmd cfg c x) ∧
    (∀ c, s.cmd = some c → s'.cmd = some c) ∧
    (s'.finished = true → s.finished = true ∨ ∃ c, ueAcc = some c ∧ s'.cmd = some c)

theorem stepOk_same {cfg : Config} {s0 : Store} {u : Option Command} {s : AmfState}
    (h : AmfInv cfg s0 s) : AmfStepOk cfg s0 u s s [] :=
  ⟨h, by simp [peerMsgs], fun _ h => h, fun h => Or.inl h⟩

theorem stepOk_abort {cfg : Config} {s0 : Store} {u : Option Command} {s : AmfState}
    (h : AmfInv cfg s0 s) : AmfStepOk cfg s0 u s (abort s).1 (abort s).2.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := abort_spec h
  refine ⟨h1, by simp [h2], fun c hc => by rw [h3]; exact hc, fun hf => Or.inl (by rw [← h4]; exact hf)⟩

theorem peerMsgs_single_inl (x : Pdu) : peerMsgs ([.inl x] : List (Pdu ⊕ AmfOut)) = [x] := rfl
theorem peerMsgs_single_inr (o : AmfOut) : peerMsgs ([.inr o] : List (Pdu ⊕ AmfOut)) = [] := rfl

/-- A resent command keeps the invariant. -/
theorem resend_ok {cfg : Config} {s0 : Store} {s : AmfState} {p : Pending} {c : Command}
    {sealed : Sealed} {ctx' : SecCtx} (hdec : ∀ m, cfg.codec.dec (cfg.codec.enc m) = some m)
    (h : AmfInv cfg s0 s) (hp : s.pending = some p) (hc : s.cmd = some c)
    (hs : sendCommand cfg c p.ctx = some (sealed, ctx')) (r : Nat) :
    AmfInv cfg s0 { s with pending := some { p with ctx := ctx', retx := r } } ∧
      GoodCmd cfg c (.sealed sealed) := by
  obtain ⟨h1, h2, h3⟩ := sendCommand_spec hs
  obtain ⟨c', hc', hT, hslot, hnull⟩ := h.pend p hp
  rw [hc] at hc'; cases hc'
  refine ⟨⟨fun hn => by simp [hc] at hn, fun p' hp' => ?_, fun hf => ?_⟩, ⟨sealed, rfl, h1, by rw [h2, hdec]⟩⟩
  · simp at hp'; subst hp'
    refine ⟨c, hc, by rw [h3]; exact hT, hslot, fun ht => ?_⟩
    have := hnull ht
    have e3 := congrArg (fun t => t.2.2) h3; simp [triple] at e3
    simp [e3, this]
  · obtain ⟨c2, h4, h5, h6, h7⟩ := h.fin hf; simp_all

theorem stepOk_noPeer {cfg : Config} {s0 : Store} {u : Option Command} {s : AmfState}
    (h : AmfInv cfg s0 s) (o : AmfOut) : AmfStepOk cfg s0 u s s [.inr o] :=
  ⟨h, by simp [peerMsgs], fun _ h => h, fun h => Or.inl h⟩

theorem candT_algs {lk : Bytes} {st : Store} {c : Command} {t : Triple}
    (h : candT lk st c = some t) : t.2.2 = some c.algs := by
  unfold candT at h
  split at h
  · cases h; rfl
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h; rfl

theorem candT_congr {lk : Bytes} {st st' : Store} (h : tripleStore st = tripleStore st') (c : Command) :
    candT lk st c = candT lk st' c := by simp [candT, h]

theorem amfOther_ok {cfg : Config} {s0 : Store} {u : Option Command} {s : AmfState} (pdu : Pdu)
    (h : AmfInv cfg s0 s) :
    AmfStepOk cfg s0 u s (amfHandle.amfOther cfg s pdu).1 (amfHandle.amfOther cfg s pdu).2.2 := by
  unfold amfHandle.amfOther
  split
  · rename_i b chk r hr
    have hts : tripleStore r.store = tripleStore s.store := by
      have := amfReceive_tripleStore cfg.A (amfClassify cfg.codec) cfg.amfCheck ⟨s.store, s.established⟩ pdu
      rw [hr] at this; exact this
    have hcur : r.store.current.map triple = s.store.current.map triple := by
      simp only [tripleStore, Prod.mk.injEq] at hts; exact hts.1
    split
    · rename_i cause p hp
      refine ⟨⟨fun hc => ?_, fun p' hp' => by simp at hp', fun hf => ?_⟩, by simp [peerMsgs],
        fun _ h => h, fun hf => Or.inl hf⟩
      · obtain ⟨_, h2, _⟩ := h.pre hc; simp_all
      · obtain ⟨_, _, _, h3, _⟩ := h.fin hf; simp_all
    · refine ⟨⟨fun hc => ?_, fun p' hp' => ?_, fun hf => ?_⟩, by simp [peerMsgs],
        fun _ h => h, fun hf => Or.inl hf⟩
      · obtain ⟨h1, h2, h3⟩ := h.pre hc; exact ⟨hts.trans h1, h2, h3⟩
      · obtain ⟨c, h1, h2, h3, h4⟩ := h.pend p' hp'
        exact ⟨c, h1, h2, tripleStore_eq_slot hts h3, h4⟩
      · obtain ⟨c, h1, h2, h3, h4⟩ := h.fin hf
        exact ⟨c, h1, hcur.trans h2, h3, h4⟩
  · exact stepOk_same h

/-- Sending the pending command again after a handover keeps the invariant. -/
theorem resend_step {cfg : Config} {s0 : Store} {u : Option Command} {s : AmfState}
    (hdec : ∀ m, cfg.codec.dec (cfg.codec.enc m) = some m) (h : AmfInv cfg s0 s) :
    AmfStepOk cfg s0 u s (amfHandle.resend cfg s).1 (amfHandle.resend cfg s).2.2 := by
  unfold amfHandle.resend
  split
  · rename_i p c hp hc
    split
    · rename_i sealed ctx' hs
      obtain ⟨h1, h2⟩ := resend_ok hdec h hp hc hs p.retx
      refine ⟨h1, ?_, fun c' hc' => hc', fun hf => ?_⟩
      · intro x hx; simp [peerMsgs] at hx; subst hx; exact ⟨c, hc, h2⟩
      · obtain ⟨c2, _, _, h6, _⟩ := h1.fin hf; simp at h6
    · exact stepOk_abort h
  · exact stepOk_same h

/-- One AMF event keeps the invariant. -/
theorem amf_step {cfg : Config} {s0 : Store} (hdec : ∀ m, cfg.codec.dec (cfg.codec.enc m) = some m)
    (u : Option Command) (tc : TCtx Timer) (s : AmfState) (e : TEvent (Pdu ⊕ AmfIn) Timer)
    (h : AmfInv cfg s0 s)
    (hacc : ∀ m, e = .input (.inl (.sealed m)) → m.sht = .integrityCipheredNew →
      ∀ c, s.cmd = some c → u = some c) :
    AmfStepOk cfg s0 u s (amfHandle cfg tc s e).1 (amfHandle cfg tc s e).2.2 := by
  cases e with
  | expiry t =>
    cases t
    simp only [amfHandle]
    split
    · rename_i p c hp hc
      split
      · split
        · rename_i sealed ctx' hs
          obtain ⟨h1, h2⟩ := resend_ok hdec h hp hc hs (p.retx + 1)
          refine ⟨h1, ?_, fun c' hc' => hc', fun hf => ?_⟩
          · intro x hx; simp [peerMsgs] at hx; subst hx; exact ⟨c, hc, h2⟩
          · obtain ⟨c2, _, _, h6, _⟩ := h1.fin hf; simp at h6
        · exact stepOk_abort h
      · exact stepOk_abort h
    · exact stepOk_same h
  | input i =>
    rcases i with pdu | inp
    · cases pdu with
      | plain b => exact amfOther_ok _ h
      | sealed m =>
        simp only [amfHandle]
        split
        · rename_i hsht
          split
          · rename_i p hp
            split
            · rename_i b e ctx' hck
              split
              · rename_i cont im hd
                obtain ⟨c, hc, hT, hslot, hnull⟩ := h.pend p hp
                have hu := hacc m rfl hsht c hc
                have htr := check_triple hck
                have hae : ctx'.algs = p.ctx.algs := by
                  simpa [triple] using congrArg (fun t => t.2.2) htr
                have hal : ctx'.algs.isSome := by
                  have := candT_algs hT.symm; simp [triple] at this; simp [hae, this]
                refine ⟨⟨fun hn => by simp_all, fun p' hp' => by simp at hp', fun _ => ?_⟩, by simp [peerMsgs],
                  fun c' hc' => hc', fun _ => Or.inr ⟨c, hu, hc⟩⟩
                refine ⟨c, hc, ?_, rfl, by rw [← hT]; rfl⟩
                simp only
                rw [install_current hslot hal (fun ht => by rw [hae]; exact hnull ht)]
                simp [htr, hT]
              · exact stepOk_same h
            · exact stepOk_same h
          · exact stepOk_same h
        · exact amfOther_ok _ h
    · cases inp with
      | start c =>
        simp only [amfHandle]
        split
        · exact stepOk_same h
        · rename_i hcn
          split
          · exact stepOk_noPeer h _
          · rename_i t ctx fr hcand
            split
            · rename_i sealed ctx' hs
              obtain ⟨h1, h2, h3⟩ := sendCommand_spec hs
              obtain ⟨hpre1, hpre2, hpre3⟩ := h.pre hcn
              have hm := candidate_map s.store c cfg.localKamf
              rw [hcand] at hm; simp only [Option.map_some] at hm
              refine ⟨⟨fun hn => by simp at hn, fun p' hp' => ?_, fun hf => by simp_all⟩, ?_,
                fun c' hc' => by simp_all, fun hf => by simp_all⟩
              · simp at hp'; subst hp'
                refine ⟨c, rfl, ?_, candidate_slotOk hcand, fun ht => ?_⟩
                · rw [h3, hm, Tc, candT_congr hpre1]
                · rcases candidate_spec hcand with ⟨hn, -⟩ | ⟨-, t', ht', -⟩
                  · have e3 := congrArg (fun t => t.2.2) h3
                    simp [triple] at e3; rw [e3, isNullLocal_algs hn]
                  · simp_all
              · intro x hx; simp [peerMsgs] at hx; subst hx
                exact ⟨c, rfl, sealed, rfl, h1, by rw [h2, hdec]⟩
            · exact stepOk_noPeer h _
      | lowerLayerFailure => exact stepOk_abort h
      | collision => exact stepOk_abort h
      | notDeliveredHandoverCompleted b =>
        simp only [amfHandle]
        split
        · exact resend_step hdec h
        · exact stepOk_same h
      | handoverFailure b =>
        simp only [amfHandle]
        split
        · exact resend_step hdec h
        · exact stepOk_same h

/-! ## UE invariant -/

/-- Invariant of the UE: before accepting, its store is the initial one up to
NAS COUNTs; after accepting `c`, `c` designates the triple it designates in the
initial store, and that triple is current. -/
def UeOk (cfg : Config) (s0 : Store) (u : UeState) : Prop :=
  (u.accepted = none → tripleStore u.store = tripleStore s0) ∧
    (∀ c, u.accepted = some c →
      candT cfg.localKamf u.store c = Tc cfg s0 c ∧ u.store.current.map triple = Tc cfg s0 c)

theorem peerMsgs_cons_inr {o : UeOut} {l : List (Pdu ⊕ UeOut)} :
    peerMsgs (.inr o :: l) = peerMsgs l := rfl
theorem peerMsgs_cons_inl {x : Pdu} {l : List (Pdu ⊕ UeOut)} :
    peerMsgs (.inl x :: l) = x :: peerMsgs l := rfl

/-- One SECURITY MODE COMMAND handled by the UE keeps the invariant; a
SECURITY MODE COMPLETE is sent only once the command is accepted. -/
theorem ueOnCommand_ok {cfg : Config} {s0 : Store} {u : UeState} {s : Sealed} {c : Command}
    (h : UeOk cfg s0 u) (hu : u.accepted = none ∨ u.accepted = some c) :
    UeOk cfg s0 (ueOnCommand cfg u s c).1 ∧
      ((ueOnCommand cfg u s c).1.accepted = u.accepted ∨
        (ueOnCommand cfg u s c).1.accepted = some c) ∧
      ∀ x ∈ peerMsgs (ueOnCommand cfg u s c).2, ∀ s', x = .sealed s' →
        s'.sht = .integrityCipheredNew → (ueOnCommand cfg u s c).1.accepted = some c := by
  have hrej : ∀ cause, UeOk cfg s0 { u with store := (rejectPdu cfg u cause).2 } ∧
      ∀ x ∈ peerMsgs [.inl (rejectPdu cfg u cause).1, .inr (UeOut.rejected cause)], ∀ s', x = .sealed s' →
        s'.sht = .integrityCipheredNew → False := by
    intro cause
    obtain ⟨h1, h2⟩ := rejectPdu_spec cfg u cause
    refine ⟨⟨fun hn => h1.trans (h.1 hn), fun c' hc' => ?_⟩, ?_⟩
    · obtain ⟨h3, h4⟩ := h.2 c' hc'
      refine ⟨(candT_congr h1 c').trans h3, ?_⟩
      have : (rejectPdu cfg u cause).2.current.map triple = u.store.current.map triple := by
        simp only [tripleStore, Prod.mk.injEq] at h1; exact h1.1
      exact this.trans h4
    · intro x hx s' hs' hsht
      simp [peerMsgs] at hx; subst hx
      have := h2 s' hs'; rw [hsht] at this; cases this
  have hrej' : ∀ cause, ∀ x ∈ peerMsgs [.inl (rejectPdu cfg u cause).1, .inr (UeOut.rejected cause)],
      ∀ s', x = .sealed s' → s'.sht = .integrityCipheredNew →
        ({ u with store := (rejectPdu cfg u cause).2 } : UeState).accepted = some c :=
    fun cause x hx s' h1 h2 => ((hrej cause).2 x hx s' h1 h2).elim
  unfold ueOnCommand
  split
  · exact ⟨(hrej _).1, Or.inl rfl, hrej' _⟩
  · split
    · exact ⟨(hrej _).1, Or.inl rfl, hrej' _⟩
    · split
      · exact ⟨(hrej _).1, Or.inl rfl, hrej' _⟩
      · rename_i t ctx fr hcand
        split
        · exact ⟨(hrej _).1, Or.inl rfl, hrej' _⟩
        · rename_i b e ctx1 hck
          split
          · rename_i s' ctx2 hp
            have htr : triple ctx2 = triple (prepare ctx c fr) :=
              (protect_triple hp).trans (check_triple hck)
            obtain ⟨hc1, hc2⟩ := candT_install hcand htr
            have hbase : candT cfg.localKamf u.store c = Tc cfg s0 c := by
              rcases hu with hn | hs
              · exact candT_congr (h.1 hn) c
              · exact (h.2 c hs).1
            refine ⟨⟨fun hn => by simp at hn, fun c' hc' => ?_⟩, Or.inr rfl, ?_⟩
            · simp at hc'; subst hc'
              exact ⟨hc1.trans hbase, hc2.trans hbase⟩
            · intro _ _ _ _ _; rfl
          · exact ⟨(hrej _).1, Or.inl rfl, hrej' _⟩

/-! ## Lifting to the timed AMF -/

theorem stepOk_trans {cfg : Config} {s0 : Store} {u : Option Command} {s₁ s₂ s₃ : AmfState}
    {o₁ o₂ : List (Pdu ⊕ AmfOut)} (h₁ : AmfStepOk cfg s0 u s₁ s₂ o₁) (h₂ : AmfStepOk cfg s0 u s₂ s₃ o₂) :
    AmfStepOk cfg s0 u s₁ s₃ (o₁ ++ o₂) := by
  refine ⟨h₂.1, ?_, fun c hc => h₂.2.2.1 c (h₁.2.2.1 c hc), fun hf => ?_⟩
  · intro x hx
    simp only [peerMsgs, List.filterMap_append, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨c, hc, hg⟩ := h₁.2.1 x hx; exact ⟨c, h₂.2.2.1 c hc, hg⟩
    · exact h₂.2.1 x hx
  · rcases h₂.2.2.2 hf with h | ⟨c, hu, hc⟩
    · rcases h₁.2.2.2 h with h' | ⟨c, hu, hc⟩
      · exact Or.inl h'
      · exact Or.inr ⟨c, hu, h₂.2.2.1 c hc⟩
    · exact Or.inr ⟨c, hu, hc⟩

theorem handleEvent_ok {cfg : Config} {s0 : Store} (hdec : ∀ m, cfg.codec.dec (cfg.codec.enc m) = some m)
    (u : Option Command) (st : Store) (s : TState AmfState Timer) (e : TEvent (Pdu ⊕ AmfIn) Timer)
    (h : AmfInv cfg s0 s.st)
    (hacc : ∀ m, e = .input (.inl (.sealed m)) → m.sht = .integrityCipheredNew →
      ∀ c, s.st.cmd = some c → u = some c) :
    AmfStepOk cfg s0 u s.st ((amf cfg st).handleEvent s e).1.st ((amf cfg st).handleEvent s e).2 :=
  amf_step hdec u ⟨s.timers, s.now⟩ s.st e h hacc

theorem handleExpiries_ok {cfg : Config} {s0 : Store} (hdec : ∀ m, cfg.codec.dec (cfg.codec.enc m) = some m)
    (u : Option Command) (st : Store) (ts : List Timer) :
    ∀ (cancelled : List Timer) (s : TState AmfState Timer), AmfInv cfg s0 s.st →
      AmfStepOk cfg s0 u s.st ((amf cfg st).handleExpiriesAux s cancelled ts).1.st
        ((amf cfg st).handleExpiriesAux s cancelled ts).2 := by
  induction ts with
  | nil => intro c s h; exact stepOk_same h
  | cons t ts ih =>
    intro c s h
    simp only [TimedMachine.handleExpiriesAux]
    split
    · exact ih c s h
    · have h1 := handleEvent_ok hdec u st s (.expiry t) h (by intro m hm; cases hm)
      exact stepOk_trans h1 (ih _ _ h1.1)

/-- One step of the connected AMF keeps its invariant. -/
theorem amfM_step {cfg : Config} {s0 : Store} (hdec : ∀ m, cfg.codec.dec (cfg.codec.enc m) = some m)
    (ord : ExpiryOrder Timer) (u : Option Command) (s : TState AmfState Timer) (i : Pdu ⊕ TInput AmfIn)
    (h : AmfInv cfg s0 s.st)
    (hacc : ∀ m, i = .inl (.sealed m) → m.sht = .integrityCipheredNew →
      ∀ c, s.st.cmd = some c → u = some c) :
    AmfStepOk cfg s0 u s.st ((((amf cfg s0).toMachine ord).comap amfInput).step s i).1.st
      ((((amf cfg s0).toMachine ord).comap amfInput).step s i).2 := by
  rcases i with x | (c | _)
  · exact handleEvent_ok hdec u s0 s _ h (by intro m hm; cases hm; exact hacc m rfl)
  · exact handleEvent_ok hdec u s0 s _ h (by intro m hm; cases hm)
  · exact handleExpiries_ok hdec u s0 _ [] _ h

/-! ## The connected system -/

/-- Invariant of the connected system. -/
structure NetInv (cfg : Config) (s0 : Store) (n : Net (TState AmfState Timer) UeState Pdu Pdu) : Prop where
  amf : AmfInv cfg s0 n.a.st
  ue : UeOk cfg s0 n.b
  ab : ∀ x ∈ n.ab, ∃ c, n.a.st.cmd = some c ∧ GoodCmd cfg c x
  ba : ∀ x ∈ n.ba, ∀ s, x = .sealed s → s.sht = .integrityCipheredNew → ∃ c, n.b.accepted = some c
  acc : ∀ c, n.b.accepted = some c → n.a.st.cmd = some c
  fin : n.a.st.finished = true → n.b.accepted = n.a.st.cmd

theorem netInv_init (cfg : Config) (ord : ExpiryOrder Timer) (kind : LinkKind) (s0 : Store)
    (u0 : UeState) (hu : tripleStore u0.store = tripleStore s0) (hn : u0.accepted = none) :
    NetInv cfg s0 (system cfg ord kind s0 u0).init := by
  refine ⟨⟨fun _ => ⟨rfl, rfl, rfl⟩, fun p hp => (by cases hp), fun hf => (by cases hf)⟩,
    ⟨fun _ => hu, fun c hc => by simp [system, Machine.connect, ue, hn] at hc⟩,
    by simp [system, Machine.connect], by simp [system, Machine.connect],
    fun c hc => by simp [system, Machine.connect, ue, hn] at hc, fun hf => by cases hf⟩

theorem net_step {cfg : Config} {s0 : Store} (hdec : ∀ m, cfg.codec.dec (cfg.codec.enc m) = some m)
    (ord : ExpiryOrder Timer) (kind : LinkKind) (u0 : UeState) :
    (system cfg ord kind s0 u0).Stable (NetInv cfg s0) := by
  intro n i h
  cases i with
  | envA i =>
    have hs := amfM_step hdec ord n.b.accepted n.a (.inr i) h.amf (by intro m hm; cases hm)
    obtain ⟨h1, h2, h3, h4⟩ := hs
    simp only [Machine.comap] at h1 h2 h3 h4
    refine ⟨h1, h.ue, ?_, h.ba, fun c hc => h3 c (h.acc c hc), fun hf => ?_⟩
    · intro x hx
      simp only [system, Machine.connect, Machine.comap, List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨c, hc, hg⟩ := h.ab x hx; exact ⟨c, h3 c hc, hg⟩
      · exact h2 x hx
    · simp only [system, Machine.connect, Machine.comap] at hf ⊢
      rcases h4 hf with hf' | ⟨c, hu, hc⟩
      · rw [h.fin hf']
        cases hcmd : n.a.st.cmd with
        | none => have := (h.amf.pre hcmd).2.2; simp_all
        | some c => exact (h3 c hcmd).symm
      · rw [hu, hc]
  | envB e => exact nomatch e
  | deliverAB =>
    simp only [system, Machine.connect]
    split
    · exact h
    · rename_i x rest hab
      have hx : x ∈ n.ab := by rw [hab]; exact List.mem_cons_self ..
      obtain ⟨c, hc, hg⟩ := h.ab x hx
      obtain ⟨sx, rfl, hs1, hs2⟩ := hg
      have hstep : (ue cfg u0).step n.b (.inl (.sealed sx)) = ueOnCommand cfg n.b sx c := by
        simp [ue, hs1, hs2]
      have hu : n.b.accepted = none ∨ n.b.accepted = some c := by
        cases hacc : n.b.accepted with
        | none => exact Or.inl rfl
        | some c' => have := h.acc c' hacc; rw [hc] at this; cases this; exact Or.inr rfl
      obtain ⟨u1, u2, u3⟩ := ueOnCommand_ok (s := sx) h.ue hu
      rw [hstep]
      refine ⟨h.amf, u1, ?_, ?_, ?_, ?_⟩
      · intro y hy; exact h.ab y (by rw [hab]; exact List.mem_cons_of_mem _ hy)
      · intro y hy s hs hsht
        simp only [List.mem_append] at hy
        rcases hy with hy | hy
        · obtain ⟨c', hc'⟩ := h.ba y hy s hs hsht
          rcases u2 with e | e
          · exact ⟨c', by rw [e]; exact hc'⟩
          · exact ⟨c, e⟩
        · exact ⟨c, u3 y hy s hs hsht⟩
      · intro c' hc'
        rcases u2 with e | e
        · exact h.acc c' (by rw [← e]; exact hc')
        · rw [e] at hc'; cases hc'; exact hc
      · intro hf
        have := h.fin hf
        rcases u2 with e | e
        · rw [e]; exact this
        · rw [e, hc]
  | deliverBA =>
    simp only [system, Machine.connect, Machine.comap]
    split
    · exact h
    · rename_i y rest hba
      have hy : y ∈ n.ba := by rw [hba]; exact List.mem_cons_self ..
      have hs := amfM_step hdec ord n.b.accepted n.a (.inl y) h.amf (by
        intro m hm hsht c hc
        injection hm with hm; subst hm
        obtain ⟨c', hc'⟩ := h.ba _ hy m rfl hsht
        have := h.acc c' hc'; rw [hc] at this; cases this; exact hc')
      obtain ⟨h1, h2, h3, h4⟩ := hs
      simp only [Machine.comap] at h1 h2 h3 h4
      refine ⟨h1, h.ue, ?_, ?_, fun c hc => h3 c (h.acc c hc), fun hf => ?_⟩
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨c, hc, hg⟩ := h.ab x hx; exact ⟨c, h3 c hc, hg⟩
        · exact h2 x hx
      · intro x hx; exact h.ba x (by rw [hba]; exact List.mem_cons_of_mem _ hx)
      · rcases h4 hf with hf' | ⟨c, hu, hc⟩
        · rw [h.fin hf']
          cases hcmd : n.a.st.cmd with
          | none => have := (h.amf.pre hcmd).2.2; simp_all
          | some c => exact (h3 c hcmd).symm
        · rw [hu, hc]
  | loseAB =>
    simp only [system, Machine.connect]
    split
    · exact h
    · exact ⟨h.amf, h.ue, fun x hx => h.ab x (List.mem_of_mem_drop hx), h.ba, h.acc, h.fin⟩
  | loseBA =>
    simp only [system, Machine.connect]
    split
    · exact h
    · exact ⟨h.amf, h.ue, h.ab, fun x hx => h.ba x (List.mem_of_mem_drop hx), h.acc, h.fin⟩

/-- **Agreement after security mode control.** For every configuration (in
particular every algorithm, timer value and receiver choice), every order of
simultaneous expiries, a reliable or a lossy link, and every schedule of
inputs, deliveries and losses: if the UE starts with the same security contexts
as the AMF (up to NAS COUNTs) and the AMF has completed the security mode control
procedure, then both have a current 5G NAS security context, with the same
ngKSI, the same K_AMF and the same algorithms. -/
theorem smc_agreement (cfg : Config) (hdec : ∀ m, cfg.codec.dec (cfg.codec.enc m) = some m)
    (ord : ExpiryOrder Timer) (kind : LinkKind) (s0 : Store) (u0 : UeState)
    (hu : tripleStore u0.store = tripleStore s0) (hn : u0.accepted = none)
    (is : List (NetInput (TInput AmfIn) Empty))
    (hf : ((system cfg ord kind s0 u0).run (system cfg ord kind s0 u0).init is).1.a.st.finished = true) :
    let n := ((system cfg ord kind s0 u0).run (system cfg ord kind s0 u0).init is).1
    n.a.st.store.current.isSome ∧ n.a.st.store.current.map triple = n.b.store.current.map triple := by
  intro n
  have h : NetInv cfg s0 n :=
    Machine.invariant (netInv_init cfg ord kind s0 u0 hu hn) (net_step hdec ord kind u0) is
  obtain ⟨c, hc, h1, -, h3⟩ := h.amf.fin hf
  have hacc := h.fin hf
  rw [hc] at hacc
  obtain ⟨-, h4⟩ := h.ue.2 c hacc
  refine ⟨?_, h1.trans h4.symm⟩
  have := congrArg Option.isSome h1
  rw [Option.isSome_map] at this
  rw [this]; exact h3

/-- An initial NAS message sent without a valid 5G NAS security context is included
entirely in the NAS message container IE of the SECURITY MODE COMPLETE message. -/
@[req "REQ-24501-5.5.1.2.2-092"]
theorem completeMsg_entire_initial_message (u : UeState) (c : Command) (m : Bytes)
    (h : u.initialMsg = some (m, true)) :
    completeMsg u c = .complete (some m) (if c.imeisvRequested then some u.imeisv else none) := by
  simp [completeMsg, h]

end FiveGLean.TS24501.Security.Smc
