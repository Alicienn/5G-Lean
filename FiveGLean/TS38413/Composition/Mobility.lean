/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.MobilityPeers


/-!
# End-to-end invariant of the connected NG-RAN node and AMF of the mobility group

`Inv A R g a sAB rAB sBA rBA` relates the NG-RAN node in state `g`, the AMF in state `a`, the
messages sent by the NG-RAN node (`sAB`) and received by the AMF (`rAB`), and those sent by the AMF
(`sBA`) and received by the NG-RAN node (`rBA`). It is an inductive invariant of
`mobLink kind cg ca A R P ord` for every link kind, every pair of configurations, every
order of simultaneous expiries and every schedule (`MobInv`, `mobInv_run`).
-/

namespace FiveGLean.TS38413.Composition.Mob

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Mobility

/-- The message is a request carrying the pair `(A, R)`. -/
def idsOf (A R : Nat) (m : NgMsg) : Bool := m.amfUeId == some A && m.ranUeId == some R

/-- A HANDOVER REQUIRED of the source connection. -/
def reqIds (A R : Nat) (m : NgMsg) : Bool := qReq m && idsOf A R m

/-- A HANDOVER CANCEL of the source connection. -/
def cancelIds (A R : Nat) (m : NgMsg) : Bool := qCancel m && idsOf A R m

theorem HasIds.unique {a r a' r' : Nat} {m : NgMsg} (h : HasIds a r m) (h' : HasIds a' r' m) :
    a = a' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  exact ⟨Option.some.inj (h1.symm.trans h1'), Option.some.inj (h2.symm.trans h2')⟩

/-- The invariant. -/
structure Inv (A R : Nat) (g : GnbState) (a : AmfState) (sAB rAB sBA rBA : List NgMsg) : Prop where
  ids : g.srcAmf = A ∧ g.srcRan = R ∧ a.amf = A ∧ a.ran = R
  recvAB : ∀ m ∈ rAB, m ∈ sAB
  recvBA : ∀ m ∈ rBA, m ∈ sBA
  /-- Messages of the source connection carry the pair `(A, R)`, in both directions. -/
  srcAB : ∀ m ∈ sAB, qSrc m = true → HasIds A R m
  srcBA : ∀ m ∈ sBA, pSrc m = true → HasIds A R m
  /-- The acknowledge and the notification of the target carry the pair of its prepared handover. -/
  ackNot : ∀ m ∈ sAB, (qAck m = true ∨ qNotify m = true) →
    ∃ x r f, g.tgt.prepared? = some (x, r, f) ∧ HasIds x r m
  /-- Downlink status transfers carry the pair the AMF has for the target. -/
  dl : ∀ m ∈ sBA, pDl m = true →
    ∃ x r, (a.tgt = .acked x r ∨ a.tgt = .notified x r) ∧ HasIds x r m
  /-- Agreement of the target pair: what the AMF has, the NG-RAN node has. -/
  agreeT : ∀ x r, (a.tgt = .acked x r ∨ a.tgt = .notified x r) →
    ∃ f, g.tgt.prepared? = some (x, r, f)
  psAck : ∀ m ∈ sBA, pPsAck m = true → ∃ x r, a.ps = .done x r ∧ HasIds x r m
  /-- Agreement of the path switch pair. -/
  agreeP : ∀ x r, g.ps = .done x r → a.ps = .done x r
  /-- The AMF UE NGAP ID of the target role comes from a delivered HANDOVER REQUEST. -/
  tgtProv : ∀ x, g.tgt.amf? = some x → ∃ h ∈ rBA, pHR h = true ∧ h.amfUeId = some x
  failProv : ∀ m ∈ sAB, qFail m = true → ∃ x, m.amfUeId = some x ∧
    ∃ h ∈ rBA, pHR h = true ∧ h.amfUeId = some x
  rep : ∀ m ∈ sAB, qRep m = true →
    ∃ x r f, (g.ps = .done x r ∨ g.tgt.prepared? = some (x, r, f)) ∧ HasIds x r m
  /-- Counts: answers never exceed the requests consumed (exactly once). -/
  c1 : cnt qResp sAB + gAlloc g.tgt ≤ cnt pHR rBA
  c2 : cnt pCmdPf sBA + aReq a.src ≤ cnt (reqIds A R) rAB
  c3 : cnt pCancelAck sBA ≤ cnt (cancelIds A R) rAB
  c4 : cnt pPsResp sBA + aSw a.ps ≤ cnt qPsReq rAB

theorem Inv.init (A R P : Nat) : Inv A R ({ srcAmf := A, srcRan := R } : GnbState)
    ({ amf := A, ran := R, pathAmf := P } : AmfState) [] [] [] [] where
  ids := ⟨rfl, rfl, rfl, rfl⟩
  recvAB := by simp
  recvBA := by simp
  srcAB := by simp
  srcBA := by simp
  ackNot := by simp
  dl := by simp
  agreeT := by intro x r h; rcases h with h | h <;> simp at h
  psAck := by simp
  agreeP := by intro x r h; simp at h
  tgtProv := by intro x h; simp [TgtSt.amf?] at h
  failProv := by simp
  rep := by simp
  c1 := by simp [gAlloc]
  c2 := by simp [cnt, aReq]
  c3 := by simp [cnt]
  c4 := by simp [cnt, aSw]

/-- One step of the NG-RAN node preserves the invariant. `rcv` is the message delivered to it
(empty for an input of the environment or a tick). -/
theorem Inv.gStep {A R : Nat} {g g' : GnbState} {a : AmfState} {sAB rAB sBA rBA ms : List NgMsg}
    {inm : Option NgMsg} (H : Inv A R g a sAB rAB sBA rBA) (f : GFacts g g' inm ms)
    (hx : ∀ m, inm = some m → m ∈ sBA) :
    Inv A R g' a (sAB ++ ms) rAB sBA (rBA ++ inm.toList) := by
  have hr : ∀ m ∈ rBA, m ∈ rBA ++ inm.toList := fun m hm => List.mem_append_left _ hm
  have hinm : ∀ m, inm = some m → m ∈ rBA ++ inm.toList := by
    intro m h; subst h; simp
  have hsA : ∀ m ∈ sAB, m ∈ sAB ++ ms := fun m hm => List.mem_append_left _ hm
  have hdHR : cnt pHR inm.toList = dHR inm := by
    cases inm <;> simp [cnt, dHR, ind, List.countP_cons]
  refine ⟨⟨f.ids.1.trans H.ids.1, f.ids.2.trans H.ids.2.1, H.ids.2.2⟩, ?_, ?_, ?_, H.srcBA, ?_, H.dl,
    ?_, H.psAck, ?_, ?_, ?_, ?_, ?_, H.c2, H.c3, H.c4⟩
  · intro m hm; exact hsA m (H.recvAB m hm)
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact H.recvBA m hm
    · cases hi : inm with
      | none => simp [hi] at hm
      | some x => simp [hi] at hm; subst hm; exact hx _ hi
  · intro m hm hq
    rcases List.mem_append.mp hm with hm | hm
    · exact H.srcAB m hm hq
    · have := f.src m hm hq
      rw [H.ids.1, H.ids.2.1] at this; exact this
  · intro m hm hq
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨x, r, f0, h1, h2⟩ := H.ackNot m hm hq
      obtain ⟨f', h3⟩ := f.tgtKeep x r f0 h1
      exact ⟨x, r, f', h3, h2⟩
    · exact f.ackNot m hm hq
  · intro x r h
    obtain ⟨f0, h1⟩ := H.agreeT x r h
    exact f.tgtKeep x r f0 h1
  · intro x r h
    rcases f.psNew x r h with h1 | ⟨m, hm, hq, hids⟩
    · exact H.agreeP x r h1
    · obtain ⟨x', r', h3, h4⟩ := H.psAck m (hx m hm) hq
      obtain ⟨e1, e2⟩ := HasIds.unique (show HasIds x r m from hids) h4
      rw [e1, e2]; exact h3
  · intro x h
    rcases f.tgtAmf x h with h1 | ⟨m, hm, hq, hid⟩
    · obtain ⟨h0, h0m, h0q, h0i⟩ := H.tgtProv x h1
      exact ⟨h0, hr h0 h0m, h0q, h0i⟩
    · exact ⟨m, hinm m hm, hq, hid⟩
  · intro m hm hq
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨x, h1, h0, h0m, h0q, h0i⟩ := H.failProv m hm hq
      exact ⟨x, h1, h0, hr h0 h0m, h0q, h0i⟩
    · obtain ⟨x, h1, h2 | ⟨m', hm', hq', hid⟩⟩ := f.fail m hm hq
      · obtain ⟨h0, h0m, h0q, h0i⟩ := H.tgtProv x h2
        exact ⟨x, h1, h0, hr h0 h0m, h0q, h0i⟩
      · exact ⟨x, h1, m', hinm m' hm', hq', hid⟩
  · intro m hm hq
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨x, r, f0, h1 | h1, h2⟩ := H.rep m hm hq
      · exact ⟨x, r, f0, Or.inl (f.psKeep x r h1), h2⟩
      · obtain ⟨f', h3⟩ := f.tgtKeep x r f0 h1
        exact ⟨x, r, f', Or.inr h3, h2⟩
    · exact f.rep m hm hq
  · have h1 := H.c1
    have h2 := f.c1
    simp only [cnt] at h1 h2 hdHR ⊢
    rw [List.countP_append, List.countP_append, hdHR]
    omega

/-- The message delivered to the AMF by an input, if any. -/
def rcvOf : NgMsg ⊕ AmfEnv → List NgMsg
  | .inl m => [m]
  | .inr _ => []

/-- One step of the AMF preserves the invariant. -/
theorem Inv.aStep {A R : Nat} {g : GnbState} {a a' : AmfState} {sAB rAB sBA rBA ms : List NgMsg}
    {x : NgMsg ⊕ AmfEnv} (H : Inv A R g a sAB rAB sBA rBA) (f : AFacts a a' x ms)
    (hx : ∀ m, x = .inl m → m ∈ sAB) :
    Inv A R g a' sAB (rAB ++ rcvOf x) (sBA ++ ms) rBA := by
  have hsB : ∀ m ∈ sBA, m ∈ sBA ++ ms := fun m hm => List.mem_append_left _ hm
  have hc : ∀ (P : NgMsg → Bool), (match x with | .inl m => ind (P m) | .inr _ => 0) =
      cnt P (rcvOf x) := by
    intro P; cases x <;> simp [rcvOf, cnt, ind, List.countP_cons]
  refine ⟨⟨H.ids.1, H.ids.2.1, f.ids.1.trans H.ids.2.2.1, f.ids.2.trans H.ids.2.2.2⟩, ?_,
    fun m hm => hsB m (H.recvBA m hm), H.srcAB, ?_, H.ackNot, ?_, ?_, ?_, ?_, H.tgtProv,
    H.failProv, H.rep, H.c1, ?_, ?_, ?_⟩
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact H.recvAB m hm
    · cases x with
      | inl m' => simp [rcvOf] at hm; subst hm; exact hx _ rfl
      | inr e => simp [rcvOf] at hm
  · intro m hm hq
    rcases List.mem_append.mp hm with hm | hm
    · exact H.srcBA m hm hq
    · have := f.src m hm hq
      rw [H.ids.2.2.1, H.ids.2.2.2] at this; exact this
  · intro m hm hq
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨y, r, h1, h2⟩ := H.dl m hm hq
      exact ⟨y, r, f.tgtKeep y r h1, h2⟩
    · obtain ⟨y, r, h1, h2⟩ := f.dl m hm hq
      exact ⟨y, r, f.tgtKeep y r h1, h2⟩
  · intro y r h
    rcases f.tgtNew y r h with h1 | ⟨m, hm, hq, hids⟩
    · exact H.agreeT y r h1
    · obtain ⟨y', r', f0, h3, h4⟩ := H.ackNot m (hx m hm) (Or.inl hq)
      obtain ⟨e1, e2⟩ := HasIds.unique (show HasIds y r m from hids) h4
      rw [e1, e2]; exact ⟨f0, h3⟩
  · intro m hm hq
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨y, r, h1, h2⟩ := H.psAck m hm hq
      exact ⟨y, r, f.psKeep y r h1, h2⟩
    · exact f.psAck m hm hq
  · intro y r h; exact f.psKeep y r (H.agreeP y r h)
  · have h1 := H.c2
    have h2 := f.c2
    simp only [cnt] at h1 ⊢
    cases x with
    | inl m =>
      dsimp only at h2; simp only [cnt] at h2
      have h3 : List.countP (reqIds A R) [m] = ind (qReq m && a.srcIds m) := by
        simp [reqIds, idsOf, AmfState.srcIds, H.ids.2.2.1, H.ids.2.2.2, ind, List.countP_cons]
      rw [List.countP_append, List.countP_append]
      simp only [rcvOf, h3]
      omega
    | inr e =>
      dsimp only at h2; simp only [cnt] at h2
      simp only [rcvOf, List.append_nil, List.countP_append]
      omega
  · have h1 := H.c3
    have h2 := f.c3
    simp only [cnt] at h1 ⊢
    cases x with
    | inl m =>
      dsimp only at h2; simp only [cnt] at h2
      have h3 : List.countP (cancelIds A R) [m] = ind (qCancel m && a.srcIds m) := by
        simp [cancelIds, idsOf, AmfState.srcIds, H.ids.2.2.1, H.ids.2.2.2, ind, List.countP_cons]
      rw [List.countP_append, List.countP_append]
      simp only [rcvOf, h3]
      omega
    | inr e =>
      dsimp only at h2; simp only [cnt] at h2
      simp only [rcvOf, List.append_nil, List.countP_append]
      omega
  · have h1 := H.c4
    have h2 := f.c4
    simp only [cnt] at h1 ⊢
    cases x with
    | inl m =>
      dsimp only at h2; simp only [cnt] at h2
      have h3 : List.countP qPsReq [m] = ind (qPsReq m) := by
        simp [ind, List.countP_cons]
      rw [List.countP_append, List.countP_append]
      simp only [rcvOf, h3]
      omega
    | inr e =>
      dsimp only at h2; simp only [cnt] at h2
      simp only [rcvOf, List.append_nil, List.countP_append]
      omega

/-- The invariant of the connected machines: `Inv` on the states and the logs, and the channel
facts (what is in flight was sent). -/
structure MobInv (A R : Nat) (n : MobNet) : Prop where
  inv : Inv A R n.a.st n.b n.sentAB n.recvAB n.sentBA n.recvBA
  abSent : ∀ m ∈ n.ab, m ∈ n.sentAB
  baSent : ∀ m ∈ n.ba, m ∈ n.sentBA

theorem MobInv.init (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer) :
    MobInv A R (mobLink kind cg ca A R P ord).init where
  inv := Inv.init A R P
  abSent := by simp [mobLink, Machine.connect]
  baSent := by simp [mobLink, Machine.connect]

theorem mobInv_step (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer)
    {n n' : MobNet} (h : MobInv A R n) (hs : StepRel kind (gPeer cg A R ord) (amf ca A R P) n n') :
    MobInv A R n' := by
  cases hs with
  | envA e =>
    have f := gPeer_facts cg A R ord n.a (.inr e)
    have := h.inv.gStep f (by intro m hm; cases hm)
    refine ⟨by simpa [inOf] using this, ?_, h.baSent⟩
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ (h.abSent m hm)
    · exact List.mem_append_right _ hm
  | envB e =>
    have f := aPeer_facts ca A R P n.b (.inr e)
    have := h.inv.aStep f (by intro m hm; cases hm)
    refine ⟨by simpa [rcvOf] using this, h.abSent, ?_⟩
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append_left _ (h.baSent m hm)
    · exact List.mem_append_right _ hm
  | deliverAB x rest hx =>
    have hxs : x ∈ n.sentAB := h.abSent x (by rw [hx]; simp)
    have f := aPeer_facts ca A R P n.b (.inl x)
    have := h.inv.aStep f (by intro m hm; cases hm; exact hxs)
    refine ⟨by simpa [rcvOf] using this, ?_, ?_⟩
    · intro m hm; apply h.abSent; rw [hx]; exact List.mem_cons_of_mem _ hm
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ (h.baSent m hm)
      · exact List.mem_append_right _ hm
  | deliverBA x rest hx =>
    have hxs : x ∈ n.sentBA := h.baSent x (by rw [hx]; simp)
    have f := gPeer_facts cg A R ord n.a (.inl x)
    have := h.inv.gStep f (by intro m hm; cases hm; exact hxs)
    refine ⟨by simpa [inOf] using this, ?_, ?_⟩
    · intro m hm
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append_left _ (h.abSent m hm)
      · exact List.mem_append_right _ hm
    · intro m hm; apply h.baSent; rw [hx]; exact List.mem_cons_of_mem _ hm
  | same => exact h
  | loseAB hk =>
    exact ⟨h.inv, fun m hm => h.abSent m (List.mem_of_mem_drop hm), h.baSent⟩
  | loseBA hk =>
    exact ⟨h.inv, h.abSent, fun m hm => h.baSent m (List.mem_of_mem_drop hm)⟩

/-- `MobInv` is stable under every scheduling input, for every link kind. -/
theorem mobInv_stable (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer) :
    (mobLink kind cg ca A R P ord).Stable (MobInv A R) :=
  fun n i h => mobInv_step kind cg ca A R P ord h (stepRel_connect kind _ _ n i)

/-- After every schedule (environment inputs and ticks of the NG-RAN node, environment inputs of
the AMF, deliveries, losses), `MobInv` holds. -/
theorem mobInv_run (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer)
    (is : List MobInput) :
    MobInv A R ((mobLink kind cg ca A R P ord).run (mobLink kind cg ca A R P ord).init is).1 :=
  Machine.invariant (MobInv.init kind cg ca A R P ord) (mobInv_stable kind cg ca A R P ord) is

theorem mobInv_reachable (kind : LinkKind) (cg ca : Cfg) (A R P : Nat) (ord : ExpiryOrder GTimer)
    {n : MobNet} (h : (mobLink kind cg ca A R P ord).toLTS.Reachable n) : MobInv A R n := by
  have : (mobLink kind cg ca A R P ord).toLTS.Inductive (MobInv A R) :=
    { init := fun s hs => by
        have : s = (mobLink kind cg ca A R P ord).init := hs
        rw [this]; exact MobInv.init kind cg ca A R P ord
      step := (mobInv_stable kind cg ca A R P ord).toLTS }
  exact this.reachable h

end FiveGLean.TS38413.Composition.Mob
