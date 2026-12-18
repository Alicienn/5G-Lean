/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.NodeInv
import FiveGLean.TS38413.Composition.Net

/-!
# The end-to-end invariant of the connected NG-RAN node and AMF

`NetInv` is an inductive invariant of `link kind cg ca`, for every link kind, every pair of
configurations and every schedule (environment inputs and ticks of both nodes, deliveries, losses).
-/

namespace FiveGLean.TS38413.Composition

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Iface

/-- The state of the NG-RAN node and the AMF connected by two channels. Peer `a` is the NG-RAN node,
peer `b` the AMF. -/
abbrev NgNet := Net GnbState AmfState NgMsg NgMsg

/-- Scheduling inputs of the connected machines. -/
abbrev NgNetInput := NetInput GnbEnv AmfEnv

/-- The end-to-end invariant. -/
structure NetInv (n : NgNet) : Prop where
  /-- The NG-RAN node and what it received. -/
  g : GInv n.a n.recvBA
  /-- The AMF, what it received and what it sent. -/
  a : AInv n.b n.recvAB n.sentBA
  /-- Messages in flight or delivered were sent (channel facts, for both link kinds). -/
  abSent : ∀ m ∈ n.ab, m ∈ n.sentAB
  recvABSent : ∀ m ∈ n.recvAB, m ∈ n.sentAB
  baSent : ∀ m ∈ n.ba, m ∈ n.sentBA
  recvBASent : ∀ m ∈ n.recvBA, m ∈ n.sentBA
  /-- The NG-RAN node sends a UE-associated message only after an NG SETUP RESPONSE was
  delivered to it. -/
  s4 : (∃ m ∈ n.sentAB, UeAssoc m) → ∃ r ∈ n.recvBA, IsSetupResp r

theorem NetInv.init (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) : NetInv (link kind cg ca).init :=
  { g := GInv.init, a := AInv.init, abSent := by simp [link, Machine.connect],
    recvABSent := by simp [link, Machine.connect], baSent := by simp [link, Machine.connect],
    recvBASent := by simp [link, Machine.connect], s4 := by simp [link, Machine.connect] }

theorem netInv_step (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n n' : NgNet}
    (h : NetInv n) (hs : StepRel kind (gnb cg) (amf ca) n n') : NetInv n' := by
  cases hs with
  | envA e =>
    obtain ⟨hg, hue⟩ := GInv.step cg h.g (fun m hm => hm) (.inr e) (by simp)
    refine ⟨hg, h.a, ?_, fun m hm => List.mem_append_left _ (h.recvABSent m hm), h.baSent,
      h.recvBASent, ?_⟩
    · intro m hm
      rcases List.mem_append.mp (show m ∈ n.ab ++ _ from hm) with hm | hm
      · exact List.mem_append_left _ (h.abSent m hm)
      · exact List.mem_append_right _ hm
    · rintro ⟨m, hm, hu⟩
      rcases List.mem_append.mp (show m ∈ n.sentAB ++ _ from hm) with hm | hm
      · exact h.s4 ⟨m, hm, hu⟩
      · exact hue ⟨m, hm, hu⟩
  | envB e =>
    have ha := AInv.step ca h.a (fun m hm => hm) (.inr e) (by simp)
    refine ⟨h.g, ha, h.abSent, h.recvABSent, ?_, fun m hm => List.mem_append_left _ (h.recvBASent m hm), h.s4⟩
    intro m hm
    rcases List.mem_append.mp (show m ∈ n.ba ++ _ from hm) with hm | hm
    · exact List.mem_append_left _ (h.baSent m hm)
    · exact List.mem_append_right _ hm
  | deliverAB x rest hx =>
    have hxs : x ∈ n.sentAB := h.abSent x (by rw [hx]; simp)
    have ha := AInv.step ca h.a (Rq' := n.recvAB ++ [x]) (fun m hm => List.mem_append_left _ hm)
      (.inl x) (by intro m hm; cases hm; simp)
    refine ⟨h.g, ha, ?_, ?_, ?_, fun m hm => List.mem_append_left _ (h.recvBASent m hm), h.s4⟩
    · intro m hm
      apply h.abSent
      rw [hx]
      exact List.mem_cons_of_mem _ hm
    · intro m hm
      rcases List.mem_append.mp (show m ∈ n.recvAB ++ [x] from hm) with hm | hm
      · exact h.recvABSent m hm
      · simp at hm; rw [hm]; exact hxs
    · intro m hm
      rcases List.mem_append.mp (show m ∈ n.ba ++ _ from hm) with hm | hm
      · exact List.mem_append_left _ (h.baSent m hm)
      · exact List.mem_append_right _ hm
  | deliverBA x rest hx =>
    have hxs : x ∈ n.sentBA := h.baSent x (by rw [hx]; simp)
    obtain ⟨hg, hue⟩ := GInv.step cg h.g (R' := n.recvBA ++ [x])
      (fun m hm => List.mem_append_left _ hm) (.inl x) (by intro m hm; cases hm; simp)
    refine ⟨hg, h.a, ?_, fun m hm => List.mem_append_left _ (h.recvABSent m hm), ?_, ?_, ?_⟩
    · intro m hm
      rcases List.mem_append.mp (show m ∈ n.ab ++ _ from hm) with hm | hm
      · exact List.mem_append_left _ (h.abSent m hm)
      · exact List.mem_append_right _ hm
    · intro m hm
      apply h.baSent
      rw [hx]
      exact List.mem_cons_of_mem _ hm
    · intro m hm
      rcases List.mem_append.mp (show m ∈ n.recvBA ++ [x] from hm) with hm | hm
      · exact h.recvBASent m hm
      · simp at hm; rw [hm]; exact hxs
    · rintro ⟨m, hm, hu⟩
      rcases List.mem_append.mp (show m ∈ n.sentAB ++ _ from hm) with hm | hm
      · obtain ⟨r, hr, hs⟩ := h.s4 ⟨m, hm, hu⟩
        exact ⟨r, List.mem_append_left _ hr, hs⟩
      · exact hue ⟨m, hm, hu⟩
  | same => exact h
  | loseAB hk =>
    exact ⟨h.g, h.a, fun m hm => h.abSent m (List.mem_of_mem_drop hm), h.recvABSent, h.baSent,
      h.recvBASent, h.s4⟩
  | loseBA hk =>
    exact ⟨h.g, h.a, h.abSent, h.recvABSent, fun m hm => h.baSent m (List.mem_of_mem_drop hm),
      h.recvBASent, h.s4⟩

/-- `NetInv` is stable under every input of the connected machines. -/
theorem netInv_stable (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) :
    (link kind cg ca).Stable NetInv :=
  fun n i h => netInv_step kind cg ca h (stepRel_connect kind (gnb cg) (amf ca) n i)

/-- `NetInv` is an inductive invariant of the relational view of the connected machines. -/
theorem netInv_inductive (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) :
    (link kind cg ca).toLTS.Inductive NetInv where
  init s hs := by
    have : s = (link kind cg ca).init := hs
    rw [this]; exact NetInv.init kind cg ca
  step := (netInv_stable kind cg ca).toLTS

/-- After any sequence of inputs (any schedule, any losses, any environment inputs and ticks of
both nodes), `NetInv` holds. -/
theorem netInv_run (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) (is : List NgNetInput) :
    NetInv ((link kind cg ca).run (link kind cg ca).init is).1 :=
  Machine.invariant (NetInv.init kind cg ca) (netInv_stable kind cg ca) is

/-- `NetInv` holds in every reachable state. -/
theorem netInv_reachable (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (h : (link kind cg ca).toLTS.Reachable n) : NetInv n :=
  (netInv_inductive kind cg ca).reachable h

end FiveGLean.TS38413.Composition
