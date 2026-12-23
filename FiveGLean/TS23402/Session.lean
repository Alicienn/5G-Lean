/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23402.Pdn

/-!
# TS 23.402 clauses 4.12, 4.13, 6.4, 8.1 and 8.2: attach, handover and detach as one machine

The state of one UE in the EPC: its PDN connections at the PDN Gateway, the resources that
the access gateways hold for them and the access being prepared for a handover. Attach,
additional PDN connectivity, handover between accesses, PDN disconnection and detach are the
events of one state machine. The two tables are updated separately; the invariant `Inv` says
that they agree in every reachable state.

The message flows inside each procedure are not modelled here (see `Handover` and
`PathSwitch`): one event is one completed procedure.
-/

namespace FiveGLean.TS23402

open FiveGLean.Spec

/-- The state of one UE. -/
structure UeState where
  /-- The PDN connections, each on the access that carries its downlink. -/
  conns : List PdnConn
  /-- Resources held by access gateways, as (access, PDN connection identity). -/
  gateway : List (Access × Nat)
  /-- The target access of a handover in preparation. -/
  prepared : Option Access
  /-- The next PDN connection identity, also the activation order. -/
  next : Nat
  deriving DecidableEq, Repr

/-- A UE that is not attached. -/
def UeState.detached : UeState := ⟨[], [], none, 0⟩

/-- The completed procedures that change the state. -/
inductive UeEvent where
  /-- Attach (first connection) or UE requested connectivity to an additional PDN. -/
  | connect (apn : Apn) (pgw : PgwId) (access : Access) (address : String)
  /-- Attach and authentication in the target access, with Handover Indication. -/
  | prepare (target : Access)
  /-- Transfer of every PDN connection of an APN to the target access. -/
  | transfer (apn : Apn) (target : Access)
  /-- PDN disconnection of an APN. -/
  | disconnect (apn : Apn)
  /-- Detach from one access. -/
  | detach (access : Access)
  deriving DecidableEq, Repr

/-- A connection on access `a` can coexist with all those of `l`: any other one on the same
side (3GPP or non-3GPP) is on `a` itself. -/
def fitsAccess (l : List PdnConn) (a : Access) : Bool :=
  l.all fun d => d.access.is3gpp != a.is3gpp || d.access == a

/-- The UE can transfer to `t` if it is already connected there or has prepared it. -/
def targetReady (s : UeState) (t : Access) : Bool :=
  s.conns.any (·.access == t) || s.prepared == some t

/-- The transition function. An event that is not allowed leaves the state unchanged. -/
def UeState.step (s : UeState) : UeEvent → UeState
  | .connect apn pgw access address =>
    let c : PdnConn := ⟨s.next, apn, pgw, access, address, s.next⟩
    if admissible s.conns c && fitsAccess s.conns access then
      { s with conns := c :: s.conns, gateway := (access, s.next) :: s.gateway,
               next := s.next + 1 }
    else s
  | .prepare t => { s with prepared := some t }
  | .transfer apn t =>
    if targetReady s t && fitsAccess (s.conns.filter fun c => c.apn != apn) t then
      { s with conns := handoverApn s.conns apn t,
               gateway := (s.gateway.filter fun r => !((ofApn s.conns apn).any (·.ident == r.2)))
                 ++ (ofApn s.conns apn).map fun c => (t, c.ident) }
    else s
  | .disconnect apn =>
    { s with conns := s.conns.filter fun c => c.apn != apn,
             gateway := s.gateway.filter fun r => !((ofApn s.conns apn).any (·.ident == r.2)) }
  | .detach a =>
    { s with conns := s.conns.filter fun c => c.access != a,
             gateway := s.gateway.filter fun r => r.1 != a,
             prepared := if s.prepared = some a then none else s.prepared }

/-- Run a sequence of procedures. -/
def UeState.run (s : UeState) (l : List UeEvent) : UeState := l.foldl UeState.step s

/-! ## The invariant -/

/-- What holds in every reachable state. -/
structure Inv (s : UeState) : Prop where
  /-- The access gateways hold resources exactly for the existing connections. -/
  sync : ∀ a i, (a, i) ∈ s.gateway ↔ ∃ c ∈ s.conns, c.access = a ∧ c.ident = i
  /-- Connection identities are unique. -/
  unique : ∀ c ∈ s.conns, ∀ d ∈ s.conns, c.ident = d.ident → c = d
  /-- Identities still to be given are unused. -/
  fresh : ∀ c ∈ s.conns, c.ident < s.next
  /-- The connections of an APN share their access and PDN Gateway. -/
  apn : ApnConsistent s.conns
  /-- At most one 3GPP access and one non-3GPP access are in use. -/
  side : ∀ c ∈ s.conns, ∀ d ∈ s.conns, c.access.is3gpp = d.access.is3gpp → c.access = d.access

theorem Inv.detached : Inv UeState.detached := by
  constructor <;> simp [UeState.detached, ApnConsistent]

/-- Removing connections and their gateway resources together preserves the invariant. -/
theorem Inv.remove {s : UeState} (h : Inv s) (p : PdnConn → Bool) (q : Access × Nat → Bool)
    (prep : Option Access) (hq : ∀ c ∈ s.conns, q (c.access, c.ident) = p c) :
    Inv ⟨s.conns.filter p, s.gateway.filter q, prep, s.next⟩ := by
  refine ⟨fun a i => ?_, fun c hc d hd => ?_, fun c hc => ?_, fun c hc d hd => ?_,
    fun c hc d hd => ?_⟩
  · simp only [List.mem_filter, h.sync]
    constructor
    · rintro ⟨⟨c, hc, rfl, rfl⟩, hr⟩
      exact ⟨c, ⟨hc, (hq c hc).symm.trans hr⟩, rfl, rfl⟩
    · rintro ⟨c, ⟨hc, hp⟩, rfl, rfl⟩
      exact ⟨⟨c, hc, rfl, rfl⟩, (hq c hc).trans hp⟩
  · exact h.unique c (List.mem_filter.1 hc).1 d (List.mem_filter.1 hd).1
  · exact h.fresh c (List.mem_filter.1 hc).1
  · exact h.apn c (List.mem_filter.1 hc).1 d (List.mem_filter.1 hd).1
  · exact h.side c (List.mem_filter.1 hc).1 d (List.mem_filter.1 hd).1

/-- A connection identity belongs to the APN `a` exactly when its connection does. -/
theorem Inv.any_ofApn {s : UeState} (h : Inv s) (a : Apn) {c : PdnConn} (hc : c ∈ s.conns) :
    (ofApn s.conns a).any (·.ident == c.ident) = (c.apn == a) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨d, hd, hid⟩
    obtain ⟨hd, hda⟩ := List.mem_filter.1 hd
    have := h.unique d hd c hc (by simpa using hid)
    subst this
    simpa using hda
  · intro hca
    exact ⟨c, List.mem_filter.2 ⟨hc, by simpa using hca⟩, by simp⟩

/-- What a connection becomes when the APN `a` is transferred to `t`. -/
def moveTo (a : Apn) (t : Access) (c : PdnConn) : PdnConn :=
  if c.apn = a then { c with access := t } else c

theorem handoverApn_eq (l : List PdnConn) (a : Apn) (t : Access) :
    handoverApn l a t = l.map (moveTo a t) := rfl

@[simp] theorem moveTo_ident (a : Apn) (t : Access) (c : PdnConn) :
    (moveTo a t c).ident = c.ident := by
  unfold moveTo; split <;> rfl

@[simp] theorem moveTo_apn (a : Apn) (t : Access) (c : PdnConn) :
    (moveTo a t c).apn = c.apn := by
  unfold moveTo; split <;> rfl

@[simp] theorem moveTo_pgw (a : Apn) (t : Access) (c : PdnConn) :
    (moveTo a t c).pgw = c.pgw := by
  unfold moveTo; split <;> rfl

theorem moveTo_access (a : Apn) (t : Access) (c : PdnConn) :
    (moveTo a t c).access = if c.apn = a then t else c.access := by
  unfold moveTo; split <;> rfl

theorem Inv.transfer {s : UeState} (h : Inv s) (a : Apn) (t : Access)
    (hfit : fitsAccess (s.conns.filter fun c => c.apn != a) t = true) :
    Inv (⟨handoverApn s.conns a t,
      (s.gateway.filter fun r => !((ofApn s.conns a).any (·.ident == r.2)))
        ++ (ofApn s.conns a).map fun c => (t, c.ident), s.prepared, s.next⟩) := by
  have other : ∀ d ∈ s.conns, d.apn ≠ a → d.access.is3gpp = t.is3gpp → d.access = t := by
    intro d hd hne hs
    have := List.all_eq_true.1 hfit d (List.mem_filter.2 ⟨hd, by simpa using hne⟩)
    simpa [hs] using this
  refine ⟨fun x i => ?_, fun c hc d hd => ?_, fun c hc => ?_, fun c hc d hd => ?_,
    fun c hc d hd => ?_⟩
  · simp only [handoverApn_eq, List.mem_append, List.mem_filter, List.mem_map, h.sync]
    constructor
    · rintro (⟨⟨c, hc, rfl, rfl⟩, hr⟩ | ⟨c, hc, hr⟩)
      · have hne : c.apn ≠ a := by simpa [h.any_ofApn a hc] using hr
        exact ⟨moveTo a t c, ⟨c, hc, rfl⟩, by simp [moveTo_access, hne], by simp⟩
      · obtain ⟨hc, hca⟩ := List.mem_filter.1 hc
        cases hr
        have hca : c.apn = a := by simpa using hca
        exact ⟨moveTo a t c, ⟨c, hc, rfl⟩, by simp [moveTo_access, hca], by simp⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl, rfl⟩
      by_cases hca : c.apn = a
      · right
        exact ⟨c, List.mem_filter.2 ⟨hc, by simpa using hca⟩, by simp [moveTo_access, hca]⟩
      · left
        exact ⟨⟨c, hc, by simp [moveTo_access, hca], by simp⟩,
          by simpa [h.any_ofApn a hc] using hca⟩
  · rw [handoverApn_eq] at hc hd
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    intro hi
    rw [h.unique c' hc' d' hd' (by simpa using hi)]
  · rw [handoverApn_eq] at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    simpa using h.fresh c' hc'
  · rw [handoverApn_eq] at hc hd
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    simp only [moveTo_apn, moveTo_pgw, moveTo_access]
    intro heq
    have := h.apn c' hc' d' hd' heq
    refine ⟨?_, this.2⟩
    rw [heq, this.1]
  · rw [handoverApn_eq] at hc hd
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    simp only [moveTo_access]
    by_cases hc1 : c'.apn = a <;> by_cases hd1 : d'.apn = a <;> simp only [hc1, hd1, ite_true,
      ite_false]
    · exact fun _ => trivial
    · exact fun hs => (other d' hd' hd1 hs.symm).symm
    · exact fun hs => other c' hc' hc1 hs
    · exact h.side c' hc' d' hd'

/-- Every procedure preserves the invariant. -/
theorem Inv.step {s : UeState} (h : Inv s) (e : UeEvent) : Inv (s.step e) := by
  cases e with
  | connect apn pgw access address =>
    simp only [UeState.step]
    split
    case isFalse => exact h
    case isTrue hg =>
      rw [Bool.and_eq_true] at hg
      obtain ⟨hadm, hfit⟩ := hg
      have fit : ∀ d ∈ s.conns, d.access.is3gpp = access.is3gpp → d.access = access := by
        intro d hd hs
        have := List.all_eq_true.1 hfit d hd
        simpa [hs] using this
      refine ⟨fun x i => ?_, fun c hc d hd => ?_, fun c hc => ?_, ?_, fun c hc d hd => ?_⟩
      · simp only [List.mem_cons, Prod.mk.injEq, h.sync]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨c, hc, h1, h2⟩)
          · exact ⟨_, Or.inl rfl, rfl, rfl⟩
          · exact ⟨c, Or.inr hc, h1, h2⟩
        · rintro ⟨c, rfl | hc, h1, h2⟩
          · exact Or.inl ⟨h1.symm, h2.symm⟩
          · exact Or.inr ⟨c, hc, h1, h2⟩
      · rcases List.mem_cons.1 hc with rfl | hc' <;> rcases List.mem_cons.1 hd with rfl | hd'
        · exact fun _ => rfl
        · exact fun hi => absurd (h.fresh d hd') (by simp [← hi])
        · exact fun hi => absurd (h.fresh c hc') (by simp [hi])
        · exact h.unique c hc' d hd'
      · rcases List.mem_cons.1 hc with rfl | hc'
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (h.fresh c hc')
      · exact establish_consistent h.apn (c := ⟨s.next, apn, pgw, access, address, s.next⟩)
          (by simp [establish, hadm])
      · rcases List.mem_cons.1 hc with rfl | hc' <;> rcases List.mem_cons.1 hd with rfl | hd'
        · exact fun _ => rfl
        · exact fun hs => (fit d hd' hs.symm).symm
        · exact fun hs => fit c hc' hs
        · exact h.side c hc' d hd'
  | prepare t => exact ⟨h.sync, h.unique, h.fresh, h.apn, h.side⟩
  | transfer apn t =>
    simp only [UeState.step]
    split
    case isFalse => exact h
    case isTrue hg =>
      rw [Bool.and_eq_true] at hg
      exact h.transfer apn t hg.2
  | disconnect apn =>
    exact h.remove _ _ _ fun c hc => by simp [h.any_ofApn apn hc, bne]
  | detach a => exact h.remove _ _ _ fun _ _ => rfl

theorem Inv.run {s : UeState} (h : Inv s) (l : List UeEvent) : Inv (s.run l) := by
  induction l generalizing s with
  | nil => exact h
  | cons e rest ih => exact ih (h.step e)

/-! ## Properties of every reachable state -/

/-- No access gateway holds resources for a connection that does not exist. -/
theorem no_orphan_session (l : List UeEvent) (a : Access) (i : Nat)
    (h : (a, i) ∈ (UeState.detached.run l).gateway) :
    ∃ c ∈ (UeState.detached.run l).conns, c.access = a ∧ c.ident = i :=
  ((Inv.detached.run l).sync a i).1 h

/-- A PDN connection is never served by two access gateways. -/
theorem one_gateway_per_connection (l : List UeEvent) (a b : Access) (i : Nat)
    (ha : (a, i) ∈ (UeState.detached.run l).gateway)
    (hb : (b, i) ∈ (UeState.detached.run l).gateway) : a = b := by
  have h := Inv.detached.run l
  obtain ⟨c, hc, rfl, hci⟩ := (h.sync a i).1 ha
  obtain ⟨d, hd, rfl, hdi⟩ := (h.sync b i).1 hb
  rw [h.unique c hc d hd (hci.trans hdi.symm)]

/-- The UE never uses two 3GPP accesses or two non-3GPP accesses at once. -/
@[req "REQ-23402-4.12-004"]
theorem one_access_per_side (l : List UeEvent) :
    ∀ c ∈ (UeState.detached.run l).conns, ∀ d ∈ (UeState.detached.run l).conns,
      c.access.is3gpp = d.access.is3gpp → c.access = d.access :=
  (Inv.detached.run l).side

/-- All connections to one APN stay on one access and one PDN Gateway. -/
@[req "REQ-23402-4.12-001"]
theorem apn_stays_together (l : List UeEvent) : ApnConsistent (UeState.detached.run l).conns :=
  (Inv.detached.run l).apn

/-! ## Handover -/

/-- The preparation with Handover Indication switches nothing. -/
@[req "REQ-23402-8.2.1.1-011"]
theorem prepare_switches_nothing (s : UeState) (t : Access) :
    (s.step (.prepare t)).conns = s.conns ∧ (s.step (.prepare t)).gateway = s.gateway :=
  ⟨rfl, rfl⟩

/-- A UE already connected to the target transfers without a new preparation. -/
@[req "REQ-23402-8.2.1.1-001"]
theorem connected_target_ready (s : UeState) (c : PdnConn) (h : c ∈ s.conns) :
    targetReady s c.access = true := by
  simp only [targetReady, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨c, h, by simp⟩

/-- A UE connected only to the source access cannot transfer without preparing the target. -/
@[req "REQ-23402-8.2.1.1-002"]
theorem unprepared_target_refused (s : UeState) (a : Apn) (t : Access)
    (hc : ∀ c ∈ s.conns, c.access ≠ t) (hp : s.prepared ≠ some t) :
    s.step (.transfer a t) = s := by
  have : targetReady s t = false := by
    simp only [targetReady, Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq]
    exact ⟨hc, by simpa using hp⟩
  simp [UeState.step, this]

/-- After an accepted transfer, the gateway of the target is the only one that holds resources
for the connections of the APN: those of the source access are released. -/
@[req "REQ-23402-8.6.1.1-007" "REQ-23402-9.3.2-012"]
theorem transfer_releases_source {s : UeState} (h : Inv s) (a : Apn) (t x : Access)
    (ready : targetReady s t = true)
    (fits : fitsAccess (s.conns.filter fun c => c.apn != a) t = true)
    (c : PdnConn) (hc : c ∈ s.conns) (ha : c.apn = a) :
    (x, c.ident) ∈ (s.step (.transfer a t)).gateway ↔ x = t := by
  have hany : (ofApn s.conns a).any (·.ident == c.ident) = true := by
    simp [h.any_ofApn a hc, ha]
  simp only [UeState.step, ready, fits, Bool.and_self, ite_true, List.mem_append,
    List.mem_filter, hany, Bool.not_true, Bool.false_eq_true, and_false, false_or, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, rfl, _⟩
    rfl
  · rintro rfl
    exact ⟨c, List.mem_filter.2 ⟨hc, by simpa using ha⟩, rfl, rfl⟩

/-- A handover keeps the identity, the IP address and the PDN Gateway of every connection. -/
@[req "REQ-23402-6.3-010" "REQ-23402-7.3-006"]
theorem transfer_preserves_address (s : UeState) (a : Apn) (t : Access) :
    (s.step (.transfer a t)).conns.map (fun c => (c.ident, c.address, c.pgw)) =
      s.conns.map (fun c => (c.ident, c.address, c.pgw)) := by
  simp only [UeState.step]
  split
  · exact handover_keeps_address s.conns a t
  · rfl

/-! ## Detach -/

/-- Detaching from each access of a list removes exactly the connections on those accesses. -/
theorem run_detach_conns (s : UeState) (l : List Access) :
    (s.run (l.map .detach)).conns = s.conns.filter fun c => !l.contains c.access := by
  induction l generalizing s with
  | nil => exact (List.filter_eq_self.2 (by simp)).symm
  | cons a rest ih =>
    show ((s.step (.detach a)).run (rest.map .detach)).conns = _
    rw [ih]
    simp only [UeState.step, List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    simp only [List.contains_cons, Bool.not_or, bne, Bool.and_comm]

/-- A UE that powers off detaches on each access it is attached through, and then neither the
PDN Gateway nor any access gateway keeps anything for it. -/
@[req "REQ-23402-4.13-002"]
theorem power_off_clears {s : UeState} (h : Inv s) :
    (s.run ((s.conns.map (·.access)).map .detach)).conns = [] ∧
      (s.run ((s.conns.map (·.access)).map .detach)).gateway = [] := by
  have hc : (s.run ((s.conns.map (·.access)).map .detach)).conns = [] := by
    rw [run_detach_conns, List.filter_eq_nil_iff]
    intro c hc
    simp only [Bool.not_eq_true, Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_eq]
    exact List.mem_map_of_mem hc
  refine ⟨hc, List.eq_nil_iff_forall_not_mem.2 fun r hr => ?_⟩
  obtain ⟨c, hm, _⟩ := ((h.run _).sync r.1 r.2).1 hr
  rw [hc] at hm
  cases hm

/-! ## A scenario -/

/-- Attach over E-UTRAN with two APNs, then move one of them to an untrusted WLAN. -/
def offloadScenario : List UeEvent :=
  [.connect "internet" (.fqdn "pgw1") (.threeGpp .eutran) "10.0.0.1",
    .connect "ims" (.fqdn "pgw2") (.threeGpp .eutran) "10.0.1.1",
    .prepare .untrusted,
    .transfer "internet" .untrusted]

theorem offload_result :
    (UeState.detached.run offloadScenario).gateway =
      [(.threeGpp .eutran, 1), (.untrusted, 0)] := by decide

end FiveGLean.TS23402
