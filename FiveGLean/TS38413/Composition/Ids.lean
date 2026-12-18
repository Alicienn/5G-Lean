/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Composition.Invariant

/-!
# UE NGAP ID consistency (end to end)

Theorems about the NG-RAN node and the AMF connected by `link kind cg ca`, for every link kind,
every configuration and every sequence of inputs. Proved on the real machines.

* `ids_consistent`: on both sides, a local UE NGAP ID identifies at most one connection.
* `ids_pair_agreement`: for every connection of the NG-RAN node with both identifiers
  `(RAN UE NGAP ID r, AMF UE NGAP ID a)`, the AMF holds the matching connection, or, after it
  announced the pair in a DOWNLINK NAS TRANSPORT, it sent a message that releases connections (an NG
  SETUP RESPONSE that does not retain the UE contexts, an NG RESET, an ERROR INDICATION or an NG
  REMOVAL RESPONSE). The inductive invariant is `NetInv` (fields `g.prov` and `a.dl`).
* `ids_pair_agreement_reliable`: on a reliable link that releasing message is still in flight or was
  delivered.
-/

namespace FiveGLean.TS38413.Composition

open FiveGLean.Core FiveGLean.TS38413 FiveGLean.TS38413.Iface

/-- A local UE NGAP ID identifies at most one connection, at the NG-RAN node and at the AMF, and
the identifiers in the tables were all allocated (they are below the allocation counters). -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003" "REQ-38413-10.6-004" "REQ-38413-10.6-005"]
theorem ids_consistent (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) :
    Consistent n.a.conns ∧ Consistent n.b.conns ∧
      Fresh n.a.conns n.a.nextRan ∧ Fresh n.b.conns n.b.nextAmf :=
  let h := netInv_reachable kind cg ca hn
  ⟨h.g.cons, h.a.cons, h.g.fresh, h.a.fresh⟩

/-- Every complete connection of the NG-RAN node comes from a DOWNLINK NAS TRANSPORT that the AMF
sent and delivered, with exactly these identifiers. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003" "REQ-38413-10.6-004" "REQ-38413-10.6-005"]
theorem ids_pair_provenance (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) {r a : Nat}
    (hc : (⟨some r, some a⟩ : Conn) ∈ n.a.conns) :
    ∃ m ∈ n.recvBA, DlIds a r m ∧ m ∈ n.sentBA := by
  have h := netInv_reachable kind cg ca hn
  obtain ⟨m, hm, hd⟩ := h.g.prov _ hc r a rfl
  exact ⟨m, hm, hd, h.recvBASent m hm⟩

/-- UE NGAP ID pair consistency. For every connection `(r, a)` of the NG-RAN node, the AMF has the
connection `(a, r)`, or the AMF sent a DOWNLINK NAS TRANSPORT announcing `(a, r)` and later a message
that releases connections. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003" "REQ-38413-10.6-004" "REQ-38413-10.6-005"]
theorem ids_pair_agreement (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) {r a : Nat}
    (hc : (⟨some r, some a⟩ : Conn) ∈ n.a.conns) :
    (⟨some a, some r⟩ : Conn) ∈ n.b.conns ∨ RelAfter (DlIds a r) RelMsg n.sentBA := by
  have h := netInv_reachable kind cg ca hn
  obtain ⟨m, hm, hd⟩ := h.g.prov _ hc r a rfl
  exact h.a.dl a r ⟨m, h.recvBASent m hm, hd⟩

theorem relAfter_exists {P Q : NgMsg → Prop} {l : List NgMsg} (h : RelAfter P Q l) :
    (∃ x ∈ l, P x) ∧ ∃ y ∈ l, Q y := by
  induction l with
  | nil => exact h.elim
  | cons x xs ih =>
    rcases h with ⟨hp, y, hy, hq⟩ | h
    · exact ⟨⟨x, List.mem_cons_self .., hp⟩, y, List.mem_cons_of_mem _ hy, hq⟩
    · obtain ⟨⟨z, hz, hp⟩, ⟨y, hy, hq⟩⟩ := ih h
      exact ⟨⟨z, List.mem_cons_of_mem _ hz, hp⟩, y, List.mem_cons_of_mem _ hy, hq⟩

/-- As long as the AMF has sent no message that releases connections, the connections of the
NG-RAN node with both identifiers are exactly known to the AMF. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003" "REQ-38413-10.6-004" "REQ-38413-10.6-005"]
theorem ids_pair_agreement_no_release (kind : LinkKind) (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link kind cg ca).toLTS.Reachable n) (hnr : ∀ m ∈ n.sentBA, ¬ RelMsg m) {r a : Nat}
    (hc : (⟨some r, some a⟩ : Conn) ∈ n.a.conns) :
    (⟨some a, some r⟩ : Conn) ∈ n.b.conns := by
  rcases ids_pair_agreement kind cg ca hn hc with h | h
  · exact h
  · obtain ⟨_, y, hy, hq⟩ := relAfter_exists h
    exact absurd hq (hnr y hy)

/-- On a reliable link, if the AMF does not hold the connection `(a, r)` of the NG-RAN node, a
message that releases connections is in flight towards the NG-RAN node or was delivered to it. -/
@[req "REQ-38413-10.6-001" "REQ-38413-10.6-002" "REQ-38413-10.6-003" "REQ-38413-10.6-004" "REQ-38413-10.6-005"]
theorem ids_pair_agreement_reliable (cg : GnbCfg) (ca : AmfCfg) {n : NgNet}
    (hn : (link .reliable cg ca).toLTS.Reachable n) {r a : Nat}
    (hc : (⟨some r, some a⟩ : Conn) ∈ n.a.conns) (hmiss : (⟨some a, some r⟩ : Conn) ∉ n.b.conns) :
    ∃ m, (m ∈ n.ba ∨ m ∈ n.recvBA) ∧ RelMsg m := by
  have hind : (link .reliable cg ca).toLTS.Inductive Machine.ReliableInv :=
    { init := fun s hs => by
        have : s = (link .reliable cg ca).init := hs
        subst this; exact ⟨rfl, rfl⟩
      step := (Machine.reliableInv_stable (gnb cg) (amf ca)).toLTS }
  have hr : n.recvBA ++ n.ba = n.sentBA := (hind.reachable hn).2
  rcases ids_pair_agreement .reliable cg ca hn hc with h | h
  · exact absurd h hmiss
  · obtain ⟨_, y, hy, hq⟩ := relAfter_exists h
    rw [← hr] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact ⟨y, Or.inr hy, hq⟩
    · exact ⟨y, Or.inl hy, hq⟩

/-! ## Why the agreement is stated with a release message

The NG-RAN node can keep a connection that the AMF has released, even on a reliable link and with
nothing left in flight: the AMF releases all connections when it accepts an NG SETUP REQUEST that
does not ask to retain the UE contexts; if the NG-RAN node had a TNL restart (`tnlUp`) before the
NG SETUP RESPONSE arrived, it ignores that response (phase `down`) and keeps its connections; a later
NG Setup that asks to retain the UE contexts is then accepted by the AMF (which has nothing to
retain) and the NG-RAN node retains its stale connection. The release is announced by a message of
the AMF, which is what `ids_pair_agreement` records. The next UE-associated message on the stale
connection is answered by an ERROR INDICATION (clause 10.6). -/

namespace Witness

def gcfg : GnbCfg := {}
def acfg : AmfCfg := { plmns := [1], name := [65], plmnSupport := [1] }
def req (retain : Bool) : SetupReq :=
  { ranNodeId := .choice 0 .null, tacs := [100], plmns := [1], retain := retain }
def ue : InitialUeParams := { nas := .octets [1], uli := .null, rrcCause := 3 }

/-- Retained setup, one UE connection, a TNL restart, a non-retaining setup whose response is
ignored, a retaining setup. -/
def sched : List NetIn :=
  [.envA (.startSetup (req true))] ++ settle 2 ++
  [.envA (.initialUe ue), .deliverAB, .envB (.downlinkNas ⟨1, .octets [2], none, []⟩), .deliverBA,
   .envA .tnlUp, .envA (.startSetup (req false)), .deliverAB, .envA .tnlUp, .deliverBA,
   .envA (.startSetup (req true))] ++ settle 2

#guard
  let n := runNet gcfg acfg sched
  n.a.phase == .up && n.a.conns == [⟨some 1, some 1⟩] && n.b.conns == [] && n.ab == [] &&
    n.ba == []

end Witness

end FiveGLean.TS38413.Composition
