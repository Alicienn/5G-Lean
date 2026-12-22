/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# PDCP COUNT handover between NG-RAN nodes (TS 38.423 clauses 8.2.2, 8.2.10)

A COUNT is a hyper frame number and a PDCP sequence number of `len` bits. The SN STATUS
TRANSFER gives the target the next downlink COUNT to assign and the first uplink COUNT it may
deliver; the EARLY STATUS TRANSFER gives the COUNT of the first forwarded downlink SDU. The
theorems show that no downlink COUNT is used twice across the two nodes.
-/

namespace FiveGLean.TS38423.Status

/-- The COUNT value: HFN followed by the `len`-bit sequence number. -/
structure Count where
  hfn : Nat
  sn : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The integer value of a COUNT for a PDCP SN length of `len` bits. -/
def Count.val (len : Nat) (c : Count) : Nat := c.hfn * 2 ^ len + c.sn

/-- The COUNT of an integer value. -/
def Count.ofVal (len n : Nat) : Count := ⟨n / 2 ^ len, n % 2 ^ len⟩

theorem Count.val_ofVal (len n : Nat) : (Count.ofVal len n).val len = n := by
  simp [Count.val, Count.ofVal, Nat.div_add_mod' n (2 ^ len)]

/-- The COUNTs given to the downlink SDUs that had none when the handover started: the
target continues from the DL COUNT it received. -/
@[req "REQ-38423-8.2.2.2-008" "REQ-38423-9.2.1.14-001" "REQ-38423-9.2.1.14-002"]
def assignDl (len : Nat) (dl : Count) (pending : Nat) : List Count :=
  (List.range pending).map fun i => Count.ofVal len (dl.val len + i)

/-- The uplink SDUs the target may deliver: none below the UL COUNT. -/
@[req "REQ-38423-8.2.2.2-006"]
def deliverable (len : Nat) (ul : Count) (received : List Count) : List Count :=
  received.filter fun c => ul.val len ≤ c.val len

/-- In a DAPS handover the source may keep assigning SNs for the radio bearers not using
DAPS while the status transfer is under way: it then reports a DL COUNT above those. -/
@[req "REQ-38423-8.2.2.2-003"]
def reportedDl (len : Nat) (atStart : Count) (assignedSince : Nat) : Count :=
  Count.ofVal len (atStart.val len + assignedSince)

theorem assignDl_val (len : Nat) (dl : Count) (pending : Nat) :
    (assignDl len dl pending).map (Count.val len) =
      (List.range pending).map (dl.val len + ·) := by
  simp [assignDl, Count.val_ofVal, Function.comp_def]

/-- The target never assigns a COUNT below the DL COUNT, so none used by the source. -/
theorem assignDl_ge (len : Nat) (dl : Count) (pending : Nat) :
    ∀ c ∈ assignDl len dl pending, dl.val len ≤ c.val len := by
  intro c hc
  simp only [assignDl, List.mem_map, List.mem_range] at hc
  obtain ⟨i, -, rfl⟩ := hc
  rw [Count.val_ofVal]
  omega

/-- The target assigns pairwise different COUNTs. -/
theorem assignDl_nodup (len : Nat) (dl : Count) (pending : Nat) :
    ((assignDl len dl pending).map (Count.val len)).Nodup := by
  rw [assignDl_val]
  exact List.Pairwise.map _ (fun a b h => by omega) List.nodup_range

/-- What the source assigned before reporting the DL COUNT stays below what the target
assigns, DAPS or not. -/
theorem source_below_target (len : Nat) (atStart : Count) (since pending : Nat)
    (i : Nat) (hi : i < since) :
    ∀ c ∈ assignDl len (reportedDl len atStart since) pending,
      atStart.val len + i < c.val len := by
  intro c hc
  have := assignDl_ge len _ pending c hc
  simp only [reportedDl, Count.val_ofVal] at this
  omega

/-- Nothing below the UL COUNT is delivered, and everything else is kept. -/
theorem mem_deliverable (len : Nat) (ul c : Count) (l : List Count) :
    c ∈ deliverable len ul l ↔ c ∈ l ∧ ul.val len ≤ c.val len := by
  simp [deliverable]

/-! ## Early status transfer -/

/-- The content of an EARLY STATUS TRANSFER, per DRB identity. -/
structure EarlyStatus where
  firstDl : List (Nat × Count) := []
  discardDl : List (Nat × Count) := []
  deriving DecidableEq, Repr, Inhabited

/-- The COUNT of the `i`-th forwarded SDU: the first one is the FIRST DL COUNT. -/
@[req "REQ-38423-8.2.10.2-001"]
def forwardedCount (len : Nat) (first : Count) (i : Nat) : Count :=
  Count.ofVal len (first.val len + i)

/-- A node in the middle of a dual-connectivity handover (the source M-node, the M-node, the
source S-node) forwards the received values to the next node unchanged. -/
@[req "REQ-38423-8.2.10.2-002" "REQ-38423-8.2.10.2-003" "REQ-38423-8.2.10.2-004"]
def forwardEarly (s : EarlyStatus) : EarlyStatus := s

/-- After any number of intermediate nodes the values are those of the origin. -/
theorem forwardEarly_iterate (s : EarlyStatus) (n : Nat) : Nat.repeat forwardEarly n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Nat.repeat, ih, forwardEarly]

/-- The forwarded downlink SDUs below the DISCARD DL COUNT are discarded, for 12 and
18 bit sequence numbers alike. -/
@[req "REQ-38423-9.1.1.14-001" "REQ-38423-9.1.1.14-002"]
def keptAfterDiscard (len : Nat) (discard : Count) (sdus : List Count) : List Count :=
  sdus.filter fun c => discard.val len ≤ c.val len

theorem keptAfterDiscard_ge (len : Nat) (d : Count) (l : List Count) :
    ∀ c ∈ keptAfterDiscard len d l, d.val len ≤ c.val len := by
  intro c hc
  simp only [keptAfterDiscard, List.mem_filter, decide_eq_true_eq] at hc
  exact hc.2

theorem forwardedCount_zero (len : Nat) (first : Count) :
    (forwardedCount len first 0).val len = first.val len := by
  simp [forwardedCount, Count.val_ofVal]

/-- Forwarded SDUs have increasing COUNTs. -/
theorem forwardedCount_strictMono (len : Nat) (first : Count) {i j : Nat} (h : i < j) :
    (forwardedCount len first i).val len < (forwardedCount len first j).val len := by
  simp only [forwardedCount, Count.val_ofVal]
  omega

end FiveGLean.TS38423.Status
