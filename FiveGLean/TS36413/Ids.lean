/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Basic

/-!
# Allocation of UE S1AP IDs

Each node allocates its own UE S1AP ID and it is unique among the UE-associated logical
S1-connections of that node.
-/

namespace FiveGLean.TS36413

/-- An identifier not in use: one more than the largest in use. -/
def freshId (used : List Nat) : Nat := used.foldr max 0 + 1

theorem le_foldr_max (l : List Nat) (a : Nat) (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with h | h
    · omega
    · have := ih h
      omega

theorem freshId_unused (used : List Nat) : freshId used ∉ used := by
  intro h
  have := le_foldr_max used _ h
  unfold freshId at this
  omega

/-- The MME's view of a UE-associated logical S1-connection: its MME UE S1AP ID and, once
known, the eNB UE S1AP ID. -/
structure MmeAssoc where
  mmeId : Nat
  enbId : Option Nat
  deriving DecidableEq, Repr

/-- Messages of the MME that can establish the association: when none exists the MME
allocates a unique MME UE S1AP ID and includes it, and the eNB establishes the connection on
reception (DOWNLINK NAS TRANSPORT, UE RADIO CAPABILITY MATCH REQUEST, CONNECTION ESTABLISHMENT
INDICATION, DOWNLINK UE ASSOCIATED transfers). -/
@[req "REQ-36413-8.3.5.2-001" "REQ-36413-8.3.9.2-001"
  "REQ-36413-8.6.2.2-001" "REQ-36413-8.6.2.2-002"]
def mmeEstablish (assocs : List MmeAssoc) (existing : Option MmeAssoc) : MmeAssoc × List MmeAssoc :=
  match existing with
  | some a => (a, assocs)
  | none =>
    let a : MmeAssoc := { mmeId := freshId (assocs.map (·.mmeId)), enbId := none }
    (a, assocs ++ [a])

theorem mmeEstablish_unique (assocs : List MmeAssoc) (h : (assocs.map (·.mmeId)).Nodup) :
    ((mmeEstablish assocs none).2.map (·.mmeId)).Nodup := by
  simp only [mmeEstablish, List.map_append, List.map_cons, List.map_nil]
  rw [List.nodup_append]
  refine ⟨h, by simp, ?_⟩
  intro a ha b hb hab
  simp only [List.mem_singleton] at hb
  exact freshId_unused _ (hb ▸ hab ▸ ha)

/-- The eNB allocates a unique eNB UE S1AP ID and includes it (INITIAL UE MESSAGE, eNB CP
RELOCATION INDICATION). -/
@[req "REQ-36413-8.6.2.1-002" "REQ-36413-8.3.12.2-001"]
def enbAllocate (used : List Nat) : Nat := freshId used

theorem enbAllocate_nodup (used : List Nat) (h : used.Nodup) : (enbAllocate used :: used).Nodup :=
  List.nodup_cons.mpr ⟨freshId_unused used, h⟩

end FiveGLean.TS36413
