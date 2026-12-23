/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38473.Base

/-!
# RRC message transfer (TS 38.473 clause 8.4)

The UE-associated logical F1 connections of the gNB-DU as they are opened and updated by the
RRC message transfer messages: the first uplink RRC message, the downlink transfer (with a
new gNB-CU UE F1AP ID, or the old gNB-DU UE F1AP ID of a re-establishment), the uplink
transfer and the delivery report.
-/

namespace FiveGLean.TS38473.Rrc

/-- A logical connection as known to the gNB-DU. -/
structure Assoc where
  du : Nat
  cu : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

abbrev State := List Assoc

def find (s : State) (du : Nat) : Option Assoc := List.find? (·.du == du) s

/-- A DL RRC MESSAGE TRANSFER as far as the connections go. -/
structure DlTransfer where
  duId : Nat
  cuId : Nat
  oldDuId : Option Nat := none
  newCuId : Option Nat := none
  rrc : String := ""
  deriving Repr, Inhabited

/-- The first uplink RRC message opens the connection at the gNB-DU, which knows no gNB-CU UE
F1AP ID for it yet. -/
@[req "REQ-38473-8.4.1.2-001"]
def initialUl (s : State) (du : Nat) : State :=
  match find s du with
  | some _ => s
  | none => List.cons { du := du } s

/-- The connection of a DL RRC MESSAGE TRANSFER is found with the gNB-DU UE F1AP ID it
contains, and established on reception when it does not exist yet. -/
@[req "REQ-38473-8.4.2.2-001"]
def upsert (s : State) (du cu : Nat) : State :=
  match find s du with
  | some _ => List.map (fun a => if a.du == du then { a with cu := some cu } else a) s
  | none => List.cons { du := du, cu := some cu } s

/-- The gNB-DU processes a DL RRC MESSAGE TRANSFER: the connection is found or established,
a different old gNB-DU UE F1AP ID releases the old context, and a new gNB-CU UE F1AP ID
replaces the one in use. -/
@[req "REQ-38473-8.4.2.2-006" "REQ-38473-8.4.2.2-009"]
def dlTransfer (s : State) (t : DlTransfer) : State :=
  let s1 := upsert s t.duId (t.newCuId.getD t.cuId)
  match t.oldDuId with
  | some old => if old != t.duId then List.filter (·.du != old) s1 else s1
  | none => s1

theorem upsert_has (s : State) (du cu : Nat) :
    ∃ a ∈ upsert s du cu, a.du = du ∧ a.cu = some cu := by
  unfold upsert
  cases h : find s du with
  | none => exact ⟨{ du := du, cu := some cu }, List.mem_cons_self, rfl, rfl⟩
  | some x =>
    have hx : x ∈ s := List.mem_of_find?_eq_some h
    have hxd : x.du = du := by simpa using List.find?_some h
    refine ⟨{ x with cu := some cu }, List.mem_map.mpr ⟨x, hx, ?_⟩, hxd, rfl⟩
    simp [hxd]

/-- After a transfer the connection carries the gNB-CU UE F1AP ID to be used next. -/
theorem dlTransfer_cu (s : State) (t : DlTransfer) :
    ∃ a ∈ dlTransfer s t, a.du = t.duId ∧ a.cu = some (t.newCuId.getD t.cuId) := by
  obtain ⟨a, ha, hd, hc⟩ := upsert_has s t.duId (t.newCuId.getD t.cuId)
  refine ⟨a, ?_, hd, hc⟩
  unfold dlTransfer
  split
  · split
    · rename_i old _ hne
      refine List.mem_filter.mpr ⟨ha, ?_⟩
      rw [hd]
      simpa [ne_comm] using hne
    · exact ha
  · exact ha

/-- The old context of a re-establishment is released. -/
theorem dlTransfer_releases_old (s : State) (t : DlTransfer) (old : Nat)
    (h : t.oldDuId = some old) (hne : old ≠ t.duId) : ∀ a ∈ dlTransfer s t, a.du ≠ old := by
  intro a ha
  have hne' : (old != t.duId) = true := by simpa using hne
  simp only [dlTransfer, h, hne', ite_true] at ha
  simpa using (List.mem_filter.mp ha).2

/-- An UL RRC MESSAGE TRANSFER. -/
structure UlTransfer where
  duId : Nat
  cuId : Nat
  container : String
  newDuId : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- An RRC message received from the radio interface on an existing connection is sent to
the gNB-CU as an RRC-Container; nothing is sent without a connection. -/
@[req "REQ-38473-8.4.3.2-001"]
def ulTransfer (s : State) (du : Nat) (rrc : String) : Option UlTransfer :=
  match find s du with
  | some ⟨d, some cu⟩ => some ⟨d, cu, rrc, none⟩
  | _ => none

theorem ulTransfer_container (s : State) (du : Nat) (rrc : String) (t : UlTransfer)
    (h : ulTransfer s du rrc = some t) : t.container = rrc := by
  unfold ulTransfer at h
  split at h
  · cases h; rfl
  · cases h

/-- The gNB-CU replaces the gNB-DU UE F1AP ID it uses when the message carries a new one. -/
@[req "REQ-38473-8.4.3.2-003"]
def duIdAfter (t : UlTransfer) : Nat := t.newDuId.getD t.duId

/-- An RRC DELIVERY REPORT. -/
structure DeliveryReport where
  srb : Nat
  status : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The gNB-DU reports the delivery of an RRC message for which the gNB-CU asked a
delivery report, and only once it is delivered. -/
@[req "REQ-38473-8.4.4.2-001"]
def report (requested delivered : Bool) (srb status : Nat) : Option DeliveryReport :=
  if requested && delivered then some ⟨srb, status⟩ else none

theorem report_iff (q d : Bool) (srb st : Nat) :
    (report q d srb st).isSome = true ↔ q = true ∧ d = true := by
  cases q <;> cases d <;> simp [report]

/-- After a transfer the gNB-DU finds, under the gNB-DU UE F1AP ID, the connection bound to
the gNB-CU UE F1AP ID to be used. -/
theorem find_dlTransfer (s : State) (t : DlTransfer) :
    find (dlTransfer s t) t.duId = some ⟨t.duId, some (t.newCuId.getD t.cuId)⟩ := by
  have key : find (upsert s t.duId (t.newCuId.getD t.cuId)) t.duId =
      some ⟨t.duId, some (t.newCuId.getD t.cuId)⟩ := by
    unfold upsert
    cases h : find s t.duId with
    | none => simp [find]
    | some x =>
      have hx : x.du = t.duId := by
        unfold find at h
        simpa using List.find?_some h
      have hf : (fun a : Assoc => a.du == t.duId) ∘
          (fun a => if a.du == t.duId then { a with cu := some (t.newCuId.getD t.cuId) } else a) =
          fun a => a.du == t.duId := by
        funext a
        simp only [Function.comp_apply]
        split <;> rfl
      unfold find at h ⊢
      rw [List.find?_map, hf, h]
      simp [hx]
  have drop : ∀ (l : State) (old : Nat), old ≠ t.duId →
      find (List.filter (·.du != old) l) t.duId = find l t.duId := by
    intro l old ho
    unfold find
    rw [List.find?_filter]
    congr 1
    funext a
    by_cases ha : a.du = t.duId
    · simp [ha, Ne.symm ho]
    · simp [ha]
  unfold dlTransfer
  cases t.oldDuId with
  | none => exact key
  | some old =>
    simp only
    split
    · rename_i ho
      rw [drop _ old (by simpa using ho)]
      exact key
    · exact key

/-- No uplink RRC transfer is possible on a connection that only had its first message: the
gNB-CU UE F1AP ID is not known before a downlink transfer. -/
theorem no_ul_before_dl (s : State) (du : Nat) (rrc : String) (h : find s du = none) :
    ulTransfer (initialUl s du) du rrc = none := by
  have : find (initialUl s du) du = some { du := du } := by
    unfold initialUl
    rw [h]
    simp [find]
  unfold ulTransfer
  rw [this]

/-- After a downlink transfer the uplink transfer carries the gNB-CU UE F1AP ID that it
gave, or the new one that replaced it. -/
theorem ul_after_dl (s : State) (t : DlTransfer) (rrc : String) :
    ulTransfer (dlTransfer s t) t.duId rrc =
      some ⟨t.duId, t.newCuId.getD t.cuId, rrc, none⟩ := by
  unfold ulTransfer
  rw [find_dlTransfer]

/-! ## L2 U2N remote UE (8.4.1) -/

/-- What the Sidelink Relay Configuration of an INITIAL UL RRC MESSAGE TRANSFER holds. -/
structure SidelinkRelay where
  duToCuContainer : Bool := false
  sidelinkConfigContainer : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Without either container, the gNB-CU assumes that the gNB-DU cannot serve the UE; with
one of them it configures it. -/
@[req "REQ-38473-8.4.1.2-002"]
def duCanServe (r : SidelinkRelay) : Bool := r.duToCuContainer || r.sidelinkConfigContainer

/-- A gNB-DU that can serve the UE includes one of the two containers. -/
@[req "REQ-38473-8.4.1.2-003"]
def relayConfig (canServe sidelinkRelay : Bool) : Option SidelinkRelay :=
  if canServe then
    some (if sidelinkRelay then { sidelinkConfigContainer := true }
      else { duToCuContainer := true })
  else none

theorem relayConfig_served (a : Bool) (r : SidelinkRelay) (h : relayConfig true a = some r) :
    duCanServe r = true := by
  unfold relayConfig at h
  cases a <;> simp at h <;> subst h <;> rfl

/-- The CellGroupConfig that the gNB-DU returns for the remote UE must not carry a
ReconfigurationWithSync. -/
@[req "REQ-38473-8.4.1.2-004"]
def cellGroupConfigAllowed (hasReconfigurationWithSync : Bool) : Bool :=
  !hasReconfigurationWithSync

end FiveGLean.TS38473.Rrc
