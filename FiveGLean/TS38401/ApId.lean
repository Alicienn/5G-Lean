/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# Application Protocol identities (TS 38.401 clause 6.2)

One rule per AP ID (who allocates it, who stores it, within which node it is
unique) and one executable model of the exchange that applies to all of them.
-/

namespace FiveGLean.TS38401

/-- The kinds of logical node that allocate AP IDs. -/
inductive ApNode where
  | ngRanNode | amf | gnbCu | gnbDu | cuCp | cuUp | ngEnbCu | ngEnbDu | aiotf
  deriving DecidableEq, Repr

/-- The rule of one identifier. -/
structure ApIdRule where
  name : String
  /-- The node that allocates the identifier. -/
  allocator : ApNode
  /-- The node that receives and stores it. -/
  storer : ApNode
  deriving DecidableEq, Repr

namespace ApIdRule

@[req "REQ-38401-6.2.1-005" "REQ-38401-6.2.1-006" "REQ-38401-6.2.1-007"]
def ranUeNgap : ApIdRule := ⟨"RAN UE NGAP ID", .ngRanNode, .amf⟩
@[req "REQ-38401-6.2.1-008" "REQ-38401-6.2.1-009" "REQ-38401-6.2.1-010"]
def amfUeNgap : ApIdRule := ⟨"AMF UE NGAP ID", .amf, .ngRanNode⟩
@[req "REQ-38401-6.2.1-011" "REQ-38401-6.2.1-012" "REQ-38401-6.2.1-013"]
def oldNodeUeXnap : ApIdRule := ⟨"Old NG-RAN node UE XnAP ID", .ngRanNode, .ngRanNode⟩
@[req "REQ-38401-6.2.1-014" "REQ-38401-6.2.1-015" "REQ-38401-6.2.1-016"]
def newNodeUeXnap : ApIdRule := ⟨"New NG-RAN node UE XnAP ID", .ngRanNode, .ngRanNode⟩
@[req "REQ-38401-6.2.1-017" "REQ-38401-6.2.1-018" "REQ-38401-6.2.1-019"]
def sourceNodeUeXnap : ApIdRule := ⟨"Source NG-RAN node UE XnAP ID", .ngRanNode, .ngRanNode⟩
@[req "REQ-38401-6.2.1-020" "REQ-38401-6.2.1-021" "REQ-38401-6.2.1-022"]
def targetNodeUeXnap : ApIdRule := ⟨"Target NG-RAN node UE XnAP ID", .ngRanNode, .ngRanNode⟩
@[req "REQ-38401-6.2.1-023" "REQ-38401-6.2.1-024" "REQ-38401-6.2.1-025"]
def mNodeUeXnap : ApIdRule := ⟨"M-NG-RAN node UE XnAP ID", .ngRanNode, .ngRanNode⟩
@[req "REQ-38401-6.2.1-026" "REQ-38401-6.2.1-027" "REQ-38401-6.2.1-028"]
def sNodeUeXnap : ApIdRule := ⟨"S-NG-RAN node UE XnAP ID", .ngRanNode, .ngRanNode⟩
@[req "REQ-38401-6.2.1-029" "REQ-38401-6.2.1-030" "REQ-38401-6.2.1-031"]
def cuUeF1ap : ApIdRule := ⟨"gNB-CU UE F1AP ID", .gnbCu, .gnbDu⟩
@[req "REQ-38401-6.2.1-032" "REQ-38401-6.2.1-033" "REQ-38401-6.2.1-034"]
def duUeF1ap : ApIdRule := ⟨"gNB-DU UE F1AP ID", .gnbDu, .gnbCu⟩
@[req "REQ-38401-6.2.1-035" "REQ-38401-6.2.1-036" "REQ-38401-6.2.1-037"]
def cuCpUeE1ap : ApIdRule := ⟨"gNB-CU-CP UE E1AP ID", .cuCp, .cuUp⟩
@[req "REQ-38401-6.2.1-038" "REQ-38401-6.2.1-039" "REQ-38401-6.2.1-040"]
def cuUpUeE1ap : ApIdRule := ⟨"gNB-CU-UP UE E1AP ID", .cuUp, .cuCp⟩
@[req "REQ-38401-6.2.1-041" "REQ-38401-6.2.1-042" "REQ-38401-6.2.1-043"]
def cuUeW1ap : ApIdRule := ⟨"ng-eNB-CU UE W1AP ID", .ngEnbCu, .ngEnbDu⟩
@[req "REQ-38401-6.2.1-044" "REQ-38401-6.2.1-045" "REQ-38401-6.2.1-046"]
def duUeW1ap : ApIdRule := ⟨"ng-eNB-DU UE W1AP ID", .ngEnbDu, .ngEnbCu⟩
@[req "REQ-38401-6.2.1-047" "REQ-38401-6.2.1-048" "REQ-38401-6.2.1-049"]
def cuMbsF1ap : ApIdRule := ⟨"gNB-CU MBS F1AP ID", .gnbCu, .gnbDu⟩
@[req "REQ-38401-6.2.1-050" "REQ-38401-6.2.1-051" "REQ-38401-6.2.1-052"]
def duMbsF1ap : ApIdRule := ⟨"gNB-DU MBS F1AP ID", .gnbDu, .gnbCu⟩
@[req "REQ-38401-6.2.1-053" "REQ-38401-6.2.1-054" "REQ-38401-6.2.1-055"]
def cuCpMbsE1ap : ApIdRule := ⟨"gNB-CU-CP MBS E1AP ID", .cuCp, .cuUp⟩
@[req "REQ-38401-6.2.1-056" "REQ-38401-6.2.1-057" "REQ-38401-6.2.1-058"]
def cuUpMbsE1ap : ApIdRule := ⟨"gNB-CU-UP MBS E1AP ID", .cuUp, .cuCp⟩
@[req "REQ-38401-6.2.1-059" "REQ-38401-6.2.1-060" "REQ-38401-6.2.1-061"]
def aiotCorrelation : ApIdRule := ⟨"A-IoT Correlation ID", .aiotf, .ngRanNode⟩
@[req "REQ-38401-6.2.1-062" "REQ-38401-6.2.1-063" "REQ-38401-6.2.1-064"]
def ranAiotDeviceNgap : ApIdRule := ⟨"RAN A-IoT Device NGAP ID", .ngRanNode, .aiotf⟩

/-- All identifier rules of clause 6.2.1. -/
def all : List ApIdRule :=
  [ranUeNgap, amfUeNgap, oldNodeUeXnap, newNodeUeXnap, sourceNodeUeXnap, targetNodeUeXnap,
   mNodeUeXnap, sNodeUeXnap, cuUeF1ap, duUeF1ap, cuCpUeE1ap, cuUpUeE1ap, cuUeW1ap, duUeW1ap,
   cuMbsF1ap, duMbsF1ap, cuCpMbsE1ap, cuUpMbsE1ap, aiotCorrelation, ranAiotDeviceNgap]

#guard (all.map (·.name)).Nodup

end ApIdRule

/-! ## Allocation and storage -/

/-- The logical connections of one node: its own AP ID and, once learnt, the AP
ID of the peer. -/
abbrev ApTable := List (Nat × Option Nat)

namespace ApTable

def ownIds (t : ApTable) : List Nat := t.map (·.1)

/-- An identifier not in use in the node. -/
def fresh (t : ApTable) : Nat := t.ownIds.foldr (fun a b => max (a + 1) b) 0

theorem lt_fresh {t : ApTable} {a : Nat} (h : a ∈ t.ownIds) : a < t.fresh := by
  unfold fresh
  generalize t.ownIds = l at h ⊢
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem fresh_not_mem (t : ApTable) : t.fresh ∉ t.ownIds :=
  fun h => Nat.lt_irrefl _ (lt_fresh h)

/-- A new connection: allocate an identifier, with the peer identifier if the
first message carried one. -/
@[req "REQ-38401-6.2.1-001"]
def allocate (t : ApTable) (peer : Option Nat) : Nat × ApTable :=
  (t.fresh, (t.fresh, peer) :: t)

/-- Allocation keeps the identifiers of a node pairwise distinct. -/
theorem allocate_nodup {t : ApTable} (h : t.ownIds.Nodup) (p : Option Nat) :
    (t.allocate p).2.ownIds.Nodup :=
  List.nodup_cons.2 ⟨fresh_not_mem t, h⟩

/-- Stores the peer identifier for the duration of the connection. -/
def store (t : ApTable) (own peer : Nat) : ApTable :=
  t.map fun e => if e.1 = own then (own, some peer) else e

theorem store_ownIds (t : ApTable) (own peer : Nat) : (t.store own peer).ownIds = t.ownIds := by
  unfold store ownIds
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp]
  split <;> simp_all

def release (t : ApTable) (own : Nat) : ApTable := t.filter (·.1 != own)

theorem release_nodup {t : ApTable} (h : t.ownIds.Nodup) (own : Nat) :
    (t.release own).ownIds.Nodup :=
  h.sublist (List.filter_sublist.map _)

end ApTable

/-- The identifiers carried by a message of a UE-associated connection, from the
point of view of its sender. -/
structure ApIds where
  sender : Nat
  receiver : Option Nat
  deriving DecidableEq, Repr

/-- The receiver of a first message stores the sender's identifier, assigns its
own, and answers with both. -/
@[req "REQ-38401-6.2.1-002" "REQ-38401-6.2.1-003"]
def answerFirst (t : ApTable) (m : ApIds) : ApIds × ApTable :=
  let (own, t') := t.allocate (some m.sender)
  (⟨own, some m.sender⟩, t')

/-- The first answer carries both identifiers, the received one unchanged. -/
theorem answerFirst_ids (t : ApTable) (m : ApIds) :
    (answerFirst t m).1 = ⟨t.fresh, some m.sender⟩ ∧
      (t.fresh, some m.sender) ∈ (answerFirst t m).2 := by
  simp [answerFirst, ApTable.allocate]

/-- The identifiers of every later message: both ends. -/
@[req "REQ-38401-6.2.1-004"]
def laterIds (own peer : Nat) : ApIds := ⟨own, some peer⟩

/-- The initiator, on the first answer, stores the peer identifier; both ends
then agree, each seeing the other's identifier. -/
theorem handshake_agrees (a b : ApTable) :
    let a1 := a.allocate none
    let r := answerFirst b ⟨a1.1, none⟩
    let a2 := a1.2.store a1.1 r.1.sender
    (a1.1, some r.1.sender) ∈ a2 ∧ (r.1.sender, some a1.1) ∈ r.2 := by
  refine ⟨?_, (answerFirst_ids b ⟨_, none⟩).2⟩
  simp [ApTable.store, ApTable.allocate]

end FiveGLean.TS38401
