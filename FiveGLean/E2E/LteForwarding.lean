/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Handover

/-!
# In-order delivery of the forwarded data of an LTE handover

The source eNodeB forwards, over X2 or through the S-GW, the downlink SDUs the UE has not
acknowledged (`forwardAm`, TS 36.300 clause 10.1.2.3.1) and the packets that still reach it from
S1. The S-GW switches the path and sends an end marker on the old one (clause 10.1.2.2), which the
source relays behind the forwarded data. The target holds the packets of the new path until the
end marker (`TargetState.step`).

The forwarding tunnel keeps the order of its packets, and the two paths interleave in any way.
GTP-U runs over UDP: the theorems assume that the forwarded packets and the end marker arrive,
and `lost_end_marker_holds_new_path` shows what happens without the marker.
-/

namespace FiveGLean.E2E.Lte

open FiveGLean.TS36300

/-- Whatever the interleaving of the two paths, the UE gets first the forwarded SDUs and then
those of the new path, in increasing order, with none twice and none of the unacknowledged ones
missing. `late` are the packets the source still receives from S1 and forwards, `new` those of the
new path; the numbering of the S-GW increases over the buffered, late and new packets. -/
theorem forwarded_delivery_in_order (buffer : List DlSdu) (late new : List Nat)
    (before after : List TargetEvent)
    (numbered : (buffer.map (·.sn) ++ late ++ new).Pairwise (· < ·))
    (marker : TargetEvent.endMarker ∉ before) (onlyNew : ∀ e ∈ after, ∃ p, e = .s1 p)
    (tunnel : x2Packets before = (forwardAm buffer).map (·.sn) ++ late)
    (path : s1Packets before ++ s1Packets after = new) :
    let delivered := ((before ++ .endMarker :: after).foldl TargetState.step {}).delivered
    delivered = (forwardAm buffer).map (·.sn) ++ late ++ new ∧
      delivered.Pairwise (· < ·) ∧ delivered.Nodup ∧
      ∀ s ∈ buffer, s.acked = false → s.sn ∈ delivered := by
  have d : ((before ++ .endMarker :: after).foldl TargetState.step {}).delivered =
      (forwardAm buffer).map (·.sn) ++ late ++ new := by
    rw [in_sequence_delivery before after marker onlyNew, tunnel, List.append_assoc, path]
  have sub : ((forwardAm buffer).map (·.sn) ++ late ++ new).Sublist
      (buffer.map (·.sn) ++ late ++ new) :=
    (((forwardAm_order buffer).map _).append (List.Sublist.refl _)).append (List.Sublist.refl _)
  have sorted := numbered.sublist sub
  refine ⟨d, ?_⟩
  rw [d]
  refine ⟨sorted, sorted.imp Nat.ne_of_lt, fun s hs ha => ?_⟩
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (forwardAm_complete buffer s hs ha)))

/-- When forwarding is active the source relays the end marker of every bearer whose path the
S-GW switched, so the target gets it. -/
theorem switched_bearers_get_end_marker (s : SgwPath) (erabs : List Nat) (e : Nat)
    (h : e ∈ erabs) :
    ∃ m ∈ (s.switch erabs).oldEndMarkers, m.erab = e ∧ sourceOnEndMarker true m = some m := by
  refine ⟨{ erab := e }, ?_, rfl, rfl⟩
  exact List.mem_map.mpr ⟨e, h, rfl⟩

/-- Without the end marker the packets of the new path are held: a lost marker stops the downlink
until the target gives up waiting, which TS 36.300 leaves to the implementation. -/
theorem lost_end_marker_holds_new_path :
    ([TargetEvent.x2 1, .s1 2, .s1 3].foldl TargetState.step {}).delivered = [1] ∧
      ([TargetEvent.x2 1, .s1 2, .s1 3].foldl TargetState.step {}).held = [2, 3] := by
  decide

end FiveGLean.E2E.Lte
