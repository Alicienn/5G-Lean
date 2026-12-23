/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Security
import FiveGLean.TS33401.Mobility

/-!
# The Security Context of S1 handover, with TS 33.401

The `{NH, NCC}` pair that S1AP carries in the HANDOVER REQUEST is the one the MME of TS 33.401
computes for an S1 handover, and the target eNB derives its key from exactly that pair.
-/

namespace FiveGLean.TS36413

open FiveGLean.TS33401 FiveGLean.Crypto.KdfEps

/-- The Security Context IE of the HANDOVER REQUEST of an S1 handover. -/
def handoverSecurityContext (c : Ctx) (s : State) : SecurityContextIe :=
  { ncc := ncc (s.mme.idx + 1), nh := nhAt c.kasme c.k0 (s.mme.idx + 1) }

/-- The target eNB stores only that pair, and its key is derived from its NH; the NCC is the
MME's new chaining count. -/
theorem handover_context_matches (c : Ctx) (s : State) (cell : Cell) (old : NhStore) :
    storeSecurityContext old (handoverSecurityContext c s) = [handoverSecurityContext c s] ∧
      (s1Handover c s cell).enb.key =
        keNBStar (handoverSecurityContext c s).nh cell.pci cell.earfcn ∧
      (handoverSecurityContext c s).ncc = ncc (s1Handover c s cell).mme.idx :=
  ⟨rfl, rfl, rfl⟩

end FiveGLean.TS36413
