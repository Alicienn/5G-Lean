/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.RanAp.F1.Link
import FiveGLean.RanAp.E1.Link
import FiveGLean.RanAp.Xn.Link

/-!
# Executable checks of the RAN AP link monitors

Scripted exchanges replayed through the monitors (N4), and the instantiation of
the generic theorems to F1AP, E1AP and XnAP (N3).
-/

namespace FiveGLean.RanAp

open Core

/-- Verdicts of a scripted exchange. -/
def verdicts (spec : ApSpec) (l : List Pdu) : List Verdict :=
  ((linkMachine spec).run (linkMachine spec).init l).2

private def ok := Verdict.accepted

private def u (a b : Option Nat) : Option UeRef := some { a := a, b := b }

/-! ### F1AP -/

/-- F1 Setup (code 1), initial UL RRC transfer (11) from the DU, DL RRC transfer (12),
UE Context Release Command and Complete (6). -/
def f1Script : List Pdu :=
  [ { code := 11, kind := .initiating, ue := u none (some 7) },       -- before setup
    { code := 1, kind := .initiating, txn := some 0 },
    { code := 1, kind := .successful, txn := some 0 },
    { code := 11, kind := .initiating, ue := u none (some 7) },
    { code := 12, kind := .initiating, ue := u (some 100) (some 7) },
    { code := 12, kind := .initiating, ue := u (some 100) (some 8) },  -- DU ID clash
    { code := 12, kind := .initiating, ue := u (some 101) none },      -- unknown UE
    { code := 6, kind := .initiating, ue := u (some 100) (some 7) },
    { code := 6, kind := .successful, ue := u (some 100) (some 7) },
    { code := 12, kind := .initiating, ue := u (some 100) (some 7) } ] -- released

#guard verdicts F1.spec f1Script =
  [.rejected .notOperational, ok, ok, ok, ok, .rejected .ueIdClash,
   .rejected .unknownUe, ok, ok, .rejected .unknownUe]

-- An outcome without an initiating message is rejected; a class 2 procedure has
-- no outcome. 
#guard verdicts F1.spec
    [ { code := 1, kind := .successful, txn := some 0 },
      { code := 2, kind := .successful },
      { code := 9999, kind := .initiating } ] =
  [.rejected .unexpectedOutcome, .rejected .kindNotAllowed, .rejected .unknownProcedure]

-- F1 Removal returns the interface to the non-operational state.
#guard verdicts F1.spec
    [ { code := 1, kind := .initiating, txn := some 0 }, { code := 1, kind := .successful, txn := some 0 },
      { code := 26, kind := .initiating, txn := some 1 }, { code := 26, kind := .successful, txn := some 1 },
      { code := 11, kind := .initiating, ue := u none (some 7) } ] =
  [ok, ok, ok, ok, .rejected .notOperational]

/-! ### E1AP -/

#guard verdicts E1.spec
    [ { code := 8, kind := .initiating, ue := u (some 1) none },
      { code := 4, kind := .initiating, txn := some 5 }, { code := 4, kind := .successful, txn := some 5 },
      { code := 8, kind := .initiating, ue := u (some 1) none },
      { code := 8, kind := .successful, ue := u (some 1) (some 9) },
      { code := 9, kind := .initiating, ue := u (some 1) (some 9) },
      { code := 11, kind := .initiating, ue := u (some 1) (some 9) },
      { code := 11, kind := .successful, ue := u (some 1) (some 9) },
      { code := 9, kind := .initiating, ue := u (some 1) (some 9) } ] =
  [.rejected .notOperational, ok, ok, ok, ok, ok, ok, ok, .rejected .unknownUe]

/-! ### XnAP -/

#guard verdicts Xn.spec
    [ { code := 0, kind := .initiating, ue := u (some 3) none },
      { code := 17, kind := .initiating, txn := none }, { code := 17, kind := .successful },
      { code := 0, kind := .initiating, ue := u (some 3) none },
      { code := 0, kind := .successful, ue := u (some 3) (some 4) },
      { code := 1, kind := .initiating, ue := u (some 3) (some 4) },
      { code := 6, kind := .initiating, ue := u (some 3) (some 4) },
      { code := 1, kind := .initiating, ue := u (some 3) (some 4) } ] =
  [.rejected .notOperational, ok, ok, ok, ok, ok, ok, .rejected .unknownUe]

/-! ### Generic theorems at the three APs -/

@[req "REQ-38473-8.2.3.1-001"]
theorem f1_setup_precedes (s : LinkState) (p : Pdu)
    (hacc : (linkStep F1.spec s p).2 = .accepted) (hue : F1.spec.isUeAssoc p.code p.kind = true)
    (hfree : F1.spec.freeCodes.contains p.code = false)
    (hsetup : F1.spec.setupCodes.contains p.code = false) : s.up = true :=
  accepted_ueAssoc_operational F1.spec s p hacc hue hfree hsetup

theorem f1_inv (s : LinkState) (p : Pdu) (h : s.Inv) : (linkStep F1.spec s p).1.Inv :=
  linkStep_inv F1.spec s p h

theorem e1_setup_precedes (s : LinkState) (p : Pdu)
    (hacc : (linkStep E1.spec s p).2 = .accepted) (hue : E1.spec.isUeAssoc p.code p.kind = true)
    (hfree : E1.spec.freeCodes.contains p.code = false)
    (hsetup : E1.spec.setupCodes.contains p.code = false) : s.up = true :=
  accepted_ueAssoc_operational E1.spec s p hacc hue hfree hsetup

theorem e1_inv (s : LinkState) (p : Pdu) (h : s.Inv) : (linkStep E1.spec s p).1.Inv :=
  linkStep_inv E1.spec s p h

theorem xn_setup_precedes (s : LinkState) (p : Pdu)
    (hacc : (linkStep Xn.spec s p).2 = .accepted) (hue : Xn.spec.isUeAssoc p.code p.kind = true)
    (hfree : Xn.spec.freeCodes.contains p.code = false)
    (hsetup : Xn.spec.setupCodes.contains p.code = false) : s.up = true :=
  accepted_ueAssoc_operational Xn.spec s p hacc hue hfree hsetup

theorem xn_inv (s : LinkState) (p : Pdu) (h : s.Inv) : (linkStep Xn.spec s p).1.Inv :=
  linkStep_inv Xn.spec s p h

/-- Reset removes the indicated UE associations at the receiving node. -/
@[req "REQ-38473-8.2.1.2.1-002" "REQ-38473-8.2.1.2.2-002"]
theorem f1_reset_removes (ues l : List UeRef) (r : UeRef) (hr : r ∈ l) :
    ∀ e ∈ resetUes ues (some (.ues l)), share e r = false :=
  resetUes_removes ues l r hr

end FiveGLean.RanAp
