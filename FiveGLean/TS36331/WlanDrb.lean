/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.10.3a2 and 5.3.10.3a3: LWA and LWIP bearers
-/

namespace FiveGLean.TS36331.WlanDrb

/-- An action on an LWA DRB. -/
inductive LwaAct
  | establishPdcp
  | establishRlc
  | reconfigurePdcp
  | reconfigureRlc
  | enableLwaap
  | disableLwaap
  | applyWlanAc
  | pdcpDataRecovery
  | indicateEstablished
  deriving Repr, DecidableEq

/-- The optional use of `lwa-WLAN-AC`. -/
def ac (configured : Bool) : List LwaAct := if configured then [.applyWlanAc] else []

/-- A new LWA DRB. -/
@[req "REQ-36331-5.3.10.3-058" "REQ-36331-5.3.10.3-059" "REQ-36331-5.3.10.3-060"
  "REQ-36331-5.3.10.3-062"]
def add (wlanAc : Bool) : List LwaAct :=
  [.establishPdcp, .establishRlc, .enableLwaap] ++ ac wlanAc ++ [.indicateEstablished]

/-- LTE only to LWA. -/
@[req "REQ-36331-5.3.10.3-063" "REQ-36331-5.3.10.3-064" "REQ-36331-5.3.10.3-065"
  "REQ-36331-5.3.10.3-066"]
def toLwa (wlanAc : Bool) : List LwaAct :=
  [.reconfigurePdcp, .reconfigureRlc, .enableLwaap] ++ ac wlanAc

/-- LWA to LTE only: PDCP data recovery for RLC AM. -/
@[req "REQ-36331-5.3.10.3-067" "REQ-36331-5.3.10.3-068" "REQ-36331-5.3.10.3-069"
  "REQ-36331-5.3.10.3-070"]
def toLte (rlcAm : Bool) : List LwaAct :=
  [.reconfigurePdcp, .reconfigureRlc] ++ (if rlcAm then [.pdcpDataRecovery] else []) ++
    [.disableLwaap]

/-- A reconfigured LWA DRB. -/
@[req "REQ-36331-5.3.10.3-061" "REQ-36331-5.3.10.3-071" "REQ-36331-5.3.10.3-072"]
def reconfigure (wlanAc : Bool) : List LwaAct :=
  [.reconfigurePdcp, .reconfigureRlc] ++ ac wlanAc

/-- Moving to LWA and back never leaves the LWAAP entity handling the DRB. -/
theorem toLte_disables (am : Bool) : (toLte am).getLast? = some .disableLwaap := by
  cases am <;> rfl

/-- `drb-TypeLWIP`. -/
inductive Lwip
  | lwip
  | dlOnly
  | ulOnly
  | eutran
  deriving Repr, DecidableEq

/-- What higher layers are told for one DRB. -/
structure Indication where
  dl : Bool
  ul : Bool
  /-- GRE sequence numbers: decode on DL, insert on UL (`none`: unchanged). -/
  dlSequence : Option Bool
  ulSequence : Option Bool
  deriving Repr, DecidableEq

/-- The indications for a received type and aggregation flags. -/
@[req "REQ-36331-5.3.10.3-075" "REQ-36331-5.3.10.3-076" "REQ-36331-5.3.10.3-077"
  "REQ-36331-5.3.10.3-078"]
def indicate (t : Lwip) (dlAgg ulAgg : Option Bool) : Indication :=
  match t with
  | .lwip => ⟨true, true, dlAgg, ulAgg⟩
  | .dlOnly => ⟨true, false, dlAgg.filter (·), none⟩
  | .ulOnly => ⟨false, true, none, ulAgg.filter (·)⟩
  | .eutran => ⟨false, false, none, none⟩

/-- DL only and UL only act on a set aggregation flag alone. -/
@[req "REQ-36331-5.3.10.3-080" "REQ-36331-5.3.10.3-082"]
theorem single_direction (b c : Option Bool) :
    (indicate .dlOnly b c).dlSequence ≠ some false ∧
      (indicate .ulOnly b c).ulSequence ≠ some false := by
  constructor
  · cases b with
    | none => simp [indicate]
    | some v => cases v <;> simp [indicate]
  · cases c with
    | none => simp [indicate]
    | some v => cases v <;> simp [indicate]

/-- With `eutran` no LWIP resource is used. -/
theorem eutran_unused (b c : Option Bool) :
    (indicate .eutran b c).dl = false ∧ (indicate .eutran b c).ul = false := ⟨rfl, rfl⟩

end FiveGLean.TS36331.WlanDrb
