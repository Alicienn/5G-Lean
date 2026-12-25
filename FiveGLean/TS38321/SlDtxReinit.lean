/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38321.SlHarq

/-!
# TS 38.321 clause 5.22.1.3.3: (re-)initialisation of `numConsecutiveDTX`
-/

namespace FiveGLean.TS38321

/-- The events upon which `numConsecutiveDTX` is (re-)initialised. -/
inductive SlDtxReinitEvent where
  /-- Upper layers establish the PC5-RRC connection. -/
  | pc5RrcConnectionEstablishment
  /-- `sl-maxNumConsecutiveDTX` is (re)configured. -/
  | maxNumConsecutiveDtxReconfiguration
  deriving Repr, DecidableEq

/-- `numConsecutiveDTX` per carrier of one PC5-RRC connection after an event; `none` while upper
layers have not established the connection. -/
def slDtxOnEvent (carriersOfConnection : List Nat) (counts : Option (List (Nat × Nat))) :
    SlDtxReinitEvent → Option (List (Nat × Nat))
  | .pc5RrcConnectionEstablishment => some (slDtxInit carriersOfConnection)
  | .maxNumConsecutiveDtxReconfiguration => counts.map fun _ => slDtxInit carriersOfConnection

theorem slDtxInit_lookup (carriers : List Nat) (c : Nat) (hc : c ∈ carriers) :
    (slDtxInit carriers).lookup c = some 0 := by
  induction carriers with
  | nil => simp at hc
  | cons a l ih =>
    by_cases h : c = a
    · subst h
      simp [slDtxInit]
    · have hl : c ∈ l := by simpa [h] using hc
      have hb : (c == a) = false := by simpa using h
      simpa [slDtxInit, List.lookup_cons, hb] using ih hl

/-- Upon the establishment of a PC5-RRC connection, and upon the (re)configuration of
`sl-maxNumConsecutiveDTX` for a connection that upper layers have established,
`numConsecutiveDTX` of each carrier associated with the connection is zero. -/
@[req "REQ-38321-5.22.1.3.3-001"]
theorem slDtx_reinitialised (carriers : List Nat) (counts : Option (List (Nat × Nat)))
    (ev : SlDtxReinitEvent)
    (h : ev = .pc5RrcConnectionEstablishment ∨ counts.isSome = true)
    (c : Nat) (hc : c ∈ carriers) :
    ∃ counts', slDtxOnEvent carriers counts ev = some counts' ∧ counts'.lookup c = some 0 := by
  refine ⟨slDtxInit carriers, ?_, slDtxInit_lookup carriers c hc⟩
  cases ev
  · rfl
  · cases counts with
    | none => simp at h
    | some _ => rfl

end FiveGLean.TS38321
