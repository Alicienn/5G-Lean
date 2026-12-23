/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.WarningMessages

/-!
# TS 36.331 clause 5.2.2.18: ETWS secondary notification (SIB11)

SIB11 carries one warning message at a time. A new message identity discards
what was buffered; segments are collected as for SIB12.
-/

namespace FiveGLean.TS36331.Warning

/-- The message being received, if any, and its segments. -/
structure Etws where
  current : Option (Nat × Nat) := none
  buffer : List Segment := []
  deriving Repr, DecidableEq

/-- A different identity than the current one replaces it and discards the
buffered segments. -/
@[req "REQ-36331-5.2.2.18-002" "REQ-36331-5.2.2.18-003"]
def Etws.switch (e : Etws) (s : Segment) : Etws :=
  if e.current = some (s.msgId, s.serial) then e else ⟨some (s.msgId, s.serial), []⟩

/-- Reception of one segment: a complete message is forwarded and the current
identity discarded, else the segment is stored and reception continues. -/
@[req "REQ-36331-5.2.2.18-005" "REQ-36331-5.2.2.18-007" "REQ-36331-5.2.2.18-008"
  "REQ-36331-5.2.2.18-009"]
def Etws.receive (e : Etws) (s : Segment) : Etws × Option (List Nat) :=
  let e' := e.switch s
  let store := e'.buffer ++ [s]
  match assemble store s with
  | some m => ({}, some m)
  | none => ({ e' with buffer := store }, none)

/-- After forwarding, nothing is current and nothing is buffered. -/
@[req "REQ-36331-5.2.2.18-013"]
theorem Etws.forwarded_reset (e : Etws) (s : Segment) (m : List Nat)
    (h : (e.receive s).2 = some m) : (e.receive s).1 = {} := by
  unfold Etws.receive at h ⊢
  cases hc : assemble ((e.switch s).buffer ++ [s]) s with
  | none => simp [hc] at h
  | some a => simp [hc]

-- A new identity drops the first segment of the old message.
example : ((({} : Etws).receive ⟨1, 1, 0, false, [1]⟩).1.receive ⟨1, 2, 1, true, [2]⟩).2 =
    none := by decide

end FiveGLean.TS36331.Warning
