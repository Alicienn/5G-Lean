/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38331.ConnEstFailReport

/-!
# TS 38.331 clause 5.3.13.5: failure to resume the RRC connection

The report kept on T319 expiry is that of a connection establishment failure;
every branch ends in RRC_IDLE with the cause `RRC Resume failure`.
-/

namespace FiveGLean.TS38331.ResumeFailure

open FiveGLean.Spec FiveGLean.TS38331.ConnEstFailReport

inductive Cause where
  | t319Expiry
  | integrityCheckFailure
  /-- RLC, random access, configured grant timer or T319a while SDT is
  ongoing. -/
  | sdtFailure
  deriving Repr, DecidableEq

structure Outcome where
  store : Store
  sdtOngoing : Bool
  releaseCause : String
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.5-010" "REQ-38331-5.3.13.5-011"]
def report (s : Store) (f : Failure) : Store := onFailure s f

@[req "REQ-38331-5.3.13.5-012" "REQ-38331-5.3.13.5-013" "REQ-38331-5.3.13.5-014"
  "REQ-38331-5.3.13.5-015"]
def onFailureOfResume (c : Cause) (sdt : Bool) (s : Store) (f : Failure) : Outcome :=
  { store := if c = .t319Expiry then report s f else s
    sdtOngoing := sdt && c != .sdtFailure
    releaseCause := "RRC Resume failure" }

theorem only_t319_records (c : Cause) (h : c ≠ .t319Expiry) (sdt : Bool) (s : Store)
    (f : Failure) : (onFailureOfResume c sdt s f).store = s := by
  simp [onFailureOfResume, h]

/-! ## Examples -/

#guard (onFailureOfResume .sdtFailure true {} { network := 1, cell := 2 }).sdtOngoing = false

end FiveGLean.TS38331.ResumeFailure
