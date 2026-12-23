/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.RanAp.Link
import FiveGLean.TS38413.General.Rules

/-!
# General principles of X2AP (TS 36.423 clauses 4.1, 5.2 and 6)

The reading rules of the procedure text are those already modelled for NGAP
(`FiveGLean.TS38413.General`), applied to X2AP.
-/

namespace FiveGLean.TS36423

open FiveGLean.Core
open FiveGLean.TS38413 (EPClass Cause)
open FiveGLean.TS38413.General (Obligation Decision decideFunctionality InSequence ConnEvent
  ConnNotice signallingConnection)

/-! ## Clause 4.1: reading the procedure text -/

/-- A rule on the originating eNB is a function of the X2AP PDUs seen on the interface, so it can
only use information visible within the system. -/
@[req "REQ-36423-4.1-001"]
structure OriginatorRule where
  name : String
  check : List RanAp.Pdu → Bool

/-- The receiving eNB and functionality Y of a supported procedure X: "shall" functionality that
cannot be performed gives the unsuccessful outcome of a class 1 procedure; "shall, if supported"
functionality that is not supported lets the procedure go on. -/
@[req "REQ-36423-4.1-002" "REQ-36423-4.1-003" "REQ-36423-4.1-004"]
def receiverDecision (cls : EPClass) (ob : Obligation) (cond supportsY canPerformY inform : Bool)
    (cause : Cause) : Decision :=
  decideFunctionality cls ob cond supportsY canPerformY inform cause

/-- A class 1 request with a "shall" function that cannot be performed is answered with the
unsuccessful outcome. -/
theorem shall_unperformable (s i : Bool) (c : Cause) :
    receiverDecision .class1 .shall true s false i c = .reportUnsuccessful c :=
  TS38413.General.shall_class1_unsuccessful true rfl s i c

/-- Unsupported "shall, if supported" functionality never fails the procedure. -/
@[req "REQ-36423-4.1-005" "REQ-36423-4.1-006" "REQ-36423-4.1-007"]
theorem unsupported_proceeds (cls : EPClass) (cond canPerform inform : Bool) (x y : Cause) :
    receiverDecision cls .shallIfSupported cond false canPerform inform x ≠ .reportUnsuccessful y :=
  TS38413.General.shallIfSupported_unsupported_proceeds cls cond canPerform inform x y

/-- The optional IEs of a response: those that the procedure text asks for. -/
@[req "REQ-36423-4.1-008"]
def responseOptionalIes (explicit available : List Nat) : List Nat :=
  available.filter explicit.contains

theorem responseOptionalIes_explicit (explicit available : List Nat) (i : Nat)
    (h : i ∈ responseOptionalIes explicit available) : i ∈ explicit := by
  have := (List.mem_filter.mp h).2
  simpa using this

/-! ## Clause 5.2: parallel transactions -/

/-- The ongoing UE-associated procedures of a peer, as pairs of UE and procedure code. -/
abbrev Ongoing := List (Nat × Nat)

/-- A new procedure for a UE may start when none is ongoing for it, unless the procedure
specification allows it to run in parallel. -/
@[req "REQ-36423-5.2-001"]
def startProcedure (parallel : Nat → Bool) (ongoing : Ongoing) (ue code : Nat) : Option Ongoing :=
  if ongoing.any (fun p => p.1 == ue) && !parallel code then none
  else some ((ue, code) :: ongoing)

/-- Without parallel procedures, at most one procedure per UE is ongoing. -/
theorem startProcedure_one_per_ue (ongoing next : Ongoing) (ue code : Nat)
    (hn : (ongoing.map (·.1)).Nodup) (h : startProcedure (fun _ => false) ongoing ue code = some next) :
    (next.map (·.1)).Nodup := by
  unfold startProcedure at h
  split at h
  · cases h
  · rename_i hc
    cases h
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, hn⟩
    intro hm
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
    apply hc
    simp only [Bool.not_false, Bool.and_true]
    exact List.any_eq_true.mpr ⟨p, hp, by simpa using hpe⟩

/-! ## Clause 6: services of the signalling transport -/

/-- On a reliable signalling connection the X2AP messages arrive in sequence. -/
@[req "REQ-36423-6-001"]
theorem signalling_in_sequence {σa σb ιa ιb οa οb mab mba : Type}
    (A : Machine σa (mba ⊕ ιa) (mab ⊕ οa)) (B : Machine σb (mab ⊕ ιb) (mba ⊕ οb))
    (is : List (NetInput ιa ιb)) :
    let n := ((Machine.connect .reliable A B).run (Machine.connect .reliable A B).init is).1
    InSequence n.sentAB n.recvAB ∧ InSequence n.sentBA n.recvBA :=
  Machine.reliable_recv_prefix A B is

/-- X2AP is told when the signalling connection breaks. -/
@[req "REQ-36423-6-002"]
def signallingBreak : Bool × List ConnNotice :=
  signallingConnection.step true ConnEvent.breaks

theorem signallingBreak_notifies : signallingBreak.2 = [.connectionBroken] := rfl

end FiveGLean.TS36423
