import FiveGLean.E2E.Theorems

/-!
# A lost REGISTRATION ACCEPT or REGISTRATION COMPLETE

The radio link may lose a number of the two NAS messages that close the initial registration, and
the AMF's timer T3550 then expires. It expires only when no message is in flight, that is, the timer
is longer than any exchange. The AMF runs its TS 24.501 handler on the expiry, which retransmits the
ACCEPT up to four times and then aborts the procedure.

A lost ACCEPT is repaired by a retransmission. After a lost COMPLETE the UE ignores the
retransmitted ACCEPT and the AMF closes the procedure by aborting it on the fifth expiry, which
leaves it registered.

The loss of any other message is not covered: the model runs no other retransmission timer.
-/

namespace FiveGLean.E2E

open FiveGLean.Core FiveGLean.TS24501 FiveGLean.TS24501.MM

/-- A configuration with a number of messages the radio link may still lose. -/
abbrev Lossy := Config × Nat

namespace Lossy

/-- The two messages the radio link may lose. -/
def droppable (m : Msg) : Bool :=
  match m.body with
  | .rrc (.registrationAccept _ _) => m.dst == .ue
  | .rrc .registrationComplete => m.src == .ue
  | _ => false

/-- The AMF on the expiry of T3550: its handler decides whether to retransmit. -/
def t3550Expiry (s : Nodes) : Nodes × List Msg :=
  let r := Reg.Amf.handle regAmfConfig tctx s.amf.reg (.expiry .t3550)
  let a := { s.amf with reg := r.1, t3550 := running .t3550 false r.2.1 }
  ({ s with amf := a },
    r.2.2.filterMap fun
      | .dl (.accept v ies) => some (to .amf a.ran (.downlinkNasTransport (.registrationAccept v ies)))
      | _ => none)

/-- A delivery, a loss, or the expiry of T3550 once the links are quiet. -/
def succ (s : Lossy) : List (Option Lossy) :=
  (net.succ s.1).map (·.map (·, s.2)) ++
  (match s.2 with
   | 0 => []
   | n + 1 => (List.range s.1.2.length).filterMap fun i =>
      if (s.1.2[i]?).any droppable then some (some ((s.1.1, s.1.2.eraseIdx i), n)) else none) ++
  (if s.1.2.isEmpty && s.1.1.amf.t3550 then [some (t3550Expiry s.1.1, s.2)] else [])

/-- Both ends are registered and the registration procedure of the AMF is over. -/
def goal (s : Lossy) : Bool :=
  let n := s.1.1
  n.ue.rm == .registered && n.amf.rm.state == .registered && n.amf.reg.st == .registered &&
  n.amf.reg.phase == .idle && n.amf.t3550 == false && n.ue.t3510 == false

def safeL (s : Lossy) : Bool := safe s.1.1

/-- The same system without the timer. -/
def succNoTimer (s : Lossy) : List (Option Lossy) :=
  (net.succ s.1).map (·.map (·, s.2)) ++
  (match s.2 with
   | 0 => []
   | n + 1 => (List.range s.1.2.length).filterMap fun i =>
      if (s.1.2[i]?).any droppable then some (some ((s.1.1, s.1.2.eraseIdx i), n)) else none)

end Lossy

open Lossy

theorem registration_loss_check :
    Explore.check succ safeL goal 60 (registrationStart, 4) = true := by decide

/-- Up to four lost messages: every run is safe, no message is unexpected, a run with nothing left
to do ends with both ends registered, and runs are shorter than sixty steps. -/
@[req "REQ-24501-5.5.1.2.8-005" "REQ-24501-5.5.1.2.8-006" "REQ-24501-5.5.1.2.8-007"]
theorem registration_loss_sound {k : Nat} {t : Lossy}
    (h : Explore.Steps succ (registrationStart, 4) k t) :
    safe t.1.1 = true ∧ none ∉ succ t ∧ (succ t = [] → goal t = true) ∧ k < 60 :=
  Explore.check_sound registration_loss_check h

/-- The bound is tight: with five losses the UE can be left unregistered, because the AMF gives up
on the fifth expiry. -/
@[req "REQ-24501-5.5.1.2.8-007"]
theorem registration_loss_five :
    ∃ k t, Explore.Steps succ (registrationStart, 5) k t ∧
      ((succ t).isEmpty && t.1.1.ue.rm != .registered) = true :=
  Explore.somewhere_sound (fuel := 60) (by decide)

/-- Without the timer a single loss stops the procedure for good. -/
theorem registration_loss_needs_timer :
    ∃ k t, Explore.Steps succNoTimer (registrationStart, 1) k t ∧
      ((succNoTimer t).isEmpty && !goal t) = true :=
  Explore.somewhere_sound (fuel := 30) (by decide)

end FiveGLean.E2E
