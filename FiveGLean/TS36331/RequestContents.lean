/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clauses 5.3.3.3, 5.3.7.4 and 5.3.11.3

The establishment and resume causes and the identity of the connection
requests, the contents of the re-establishment request, and the triggers of
radio link failure.

Not modelled: EDT, PUR, NB-IoT fields, the MAC-I calculation and the radio
link failure report.
-/

namespace FiveGLean.TS36331.Request

/-- `establishmentCause` or `resumeCause`. `upper n` is the cause given by
upper layers. -/
inductive Cause
  | highPriorityAccess
  | moVoiceCall
  | upper (n : Nat)
  deriving Repr, DecidableEq

/-- What the cause depends on. -/
structure CauseCtx where
  /-- Release with redirect with `mpsPriorityIndication` led here. -/
  mpsRedirect : Bool
  /-- The `mo-VoiceCall` rules apply: the UE supports the cause, the call is MMTEL
  voice or video (or follows EPS fallback) and SIB2 includes the indication. -/
  voiceRule : Bool
  upper : Nat

/-- The cause of `RRCConnectionRequest` from an E-UTRAN connected to EPC. -/
@[req "REQ-36331-5.3.3.3-062" "REQ-36331-5.3.3.3-063" "REQ-36331-5.3.3.3-064"
  "REQ-36331-5.3.3.3-065"]
def establishmentCause (c : CauseCtx) : Cause :=
  if c.mpsRedirect then .highPriorityAccess
  else if c.voiceRule then .moVoiceCall
  else .upper c.upper

/-- The cause of `RRCConnectionResumeRequest` from a suspended connection. -/
@[req "REQ-36331-5.3.3.3-013" "REQ-36331-5.3.3.3-014" "REQ-36331-5.3.3.3-015"
  "REQ-36331-5.3.3.3-017"]
def resumeCause (c : CauseCtx) : Cause := establishmentCause c

theorem priority_first (c : CauseCtx) (h : c.mpsRedirect = true) :
    establishmentCause c = .highPriorityAccess := by
  simp [establishmentCause, h]

/-- `ue-Identity`: the identity from upper layers, else a random 40 bit value. -/
@[req "REQ-36331-5.3.3.3-002" "REQ-36331-5.3.3.3-003" "REQ-36331-5.3.3.3-004"]
def ueIdentity (fromUpper : Option Nat) (random : Nat) : Nat :=
  fromUpper.getD (random % 2 ^ 40)

theorem random_identity_range (r : Nat) : ueIdentity none r < 2 ^ 40 :=
  Nat.mod_lt _ (by decide)

/-- Why re-establishment was started. -/
inductive Trigger
  | reconfigurationFailure
  | handoverFailure
  | radioLinkFailure
  | other
  deriving Repr, DecidableEq

/-- `reestablishmentCause`. -/
inductive ReestCause
  | reconfigurationFailure
  | handoverFailure
  | otherFailure
  deriving Repr, DecidableEq

/-- Cause of `RRCConnectionReestablishmentRequest`. -/
@[req "REQ-36331-5.3.7.4-014" "REQ-36331-5.3.7.4-015" "REQ-36331-5.3.7.4-016"]
def reestablishmentCause : Trigger → ReestCause
  | .reconfigurationFailure => .reconfigurationFailure
  | .handoverFailure => .handoverFailure
  | _ => .otherFailure

/-- A cell identity pair: C-RNTI and physical cell identity. -/
structure Ident where
  cRnti : Nat
  pci : Nat
  deriving Repr, DecidableEq

/-- The identity: the source PCell after a handover failure, else the PCell
where the trigger occurred. -/
@[req "REQ-36331-5.3.7.4-004" "REQ-36331-5.3.7.4-005"]
def reestablishmentIdentity (t : Trigger) (source current : Ident) : Ident :=
  if t = .handoverFailure then source else current

/-- What can reveal a radio link problem. -/
inductive Problem
  | t310Expiry
  | t312Expiry
  /-- Random access problem from MCG MAC; the flag says whether T300, T301,
  T304 or T311 is running. -/
  | randomAccess (procedureTimer : Bool)
  /-- RLC of an MCG radio bearer reached the maximum retransmissions. -/
  | maxRetransmissions
  deriving Repr, DecidableEq

/-- Whether the MCG radio link has failed (clause 5.3.11.3). -/
@[req "REQ-36331-5.3.11.3-002"]
def rlf : Problem → Bool
  | .randomAccess procedureTimer => !procedureTimer
  | _ => true

/-- A random access problem during a procedure with its own timer is not a
radio link failure. -/
theorem random_access_during_procedure : rlf (.randomAccess true) = false := rfl

end FiveGLean.TS36331.Request
