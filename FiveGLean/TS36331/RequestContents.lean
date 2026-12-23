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
  | mtEdt
  | upper (n : Nat)
  deriving Repr, DecidableEq

/-- The access the `mo-VoiceCall` rules look at. -/
inductive Call
  /-- Mobile originating MMTEL voice. -/
  | voice
  /-- After EPS fallback for IMS voice, triggered by `voiceFallbackIndication`. -/
  | epsFallback
  /-- Mobile originating MMTEL video. -/
  | video
  | other
  deriving Repr, DecidableEq

/-- What the cause depends on. -/
structure CauseCtx where
  /-- Release with redirect with `mpsPriorityIndication` led here. -/
  mpsRedirect : Bool
  call : Call
  /-- The UE supports the `mo-VoiceCall` cause. -/
  supportsVoiceCause : Bool
  /-- The UE supports it for MMTEL video. -/
  supportsVideoCause : Bool
  /-- SIB2 includes `voiceServiceCauseIndication`. -/
  voiceIndication : Bool
  /-- SIB2 includes `videoServiceCauseIndication`. -/
  videoIndication : Bool
  /-- The upper layer cause is `highPriorityAccess`. -/
  upperHighPriority : Bool
  /-- The upper layer cause is `emergency`. -/
  upperEmergency : Bool
  upper : Nat
  deriving Repr, DecidableEq

/-- Whether a `mo-VoiceCall` rule applies. -/
def moVoiceCallApplies (c : CauseCtx) : Bool :=
  match c.call with
  | .voice => c.supportsVoiceCause && c.voiceIndication && !c.upperHighPriority
  | .epsFallback => c.supportsVoiceCause && c.voiceIndication && !c.upperHighPriority &&
      !c.upperEmergency
  | .video => c.supportsVideoCause && c.videoIndication && !c.upperHighPriority
  | .other => false

/-- The cause of `RRCConnectionRequest` from an E-UTRAN connected to EPC. -/
@[req "REQ-36331-5.3.3.3-062" "REQ-36331-5.3.3.3-063" "REQ-36331-5.3.3.3-064"
  "REQ-36331-5.3.3.3-065"]
def establishmentCause (c : CauseCtx) : Cause :=
  if c.mpsRedirect then .highPriorityAccess
  else if moVoiceCallApplies c then .moVoiceCall
  else .upper c.upper

/-- The cause of `RRCConnectionResumeRequest` from a suspended connection; the
EPS fallback rule is for establishment only. -/
@[req "REQ-36331-5.3.3.3-013" "REQ-36331-5.3.3.3-014" "REQ-36331-5.3.3.3-015"
  "REQ-36331-5.3.3.3-017"]
def resumeCause (mtEdt : Bool) (c : CauseCtx) : Cause :=
  if c.mpsRedirect then .highPriorityAccess
  else if c.call != .epsFallback && moVoiceCallApplies c then .moVoiceCall
  else if mtEdt then .mtEdt
  else .upper c.upper

/-- UP-EDT for mobile terminating calls uses `mt-EDT`, when no priority or
`mo-VoiceCall` rule applies. -/
@[req "REQ-36331-5.3.3.3-016"]
theorem resume_mtEdt (c : CauseCtx) (h : c.mpsRedirect = false) (h' : moVoiceCallApplies c = false) :
    resumeCause true c = .mtEdt := by
  simp [resumeCause, h, h']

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
where the trigger occurred. An NB-IoT UE without AS security sends none. -/
@[req "REQ-36331-5.3.7.4-004" "REQ-36331-5.3.7.4-005"]
def reestablishmentIdentity (nbUnsecured : Bool) (t : Trigger) (source current : Ident) :
    Option Ident :=
  if nbUnsecured then none
  else some (if t = .handoverFailure then source else current)

/-- What can reveal a radio link problem. -/
inductive Problem
  | t310Expiry
  | t312Expiry
  /-- Random access problem from MCG MAC; the flag says whether T300, T301,
  T304 or T311 is running. -/
  | randomAccess (procedureTimer : Bool)
  /-- RLC of an MCG radio bearer reached the maximum retransmissions;
  `onPCell` says that the RLC entity is allowed to send on the PCell. -/
  | maxRetransmissions (onPCell : Bool)
  /-- T318 expired; the flag says whether SIB31 (SIB31-NB) was acquired. -/
  | t318Expiry (sib31Acquired : Bool)
  /-- `t-Service` was reached; the flag says whether it is broadcast. -/
  | tServiceReached (broadcast : Bool)
  deriving Repr, DecidableEq

/-- Whether the MCG radio link has failed (clause 5.3.11.3). -/
@[req "REQ-36331-5.3.11.3-002"]
def rlf : Problem → Bool
  | .randomAccess procedureTimer => !procedureTimer
  | .maxRetransmissions onPCell => onPCell
  | .t310Expiry => true
  | .t312Expiry => true
  | .t318Expiry sib31Acquired => !sib31Acquired
  | .tServiceReached broadcast => broadcast

/-- A random access problem during a procedure with its own timer is not a
radio link failure. -/
theorem random_access_during_procedure : rlf (.randomAccess true) = false := rfl

end FiveGLean.TS36331.Request
