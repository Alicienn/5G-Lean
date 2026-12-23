/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.011: transports, parallel and successive transfers, timers

Clauses 2 (which lower layer carries SMS, and the fallback from GPRS), 3.2, 5.1, 5.4 and 6.1
(several transactions at once) and 10 (timer values).
-/

namespace FiveGLean.TS24011

/-! ## Lower layers (clause 2) -/

/-- The access on which the mobile is served. -/
inductive AccessMode where
  | gsm
  | gprs
  | iu
  | s1
  | n1
  deriving DecidableEq, Repr

/-- The bearer of the CM sublayer. The short message service of GPRS runs on a PDTCH. -/
@[req "REQ-24011-2.2-001"]
inductive Bearer where
  /-- MM connection on an SDCCH or SACCH channel. -/
  | mm
  /-- LLC frames on a PDTCH, unacknowledged mode, SAPI 7. -/
  | llc
  | gmm
  | emm
  | fiveGmm
  deriving DecidableEq, Repr

/-- The kind of mobile: whether it is attached for circuit and packet switched service. -/
structure Attachment where
  circuit : Bool
  packet : Bool
  deriving DecidableEq, Repr

/-- The bearers a mobile may use in each access mode. In S1 mode the network may choose
either service; in N1 mode SMS goes over 5GMM. -/
@[req "REQ-24011-2.4-003" "REQ-24011-2.4-004" "REQ-24011-2.5-002" "REQ-24011-2.5-003"]
def bearers (a : Attachment) : AccessMode → List Bearer
  | .gsm => if a.circuit then [.mm] else []
  | .gprs => (if a.circuit then [.mm] else []) ++ if a.packet then [.llc] else []
  | .iu => (if a.circuit then [.mm] else []) ++ if a.packet then [.gmm] else []
  | .s1 => (if a.circuit then [.mm] else []) ++ if a.packet then [.emm] else []
  | .n1 => [.fiveGmm]

/-- A mobile attached for the service of an access mode can send and receive short
messages there. -/
@[req "REQ-24011-2.4-001" "REQ-24011-2.5-001" "REQ-24011-2.5A-001" "REQ-24011-2.5B-001"]
theorem bearers_nonempty (a : Attachment) (m : AccessMode) (h : a.packet = true)
    (hm : m ≠ .gsm) : bearers a m ≠ [] := by
  cases m <;> simp_all [bearers]

/-- In S1 mode a mobile attached for packet service only uses the EMM sublayer, and with
both attachments the network chooses. -/
@[req "REQ-24011-2.5A-002" "REQ-24011-2.5A-003" "REQ-24011-2-001"]
def s1Bearer (a : Attachment) (networkChoosesCircuit : Bool) : Bearer :=
  if a.circuit && (networkChoosesCircuit || !a.packet) then .mm else .emm

theorem s1Bearer_packetOnly (n : Bool) : s1Bearer ⟨false, true⟩ n = .emm := by
  cases n <;> rfl

/-- The service access point used for SMS: SAPI 3 of the radio layer (also over Iu, in the
RANAP direct transfer), SAPI 7 of LLC for GPRS. -/
@[req "REQ-24011-2.5-006" "REQ-24011-2.4-002"]
def sapi : Bearer → Option Nat
  | .mm => some 3
  | .gmm => some 3
  | .llc => some 7
  | _ => none

/-- The side that establishes the acknowledged mode of SAPI 3: the mobile for a mobile
originated transfer, the network for a mobile terminated one. -/
@[req "REQ-24011-2.3-001"]
def establishesSapi3 (mobileOriginated : Bool) : Bool × Bool := (mobileOriginated, !mobileOriginated)

theorem one_side_establishes (mo : Bool) :
    (establishesSapi3 mo).1 ≠ (establishesSapi3 mo).2 := by cases mo <;> simp [establishesSapi3]

/-- Only the network releases the acknowledged mode, and it may also keep it for further
short messages. -/
@[req "REQ-24011-2.3-003" "REQ-24011-2.3-004"]
def releasesSapi3 (network moreMessages : Bool) : Bool := network && !moreMessages

/-- A class A or B mobile (attached for both services) asks its mobility management which
transport to use for a mobile originated message, over GPRS and Iu. -/
@[req "REQ-24011-2.4-005" "REQ-24011-2.5-004"]
def asksMobilityManagement (a : Attachment) (m : AccessMode) : Bool :=
  a.circuit && a.packet && (m == .gprs || m == .iu)

/-- In Iu mode all signalling is integrity protected. -/
@[req "REQ-24011-2.1-001"]
def integrityRequired (m : AccessMode) : Bool := m == .iu

/-! ## Fallback from GPRS (clause 2.6) -/

structure Fallback where
  /-- The mobile prefers to send SMS over GPRS. -/
  prefersGprs : Bool
  /-- It uses the circuit switched domain for a while. -/
  useCircuit : Bool
  deriving DecidableEq, Repr

/-- Why an SMS transfer over GPRS failed. -/
inductive GprsFailure where
  /-- RP-ERROR with cause 69. -/
  | notImplemented
  | noResponse
  /-- RP-ERROR with another cause: falling back is an implementation option. -/
  | other
  deriving DecidableEq, Repr

/-- After a failure on GPRS a mobile attached to the circuit switched domain uses it. -/
@[req "REQ-24011-2.6-001" "REQ-24011-2.6-002" "REQ-24011-2.6-005"]
def onGprsFailure (s : Fallback) (circuitAttached optionOnOther : Bool) : GprsFailure → Fallback
  | .notImplemented | .noResponse => { s with useCircuit := circuitAttached }
  | .other => { s with useCircuit := circuitAttached && optionOnOther }

/-- Selecting another PLMN brings a mobile that prefers GPRS back to it. -/
@[req "REQ-24011-2.6-003"]
def onPlmnChange (s : Fallback) : Fallback :=
  if s.prefersGprs then { s with useCircuit := false } else s

/-- The user is told when both domains failed. -/
@[req "REQ-24011-2.6-004"]
def informUser (gprsFailed circuitFailed : Bool) : Bool := gprsFailed && circuitFailed

theorem onPlmnChange_reverts (s : Fallback) (h : s.prefersGprs = true) :
    (onPlmnChange s).useCircuit = false := by simp [onPlmnChange, h]

/-! ## Device triggering (clause 2.7) -/

/-- On a device triggering message asking for a non-IP PDN connection, a UE attached to EPS
that supports it asks the session management for one. -/
@[req "REQ-24011-2.7-001"]
def requestsNonIpPdn (epsAttached nonIpSupported triggerSupported asksNonIp : Bool) : Bool :=
  epsAttached && nonIpSupported && triggerSupported && asksNonIp

/-! ## Parallel and successive transfers (clauses 3.2, 5.1, 5.4, 6.1) -/

/-- Direction of a short message transfer. -/
inductive Transfer where
  | mobileOriginated
  | mobileTerminated
  deriving DecidableEq, Repr

/-- A new transfer may start only when none runs in the same direction, so two entities of
each kind are enough. -/
@[req "REQ-24011-3.2-001" "REQ-24011-3.2-002" "REQ-24011-3.2-003" "REQ-24011-3.2-004"]
def mayStart (running : List Transfer) (t : Transfer) : Bool := !running.contains t

/-- Starting only when allowed keeps at most two transfers, one per direction. -/
@[req "REQ-24011-5.1-001" "REQ-24011-6.1-001"]
theorem running_le_two {running : List Transfer} (h : running.Nodup) : running.length ≤ 2 := by
  have : running.length ≤ [Transfer.mobileOriginated, Transfer.mobileTerminated].length :=
    List.Nodup.length_le_of_subset h fun x _ => by cases x <;> simp
  simpa using this

theorem mayStart_nodup {running : List Transfer} {t : Transfer} (h : running.Nodup)
    (ht : mayStart running t = true) : (t :: running).Nodup := by
  simp only [mayStart, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ht
  exact List.nodup_cons.mpr ⟨ht, h⟩

/-- The transaction identifier value of a successive transfer: the next of the seven. -/
@[req "REQ-24011-5.4-004" "REQ-24011-5.4-007"]
def nextTi (v : Fin 7) : Fin 7 := v + 1

theorem nextTi_ne (v : Fin 7) : nextTi v ≠ v := by
  revert v
  decide

/-- What the mobile does with its connection when it has another message to send. -/
structure Successive where
  /-- Circuit switched domain, where a new MM connection needs a CM SERVICE REQUEST. -/
  circuitSwitched : Bool
  /-- The final CP-DATA (with the RP-ACK) of the current transfer has been received. -/
  finalDataReceived : Bool
  deriving DecidableEq, Repr

/-- The next CP-DATA, or the new MM connection, waits for the final CP-DATA of the current
transfer. -/
@[req "REQ-24011-5.4-005" "REQ-24011-5.4-008"]
def maySendNext (s : Successive) : Bool := s.finalDataReceived

/-- Over the circuit switched domain the new connection is asked for with a CM SERVICE
REQUEST before the final CP-ACK of the old one. -/
@[req "REQ-24011-5.4-002"]
def serviceRequestFirst (s : Successive) : Bool := s.circuitSwitched

/-- Whether the final CP-ACK may still be sent: over the circuit switched domain until the
new CP-DATA goes, over the packet switched one never, the new CP-DATA taking its place. -/
@[req "REQ-24011-5.4-003" "REQ-24011-5.4-006"]
def finalAckAllowed (s : Successive) (afterNextData : Bool) : Bool :=
  s.circuitSwitched && !afterNextData

/-- A CP-DATA carrying an RPDU with another transaction identifier is taken as the lost
CP-ACK followed by the new message; over the circuit switched domain the mobile's CP-DATA
comes after a CM SERVICE REQUEST. -/
@[req "REQ-24011-5.4-010" "REQ-24011-5.4-011" "REQ-24011-5.4-012" "REQ-24011-5.4-013"]
def implicitAck (awaited received : Nat) (carriesRpdu circuitSwitched serviceRequest : Bool)
    (mobileOriginated : Bool) : Bool :=
  carriesRpdu && received != awaited &&
    (!mobileOriginated || !circuitSwitched || serviceRequest)

theorem implicitAck_other_transaction {a r : Nat} {c cs sr mo : Bool}
    (h : implicitAck a r c cs sr mo = true) : r ≠ a := by
  simp only [implicitAck, Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.2

/-! ## Timers (clause 10) -/

/-- The radio condition that lengthens the timers. -/
inductive Coverage where
  | normal
  /-- NB-S1 or NB-N1 mode. -/
  | narrowBand
  /-- CE mode B capable, in wide band S1 or N1 mode with coverage enhancement. -/
  | enhancedCoverage
  deriving DecidableEq, Repr

/-- A timer value in seconds lies strictly between the two bounds. -/
def Within (bounds : Nat × Nat) (t : Nat) : Prop := bounds.1 < t ∧ t < bounds.2

instance (b : Nat × Nat) (t : Nat) : Decidable (Within b t) := by unfold Within; infer_instance

@[req "REQ-24011-10.1-001" "REQ-24011-10.2-001" "REQ-24011-10.2-002"]
def tr1mBounds : Coverage → Nat × Nat
  | .normal => (35, 45)
  | .narrowBand => (35 + 360, 45 + 360)
  | .enhancedCoverage => (195, 205)

@[req "REQ-24011-10.1-002"]
def tramBounds : Nat × Nat := (25, 35)

@[req "REQ-24011-10.1-003"]
def tr2mBounds : Nat × Nat := (12, 20)

/-- No value of TR1M suits two coverage conditions. -/
theorem tr1m_disjoint {a b : Coverage} {t : Nat} (ha : Within (tr1mBounds a) t)
    (hb : Within (tr1mBounds b) t) : a = b := by
  unfold Within at ha hb
  cases a <;> cases b <;> simp only [tr1mBounds] at ha hb <;> first | rfl | omega

/-- The lengthening of TC1, in seconds, for the first transmission and for
retransmissions. -/
def tc1Extension (c : Coverage) (retransmission : Bool) : Nat :=
  match c with
  | .normal => 0
  | .narrowBand => if retransmission then 40 else 240
  | .enhancedCoverage => 40

end FiveGLean.TS24011
