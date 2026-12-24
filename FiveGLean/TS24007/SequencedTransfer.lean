/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24007.Format

/-!
# TS 24.007 clause 11.2.3.2.3: sequenced message transfer operation

Upper layer messages sent from the mobile station over the RR sub-layer can be
duplicated by the data link layer (channel change, RLC re-establishment,
inter-system change). Each message of an *upper layer message flow* carries a
send sequence number N(SD) in bits 7 (and 8) of its message type octet, so the
core network can discard duplicates.

The flows are MM+CC+SS (via CS domain), GCC, BCC and LCS. 5GMM and 5GSM (and
GMM, EMM, SM, ESM, SMS, SS via PS domain, TC) do not use layer-3 sequence
numbering (`flowOf_fiveGMM`, `flowOf_fiveGSM`). The model is a pair of
computable step functions, one for the mobile station and one for the core
network.
-/

namespace FiveGLean.TS24007.Sequenced

/-- The upper layer message flows. -/
inductive Flow where
  | mmCcSs | gcc | bcc | lcs
  deriving Repr, DecidableEq

/-- The flow a protocol's messages belong to, if any (clause 11.2.3.2.3). -/
def flowOf : L3Protocol → Option Flow
  | .mm | .callControl | .ss => some .mmCcSs
  | .groupCallControl => some .gcc
  | .broadcastCallControl => some .bcc
  | .lcs => some .lcs
  | _ => none

theorem flowOf_fiveGMM : flowOf .fiveGMM = none := rfl
theorem flowOf_fiveGSM : flowOf .fiveGSM = none := rfl

/-- Release of the core network or of the mobile station. -/
inductive Release where
  | rel98OrEarlier
  | rel99OrLater
  deriving Repr, DecidableEq

/-- Modulus of V(SD) for a flow, given the release of the core network the RR
connection started with (clause 11.2.3.2.3.1.1). -/
def modulus (cn : Release) : Flow → Nat
  | .mmCcSs => match cn with
    | .rel98OrEarlier => 2
    | .rel99OrLater => 4
  | _ => 2

/-- Mobile station state: one V(SD) per flow and the modulus fixed for the
duration of the RR connection. -/
structure MsState where
  /-- Whether the sequenced message transfer operation is running. -/
  active : Bool
  /-- Send state variable of each flow. -/
  vsd : Flow → Nat
  /-- Modulus in use for each flow. -/
  modulo : Flow → Nat

/-- Events seen by the mobile station. -/
inductive MsEvent where
  /-- RR connection established with a core network of the given release. -/
  | rrEstablished (cn : Release)
  /-- A numbered message of the flow is designated for transmission. -/
  | send (f : Flow)
  /-- Successful completion of SRVCC handover. -/
  | srvccCompleted
  /-- Inter-system change between A/Gb mode and Iu mode. -/
  | interSystemChange
  /-- UMTS SRNC relocation. -/
  | srncRelocation
  /-- RR connection release. -/
  | rrReleased

/-- Initial state: no RR connection. -/
def MsState.initial : MsState := ⟨false, fun _ => 0, fun _ => 2⟩

/-- Mobile station step. A `send f` outputs the N(SD) given to the message,
equal to V(SD), and increments V(SD) by one with the modulus of the flow
(clauses 11.2.3.2.3.1.1 and 11.2.3.2.3.1.2). Establishing the RR connection
sets every V(SD) to 0; so does SRVCC handover, after which MM+CC+SS uses
modulo 4 until the RR connection is released (see AMB-0004). Inter-system
change and SRNC relocation do not terminate the operation. -/
@[req "REQ-24007-11.2.3.2.3.1.1-001" "REQ-24007-11.2.3.2.3.1.1-002"
  "REQ-24007-11.2.3.2.3.1.1-003" "REQ-24007-11.2.3.2.3.1.1-004"
  "REQ-24007-11.2.3.2.3.1.1-005" "REQ-24007-11.2.3.2.3.1.1-006"
  "REQ-24007-11.2.3.2.3.2.1-001" "REQ-24007-11.2.3.2.3.2.3-001"
  "REQ-24007-11.2.3.2.3.2.3-002"]
def msStep (s : MsState) : MsEvent → MsState × List (Flow × Nat)
  | .rrEstablished cn => (⟨true, fun _ => 0, modulus cn⟩, [])
  | .send f =>
    if s.active then
      (⟨true, fun g => if g = f then (s.vsd f + 1) % s.modulo f else s.vsd g, s.modulo⟩,
        [(f, s.vsd f)])
    else (s, [])
  | .srvccCompleted => (⟨true, fun _ => 0, modulus .rel99OrLater⟩, [])
  | .interSystemChange => (s, [])
  | .srncRelocation => (s, [])
  | .rrReleased => ({ s with active := false }, [])

/-- Runs the mobile station on a list of events and collects the outputs. -/
def msRun (s : MsState) : List MsEvent → MsState × List (Flow × Nat)
  | [] => (s, [])
  | e :: es =>
    let (s', o) := msStep s e
    let (s'', os) := msRun s' es
    (s'', o ++ os)

/-- Inter-system change and SRNC relocation leave V(SD) unchanged. -/
theorem msStep_interSystemChange (s : MsState) : (msStep s .interSystemChange).1 = s := rfl
theorem msStep_srncRelocation (s : MsState) : (msStep s .srncRelocation).1 = s := rfl

/-- Core network check of a received N(SD) against the reference value (the
N(SD) of the last accepted message, or the value received during a MOCN
redirection). `none` means there is no reference yet. GCC, BCC, LCS and a
Release 98 or earlier MS: identical numbers mean a duplicate. Release 99 or
later MS on MM+CC+SS: accept only the increment by one modulo 4
(clause 11.2.3.2.3.2.2). -/
def cnAccepts (f : Flow) (ms : Release) (reference : Option Nat) (nsd : Nat) : Bool :=
  match reference with
  | none => true
  | some r =>
    match f, ms with
    | .mmCcSs, .rel99OrLater => nsd == (r + 1) % 4
    | _, _ => nsd != r

/-- Core network step for one flow: the reference becomes the N(SD) of the
message if it is accepted; a discarded message changes nothing. -/
@[req "REQ-24007-11.2.3.2.3.2.2-003"]
def cnStep (f : Flow) (ms : Release) (reference : Option Nat) (nsd : Nat) :
    Option Nat × Bool :=
  if cnAccepts f ms reference nsd then (some nsd, true) else (reference, false)

/-- The core network keeps one reference per upper layer message flow: a
message is compared with the previous accepted message of the same flow, and
the references of the other flows are untouched. -/
@[req "REQ-24007-11.2.3.2.3.2.2-001" "REQ-24007-11.2.3.2.3.2.2-002"]
def cnReceive (ms : Release) (references : Flow → Option Nat) (f : Flow) (nsd : Nat) :
    (Flow → Option Nat) × Bool :=
  let step := cnStep f ms (references f) nsd
  (fun g => if g = f then step.1 else references g, step.2)

/-- Clause 11.2.3.2.3.2.2, shared network with a MOCN configuration: the core
network node the mobile station was redirected to compares the first MM+CC+SS
message with the N(SD) received during the redirection procedure. -/
@[req "REQ-24007-11.2.3.2.3.2.2-004" "REQ-24007-11.2.3.2.3.2.2-005"
  "REQ-24007-11.2.3.2.3.2.2-006"]
def cnFirstAfterRedirection (ms : Release) (nsdFromRedirection nsd : Nat) : Option Nat × Bool :=
  cnStep .mmCcSs ms (some nsdFromRedirection) nsd

/-- A Release 99 or later CN accepts the next number of the MS's sequence and
discards a duplicate of the last accepted message. -/
theorem rel99_next_accepted (r : Nat) :
    cnAccepts .mmCcSs .rel99OrLater (some r) ((r + 1) % 4) = true := by
  simp [cnAccepts]

theorem rel99_duplicate_discarded (r : Nat) :
    cnAccepts .mmCcSs .rel99OrLater (some r) r = false := by
  simp [cnAccepts]; omega

theorem duplicate_discarded (f : Flow) (ms : Release) (r : Nat)
    (h : ¬ (f = .mmCcSs ∧ ms = .rel99OrLater)) : cnAccepts f ms (some r) r = false := by
  cases f <;> cases ms <;> simp_all [cnAccepts]

end FiveGLean.TS24007.Sequenced
