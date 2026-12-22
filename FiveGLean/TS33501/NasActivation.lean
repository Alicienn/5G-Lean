/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AlgSelection
import FiveGLean.TS24501.Security.Accept

/-!
# TS 33.501 clauses 6.4.3.2, 6.4.4.2 and 6.7.2: order of NAS security activation

The NAS security mode command procedure switches the four protections of a NAS
security context on in a fixed order (clause 6.7.2, steps 1a to 1d, 2a, 2b):

1. the AMF activates integrity protection, sends the Security Mode Command
   (integrity protected, not ciphered), then activates uplink deciphering;
2. the UE verifies the command and, if it passes, starts integrity protection and
   ciphering in both directions, and answers with a Security Mode Complete that is
   ciphered and integrity protected;
3. the AMF starts downlink ciphering only after it received and checked the
   Complete message.

`EndFlags` records which of the four protections one end has switched on for the
context being taken into use. `amfStep` and `ueStep` are the executable
transitions. The theorems state the order (no ciphered message before the
receiver can decipher it, downlink ciphering only after the Complete message),
that a failed verification activates nothing, and, with `FiveGLean.TS24501.Security`,
that messages without integrity protection are refused once integrity is on, that
an unprotected or unchecked message never changes the stored security contexts,
that no message is protected or accepted with a context that has not been taken
into use, and that the receiver's NAS COUNT estimate never decreases.
-/

namespace FiveGLean.TS33501

open FiveGLean.TS24501.Security

/-- The protection a signalling message carries. -/
structure MessageProtection where
  integrity : Bool
  ciphered : Bool
  deriving DecidableEq, Repr

/-- Which protections one end (the AMF or the UE) has switched on for the NAS
security context being taken into use: integrity protection of what it sends
(`integrityTx`) and of what it receives (`integrityRx`), ciphering of what it
sends (`cipherTx`) and deciphering of what it receives (`cipherRx`). -/
structure EndFlags where
  integrityTx : Bool := false
  integrityRx : Bool := false
  cipherTx : Bool := false
  cipherRx : Bool := false
  deriving DecidableEq, Repr

/-- The protection a message sent now gets. -/
def EndFlags.protection (f : EndFlags) : MessageProtection :=
  { integrity := f.integrityTx, ciphered := f.cipherTx }

/-- What happens at the AMF: it sends the command, receives a Complete message
that passes the checks, or one that fails them. -/
inductive AmfEvent where
  | sendCommand
  | completeOk
  | completeBad
  deriving DecidableEq, Repr

/-- The AMF activates integrity protection before it sends the command and
uplink deciphering after it (steps 1a and 1c); it activates downlink ciphering
after the Complete message passed the checks (step 1d). A Complete message with
no command outstanding, or one that fails the checks, changes nothing. -/
def amfStep (f : EndFlags) : AmfEvent → EndFlags
  | .sendCommand => { f with integrityTx := true, integrityRx := true, cipherRx := true }
  | .completeOk => if f.cipherRx then { f with cipherTx := true } else f
  | .completeBad => f

def amfRun (es : List AmfEvent) : EndFlags := es.foldl amfStep {}

/-- The command and its protection: integrity protected, never ciphered. -/
def amfEmitCommand (f : EndFlags) : EndFlags × MessageProtection :=
  let f' := amfStep f .sendCommand
  (f', { integrity := f'.integrityTx, ciphered := false })

/-- The command is always integrity protected and not ciphered (step 1b). -/
theorem amfEmitCommand_protection (f : EndFlags) :
    (amfEmitCommand f).2 = { integrity := true, ciphered := false } := rfl

/-- The command leaves with integrity activated and uplink deciphering on, and
downlink ciphering untouched. -/
theorem amfEmitCommand_flags (f : EndFlags) :
    (amfEmitCommand f).1.integrityTx = true ∧ (amfEmitCommand f).1.cipherRx = true ∧
      (amfEmitCommand f).1.cipherTx = f.cipherTx := ⟨rfl, rfl, rfl⟩

/-- What happens at the UE: the command passes the verification (steps 2a) or
does not. -/
inductive UeEvent where
  | commandOk
  | commandBad
  deriving DecidableEq, Repr

/-- A verified command switches integrity protection and ciphering on in both
directions; a command that fails the verification switches nothing on. -/
def ueStep (f : EndFlags) : UeEvent → EndFlags
  | .commandOk =>
    { integrityTx := true, integrityRx := true, cipherTx := true, cipherRx := true }
  | .commandBad => f

def ueRun (es : List UeEvent) : EndFlags := es.foldl ueStep {}

/-- The Complete message is ciphered and integrity protected (step 2b). -/
def ueCompleteProtection : MessageProtection := { integrity := true, ciphered := true }

/-! ## Order at the AMF -/

/-- Ciphering order at the AMF: downlink ciphering implies uplink deciphering,
which implies integrity protection in both directions. -/
abbrev AmfInv (f : EndFlags) : Prop :=
  (f.cipherTx = true → f.cipherRx = true) ∧
    (f.cipherRx = true → f.integrityTx = true ∧ f.integrityRx = true)

theorem amfInv_init : AmfInv {} := by simp [AmfInv]

theorem amfInv_step {f : EndFlags} (h : AmfInv f) (e : AmfEvent) : AmfInv (amfStep f e) := by
  obtain ⟨h1, h2⟩ := h
  cases e with
  | sendCommand => exact ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  | completeOk =>
    by_cases hc : f.cipherRx = true
    · have e : amfStep f .completeOk = { f with cipherTx := true } := by simp [amfStep, hc]
      rw [e]
      exact ⟨fun _ => hc, h2⟩
    · have e : amfStep f .completeOk = f := by simp [amfStep, hc]
      rw [e]
      exact ⟨h1, h2⟩
  | completeBad => exact ⟨h1, h2⟩

theorem amfFold_inv (es : List AmfEvent) (f : EndFlags) (h : AmfInv f) :
    AmfInv (es.foldl amfStep f) := by
  induction es generalizing f with
  | nil => exact h
  | cons e es ih => exact ih _ (amfInv_step h e)

/-- Whatever the events, the AMF never ciphers downlink without deciphering
uplink, and never deciphers without integrity protection. -/
theorem amfRun_inv (es : List AmfEvent) : AmfInv (amfRun es) :=
  amfFold_inv es {} amfInv_init

theorem amfStep_cipherTx (f : EndFlags) (e : AmfEvent) (h : (amfStep f e).cipherTx = true) :
    f.cipherTx = true ∨ e = .completeOk := by
  cases e with
  | sendCommand => exact Or.inl h
  | completeOk => exact Or.inr rfl
  | completeBad => exact Or.inl h

theorem amfStep_cipherRx (f : EndFlags) (e : AmfEvent) (h : (amfStep f e).cipherRx = true) :
    f.cipherRx = true ∨ e = .sendCommand := by
  cases e with
  | sendCommand => exact Or.inr rfl
  | completeOk =>
    by_cases hc : f.cipherRx = true
    · exact Or.inl hc
    · have e : amfStep f .completeOk = f := by simp [amfStep, hc]
      rw [e] at h
      exact Or.inl h
  | completeBad => exact Or.inl h

theorem amfFold_cipherTx (es : List AmfEvent) (f : EndFlags)
    (h : (es.foldl amfStep f).cipherTx = true) :
    f.cipherTx = true ∨ AmfEvent.completeOk ∈ es := by
  induction es generalizing f with
  | nil => exact Or.inl h
  | cons e es ih =>
    rcases ih (amfStep f e) h with h1 | h1
    · rcases amfStep_cipherTx f e h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by simp [h2])
    · exact Or.inr (by simp [h1])

theorem amfFold_cipherRx (es : List AmfEvent) (f : EndFlags)
    (h : (es.foldl amfStep f).cipherRx = true) :
    f.cipherRx = true ∨ AmfEvent.sendCommand ∈ es := by
  induction es generalizing f with
  | nil => exact Or.inl h
  | cons e es ih =>
    rcases ih (amfStep f e) h with h1 | h1
    · rcases amfStep_cipherRx f e h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by simp [h2])
    · exact Or.inr (by simp [h1])

/-- Downlink ciphering at the AMF starts only after a Complete message passed the
checks (step 1d). -/
@[req "REQ-33501-6.7.2-011" "REQ-33501-6.7.2-019"]
theorem amf_downlink_cipher_needs_complete (es : List AmfEvent)
    (h : (amfRun es).cipherTx = true) : AmfEvent.completeOk ∈ es := by
  rcases amfFold_cipherTx es {} h with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1

/-- ... and only after the command was sent. -/
theorem amf_downlink_cipher_needs_command (es : List AmfEvent)
    (h : (amfRun es).cipherTx = true) : AmfEvent.sendCommand ∈ es := by
  have h2 := (amfRun_inv es).1 h
  rcases amfFold_cipherRx es {} h2 with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1

/-- A Complete message that arrives with no command outstanding is ignored. -/
theorem amf_unsolicited_complete : amfStep {} .completeOk = {} := by decide

/-- A Complete message that fails the checks activates nothing. -/
theorem amf_bad_complete (f : EndFlags) : amfStep f .completeBad = f := rfl

/-! ## Order at the UE -/

/-- The UE switches its four protections on together. -/
abbrev UeUniform (f : EndFlags) : Prop :=
  f.integrityRx = f.integrityTx ∧ f.cipherTx = f.integrityTx ∧ f.cipherRx = f.integrityTx

theorem ueUniform_init : UeUniform {} := by simp [UeUniform]

theorem ueUniform_step {f : EndFlags} (h : UeUniform f) (e : UeEvent) : UeUniform (ueStep f e) := by
  cases e with
  | commandOk => exact ⟨rfl, rfl, rfl⟩
  | commandBad => exact h

theorem ueFold_uniform (es : List UeEvent) (f : EndFlags) (h : UeUniform f) :
    UeUniform (es.foldl ueStep f) := by
  induction es generalizing f with
  | nil => exact h
  | cons e es ih => exact ih _ (ueUniform_step h e)

theorem ueRun_uniform (es : List UeEvent) : UeUniform (ueRun es) :=
  ueFold_uniform es {} ueUniform_init

theorem ueFold_integrity (es : List UeEvent) (f : EndFlags)
    (h : (es.foldl ueStep f).integrityTx = true) :
    f.integrityTx = true ∨ UeEvent.commandOk ∈ es := by
  induction es generalizing f with
  | nil => exact Or.inl h
  | cons e es ih =>
    rcases ih (ueStep f e) h with h1 | h1
    · cases e with
      | commandOk => exact Or.inr (by simp)
      | commandBad => exact Or.inl h1
    · exact Or.inr (by simp [h1])

/-- The UE protects and ciphers only after it verified a command: a command that
fails the verification (modified capabilities, wrong MAC) activates nothing. -/
@[req "REQ-33501-6.7.2-011" "REQ-33501-6.7.2-019"]
theorem ue_activates_only_after_verified_command (es : List UeEvent)
    (h : (ueRun es).integrityTx = true) : UeEvent.commandOk ∈ es := by
  rcases ueFold_integrity es {} h with h1 | h1
  · exact absurd h1 (by decide)
  · exact h1

theorem ue_rejected_commands_activate_nothing (n : Nat) :
    ueRun (List.replicate n .commandBad) = {} := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-! ## The two ends together -/

/-- One command and its answer over a link: the command reaches the UE
(`delivered`), the UE verifies it (`verified`), the Complete message reaches the
AMF (`completeDelivered`). Returns the flags of the AMF and of the UE. -/
def smcRound (delivered verified completeDelivered : Bool) : EndFlags × EndFlags :=
  let a1 := amfStep {} .sendCommand
  let ue := if delivered && verified then ueStep {} .commandOk else ueStep {} .commandBad
  let a2 := if delivered && verified && completeDelivered then amfStep a1 .completeOk else a1
  (a2, ue)

/-- No end ciphers what the other end cannot decipher: the AMF ciphers downlink
only when the UE has downlink deciphering and integrity checking on, the UE
ciphers uplink only when the AMF deciphers uplink. -/
theorem smcRound_ciphering_safe (c p d : Bool) :
    ((smcRound c p d).1.cipherTx = true →
        (smcRound c p d).2.cipherRx = true ∧ (smcRound c p d).2.integrityRx = true) ∧
      ((smcRound c p d).2.cipherTx = true →
        (smcRound c p d).1.cipherRx = true ∧ (smcRound c p d).1.integrityRx = true) := by
  cases c <;> cases p <;> cases d <;> decide

/-- The command always leaves integrity protected, whatever happens next. -/
theorem smcRound_command_protected (c p d : Bool) :
    (smcRound c p d).1.integrityTx = true := by
  cases c <;> cases p <;> cases d <;> decide

/-- The successful procedure ends with everything on at both ends. -/
theorem smcRound_success :
    (smcRound true true true).1 = { integrityTx := true, integrityRx := true, cipherTx := true,
      cipherRx := true } ∧
    (smcRound true true true).2 = { integrityTx := true, integrityRx := true, cipherTx := true,
      cipherRx := true } := by
  decide

/-- If the UE does not verify the command, it activates nothing and the AMF does
not start downlink ciphering. -/
theorem smcRound_unverified (c d : Bool) :
    (smcRound c false d).2 = {} ∧ (smcRound c false d).1.cipherTx = false := by
  cases c <;> cases d <;> decide

/-! ## Messages without protection (clauses 6.4.3.2 and 6.4.4.2) -/

/-- The UE accepts a message without integrity protection only while it has not
activated integrity protection, and then only the messages of TS 24.501
clause 4.4.4.2. -/
@[req "REQ-33501-6.4.3.2-004" "REQ-33501-6.4.3.2-005"]
def ueAcceptsPlain (f : EndFlags) (v : MsgView) : Bool :=
  !f.integrityRx && ueMayProcessUnprotected v

/-- The AMF's counterpart, with the lists of TS 24.501 clause 4.4.4.3. -/
@[req "REQ-33501-6.4.3.2-004" "REQ-33501-6.4.3.2-005"]
def amfAcceptsPlain (f : EndFlags) (v : MsgView) : Bool :=
  !f.integrityRx && amfMayProcessUnprotected v

/-- Once integrity is activated, no message without integrity protection is
accepted, whatever it is. -/
theorem plain_refused_after_activation (f : EndFlags) (hf : f.integrityRx = true)
    (v : MsgView) : ueAcceptsPlain f v = false ∧ amfAcceptsPlain f v = false := by
  simp [ueAcceptsPlain, amfAcceptsPlain, hf]

/-- The UE never accepts without protection a message of the security mode
control procedure, a registration accept or a service accept. -/
theorem ue_never_accepts_plain_command (f : EndFlags) (v : MsgView)
    (hk : v.kind = .securityModeCommand ∨ v.kind = .other) :
    ueAcceptsPlain f v = false := by
  rcases hk with hk | hk <;> simp [ueAcceptsPlain, ueMayProcessUnprotected, hk]

/-- The rejects with these causes are never processed without protection, so a
forged reject cannot trigger the handling reserved for authentic ones. -/
theorem plain_registrationReject_excluded (f : EndFlags) (v : MsgView) (c : Nat)
    (hk : v.kind = .registrationReject) (hv : v.cause = some c)
    (hc : c = 76 ∨ c = 78 ∨ c = 81 ∨ c = 82) : ueAcceptsPlain f v = false := by
  rcases hc with rfl | rfl | rfl | rfl <;> simp [ueAcceptsPlain, ueMayProcessUnprotected, hk, hv]

theorem plain_serviceReject_excluded (f : EndFlags) (v : MsgView) (c : Nat)
    (hk : v.kind = .serviceReject) (hv : v.cause = some c) (hc : c = 76 ∨ c = 78) :
    ueAcceptsPlain f v = false := by
  rcases hc with rfl | rfl <;> simp [ueAcceptsPlain, ueMayProcessUnprotected, hk, hv]

variable {A : Algorithms} {classify : Bytes → MsgView} {p : CheckParams} {r r' : RxSide}
  {pdu : Pdu} {v : Verdict}

/-- The detailed UE receiver agrees with the flag abstraction: a plain message is
processed exactly when the flags allow it. -/
theorem ueReceive_plain_agrees (f : EndFlags) (m : Bytes) (h : f.integrityRx = r.established) :
    (ueReceive A classify p r (.plain m)).1 ≠ .discard ↔
      ueAcceptsPlain f (classify m) = true := by
  have h' : f.integrityRx = r.established := h
  cases hr : r.established <;> cases hv : ueMayProcessUnprotected (classify m) <;>
    simp [ueReceive, ueAcceptsPlain, hr, hv, h']

/-- A message without protection never changes the stored security contexts or
the secure-exchange flag, at the UE. -/
theorem ueReceive_plain_keeps_rx (m : Bytes) : (ueReceive A classify p r (.plain m)).2 = r := by
  simp only [ueReceive]
  split <;> (try split) <;> rfl

theorem amfReceive_plain_keeps_rx (m : Bytes) : (amfReceive A classify p r (.plain m)).2 = r := by
  simp only [amfReceive]
  split <;> (try split) <;> rfl

/-- A message that is discarded or processed without a successful integrity
check leaves the UE's security contexts, NAS COUNTs and flag untouched: forged
or corrupted messages cannot corrupt an established context. -/
theorem ueReceive_unchecked_keeps_rx (h : ueReceive A classify p r pdu = (v, r'))
    (hv : v = .discard ∨ ∃ m, v = .process m false) : r' = r := by
  rcases hv with rfl | ⟨m0, rfl⟩ <;> cases pdu <;> simp only [ueReceive] at h
  all_goals (repeat' split at h)
  all_goals simp_all

theorem amfReceive_unchecked_keeps_rx (h : amfReceive A classify p r pdu = (v, r'))
    (hv : v = .discard ∨ ∃ m, v = .process m false) : r' = r := by
  rcases hv with rfl | ⟨m0, rfl⟩ <;> cases pdu <;> simp only [amfReceive] at h
  all_goals (repeat' split at h)
  all_goals simp_all

/-! ## No protection with a context that is not taken into use -/

/-- A partial context (no algorithms selected yet) protects nothing. -/
theorem protect_needs_full_context (c : SecCtx) (hc : c.algs = none) (b : Fin 32)
    (d : Direction) (s : Sht) (m : Bytes) : protect A c b d s m = .release := by
  simp [FiveGLean.TS24501.Security.protect, hc]

/-- ... and accepts nothing. -/
theorem check_needs_full_context (c : SecCtx) (hc : c.algs = none) (b : Fin 32)
    (d : Direction) (g : Bool) (ch : Estimate) (s : Sealed) :
    check A c b d g ch s = .fail := by
  simp [FiveGLean.TS24501.Security.check, hc]

/-! ## NAS COUNT never goes back (replay protection) -/

theorem max_toNat_ge_left (a b : NasCount) : a.toNat ≤ (a.max b).toNat := by
  unfold NasCount.max
  by_cases h : a ≤ b
  · rw [if_pos h]; exact h
  · rw [if_neg h]; exact Nat.le_refl _

theorem max_toNat_ge_right (a b : NasCount) : b.toNat ≤ (a.max b).toNat := by
  unfold NasCount.max
  by_cases h : a ≤ b
  · rw [if_pos h]; exact Nat.le_refl _
  · rw [if_neg h]
    have h' : ¬ a.toNat ≤ b.toNat := h
    omega

theorem accept_largest {rx rx' : Rx} {e : NasCount} (h : rx.accept e = some rx') :
    rx'.largest = some (match rx.largest with | none => e | some s => s.max e) := by
  unfold Rx.accept at h
  split at h
  · cases h
  · cases h; rfl

/-- Accepting a message never lowers the largest accepted NAS COUNT, and the
accepted value is at most the new largest one. -/
theorem accept_largest_mono {rx rx' : Rx} {e : NasCount} (h : rx.accept e = some rx') :
    (∀ s, rx.largest = some s → ∃ s', rx'.largest = some s' ∧ s.toNat ≤ s'.toNat) ∧
      ∃ s', rx'.largest = some s' ∧ e.toNat ≤ s'.toNat := by
  have h1 := accept_largest h
  constructor
  · intro s hs
    rw [hs] at h1
    exact ⟨s.max e, h1, max_toNat_ge_left s e⟩
  · cases hl : rx.largest with
    | none => rw [hl] at h1; exact ⟨e, h1, Nat.le_refl _⟩
    | some s => rw [hl] at h1; exact ⟨s.max e, h1, max_toNat_ge_right s e⟩

end FiveGLean.TS33501
