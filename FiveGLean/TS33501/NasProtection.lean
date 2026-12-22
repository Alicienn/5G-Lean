/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.SecurityModeAlg

/-!
# TS 33.501 clause 6.4: NAS security mechanisms

The parameters of the NAS algorithms, the two NAS connections (3GPP and non-3GPP)
sharing one security context, when NAS COUNTs restart, activation of the
protections, and the protection of the initial NAS message. Message protection
and replay checking themselves are `FiveGLean.TS24501.Security`.
-/

namespace FiveGLean.TS33501

open FiveGLean.TS24501.Security

/-- The NAS connection identifier: `0x01` for 3GPP access, `0x02` for non-3GPP. -/
@[req "REQ-33501-6.4.2.2-002" "REQ-33501-6.4.2.2-001"]
def nasConnectionId : Access → Fin 32
  | .threeGpp => 1
  | .nonThreeGpp => 2

/-- The two connections have different identifiers, hence separate algorithm
inputs. -/
theorem nasConnectionId_injective (a b : Access) (h : nasConnectionId a = nasConnectionId b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | simp [nasConnectionId] at h

/-- The inputs are set as follows for every 128-bit NAS integrity algorithm, and
NAS COUNT is the overflow counter followed by the sequence number. -/
@[req "REQ-33501-6.4.3.1-001" "REQ-33501-6.4.3.1-006"]
theorem nasCount_value (c : NasCount) : c.toNat = c.overflow.val * 256 + c.sqn.val := rfl

/-- Inputs of a 128-bit NAS integrity or ciphering algorithm. -/
structure NasAlgInput where
  key : Octets
  bearer : Fin 32
  /-- 0 uplink, 1 downlink. -/
  direction : Bool
  count : BitVec 32
  deriving DecidableEq, Repr

/-- KEY is K_NASint, BEARER the connection identifier, DIRECTION 0 for uplink and
1 for downlink, COUNT the 24-bit NAS COUNT padded with 8 zero bits. -/
@[req "REQ-33501-6.4.3.1-002" "REQ-33501-6.4.3.1-003" "REQ-33501-6.4.3.1-004" "REQ-33501-6.4.3.1-005"]
def nasIntegrityInput (kNasInt : Octets) (a : Access) (downlink : Bool) (c : NasCount) :
    NasAlgInput :=
  { key := kNasInt, bearer := nasConnectionId a, direction := downlink, count := c.toCount32 }

/-- Ciphering takes the same inputs with K_NASenc, plus the key stream length. -/
@[req "REQ-33501-6.4.4.1-001"]
def nasCipherInput (kNasEnc : Octets) (a : Access) (downlink : Bool) (c : NasCount)
    (length : Nat) : NasAlgInput × Nat :=
  ({ nasIntegrityInput kNasEnc a downlink c with }, length)

/-- Two inputs with the same key, connection and direction but different counts
are different, so no keystream is reused. -/
theorem nasIntegrityInput_count_inj (k : Octets) (a : Access) (d : Bool) (c c' : NasCount)
    (h : nasIntegrityInput k a d c = nasIntegrityInput k a d c') : c = c' := by
  simp only [nasIntegrityInput, NasAlgInput.mk.injEq] at h
  refine NasCount.toNat_inj ?_
  rw [← NasCount.toCount32_toNat c, ← NasCount.toCount32_toNat c', h.2.2.2]

/-- Events after which all NAS COUNT pairs of a context may restart at 0. -/
inductive CountReset where
  | newPartialNativeContext
  | mappedContextFromEps
  | newKamfAtTargetAmf
  deriving DecidableEq, Repr

/-- The only other events: the counts are kept. -/
inductive ContextEvent where
  | reset (r : CountReset)
  | moveBetweenAmfs
  | reactivate
  deriving DecidableEq, Repr

/-- A pair of NAS COUNTs per connection. -/
structure NasCountPairs where
  threeGpp : Nat × Nat := (0, 0)
  nonThreeGpp : Nat × Nat := (0, 0)
  deriving DecidableEq, Repr

/-- The NAS COUNTs restart at the start value, 0, only when a new K_AMF is
taken into use. -/
@[req "REQ-33501-6.4.5-001" "REQ-33501-6.4.5-002" "REQ-33501-6.4.5-003" "REQ-33501-6.4.5-004"]
def countsAfter (e : ContextEvent) (c : NasCountPairs) : NasCountPairs :=
  match e with
  | .reset _ => {}
  | .moveBetweenAmfs | .reactivate => c

theorem counts_kept_without_new_kamf (e : ContextEvent) (c : NasCountPairs)
    (h : ∀ r, e ≠ .reset r) : countsAfter e c = c := by
  cases e <;> first | rfl | exact absurd rfl (h _)

/-! ## Activation -/

/-- How NAS security gets activated. -/
inductive Activation where
  | securityModeControl
  | handoverFromEpc
  deriving DecidableEq, Repr

/-- State of the NAS protections of a connection. -/
structure NasProtections where
  integrity : Option AlgId := none
  ciphering : Option AlgId := none
  deriving DecidableEq, Repr

@[req "REQ-33501-6.4.3.2-001" "REQ-33501-6.4.4.2-001" "REQ-33501-6.4.3.0-001" "REQ-33501-6.4.4.0-001"]
def activateNas (_ : Activation) (a : ChosenAlgs) : NasProtections :=
  { integrity := some a.integrity, ciphering := some a.ciphering }

/-- Replay protection comes with integrity protection, except with NIA0. -/
@[req "REQ-33501-6.4.3.2-002" "REQ-33501-6.4.3.2-003"]
def replayProtectionOn (p : NasProtections) : Bool :=
  match p.integrity with
  | some a => a != 0
  | none => false

/-- A change of algorithms never downgrades a real integrity algorithm to the
null one; once activated, integrity stays on while the context exists. -/
@[req "REQ-33501-6.4.3.2-007" "REQ-33501-6.4.3.2-006" "REQ-33501-6.4.4.2-004"]
def changeAlgs (p : NasProtections) (a : ChosenAlgs) : NasProtections :=
  match p.integrity with
  | some i => if i != 0 && a.integrity == 0 then p else activateNas .securityModeControl a
  | none => activateNas .securityModeControl a

theorem integrity_never_downgraded (p : NasProtections) (a : ChosenAlgs) (i : AlgId)
    (h : p.integrity = some i) (hi : i ≠ 0) : (changeAlgs p a).integrity ≠ some 0 := by
  unfold changeAlgs
  rw [h]
  simp only
  split
  · rw [h]; simpa using hi
  · rename_i hn
    simp [activateNas]
    intro e
    exact hn (by simp [hi, e])

/-- A received NAS message. Integrity failures are supervised in the ME and the
AMF; which messages are exempt, and what the AMF then does, is TS 24.501. -/
@[req "REQ-33501-6.4.3.3-001" "REQ-33501-6.4.3.3-003" "REQ-33501-6.4.4.2-003"]
structure NasRx where
  integrityProtected : Bool
  ciphered : Bool
  /-- Allowed without protection by TS 24.501 (the exceptions). -/
  exempt : Bool
  macValid : Bool
  deriving DecidableEq, Repr

/-- After activation unprotected messages are refused, except the cases
TS 24.501 lists, both at the UE and the AMF; a failed check discards the
message. -/
@[req "REQ-33501-6.4.3.2-004" "REQ-33501-6.4.3.2-005" "REQ-33501-6.4.3.3-002" "REQ-33501-6.4.4.2-002"]
def nasAccepts (p : NasProtections) (m : NasRx) : Bool :=
  match p.integrity with
  | none => m.exempt || (m.integrityProtected && m.macValid)
  | some _ => (m.integrityProtected && m.macValid && (m.ciphered || p.ciphering == some 0 || m.exempt))
      || m.exempt

/-- Before activation a message without integrity protection is accepted exactly
when TS 24.501 lists it; a message that claims protection is accepted only if
its integrity check passes. -/
theorem unprotected_before_activation (p : NasProtections) (m : NasRx)
    (hp : p.integrity = none) (hu : m.integrityProtected = false) :
    nasAccepts p m = m.exempt := by
  simp [nasAccepts, hp, hu]

theorem protected_needs_valid_mac (p : NasProtections) (m : NasRx)
    (hp : p.integrity = none) (hm : m.macValid = false) (he : m.exempt = false) :
    nasAccepts p m = false := by
  simp [nasAccepts, hp, hm, he]

theorem unprotected_refused_after_activation (p : NasProtections) (m : NasRx) (i : AlgId)
    (hp : p.integrity = some i) (hu : m.integrityProtected = false) (he : m.exempt = false) :
    nasAccepts p m = false := by
  simp [nasAccepts, hp, hu, he]

/-! ## Protection of the initial NAS message (clause 6.4.6) -/

/-- The contents of an initial NAS message, split between cleartext IEs and the
rest. -/
structure InitialMessage where
  cleartext : Octets
  full : Octets
  deriving DecidableEq, Repr

/-- What is sent: cleartext IEs, a ciphered NAS container with the whole message,
and a MAC. -/
structure InitialPdu where
  cleartext : Octets
  container : Option Octets
  integrityProtected : Bool
  deriving DecidableEq, Repr

/-- With no NAS security context only the cleartext IEs are sent; with one, the
whole message goes ciphered in a container next to them, the message being
integrity protected. `cipher` is the NAS ciphering with the current context. -/
@[req "REQ-33501-6.4.6-001" "REQ-33501-6.4.6-002" "REQ-33501-6.4.6-005" "REQ-33501-6.4.6-006"]
def initialNasPdu (ctx : Option (Octets → Octets)) (m : InitialMessage) : InitialPdu :=
  match ctx with
  | none => { cleartext := m.cleartext, container := none, integrityProtected := false }
  | some cipher =>
    { cleartext := m.cleartext, container := some (cipher m.full), integrityProtected := true }

/-- Without a context nothing but the cleartext IEs leaves the UE. -/
theorem no_context_only_cleartext (m : InitialMessage) :
    (initialNasPdu none m).container = none ∧ (initialNasPdu none m).cleartext = m.cleartext :=
  ⟨rfl, rfl⟩

/-- A context that uses NEA0 is discarded when the UE picks a PLMN outside the
registered/equivalent ones from idle. -/
@[req "REQ-33501-6.4.6-003"]
def keepContextAtPlmnChange (idle newPlmnOutsideEquivalent : Bool) (ciphering : AlgId) : Bool :=
  !(idle && newPlmnOutsideEquivalent && ciphering == 0)

/-- Whether the AMF requests the full initial message again in the Security Mode
Command. -/
@[req "REQ-33501-6.4.6-013"]
def amfRequestsInitialMessage (wasProtected macOk deciphered : Bool) : Bool :=
  wasProtected && (!macOk || !deciphered)

/-- The AMF authenticates the UE when it finds no context or the check fails. -/
@[req "REQ-33501-6.4.6-009"]
def amfNeedsAuthentication (contextFound macOk : Bool) : Bool := !contextFound || !macOk

/-- The Security Mode Complete carries the full initial message if requested or
if the UE sent it unprotected. -/
@[req "REQ-33501-6.4.6-014" "REQ-33501-6.4.6-015" "REQ-33501-6.4.6-016"]
def smcCompleteContainer (requested sentUnprotected : Bool) (m : InitialMessage) :
    Option Octets :=
  if requested || sentUnprotected then some m.full else none

/-- The AMF answers the message in the container, when there is one. -/
@[req "REQ-33501-6.4.6-017" "REQ-33501-6.4.6-008"]
def amfRespondsTo (container : Option Octets) (received : Octets) : Octets :=
  container.getD received

/-- After a protected exchange the AMF answers the complete message. -/
theorem amf_answers_complete_message (m : InitialMessage) (u : Bool) (c : Octets) :
    amfRespondsTo (smcCompleteContainer true u m) c = m.full := rfl

/-- SMS over NAS uses the NAS security context once activated. -/
@[req "REQ-33501-6.4.7-001"]
def smsTransportProtected (p : NasProtections) : Bool := p.integrity.isSome && p.ciphering.isSome

/-! ## Two NAS connections with the same AMF (clause 6.4.2.2) -/

/-- Which security context (by a generation number) each access uses, and which
accesses are in CM-CONNECTED. -/
structure TwoAccess where
  ctx3gpp : Nat
  ctxNon3gpp : Nat
  connected3gpp : Bool
  connectedNon3gpp : Bool
  deriving DecidableEq, Repr

def TwoAccess.other (a : Access) : Access :=
  match a with
  | .threeGpp => .nonThreeGpp
  | .nonThreeGpp => .threeGpp

def TwoAccess.ctx (s : TwoAccess) : Access → Nat
  | .threeGpp => s.ctx3gpp
  | .nonThreeGpp => s.ctxNon3gpp

def TwoAccess.connected (s : TwoAccess) : Access → Bool
  | .threeGpp => s.connected3gpp
  | .nonThreeGpp => s.connectedNon3gpp

def TwoAccess.set (s : TwoAccess) (a : Access) (g : Nat) : TwoAccess :=
  match a with
  | .threeGpp => { s with ctx3gpp := g }
  | .nonThreeGpp => { s with ctxNon3gpp := g }

/-- A NAS SMC over access `a` installs the new context there. If the other access
is not connected it is switched too, otherwise it is left unchanged. -/
@[req "REQ-33501-6.4.2.2-003" "REQ-33501-6.4.2.2-004" "REQ-33501-6.4.2.2-008"]
def smcOver (s : TwoAccess) (a : Access) (g : Nat) : TwoAccess :=
  let s' := s.set a g
  if s.connected (TwoAccess.other a) then s' else s'.set (TwoAccess.other a) g

theorem connected_other_unchanged (s : TwoAccess) (a : Access) (g : Nat)
    (h : s.connected (TwoAccess.other a) = true) :
    (smcOver s a g).ctx (TwoAccess.other a) = s.ctx (TwoAccess.other a) := by
  cases a <;> simp_all [smcOver, TwoAccess.set, TwoAccess.ctx, TwoAccess.other, TwoAccess.connected]

theorem idle_other_follows (s : TwoAccess) (a : Access) (g : Nat)
    (h : s.connected (TwoAccess.other a) = false) :
    (smcOver s a g).ctx (TwoAccess.other a) = g ∧ (smcOver s a g).ctx a = g := by
  cases a <;> simp_all [smcOver, TwoAccess.set, TwoAccess.ctx, TwoAccess.other, TwoAccess.connected]

/-- A second NAS SMC on the other access takes the same context into use (same
ngKSI and algorithms); afterwards the old context is deleted. -/
@[req "REQ-33501-6.4.2.2-005" "REQ-33501-6.4.2.2-006" "REQ-33501-6.4.2.2-007" "REQ-33501-6.4.2.2-010"]
def alignOtherAccess (s : TwoAccess) (a : Access) : TwoAccess :=
  s.set (TwoAccess.other a) (s.ctx a)

theorem aligned_after_second_smc (s : TwoAccess) (a : Access) :
    (alignOtherAccess s a).ctx3gpp = (alignOtherAccess s a).ctxNon3gpp := by
  cases a <;> rfl

/-- Contexts still in use after alignment: any other generation is deleted. -/
def liveContexts (s : TwoAccess) : List Nat := [s.ctx3gpp, s.ctxNon3gpp].eraseDups

/-- The AMF aligns the two accesses after a K_AMF change or a registration over
3GPP access: the same operation run from the 3GPP side. -/
@[req "REQ-33501-6.4.2.2-009" "REQ-33501-6.4.2.2-012"]
def alignNon3gpp (s : TwoAccess) : TwoAccess := alignOtherAccess s .threeGpp

/-- When a mapped context is used on 3GPP access the native context of non-3GPP
access is kept, and a NAS SMC on 3GPP access takes it into use. -/
@[req "REQ-33501-6.4.2.2-011" "REQ-33501-6.4.2.2-013" "REQ-33501-6.4.2.2-014" "REQ-33501-6.4.2.2-015"]
def keptNativeContext (mappedOn3gpp : Bool) (nativeNon3gpp : Option SecCtx) : Option SecCtx :=
  if mappedOn3gpp then nativeNon3gpp else none

end FiveGLean.TS33501
