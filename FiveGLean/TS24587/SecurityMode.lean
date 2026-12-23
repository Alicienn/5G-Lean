/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24587.LinkEstablishment

/-!
# TS 24.587 clause 6.1.2.7: security mode control on a PC5 unicast link

Keys are symbolic: a session key is the record of its inputs (K NRP and the two nonces), and
NRPIK and NRPEK are records of a session key and an algorithm. A message "integrity
protected" with a key carries that key, so a check succeeds exactly when both ends derived
the same key. The cryptography of TS 33.536 is not modelled.
-/

namespace FiveGLean.TS24587.Link

open FiveGLean.TS24554.IE (Policy)
open FiveGLean.TS24554.Link (Supervision)
open FiveGLean.TS24587.IE (Cause PolicyPair Algorithms)

/-! ## Symbolic keys -/

structure SessionKey where
  knrp : Nat
  nonce1 : Nat
  nonce2 : Nat
  deriving Repr, DecidableEq

structure Nrpik where
  session : SessionKey
  algorithm : BitVec 3
  deriving Repr, DecidableEq

structure Nrpek where
  session : SessionKey
  algorithm : BitVec 3
  deriving Repr, DecidableEq

/-- The keys of a security context: none for a null algorithm. -/
structure Keys where
  nrpik : Option Nrpik
  nrpek : Option Nrpek
  deriving Repr, DecidableEq

/-- NRPIK for a non-null integrity algorithm, NRPEK for a non-null ciphering one (with
integrity protection activated). -/
def deriveKeys (s : SessionKey) (a : Algorithms) : Keys :=
  if a.integrity = 0 then ⟨none, none⟩
  else ⟨some ⟨s, a.integrity⟩, if a.ciphering = 0 then none else some ⟨s, a.ciphering⟩⟩

/-! ## Selection of the security algorithms -/

/-- A non-null algorithm, 128-5G-IA2 or 128-5G-EA2 by default. -/
def nonNull (a : BitVec 3) : BitVec 3 := if a = 0 then 2 else a

theorem nonNull_ne (a : BitVec 3) : nonNull a ≠ 0 := by
  unfold nonNull
  split
  · decide
  · assumption

/-- The choice of one algorithm at establishment: none if the two policies exclude each other,
null if either UE does not need protection, else a non-null one. -/
def chooseByPolicy (mine peer : Policy) (preferred : BitVec 3) : Option (BitVec 3) :=
  if !compatible mine peer then none
  else if mine == .notNeeded || peer == .notNeeded then some 0
  else some (nonNull preferred)

/-- At re-keying, a null algorithm stays null and a non-null one stays non-null. -/
def chooseByCurrent (current preferred : BitVec 3) : BitVec 3 :=
  if current = 0 then 0 else nonNull preferred

/-- The algorithms of the security mode command. -/
@[req "REQ-24587-6.1.2.7.2-007"]
def selectAlgorithms (mine peer : PolicyPair) (preferred : Algorithms)
    (current : Option Algorithms) : Option Algorithms :=
  match current with
  | some c =>
    some ⟨chooseByCurrent c.integrity preferred.integrity,
      chooseByCurrent c.ciphering preferred.ciphering⟩
  | none =>
    match chooseByPolicy mine.integrity peer.integrity preferred.integrity,
        chooseByPolicy mine.ciphering peer.ciphering preferred.ciphering with
    | some i, some e => some ⟨i, e⟩
    | _, _ => none

@[req "REQ-24587-6.1.2.7.2-008"]
theorem required_not_null (mine peer : PolicyPair) (p a : Algorithms)
    (h : selectAlgorithms mine peer p none = some a)
    (hr : mine.integrity = .required ∨ peer.integrity = .required) : a.integrity ≠ 0 := by
  simp only [selectAlgorithms] at h
  split at h
  · rename_i i e hi he
    cases h
    unfold chooseByPolicy at hi
    split at hi
    · simp at hi
    rename_i hc
    split at hi
    · rename_i hn
      rcases hr with hr | hr <;> simp_all [compatible]
    · cases hi
      exact nonNull_ne _
  · simp at h

@[req "REQ-24587-6.1.2.7.2-009" "REQ-24587-6.1.2.7.2-011"]
theorem rekey_integrity_kept (mine peer : PolicyPair) (p c a : Algorithms)
    (h : selectAlgorithms mine peer p (some c) = some a) :
    a.integrity = 0 ↔ c.integrity = 0 := by
  cases h
  by_cases h0 : c.integrity = 0
  · simp [chooseByCurrent, h0]
  · simp only [chooseByCurrent, ite_eq_right h0]
    exact iff_of_false (nonNull_ne _) h0

@[req "REQ-24587-6.1.2.7.2-010" "REQ-24587-6.1.2.7.2-012"]
theorem rekey_ciphering_kept (mine peer : PolicyPair) (p c a : Algorithms)
    (h : selectAlgorithms mine peer p (some c) = some a) :
    a.ciphering = 0 ↔ c.ciphering = 0 := by
  cases h
  by_cases h0 : c.ciphering = 0
  · simp [chooseByCurrent, h0]
  · simp only [chooseByCurrent, ite_eq_right h0]
    exact iff_of_false (nonNull_ne _) h0

/-! ## Initiation by the initiating UE (clause 6.1.2.7.2) -/

/-- The state of the procedure that triggered security mode control. -/
structure SmTrigger where
  rekeying : Bool := false
  /-- The establishment request names this UE. -/
  namesMe : Bool := true
  noTarget : Bool := false
  interested : Bool := false
  knrpFound : Bool := false
  knrpNew : Bool := false
  noSecurity : Bool := false
  reauthentication : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-24587-6.1.2.7.2-001" "REQ-24587-6.1.2.7.2-002" "REQ-24587-6.1.2.7.2-003"
  "REQ-24587-6.1.2.7.2-004"]
def mayStartSmc (t : SmTrigger) : Bool :=
  if t.rekeying then !t.reauthentication || t.knrpNew
  else (t.namesMe || (t.noTarget && t.interested)) && (t.knrpFound || t.knrpNew || t.noSecurity)

/-- Without protection no K NRP is needed. -/
@[req "REQ-24587-6.1.2.7.2-005"]
theorem smc_without_security (t : SmTrigger) (h : t.rekeying = false) (hn : t.noSecurity = true)
    (hm : t.namesMe = true) : mayStartSmc t = true := by
  simp [mayStartSmc, h, hn, hm]

/-- A K NRP ID half not used yet. -/
def freshMsb (used : List (BitVec 16)) : Option (BitVec 16) :=
  ((List.range (used.length + 1)).map (BitVec.ofNat 16)).find? (fun x => !used.contains x)

@[req "REQ-24587-6.1.2.7.2-006"]
theorem freshMsb_unused (used : List (BitVec 16)) (x : BitVec 16) (h : freshMsb used = some x) :
    x ∉ used := by
  have := List.find?_some h
  simpa using this

structure SmCommand where
  keyContainer : Bool
  msbKnrpId : Option (BitVec 16)
  nonce2 : Option Nat
  algorithms : Algorithms
  /-- The target's capabilities and, at establishment, its policy, echoed. -/
  capabilities : Nat
  policy : Option PolicyPair
  lsbSessId : Option Nat
  /-- The key the lower layer protects the message with. -/
  integrity : Option Nrpik
  deriving Repr, DecidableEq

structure SmContext where
  /-- Triggered by an establishment request (not by a re-keying request). -/
  establishment : Bool := true
  /-- The K NRP, existing or newly derived. -/
  knrp : Nat
  /-- The new K NRP ID half, if a new K NRP was derived. -/
  msbKnrpId : Option (BitVec 16)
  /-- The authentication method needs information to be sent. -/
  containerNeeded : Bool := false
  algorithms : Algorithms
  peerCapabilities : Nat
  peerPolicy : PolicyPair
  peerNonce1 : Nat
  nonce2 : Nat
  lsbSessId : Nat
  deriving Repr, DecidableEq

def SmContext.session (c : SmContext) : SessionKey := ⟨c.knrp, c.peerNonce1, c.nonce2⟩

def SmContext.keys (c : SmContext) : Keys := deriveKeys c.session c.algorithms

/-- The nonce and the session key identifier half go with non-null integrity protection. -/
@[req "REQ-24587-6.1.2.7.2-013" "REQ-24587-6.1.2.7.2-017" "REQ-24587-6.1.2.7.2-018"
  "REQ-24587-6.1.2.7.2-019"]
def buildCommand (c : SmContext) : SmCommand :=
  { keyContainer := c.msbKnrpId.isSome && c.containerNeeded
    msbKnrpId := c.msbKnrpId
    nonce2 := if c.algorithms.integrity = 0 then none else some c.nonce2
    algorithms := c.algorithms
    capabilities := c.peerCapabilities
    policy := if c.establishment then some c.peerPolicy else none
    lsbSessId := if c.algorithms.integrity = 0 then none else some c.lsbSessId
    integrity := c.keys.nrpik }

@[req "REQ-24587-6.1.2.7.2-020" "REQ-24587-6.1.2.7.2-021" "REQ-24587-6.1.2.7.2-022"
  "REQ-24587-6.1.2.7.2-023"]
theorem command_carries (c : SmContext) :
    (buildCommand c).algorithms = c.algorithms ∧
    (buildCommand c).capabilities = c.peerCapabilities ∧
    (c.establishment = true → (buildCommand c).policy = some c.peerPolicy) ∧
    ((buildCommand c).nonce2.isSome = true ↔ c.algorithms.integrity ≠ 0) := by
  refine ⟨rfl, rfl, fun h => by simp [buildCommand, h], ?_⟩
  simp only [buildCommand]
  split <;> simp_all

@[req "REQ-24587-6.1.2.7.2-024"]
theorem command_has_lsb (c : SmContext) :
    (buildCommand c).lsbSessId.isSome = true ↔ c.algorithms.integrity ≠ 0 := by
  simp only [buildCommand]
  split <;> simp_all

/-- The integrity key is derived from the K NRP and the two nonces, and both keys use the
selected algorithms. -/
@[req "REQ-24587-6.1.2.7.2-014" "REQ-24587-6.1.2.7.2-015" "REQ-24587-6.1.2.7.2-016"]
theorem initiator_keys (c : SmContext) (h : c.algorithms.integrity ≠ 0) :
    c.keys.nrpik = some ⟨⟨c.knrp, c.peerNonce1, c.nonce2⟩, c.algorithms.integrity⟩ := by
  simp only [SmContext.keys, SmContext.session, deriveKeys, ite_eq_right h]

/-- The session key identifier, from the two halves; only with protection. -/
@[req "REQ-24587-6.1.2.7.2-025" "REQ-24587-6.1.2.7.2-026"]
def sessionId (msb lsb : Option Nat) : Option (Nat × Nat) :=
  match msb, lsb with
  | some m, some l => some (m, l)
  | _, _ => none

structure SmInitiator where
  t5007 : Option Supervision := none
  command : Option SmCommand := none
  /-- The lower layer holds the security context. -/
  protection : Bool := false
  /-- The triggering procedure is still going. -/
  outer : Bool := true
  deriving Repr, DecidableEq

/-- What the lower layers get with the command, and T5007 starts. No second command while it
runs. -/
@[req "REQ-24587-6.1.2.7.2-027" "REQ-24587-6.1.2.7.2-028"]
def startSmc (s : SmInitiator) (c : SmContext) : Option (SmInitiator × SmCommand) :=
  if s.t5007.any (·.isRunning) then none
  else
    some ({ s with
      t5007 := some .start, command := some (buildCommand c),
      protection := c.algorithms.integrity != 0 }, buildCommand c)

/-- At re-keying the user plane protection of the new context is activated too. -/
@[req "REQ-24587-6.1.2.7.2-029"]
def activatesUserPlane (rekeying : Bool) (c : SmContext) : Bool :=
  rekeying && c.algorithms.integrity != 0

/-! ## The target UE (clauses 6.1.2.7.3 and 6.1.2.7.5) -/

structure SmTarget where
  /-- The target's own signalling integrity protection policy. -/
  policy : PolicyPair
  capabilities : Nat
  msbSessId : Nat
  nonce1 : Nat
  knrp : Nat
  /-- K NRP ID halves in use in the target. -/
  usedKnrpLsbs : List (BitVec 16) := []
  /-- The LSBs received from other UEs for the same establishment request. -/
  otherLsbs : List Nat := []
  /-- The integrity algorithm in use, at re-keying. -/
  currentIntegrity : Option (BitVec 3) := none
  duringEstablishment : Bool := true
  links : Nat := 0
  maxLinks : Nat := 8
  deriving Repr, DecidableEq

/-- The target's session key, from its K NRP, its Nonce_1 and the command's Nonce_2. -/
def SmTarget.session (t : SmTarget) (m : SmCommand) : SessionKey :=
  ⟨t.knrp, t.nonce1, m.nonce2.getD 0⟩

def SmTarget.keys (t : SmTarget) (m : SmCommand) : Keys := deriveKeys (t.session m) m.algorithms

/-- A command protected by a null algorithm offers no protection. -/
@[req "REQ-24587-6.1.2.7.3-002"]
def integrityOffered (a : Algorithms) : Bool := a.integrity != 0

def cipheringOffered (a : Algorithms) : Bool := a.integrity != 0 && a.ciphering != 0

/-- The checks of the command: room for the link, the integrity policy, the integrity of the
message, unaltered capabilities and policy, and a session key identifier not used by another
peer. The first failed check gives the cause. -/
@[req "REQ-24587-6.1.2.7.3-008" "REQ-24587-6.1.2.7.3-009" "REQ-24587-6.1.2.7.3-010"
  "REQ-24587-6.1.2.7.3-011"]
def smcRejectCause (t : SmTarget) (m : SmCommand) (sentPolicy : PolicyPair) : Option Cause :=
  if t.duringEstablishment && decide (t.maxLinks ≤ t.links) then some .lackOfResources
  else if t.duringEstablishment && t.policy.integrity == .required && m.algorithms.integrity == 0 then
    some .signallingPolicyMismatch
  else if t.currentIntegrity.any (· != 0) && m.algorithms.integrity == 0 then
    some .signallingPolicyMismatch
  else if m.algorithms.integrity != 0 && m.integrity != (t.keys m).nrpik then
    some .integrityFailure
  else if m.capabilities != t.capabilities then some .securityCapabilitiesMismatch
  else if t.duringEstablishment && m.policy != some sentPolicy then some .signallingPolicyMismatch
  else if t.duringEstablishment && m.lsbSessId.any (t.otherLsbs.contains ·) then
    some .knrpSessIdConflict
  else none

@[req "REQ-24587-6.1.2.7.3-003" "REQ-24587-6.1.2.7.5-003"]
theorem required_refuses_null (t : SmTarget) (m : SmCommand) (p : PolicyPair)
    (he : t.duringEstablishment = true) (hr : t.policy.integrity = .required)
    (h0 : m.algorithms.integrity = 0) (hroom : t.links < t.maxLinks) :
    smcRejectCause t m p = some .signallingPolicyMismatch := by
  simp [smcRejectCause, he, hr, h0, Nat.not_le.2 hroom]

@[req "REQ-24587-6.1.2.7.5-004"]
theorem rekeying_refuses_null (t : SmTarget) (m : SmCommand) (p : PolicyPair) (i : BitVec 3)
    (hc : t.currentIntegrity = some i) (hi : i ≠ 0) (h0 : m.algorithms.integrity = 0)
    (hroom : t.duringEstablishment = false) :
    smcRejectCause t m p = some .signallingPolicyMismatch := by
  simp [smcRejectCause, hroom, hc, h0]
  exact hi

@[req "REQ-24587-6.1.2.7.5-002"]
theorem full_target_rejects (t : SmTarget) (m : SmCommand) (p : PolicyPair)
    (he : t.duringEstablishment = true) (h : t.maxLinks ≤ t.links) :
    smcRejectCause t m p = some .lackOfResources := by
  simp [smcRejectCause, he, h]

/-- An accepted command has unaltered capabilities and policy and an unused LSB. -/
@[req "REQ-24587-6.1.2.7.3-012" "REQ-24587-6.1.2.7.3-013" "REQ-24587-6.1.2.7.5-005"
  "REQ-24587-6.1.2.7.5-006"]
theorem accepted_unaltered (t : SmTarget) (m : SmCommand) (p : PolicyPair)
    (h : smcRejectCause t m p = none) :
    m.capabilities = t.capabilities ∧
    (t.duringEstablishment = true → m.policy = some p ∧ m.lsbSessId.any (t.otherLsbs.contains ·) = false) := by
  unfold smcRejectCause at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  rename_i _ _ _ _ hcap hpol hlsb
  refine ⟨by simpa using hcap, fun he => ⟨?_, ?_⟩⟩
  · simpa [he] using hpol
  · simpa [he] using hlsb

/-- A protected command the target accepts was integrity protected with the key the target
derived, so both ends hold the same session key. -/
theorem accepted_keys_agree (t : SmTarget) (c : SmContext) (p : PolicyPair)
    (h : smcRejectCause t (buildCommand c) p = none) (hn : c.algorithms.integrity ≠ 0) :
    t.session (buildCommand c) = c.session := by
  unfold smcRejectCause at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  split at h; · simp at h
  rename_i _ _ _ hmac
  simp only [buildCommand, SmContext.keys, SmTarget.keys, deriveKeys, hn, ite_false,
    Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Decidable.not_not, not_false_eq_true,
    true_implies, Option.some.injEq, Nrpik.mk.injEq, and_true] at hmac
  simp only [SmTarget.session, buildCommand, ite_eq_right hn]
  simp only [SmTarget.session] at hmac
  exact hmac.symm

/-- The K NRP ID is the initiator's 16 most significant bits and the target's 16 least
significant bits, which are unused in the target. -/
@[req "REQ-24587-6.1.2.7.3-014" "REQ-24587-6.1.2.7.3-015" "REQ-24587-6.1.2.7.3-016"]
def knrpIdAtTarget (t : SmTarget) (m : SmCommand) : Option (BitVec 32) :=
  match m.msbKnrpId, freshMsb t.usedKnrpLsbs with
  | some msb, some lsb => some (msb ++ lsb)
  | _, _ => none

theorem knrpIdAtTarget_fresh (t : SmTarget) (m : SmCommand) (k : BitVec 32)
    (h : knrpIdAtTarget t m = some k) : BitVec.extractLsb' 0 16 k ∉ t.usedKnrpLsbs := by
  unfold knrpIdAtTarget at h
  split at h
  · rename_i msb lsb _ hl
    cases h
    have := freshMsb_unused _ _ hl
    rwa [BitVec.extractLsb'_append_eq_right]
  · simp at h

/-! ### The COMPLETE message -/

structure SmComplete where
  /-- The PQFIs with their parameters. -/
  pqfis : List Nat
  ipConfig : Option FiveGLean.TS24587.IE.IpAddressConfiguration
  linkLocal : Option Nat
  lsbKnrpId : Option (BitVec 16)
  userPolicy : Option PolicyPair
  integrity : Option Nrpik
  ciphered : Bool
  deriving Repr, DecidableEq

structure SmCompleteInputs where
  pqfis : List Nat
  ipData : Bool
  ipv6Router : Bool
  linkLocal : Nat
  userPolicy : PolicyPair
  deriving Repr, DecidableEq

/-- The IP address configuration and the link local address only when the procedure is part of
an establishment; the K NRP ID half only for a new K NRP. -/
@[req "REQ-24587-6.1.2.7.3-017" "REQ-24587-6.1.2.7.3-018" "REQ-24587-6.1.2.7.3-019"
  "REQ-24587-6.1.2.7.3-023"]
def buildComplete (t : SmTarget) (m : SmCommand) (i : SmCompleteInputs) : SmComplete :=
  let ip := t.duringEstablishment && i.ipData
  { pqfis := i.pqfis
    ipConfig :=
      if ip then
        some (if i.ipv6Router then .ipv6Router else .notSupported)
      else none
    linkLocal := if ip && !i.ipv6Router then some i.linkLocal else none
    lsbKnrpId := if m.msbKnrpId.isSome then freshMsb t.usedKnrpLsbs else none
    userPolicy := if t.duringEstablishment then some i.userPolicy else none
    integrity := (t.keys m).nrpik
    ciphered := (t.keys m).nrpek.isSome }

@[req "REQ-24587-6.1.2.7.3-020" "REQ-24587-6.1.2.7.3-021" "REQ-24587-6.1.2.7.3-022"
  "REQ-24587-6.1.2.7.3-024"]
theorem complete_contents (t : SmTarget) (m : SmCommand) (i : SmCompleteInputs)
    (he : t.duringEstablishment = true) (hip : i.ipData = true) :
    (i.ipv6Router = true → (buildComplete t m i).ipConfig = some .ipv6Router) ∧
    (i.ipv6Router = false → (buildComplete t m i).ipConfig = some .notSupported ∧
      (buildComplete t m i).linkLocal = some i.linkLocal) ∧
    (buildComplete t m i).userPolicy = some i.userPolicy := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩ <;> simp [buildComplete, *]

/-- With several V2X services, their user plane policies must be compatible. -/
@[req "REQ-24587-6.1.2.7.3-025"]
def userPoliciesCompatible (ps : List Policy) : Bool :=
  ps.all fun a => ps.all fun b => compatible a b

/-- What the target does with an accepted command: the K NRP-sess ID names the context, and
the keys go to the lower layers. -/
@[req "REQ-24587-6.1.2.7.3-026" "REQ-24587-6.1.2.7.3-027"]
def targetSessionId (t : SmTarget) (m : SmCommand) : Option (Nat × Nat) :=
  if m.algorithms.integrity = 0 then none
  else sessionId (some t.msbSessId) m.lsbSessId

/-- Both ends name the context alike. -/
theorem sessionIds_agree (t : SmTarget) (c : SmContext) (h : c.algorithms.integrity ≠ 0) :
    targetSessionId t (buildCommand c) = sessionId (some t.msbSessId) (some c.lsbSessId) := by
  simp only [targetSessionId, buildCommand, ite_eq_right h]

/-- The derivation and checks of the target for a protected command. -/
@[req "REQ-24587-6.1.2.7.3-004" "REQ-24587-6.1.2.7.3-005" "REQ-24587-6.1.2.7.3-006"
  "REQ-24587-6.1.2.7.3-007"]
theorem target_keys (t : SmTarget) (m : SmCommand) (h : m.algorithms.integrity ≠ 0) :
    (t.keys m).nrpik = some ⟨⟨t.knrp, t.nonce1, m.nonce2.getD 0⟩, m.algorithms.integrity⟩ ∧
    ((t.keys m).nrpek.isSome = true ↔ m.algorithms.ciphering ≠ 0) := by
  simp only [SmTarget.keys, SmTarget.session, deriveKeys, h, ite_false, true_and]
  split <;> simp_all

/-- A new layer-2 ID of the initiator replaces the old one unless authentication already did. -/
@[req "REQ-24587-6.1.2.7.3-001"]
def peerL2After (current : L2Id) (assigned : Option L2Id) (authenticated : Bool) : L2Id :=
  if authenticated then current else assigned.getD current

/-- At re-keying the target activates the user plane protection of the new context. -/
@[req "REQ-24587-6.1.2.7.3-028" "REQ-24587-6.1.2.7.3-029"]
def targetActivates (t : SmTarget) (m : SmCommand) : Bool × Bool :=
  (integrityOffered m.algorithms, !t.duringEstablishment && integrityOffered m.algorithms)

/-! ### Rejection -/

structure SmReject where
  cause : Cause
  deriving Repr, DecidableEq

/-- The target rejects and aborts the triggering procedure, unless it is an establishment whose
request named no target. -/
@[req "REQ-24587-6.1.2.7.5-001" "REQ-24587-6.1.2.7.5-007"]
def onSmCommand (t : SmTarget) (m : SmCommand) (sentPolicy : PolicyPair) (targetInfo : Bool)
    (i : SmCompleteInputs) : Except (SmReject × Bool) SmComplete :=
  match smcRejectCause t m sentPolicy with
  | some c => .error (⟨c⟩, !(t.duringEstablishment && !targetInfo))
  | none => .ok (buildComplete t m i)

/-! ## Completion, rejection and abnormal cases at the initiator -/

/-- COMPLETE: stop T5007; with protection the integrity is checked; then the triggering
procedure goes on and the old context is deleted. -/
@[req "REQ-24587-6.1.2.7.4-001" "REQ-24587-6.1.2.7.4-002" "REQ-24587-6.1.2.7.4-003"]
def onSmComplete (s : SmInitiator) (c : SmContext) (m : SmComplete) : SmInitiator × Bool :=
  if c.algorithms.integrity != 0 && m.integrity != c.keys.nrpik then (s, false)
  else ({ s with t5007 := s.t5007.map (·.stop), command := none }, true)

/-- REJECT: stop T5007 and deactivate the protection. On a session key identifier conflict a
command with a new LSB is sent again; on any other cause the triggering procedure aborts. -/
@[req "REQ-24587-6.1.2.7.5-008"]
def onSmReject (s : SmInitiator) (c : SmContext) (r : SmReject) (newLsb : Nat) :
    SmInitiator × Option SmCommand :=
  if r.cause = .knrpSessIdConflict then
    let c' := { c with lsbSessId := newLsb }
    ({ s with t5007 := some .start, command := some (buildCommand c'), protection := false },
      some (buildCommand c'))
  else ({ s with t5007 := s.t5007.map (·.stop), command := none, protection := false,
                 outer := false }, none)

theorem reject_other_aborts (s : SmInitiator) (c : SmContext) (r : SmReject) (l : Nat)
    (h : r.cause ≠ .knrpSessIdConflict) : (onSmReject s c r l).1.outer = false := by
  simp [onSmReject, h]

/-- T5007 expiry: retransmit the command, after the maximum abort everything. -/
@[req "REQ-24587-6.1.2.7.6.1-001" "REQ-24587-6.1.2.7.6.1-002"]
def onT5007 (max : Nat) (s : SmInitiator) : SmInitiator × Option SmCommand :=
  match s.t5007 with
  | some t =>
    match t.expire max with
    | .aborted => ({ t5007 := some .aborted, command := none, protection := false,
                     outer := false }, none)
    | t' => ({ s with t5007 := some t' }, s.command)
  | none => (s, none)

@[req "REQ-24587-6.1.2.7.6.1-003"]
def onSmNeedGone (_ : SmInitiator) : SmInitiator := { outer := false }

/-- After `max + 1` expiries with no answer the procedure is over. -/
theorem unanswered_smc_ends (max : Nat) (s : SmInitiator) (h : s.t5007 = some (.running max)) :
    (onT5007 max s).1.outer = false ∧ (onT5007 max s).1.protection = false := by
  simp [onT5007, h, Supervision.expire]

end FiveGLean.TS24587.Link
