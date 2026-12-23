/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Bytes
import FiveGLean.TS24501.Security.Count

/-!
# TS 24.501 clause 4.4.2: 5G NAS security contexts

A 5G NAS security context ties together the key K_AMF (or K'_AMF for a mapped
context), the key set identifier ngKSI, the selected NAS security algorithms
and the NAS COUNT pairs. The UE and the AMF hold at most two of them at a time:
the current one, taken into use most recently, and a non-current one (clause
4.4.2.1.1).

This module gives the data types (`Ksi`, `Algs`, `SecCtx`, `Store`) and the
transitions of clause 4.4.2.1.1 (lettered rules a to i), of clauses 4.4.2.1.2
and 4.4.2.1.3 (storage on the USIM or in non-volatile memory), and the NAS
COUNT handling of handover and inter-system change (clauses 4.4.2.2 to 4.4.2.4,
4.4.3.1). Theorems: the well-formedness of the store (`Store.WF`: the current
context is full, the non-current one is native) is preserved by every
transition.

Roles: the security context of the UE and of the AMF have the same shape. The
sending counter `tx` is the uplink NAS COUNT in the UE and the downlink NAS
COUNT in the AMF; the receiving counter `rx` is the other one.

Key derivations (K_NASint, K_NASenc, K'_AMF) belong to TS 33.501 and are
parameters here (see `Protect.lean`).
-/

namespace FiveGLean.TS24501.Security

open FiveGLean.Core

/-- Type of security context flag (TSC) of the ngKSI. -/
inductive Tsc where
  | native
  | mapped
  deriving DecidableEq, Repr

/-- A key set identifier ngKSI: a type of security context and a value `0` to
`6`. The value "no key is available" (`111`) is represented by `none` in an
`Option Ksi`. -/
structure Ksi where
  tsc : Tsc
  value : Fin 7
  deriving DecidableEq, Repr

/-- The selected 5G NAS security algorithms: integrity 5G-IA0 to 5G-IA7 and
ciphering 5G-EA0 to 5G-EA7 (value `0` is the null algorithm). -/
structure Algs where
  integrity : Fin 8
  ciphering : Fin 8
  deriving DecidableEq, Repr

/-- The null algorithms 5G-IA0 and 5G-EA0. -/
def Algs.null : Algs := ⟨0, 0⟩

/-- Is the integrity algorithm the null one, 5G-IA0? -/
def Algs.nullIntegrity (a : Algs) : Bool := a.integrity == 0

/-- A 5G NAS security context. `algs = none` for a partial native context, one
created by a primary authentication and not yet taken into use by a security
mode control procedure; `some` for a full context. -/
structure SecCtx where
  ksi : Ksi
  /-- K_AMF, or K'_AMF for a mapped context. -/
  kamf : Bytes
  algs : Option Algs
  /-- Sending NAS COUNT (uplink in the UE, downlink in the AMF). -/
  tx : Tx
  /-- Receiving NAS COUNT (downlink in the UE, uplink in the AMF). -/
  rx : Rx
  /-- Selected EPS NAS security algorithms, if received (clause 5.4.2.3). -/
  epsAlgs : Option Algs := none
  deriving DecidableEq, Repr

namespace SecCtx

def isNative (c : SecCtx) : Bool := c.ksi.tsc == .native
def isMapped (c : SecCtx) : Bool := c.ksi.tsc == .mapped
def isFull (c : SecCtx) : Bool := c.algs.isSome
def isPartial (c : SecCtx) : Bool := c.algs.isNone

/-- Set both the uplink and the downlink NAS COUNT to zero. -/
def resetCounts (c : SecCtx) : SecCtx := { c with tx := Tx.fresh, rx := Rx.fresh }

/-- A new partial native context, as created by a primary authentication. -/
def partialNative (v : Fin 7) (kamf : Bytes) : SecCtx :=
  ⟨⟨.native, v⟩, kamf, none, Tx.fresh, Rx.fresh, none⟩

end SecCtx

/-- The 5G NAS security contexts held by the UE or the AMF for one access:
the current one and the non-current one (at most two, clause 4.4.2.1.1). -/
structure Store where
  current : Option SecCtx
  nonCurrent : Option SecCtx
  deriving DecidableEq, Repr

namespace Store

/-- No security context. -/
def empty : Store := ⟨none, none⟩

/-- The ngKSI of the current context, "no key is available" (`none`) if there
is none. -/
def currentKsi (s : Store) : Option Ksi := s.current.map (·.ksi)

/-- Well-formedness: the current context is a full context (it has been taken
into use, which selects algorithms), and the non-current context is native
(only native contexts are kept as non-current: rules a, b, d). -/
def WF (s : Store) : Prop :=
  (∀ c, s.current = some c → c.isFull) ∧ (∀ c, s.nonCurrent = some c → c.isNative)

instance (s : Store) : Decidable s.WF := by
  unfold WF
  exact inferInstanceAs (Decidable ((∀ c, s.current = some c → c.isFull = true) ∧ _))

theorem empty_wf : empty.WF := ⟨by simp [empty], by simp [empty]⟩

/-- Rule a: after a successful primary authentication, which creates a new
partial native context, the non-current context, if any, is deleted; the new
partial native context becomes the non-current one. -/
@[req "REQ-24501-4.4.2.1.1-008" "REQ-24501-4.4.2.6-001"]
def afterAuthentication (s : Store) (v : Fin 7) (kamf : Bytes) : Store :=
  { s with nonCurrent := some (SecCtx.partialNative v kamf) }

/-- Which context a security mode control procedure takes into use: the
non-current one (a partial native context created by an authentication, or a
non-current full native context), or the current one with new algorithms. -/
inductive SmcTarget where
  | nonCurrent
  | current
  deriving DecidableEq, Repr

/-- Find the context identified by an ngKSI. -/
def lookup (s : Store) (k : Ksi) : Option (SmcTarget × SecCtx) :=
  match s.nonCurrent with
  | some c => if c.ksi = k then some (.nonCurrent, c) else
      match s.current with
      | some c' => if c'.ksi = k then some (.current, c') else none
      | none => none
  | none =>
    match s.current with
    | some c' => if c'.ksi = k then some (.current, c') else none
    | none => none

/-- Take a context into use with a security mode control procedure, with the
selected algorithms. When the non-current context is taken into use, the
previously current context is deleted (rule b for a partial native context,
rule f for a non-current full native context replacing a current mapped one).
When the current context is modified, only its algorithms change. The NAS
COUNT handling of the procedure is done by the caller (clause 5.4.2).

The UE variant with multiple records of NAS security context storage
(rule b 1 to 2) keeps the previously current context in the USIM records; this
does not change the contexts used for protection and is modelled in the UE
storage. -/
@[req "REQ-24501-4.4.2.1.1-009" "REQ-24501-4.4.2.1.1-019" "REQ-24501-4.4.2.2-016"
  "REQ-24501-5.4.2.3-005"]
def takeIntoUse (s : Store) (t : SmcTarget) (algs : Algs) (f : SecCtx → SecCtx) : Store :=
  match t with
  | .nonCurrent =>
    match s.nonCurrent with
    | some c => ⟨some (f { c with algs := some algs }), none⟩
    | none => s
  | .current =>
    match s.current with
    | some c => { s with current := some (f { c with algs := some algs }) }
    | none => s

/-- Rule c: a context created with the null algorithms (emergency services
without a valid context) replaces the previous current one, which is deleted.
The new context is mapped or native according to its ngKSI. -/
@[req "REQ-24501-4.4.2.1.1-013" "REQ-24501-5.4.2.3-003"]
def takeNullContextIntoUse (s : Store) (c : SecCtx) : Store :=
  { s with current := some { c with algs := some Algs.null } }

/-- Rules d and e: a new mapped context (or a context with the null algorithms)
taken into use during an inter-system change from S1 mode to N1 mode. A
previously current native context is not deleted but becomes the non-current
native context, and any partial native context is deleted; if there is no
previously current native context, a partial native context is kept. A
previously current mapped context is deleted. -/
@[req "REQ-24501-4.4.2.1.1-015" "REQ-24501-4.4.2.1.1-016" "REQ-24501-4.4.2.1.1-017"
  "REQ-24501-4.4.2.1.1-018"]
def takeMappedIntoUse (s : Store) (m : SecCtx) (algs : Algs) : Store :=
  let m' := { m with algs := some algs }
  match s.current with
  | some c => if c.isNative then ⟨some m', some c⟩ else ⟨some m', s.nonCurrent⟩
  | none => ⟨some m', s.nonCurrent⟩

/-- Rule g: moving from 5GMM-REGISTERED to 5GMM-DEREGISTERED. If the current
context is mapped and a non-current full native context exists, the latter
becomes current. Any mapped context and any partial native context are
deleted. -/
@[req "REQ-24501-4.4.2.1.1-020" "REQ-24501-4.4.2.1.1-021"]
def onDeregistered (s : Store) : Store :=
  match s.current, s.nonCurrent with
  | some c, some n =>
    if c.isMapped && n.isNative && n.isFull then ⟨some n, none⟩
    else ⟨if c.isMapped then none else some c, keepFullNative n⟩
  | some c, none => ⟨if c.isMapped then none else some c, none⟩
  | none, some n => ⟨none, keepFullNative n⟩
  | none, none => ⟨none, none⟩
where
  /-- A non-current context survives unless it is mapped or partial. -/
  keepFullNative (n : SecCtx) : Option SecCtx :=
    if n.isMapped || n.isPartial then none else some n

/-- Rules h and i: after an inter-system change between N1 mode and S1 mode
(rule h: after the change to S1 mode completes; rule i: change from S1 mode to
N1 mode in 5GMM-IDLE mode) the UE deletes the mapped context and a non-current
full native context, if any, becomes the current one. -/
@[req "REQ-24501-4.4.2.1.1-024"]
def deleteMapped (s : Store) : Store :=
  match s.nonCurrent with
  | some n =>
    if n.isNative && n.isFull then ⟨some n, none⟩
    else ⟨s.current.filter SecCtx.isNative, s.nonCurrent⟩
  | none => ⟨s.current.filter SecCtx.isNative, none⟩

/-- Delete the ngKSI: the ngKSI is set to "no key is available" and the keys of
the associated context are considered invalid, i.e. the current context is
deleted (clause 4.4.2.1.1; used for instance on K_AUSF invalid in an initial
registration and before the next uplink message after a NAS COUNT wrap-around,
clause 4.4.3.5). -/
@[req "REQ-24501-4.4.2.1.1-003"]
def deleteKsi (s : Store) : Store := { s with current := none }

/-- The UE is deregistered from emergency services (for instance before
registering for normal service): the current context, which was not written to
the USIM or the non-volatile memory, is deleted (clause 4.4.2.1.1 rule c). -/
def deregisteredFromEmergency (s : Store) : Store := { s with current := none }

/-! ### Well-formedness is preserved -/

theorem afterAuthentication_wf {s : Store} (h : s.WF) (v : Fin 7) (k : Bytes) :
    (s.afterAuthentication v k).WF := by
  refine ⟨h.1, ?_⟩
  intro c hc; simp [afterAuthentication] at hc; subst hc; rfl

theorem takeIntoUse_wf {s : Store} (h : s.WF) (t : SmcTarget) (a : Algs) (f : SecCtx → SecCtx)
    (hf : ∀ c, (f c).algs = c.algs) : (s.takeIntoUse t a f).WF := by
  unfold takeIntoUse
  cases t with
  | nonCurrent =>
    cases hn : s.nonCurrent with
    | none => simpa [hn] using h
    | some c =>
      simp only
      refine ⟨?_, by simp⟩
      intro c' hc'; simp at hc'; subst hc'; simp [SecCtx.isFull, hf]
  | current =>
    cases hc : s.current with
    | none => simpa [hc] using h
    | some c =>
      simp only
      refine ⟨?_, h.2⟩
      intro c' hc'; simp at hc'; subst hc'; simp [SecCtx.isFull, hf]

theorem takeNullContextIntoUse_wf {s : Store} (h : s.WF) (c : SecCtx) :
    (s.takeNullContextIntoUse c).WF :=
  ⟨by intro c' hc'; simp [takeNullContextIntoUse] at hc'; subst hc'; rfl, h.2⟩

theorem takeMappedIntoUse_wf {s : Store} (h : s.WF) (m : SecCtx) (a : Algs) :
    (s.takeMappedIntoUse m a).WF := by
  unfold takeMappedIntoUse
  have hm : ∀ c, some { m with algs := some a } = some c → c.isFull := by
    intro c hc; simp at hc; subst hc; rfl
  cases hc : s.current with
  | none => exact ⟨hm, h.2⟩
  | some c =>
    simp only
    split
    · refine ⟨hm, ?_⟩; intro c' hc'; simp at hc'; subst hc'; assumption
    · exact ⟨hm, h.2⟩

theorem onDeregistered_wf {s : Store} (h : s.WF) : s.onDeregistered.WF := by
  obtain ⟨h1, h2⟩ := h
  unfold onDeregistered onDeregistered.keepFullNative
  cases hc : s.current <;> cases hn : s.nonCurrent <;> simp only
  · exact ⟨by simp, by simp⟩
  · rename_i n
    refine ⟨by simp, ?_⟩
    intro c h; split at h
    · cases h
    · cases h; exact h2 _ hn
  · rename_i c0
    refine ⟨?_, by simp⟩
    intro c h; split at h
    · cases h
    · cases h; exact h1 _ hc
  · rename_i c0 n
    split
    · rename_i hb
      refine ⟨?_, by simp⟩
      intro c h; cases h; simp at hb; exact hb.2
    · refine ⟨?_, ?_⟩
      · intro c h; split at h
        · cases h
        · cases h; exact h1 _ hc
      · intro c h
        by_cases hb : (n.isMapped || n.isPartial) = true <;> simp [hb] at h
        subst h; exact h2 _ hn

theorem deleteMapped_wf {s : Store} (h : s.WF) : s.deleteMapped.WF := by
  obtain ⟨h1, h2⟩ := h
  unfold deleteMapped
  cases hn : s.nonCurrent with
  | none =>
    refine ⟨?_, by simp⟩
    intro c hc; simp [Option.filter] at hc
    cases hcur : s.current with
    | none => simp [hcur] at hc
    | some c0 => simp only [hcur] at hc; split at hc <;> simp_all
  | some n =>
    simp only
    split
    · rename_i hfull
      refine ⟨?_, by simp⟩
      intro c hc; simp at hc; subst hc; simp_all
    · refine ⟨?_, by simpa [hn] using h2⟩
      intro c hc
      cases hcur : s.current with
      | none => simp [hcur] at hc
      | some c0 => simp only [hcur, Option.filter] at hc; split at hc <;> simp_all

theorem deleteKsi_wf {s : Store} (h : s.WF) : s.deleteKsi.WF :=
  ⟨by simp [deleteKsi], h.2⟩

theorem deregisteredFromEmergency_wf {s : Store} (h : s.WF) :
    s.deregisteredFromEmergency.WF :=
  ⟨by simp [deregisteredFromEmergency], h.2⟩

/-- A UE in single-registration mode in a network supporting the N26 interface
that changes from N1 mode to S1 mode deletes a mapped 5G NAS security context: in
5GMM-IDLE mode after the tracking area updating or attach procedure succeeded, in
5GMM-CONNECTED mode after the inter-system change completed. -/
@[req "REQ-24501-4.4.2.1.1-022" "REQ-24501-4.4.2.1.1-023"]
def deleteMappedAfterN1ToS1 (singleReg n26 fiveGmmIdle tauOrAttachCompleted changeCompleted : Bool)
    (s : Store) : Store :=
  if singleReg && n26 && (if fiveGmmIdle then tauOrAttachCompleted else changeCompleted) then
    s.deleteMapped
  else s

/-- A change from S1 mode to N1 mode in 5GMM-IDLE mode (single-registration mode,
N26 interface): a non-current full native context becomes the current one and the
mapped context, if any, is deleted. -/
@[req "REQ-24501-4.4.2.1.1-025" "REQ-24501-4.4.2.1.1-026"]
def onIdleS1ToN1 (singleReg n26 fiveGmmIdle : Bool) (s : Store) : Store :=
  if singleReg && n26 && fiveGmmIdle then s.deleteMapped else s

end Store

/-! ## Storage on the USIM or in non-volatile memory (clauses 4.4.2.1.2, 4.4.2.1.3) -/

/-- The 5G NAS security context stored on the USIM or in the non-volatile memory
of the ME, with its validity mark (UE capable of registration over a single
access). -/
structure Stored where
  ctx : Option SecCtx
  valid : Bool
  deriving DecidableEq, Repr

namespace Stored

/-- The UE initiates an initial registration, or leaves 5GMM-DEREGISTERED for a
state other than 5GMM-NULL: the stored context is marked invalid. -/
def markInvalid (s : Stored) : Stored := { s with valid := false }

/-- The UE enters 5GMM-DEREGISTERED from a state other than 5GMM-NULL, or aborts
an initial registration without having left 5GMM-DEREGISTERED: the current
native context is stored and marked valid. Only then is it marked valid. A
mapped context, a context created with the null algorithms for emergency
services (rule c) and the absence of a context leave the stored one unchanged.
-/
def storeCurrent (s : Stored) (current : Option SecCtx) (emergencyNull : Bool) : Stored :=
  match current with
  | some c => if c.isNative && !emergencyNull then ⟨some c, true⟩ else s
  | none => s

/-- A UE capable of registration over a single access only marks the stored context
invalid when it initiates an initial registration or leaves 5GMM-DEREGISTERED for
a state other than 5GMM-NULL. -/
@[req "REQ-24501-4.4.2.1.2-001"]
def markInvalidSingleAccess (singleAccessOnly initiatesInitialRegistration
    leavesDeregisteredNotToNull : Bool) (s : Stored) : Stored :=
  if singleAccessOnly && (initiatesInitialRegistration || leavesDeregisteredNotToNull) then
    s.markInvalid
  else s

/-- A UE capable of registration over a single access only stores the current
native context and marks it valid only when it enters 5GMM-DEREGISTERED from a
state other than 5GMM-NULL, or aborts an initial registration without having left
5GMM-DEREGISTERED. -/
@[req "REQ-24501-4.4.2.1.3-001"]
def storeSingleAccess (singleAccessOnly entersDeregisteredNotFromNull
    abortsInitialRegistrationStillDeregistered : Bool) (s : Stored) (current : Option SecCtx)
    (emergencyNull : Bool) : Stored :=
  if singleAccessOnly &&
      (entersDeregisteredNotFromNull || abortsInitialRegistrationStillDeregistered) then
    s.storeCurrent current emergencyNull
  else s

/-- A UE deregistered from emergency services deletes the current context and
does not update the USIM and non-volatile ME memory with it. -/
@[req "REQ-24501-4.4.2.1.1-014"]
def leaveEmergencyServices (deregisteredFromEmergencyServices : Bool) (s : Store)
    (stored : Stored) : Store × Stored :=
  if deregisteredFromEmergencyServices then (s.deregisteredFromEmergency, stored) else (s, stored)

end Stored

/-! ## NAS COUNT handling at handover and inter-system change -/

namespace SecCtx

/-- Increase the sending NAS COUNT by one (for the AMF: the downlink NAS COUNT),
as done after the creation of a NAS transparent container. A wrap-around is
handled as in `Tx.send` with the null integrity algorithm, since no message is
protected with this value. See AMB-0121. -/
def bumpTx (c : SecCtx) : SecCtx := { c with tx := ⟨c.tx.next.succWrap⟩ }

/-- AMF, N1 mode to N1 mode handover (clauses 4.4.2.3 and 4.4.3.1): the 8 least
significant bits of the current downlink NAS COUNT are signalled in the Intra N1
mode NAS transparent container. With a new K_AMF, both NAS COUNTs are then set
to zero. In both cases the downlink NAS COUNT is then increased by one. Returns
the signalled sequence number and the new context (with K_AMF replaced by
`newKamf` if given). -/
@[req "REQ-24501-4.4.2.3-003" "REQ-24501-4.4.2.3-005" "REQ-24501-4.4.2.3-006"
  "REQ-24501-4.4.3.1-015" "REQ-24501-4.4.3.1-016" "REQ-24501-4.4.3.1-017" "REQ-24501-4.4.3.1-018"]
def amfIntraN1Container (c : SecCtx) (newKamf : Option Bytes) : Fin 256 × SecCtx :=
  let sqn := c.tx.next.sqn
  let c' := match newKamf with
    | some k => { c with kamf := k }.resetCounts
    | none => c
  (sqn, c'.bumpTx)

/-- UE, N1 mode to N1 mode handover: when the container indicates a new K_AMF,
the UE sets both NAS COUNTs to zero after creating the new context. -/
@[req "REQ-24501-4.4.2.3-007" "REQ-24501-4.4.3.1-019"]
def ueIntraN1 (c : SecCtx) (newKamf : Option Bytes) : SecCtx :=
  match newKamf with
  | some k => { c with kamf := k }.resetCounts
  | none => c

/-- AMF, inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode: the
new mapped context has its NAS COUNTs set to zero, then the downlink NAS COUNT
is increased by one after the creation of the S1 mode to N1 mode NAS
transparent container. -/
@[req "REQ-24501-4.4.3.1-011" "REQ-24501-4.4.3.1-013"]
def amfS1ToN1Mapped (m : SecCtx) : SecCtx := m.resetCounts.bumpTx

/-- UE, inter-system change from S1 mode to N1 mode in 5GMM-CONNECTED mode: both
NAS COUNTs of the new mapped context are set to zero. -/
@[req "REQ-24501-4.4.3.1-012"]
def ueS1ToN1Mapped (m : SecCtx) : SecCtx := m.resetCounts

/-- AMF, inter-system change from N1 mode to S1 mode in 5GMM-CONNECTED mode: the
NAS sequence number of the downlink NAS COUNT used to derive K'_ASME is put in
the N1 mode to S1 mode NAS transparent container, then the stored downlink NAS
COUNT is increased by one. Returns that count and the new context. -/
@[req "REQ-24501-4.4.3.1-014"]
def amfN1ToS1Container (c : SecCtx) : NasCount × SecCtx := (c.tx.next, c.bumpTx)

/-- The eKSI of the mapped EPS context derived at an inter-system change from N1
mode to S1 mode: the value is taken from the ngKSI and the type is "mapped". -/
@[req "REQ-24501-4.4.2.4-004"]
def eKsiOfMappedEps (c : SecCtx) : Ksi := ⟨.mapped, c.ksi.value⟩

/-- The ngKSI of a mapped 5G context derived from an EPS context: the value is
taken from the eKSI of K_ASME and the type is "mapped". -/
@[req "REQ-24501-4.4.2.2-003"]
def ngKsiOfMapped (eKsiValue : Fin 7) : Ksi := ⟨.mapped, eKsiValue⟩

end SecCtx

/-! ### Properties of the handover counters -/

/-- After an N1 mode to N1 mode handover with a new K_AMF, the AMF's next
downlink NAS COUNT is one and nothing has been received with the new key. -/
theorem amfIntraN1Container_newKamf (c : SecCtx) (k : Bytes) :
    ((c.amfIntraN1Container (some k)).2.tx.next.toNat = 1) ∧
      (c.amfIntraN1Container (some k)).2.rx = Rx.fresh := by
  simp [SecCtx.amfIntraN1Container, SecCtx.bumpTx, SecCtx.resetCounts, Tx.fresh,
    NasCount.succWrap, NasCount.succ?, NasCount.zero, NasCount.toNat]

/-- The signalled sequence number is the 8 least significant bits of the
downlink NAS COUNT before the handover. -/
theorem amfIntraN1Container_sqn (c : SecCtx) (k : Option Bytes) :
    (c.amfIntraN1Container k).1.val = c.tx.next.toNat % 256 := by
  simp only [SecCtx.amfIntraN1Container, NasCount.toNat]; have := c.tx.next.sqn.isLt; omega

end FiveGLean.TS24501.Security
