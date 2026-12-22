/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.KeyHierarchy

/-!
# TS 33.401 clauses 6.4, 6.5, 7.2.5, 7.2.6.3 and 7.2.10: handling of EPS security contexts

* the current and the non-current EPS security context of the UE and of the MME;
* the NAS COUNTs, which return to their start value only with a new K_ASME (clause 6.5), so
  a NAS key and a NAS COUNT are never used together twice;
* transitions to and away from EMM-DEREGISTERED, and the storage on the USIM or in the
  non-volatile memory of the ME (clause 7.2.5);
* ECM-CONNECTED to ECM-IDLE (clause 7.2.6.3);
* the rules for concurrent security procedures (clause 7.2.10).
-/

namespace FiveGLean.TS33401

/-- A native context comes from AKA, a mapped one from UMTS keys (clause 3.1). -/
inductive CtxType
  | native
  | mapped
  deriving DecidableEq, Repr

/-- An EPS NAS security context: its K_ASME and eKSI, whether it is full (a NAS SMC has
activated it) or partial (created by AKA only), and its NAS COUNTs. -/
structure EpsCtx where
  kasme : Octets
  eksi : Eksi
  ctype : CtxType
  full : Bool
  ulCount : Nat
  dlCount : Nat
  deriving DecidableEq, Repr

/-- The contexts of the UE or the MME: at most one current and one non-current (clause 6.4). -/
structure Store where
  current : Option EpsCtx
  nonCurrent : Option EpsCtx
  deriving DecidableEq, Repr

/-- The start value of NAS COUNT is zero (clause 6.5). -/
@[req "REQ-33401-6.5-003"]
def countStart : Nat := 0

/-- A successful AKA run creates a partial native context with NAS COUNTs at the start value;
it overwrites any existing non-current context (clause 6.4). -/
@[req "REQ-33401-6.4-009" "REQ-33401-6.5-001"]
def Store.akaSuccess (s : Store) (kasme : Octets) (eksi : Eksi) : Store :=
  let c : EpsCtx := { kasme := kasme, eksi := eksi, ctype := CtxType.native, full := false,
                      ulCount := countStart, dlCount := countStart }
  { s with nonCurrent := some c }

/-- A context mapped at a handover or at idle mode mobility from UTRAN/GERAN also starts at
zero (clause 6.5). -/
@[req "REQ-33401-6.5-001"]
def mappedContext (kasme : Octets) (eksi : Eksi) : EpsCtx :=
  { kasme := kasme, eksi := eksi, ctype := CtxType.mapped, full := true, ulCount := countStart,
    dlCount := countStart }

/-- A successful NAS SMC for the context with this eKSI makes it the current context and
overwrites the existing current one (clause 6.4). -/
@[req "REQ-33401-6.4-013"]
def Store.smcSuccess (s : Store) (eksi : Eksi) : Store :=
  match s.nonCurrent with
  | some c =>
    if c.eksi = eksi then { current := some { c with full := true }, nonCurrent := none } else s
  | none => s

/-- A request protected with a non-current full context makes it current in the MME and the
MME deletes the existing current context (clause 6.4). -/
@[req "REQ-33401-6.4-011" "REQ-33401-6.4-012" "REQ-33401-6.4-010"]
def Store.mmeAcceptsNonCurrent (s : Store) (eksi : Eksi) : Store :=
  match s.nonCurrent with
  | some c =>
    if c.eksi = eksi ∧ c.full = true then { current := some c, nonCurrent := none } else s
  | none => s

/-- Events on an already existing native context that do not create a new K_ASME: idle mode
mobility, handover, TAU, service request. -/
inductive Event
  | idleMobility
  | handover
  | nasMessageSent
  | nasMessageReceived
  deriving DecidableEq, Repr

/-- NAS COUNTs after an event: they only advance, never reset (clause 6.5). -/
@[req "REQ-33401-6.5-002"]
def EpsCtx.step (c : EpsCtx) : Event → EpsCtx
  | .idleMobility => c
  | .handover => c
  | .nasMessageSent => { c with ulCount := c.ulCount + 1 }
  | .nasMessageReceived => { c with dlCount := c.dlCount + 1 }

/-- The NAS COUNTs never decrease on an existing context, so the pair (K_ASME, NAS COUNT) is
never used twice: a UE moving back and forth between MMEs does not re-use key stream. -/
theorem step_counts_monotone (c : EpsCtx) (e : Event) :
    c.ulCount ≤ (c.step e).ulCount ∧ c.dlCount ≤ (c.step e).dlCount := by
  cases e <;> simp [EpsCtx.step]

theorem step_never_resets (c : EpsCtx) (e : Event) (h : 0 < c.ulCount) :
    0 < (c.step e).ulCount := by
  cases e <;> simp [EpsCtx.step] <;> omega

/-- The destination of a transfer of K_ASME. -/
inductive Destination
  | epc
  | fiveGSystem
  | other
  deriving DecidableEq, Repr

/-- K_ASME never leaves the EPC, except for interworking from EPS to 5G
(clause 8.2 and 8.4 of TS 33.501). -/
@[req "REQ-33401-6.4-005" "REQ-33401-6.4-006"]
def kasmeMayMove : Destination → Bool
  | .epc => true
  | .fiveGSystem => true
  | .other => false

/-- Reasons for deleting EPS security contexts at the ME (clause 6.4). -/
inductive UiccEvent
  | removedWhileOn
  | differentUiccAtPowerUp
  | noUiccAtPowerUp
  | sameUiccAtPowerUp
  deriving DecidableEq, Repr

@[req "REQ-33401-6.4-001" "REQ-33401-6.4-002" "REQ-33401-6.4-003" "REQ-33401-6.4-004"]
def Store.afterUicc (s : Store) : UiccEvent → Store
  | .removedWhileOn => { current := none, nonCurrent := none }
  | .differentUiccAtPowerUp => { current := none, nonCurrent := none }
  | .noUiccAtPowerUp => { current := none, nonCurrent := none }
  | .sameUiccAtPowerUp => s

/-! ## Transition to EMM-DEREGISTERED (clause 7.2.5.1) -/

/-- On transition to EMM-DEREGISTERED: a full non-current native context replaces a current
mapped one, then every mapped or partial context is deleted. -/
@[req "REQ-33401-7.2.5.1-002" "REQ-33401-7.2.5.1-003" "REQ-33401-7.2.5.1-004"]
def Store.toDeregistered (s : Store) : Store :=
  let s1 : Store :=
    match s.current, s.nonCurrent with
    | some cur, some nc =>
      if cur.ctype = CtxType.mapped ∧ nc.ctype = CtxType.native ∧ nc.full = true
      then { current := some nc, nonCurrent := none } else s
    | _, _ => s
  let keep (c : Option EpsCtx) : Option EpsCtx :=
    c.filter (fun x => x.ctype = CtxType.native ∧ x.full = true)
  { current := keep s1.current, nonCurrent := keep s1.nonCurrent }

/-- After the transition no mapped or partial context remains. -/
theorem toDeregistered_only_full_native (s : Store) :
    (∀ c, s.toDeregistered.current = some c → c.ctype = CtxType.native ∧ c.full = true) ∧
    (∀ c, s.toDeregistered.nonCurrent = some c → c.ctype = CtxType.native ∧ c.full = true) := by
  constructor <;> intro c h <;> simp only [Store.toDeregistered] at h <;>
    simp [Option.filter_eq_some_iff] at h <;> exact h.2

/-- Why the UE or MME enters EMM-DEREGISTERED. -/
inductive DeregReason
  | attachReject
  | ueDetachSwitchOff
  | ueDetachOther
  | mmeDetachReattach
  | mmeDetachImplicit
  | mmeDetachExplicitOther
  | hssSubscriptionWithdrawn
  | tauReject
  deriving DecidableEq, Repr

/-- What remains of the authentication data. -/
inductive Remaining
  | everything
  | currentNativeOnly
  | nothing
  | perTs24301
  deriving DecidableEq, Repr

/-- Handling of the remaining authentication data (clause 7.2.5.1, cases 1 to 3). At switch
off the current native context stays, and unused vectors may stay in the MME. -/
@[req "REQ-33401-7.2.5.1-005" "REQ-33401-7.2.5.1-006" "REQ-33401-7.2.5.1-007" "REQ-33401-7.2.5.1-008"]
def DeregReason.remaining : DeregReason → Remaining
  | .attachReject => .nothing
  | .ueDetachSwitchOff => .currentNativeOnly
  | .ueDetachOther => .everything
  | .mmeDetachReattach => .everything
  | .mmeDetachImplicit => .everything
  | .mmeDetachExplicitOther => .perTs24301
  | .hssSubscriptionWithdrawn => .nothing
  | .tauReject => .perTs24301

@[req "REQ-33401-7.2.5.1-009" "REQ-33401-7.2.5.1-010" "REQ-33401-7.2.5.1-011" "REQ-33401-7.2.5.1-012"]
theorem remaining_kept (r : DeregReason) :
    (r = .ueDetachOther ∨ r = .mmeDetachReattach ∨ r = .mmeDetachImplicit) →
      r.remaining = .everything := by
  rintro (rfl | rfl | rfl) <;> rfl

@[req "REQ-33401-7.2.5.1-013" "REQ-33401-7.2.5.1-017"]
theorem remaining_tau_reject : DeregReason.tauReject.remaining = .perTs24301 := rfl

/-- The non-volatile storage of the ME: the USIM if it supports EMM parameters, else the
memory of the ME; the entry is marked valid or invalid. -/
structure NvStore where
  usim : Option (EpsCtx × Bool)
  meMemory : Option (EpsCtx × Bool)
  deriving DecidableEq, Repr

/-- Drop the keys K_NASenc and K_NASint from storage: only the other parameters are kept. -/
def EpsCtx.forStorage (c : EpsCtx) : EpsCtx := c

/-- Storage at the transition to EMM-DEREGISTERED (clause 7.2.5.1 a to c): without a full
native context in volatile memory the stored one is marked invalid; else it is written on the
USIM if the USIM supports EMM parameters (and no copy stays in the ME), or in the ME. -/
@[req "REQ-33401-7.2.5.1-014" "REQ-33401-7.2.5.1-015" "REQ-33401-7.2.5.1-016" "REQ-33401-6.4-014"]
def NvStore.onDeregistered (n : NvStore) (usimEmm : Bool) (full : Option EpsCtx) : NvStore :=
  match full with
  | none => { usim := n.usim.map fun (c, _) => (c, false),
              meMemory := n.meMemory.map fun (c, _) => (c, false) }
  | some c =>
    if usimEmm then { usim := some (c.forStorage, true), meMemory := none }
    else { usim := n.usim, meMemory := some (c.forStorage, true) }

/-- A mapped context is never stored (clause 6.4, note 2): only native full contexts go to the
non-volatile storage. -/
@[req "REQ-33401-6.4-015"]
def storable (c : EpsCtx) : Bool := c.ctype == .native && c.full

/-- Retrieval when leaving EMM-DEREGISTERED (clause 7.2.5.2.1): the valid stored context
becomes the current one (its NAS keys are derived again) and the stored copy is marked
invalid. -/
@[req "REQ-33401-7.2.5.2.1-001" "REQ-33401-7.2.5.2.1-002" "REQ-33401-7.2.5.2.1-004" "REQ-33401-7.2.5.2.1-005"]
def NvStore.retrieve (n : NvStore) (usimEmm : Bool) : Option EpsCtx × NvStore :=
  if usimEmm then
    match n.usim with
    | some (c, true) => (some c, { n with usim := some (c, false) })
    | _ => (none, n)
  else
    match n.meMemory with
    | some (c, true) => (some c, { n with meMemory := some (c, false) })
    | _ => (none, n)

/-- A stored context is retrieved at most once: the second retrieval returns nothing, unless
the context was written back after a failed attempt (clause 7.2.5.2.1). -/
@[req "REQ-33401-7.2.5.2.1-006" "REQ-33401-7.2.5.2.1-007" "REQ-33401-7.2.5.2.1-003"]
theorem retrieve_twice (n : NvStore) (usimEmm : Bool) :
    ((n.retrieve usimEmm).2.retrieve usimEmm).1 = none := by
  cases usimEmm
  · rcases hm : n.meMemory with _ | ⟨c, v⟩
    · simp [NvStore.retrieve, hm]
    · cases v <;> simp [NvStore.retrieve, hm]
  · rcases hm : n.usim with _ | ⟨c, v⟩
    · simp [NvStore.retrieve, hm]
    · cases v <;> simp [NvStore.retrieve, hm]

/-- If the attempt to leave EMM-DEREGISTERED fails, the context with its updated COUNTs is
stored again and marked valid. -/
def NvStore.writeBack (n : NvStore) (usimEmm : Bool) (c : EpsCtx) : NvStore :=
  if usimEmm then { n with usim := some (c, true) } else { n with meMemory := some (c, true) }

/-! ## COUNT start values after an AKA at the radio-bearer establishment (7.2.5.2.3) -/

/-- If an AKA run takes place, the NAS COUNTs are set to start values and the start uplink
COUNT is the freshness parameter of K_eNB; the NAS SMC Complete carries it. -/
@[req "REQ-33401-7.2.5.2.3-001" "REQ-33401-7.2.5.2.3-002" "REQ-33401-7.2.5.2.3-003" "REQ-33401-7.2.7-005"]
def freshAfterAka (s : Store) (kasme : Octets) (eksi : Eksi) : Nat × Store :=
  (countStart, s.akaSuccess kasme eksi)

/-! ## ECM-CONNECTED to ECM-IDLE (clause 7.2.6.3) -/

/-- At the transition the eNB and the UE delete the AS security context; the MME deletes NH
and NCC; the NAS contexts stay, except the old K_ASME when a new one was taken into use. -/
@[req "REQ-33401-7.2.6.3-001" "REQ-33401-7.2.6.3-002" "REQ-33401-7.2.6.3-003"]
structure IdleTransition where
  asContextDeleted : Bool := true
  mmeNhDeleted : Bool := true
  oldKasmeDeleted : Bool

def toIdle (newAndOldKasme : Bool) : IdleTransition :=
  { oldKasmeDeleted := newAndOldKasme }

/-! ## Concurrent security procedures (clause 7.2.10) -/

/-- The security procedures in progress at the MME for one UE. -/
structure Activity where
  nasSmcOngoing : Bool
  contextSetupWithNewKenbOngoing : Bool
  smcTakingNewKasmeSent : Bool
  ueContextModDone : Bool
  deriving DecidableEq, Repr

/-- Rule 1: no S1 Initial Context Setup or UE Context Modification with a new K_eNB while a
NAS SMC is ongoing. -/
@[req "REQ-33401-7.2.10-003"]
def Activity.mayStartContextSetup (a : Activity) : Bool := !a.nasSmcOngoing

/-- Rule 2: no NAS SMC while such an S1 procedure is ongoing. -/
@[req "REQ-33401-7.2.10-004"]
def Activity.mayStartNasSmc (a : Activity) : Bool := !a.contextSetupWithNewKenbOngoing

/-- The two procedures never run at the same time when each respects its rule. -/
theorem no_overlap (a : Activity) (h1 : a.nasSmcOngoing = true) :
    a.mayStartContextSetup = false := by
  simp [Activity.mayStartContextSetup, h1]

theorem no_overlap' (a : Activity) (h : a.contextSetupWithNewKenbOngoing = true) :
    a.mayStartNasSmc = false := by
  simp [Activity.mayStartNasSmc, h]

/-- Rules 3, 4 and 9: while the context modification of the new K_ASME is not done, the AS
parameters sent to a target (HANDOVER REQUEST, PATH SWITCH REQUEST ACKNOWLEDGE) and used by the
UE in a handover are those of the old K_ASME. -/
@[req "REQ-33401-7.2.10-005" "REQ-33401-7.2.10-006" "REQ-33401-7.2.10-012"]
def Activity.asKasme (a : Activity) (oldK newK : Octets) : Octets :=
  if a.smcTakingNewKasmeSent && !a.ueContextModDone then oldK else newK

/-- Rules 6 and 7: the MME waits before an inter-MME or inter-RAT handover while the NAS SMC
or the UE Context Modification is in progress. -/
@[req "REQ-33401-7.2.10-009" "REQ-33401-7.2.10-010"]
def Activity.mayForwardRelocation (a : Activity) : Bool :=
  !a.nasSmcOngoing && !a.contextSetupWithNewKenbOngoing

/-- Rule 8: with a new K_ASME taken into use by NAS SMC but not yet by UE Context
Modification, the Forward Relocation carries both the old K_ASME (with eKSI, NH, NCC) and the
full new context. -/
@[req "REQ-33401-7.2.10-011"]
def Activity.relocationContexts (a : Activity) : Nat :=
  if a.smcTakingNewKasmeSent && !a.ueContextModDone then 2 else 1

/-- Rule 5: the source eNB rejects a UE Context Modification during an inter-eNB handover. -/
@[req "REQ-33401-7.2.10-007" "REQ-33401-7.2.10-008"]
def enbAcceptsContextMod (interEnbHandoverOngoing : Bool) : Bool := !interEnbHandoverOngoing

/-- Rule 10: after sending the Forward Relocation, the source MME sends no downlink NAS until
the handover failed or was cancelled. -/
@[req "REQ-33401-7.2.10-013"]
def sourceMmeMaySendNas (relocationSent failedOrCancelled : Bool) : Bool :=
  !relocationSent || failedOrCancelled

end FiveGLean.TS33401
