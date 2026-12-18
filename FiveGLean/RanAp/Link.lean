/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.LTS
import FiveGLean.RanAp.Proc

/-!
# Interface link monitor for F1AP, E1AP and XnAP

An AP-agnostic, executable model of one signalling interface instance, seen as
a monitor of the PDUs exchanged between the two nodes (`Machine`, so it can be
replayed against traces and reasoned about). It tracks

* whether the interface is operational (a setup procedure has completed, and no
  removal since), see `ApSpec.setupCodes`;
* outstanding class 1 procedures (an outcome without an initiating message is
  rejected);
* the UE-associated logical connections, as pairs of UE application protocol
  IDs (`UeRef`), kept pairwise distinct.

Everything specific to one AP is data (`ApSpec`), instantiated in
`FiveGLean/RanAp/{F1,E1,Xn}/Link.lean` from the generated procedure and message
tables. Criticality handling of received IEs (clause 10 of the APs) is separate.
-/

namespace FiveGLean.RanAp

/-- A UE-associated logical connection: the two UE application protocol IDs
(each allocated by one of the two nodes), either of which may be unknown yet. -/
structure UeRef where
  a : Option Nat := none
  b : Option Nat := none
  deriving DecidableEq, Repr

/-- Scope of a reset: the whole interface or listed UE associations. -/
inductive ResetScope where
  | all
  | ues (l : List UeRef)
  deriving DecidableEq, Repr

/-- Abstract view of a received or sent PDU. -/
structure Pdu where
  code : Nat
  kind : MsgKind
  /-- Transaction ID, for non-UE-associated procedures. -/
  txn : Option Nat := none
  /-- UE application protocol IDs carried by the message. -/
  ue : Option UeRef := none
  /-- Reset scope, for reset procedures. -/
  scope : Option ResetScope := none
  deriving DecidableEq, Repr

/-- The AP-specific parameters of the link monitor. -/
structure ApSpec where
  procs : List ProcDesc
  msgs : List MsgDesc
  /-- Names of the IEs that carry UE application protocol IDs. -/
  ueIdIEs : List String
  /-- Setup procedures: success makes the interface operational. -/
  setupCodes : List Nat
  /-- Removal procedures: success makes the interface non operational. -/
  removalCodes : List Nat
  /-- Reset procedures. -/
  resetCodes : List Nat
  /-- Procedures allowed while the interface is not operational. -/
  freeCodes : List Nat
  /-- Procedures whose initiating message may open a UE association. -/
  createCodes : List Nat
  /-- Messages after which a UE association is closed. -/
  releaseOn : List (Nat × MsgKind)

namespace ApSpec

/-- The message name of a PDU kind of a procedure. -/
def msgName (d : ProcDesc) : MsgKind → Option String
  | .initiating => some d.initiating
  | .successful => d.successful
  | .unsuccessful => d.unsuccessful

/-- Whether a message of the procedure carries a UE application protocol ID
among its top-level IEs (UE-associated signalling). -/
def isUeAssoc (spec : ApSpec) (code : Nat) (k : MsgKind) : Bool :=
  match lookupCode spec.procs code with
  | none => false
  | some d =>
    match (msgName d k).bind (lookupMsg spec.msgs) with
    | none => false
    | some m => m.ies.any (fun ie => spec.ueIdIEs.contains ie.name)

/-- Whether a PDU kind exists for the procedure (class 2 procedures have only
an initiating message). -/
def kindAllowed (d : ProcDesc) : MsgKind → Bool
  | .initiating => true
  | .successful => d.successful.isSome
  | .unsuccessful => d.unsuccessful.isSome

end ApSpec

/-- The IDs of `x` and `y` identify the same connection through one ID. -/
def sh (x y : Option Nat) : Bool := x.isSome && x == y

/-- Two UE references identify the same UE association (an ID in common). -/
def share (e r : UeRef) : Bool := sh e.a r.a || sh e.b r.b

/-- The IDs of `r` do not contradict those of `e`. -/
def compat (e r : UeRef) : Bool :=
  (r.a.isNone || e.a.isNone || r.a == e.a) && (r.b.isNone || e.b.isNone || r.b == e.b)

/-- Fill the unknown IDs of `e` with those of `r`. -/
def merge (e r : UeRef) : UeRef := { a := e.a.or r.a, b := e.b.or r.b }

/-- UE associations that remain after a reset. -/
def resetUes (ues : List UeRef) : Option ResetScope → List UeRef
  | some (.ues l) => ues.filter (fun e => !(l.any (share e)))
  | _ => []

/-- Reasons for which the monitor rejects a PDU. -/
inductive Reject where
  | unknownProcedure
  | kindNotAllowed
  | notOperational
  | unexpectedOutcome
  | missingUeIds
  | unknownUe
  | ueIdClash
  deriving DecidableEq, Repr

/-- Reaction to a PDU. -/
inductive Verdict where
  | accepted
  | rejected (r : Reject)
  deriving DecidableEq, Repr

/-- State of one interface instance. -/
structure LinkState where
  /-- A setup procedure completed and no removal since. -/
  up : Bool := false
  /-- Outstanding class 1 procedures (procedure code, transaction ID). -/
  pending : List (Nat × Option Nat) := []
  /-- UE-associated logical connections. -/
  ues : List UeRef := []
  deriving Repr

/-- Invariant: UE associations are pairwise distinct, and there are none while
the interface is not operational. -/
def LinkState.Inv (s : LinkState) : Prop :=
  s.ues.Pairwise (fun x y => share x y = false) ∧ (s.up = false → s.ues = [])

/-- UE-associated step, for a message already accepted by the other checks. -/
def ueStep (spec : ApSpec) (s : LinkState) (p : Pdu) : LinkState × Verdict :=
  match p.ue with
  | none => (s, .rejected .missingUeIds)
  | some r =>
    match s.ues.filter (share · r) with
    | [] =>
      if spec.createCodes.contains p.code && p.kind == .initiating && s.up
          && (r.a.isSome || r.b.isSome) then
        ({ s with ues := s.ues ++ [r] }, .accepted)
      else (s, .rejected .unknownUe)
    | [e] =>
      if compat e r then
        if spec.releaseOn.contains (p.code, p.kind) then
          ({ s with ues := s.ues.erase e }, .accepted)
        else
          ({ s with ues := s.ues.erase e ++ [merge e r] }, .accepted)
      else (s, .rejected .ueIdClash)
    | _ => (s, .rejected .ueIdClash)

/-- Bookkeeping of class 1 procedures: an initiating message registers the
procedure, an outcome must match an outstanding one. -/
def bookkeep (d : ProcDesc) (s : LinkState) (p : Pdu) : Option LinkState :=
  match p.kind with
  | .initiating =>
    some (if d.expectsResponse then { s with pending := s.pending ++ [(p.code, p.txn)] } else s)
  | _ =>
    if s.pending.contains (p.code, p.txn) then
      some { s with pending := s.pending.erase (p.code, p.txn) }
    else none

/-- One step of the link monitor. -/
def linkStep (spec : ApSpec) (s : LinkState) (p : Pdu) : LinkState × Verdict :=
  match lookupCode spec.procs p.code with
  | none => (s, .rejected .unknownProcedure)
  | some d =>
    if !(ApSpec.kindAllowed d p.kind) then (s, .rejected .kindNotAllowed)
    else if !(s.up || spec.setupCodes.contains p.code || spec.freeCodes.contains p.code) then
      (s, .rejected .notOperational)
    else
      match bookkeep d s p with
      | none => (s, .rejected .unexpectedOutcome)
      | some s1 =>
        if spec.setupCodes.contains p.code then
          if p.kind == .successful then ({ s1 with up := true, ues := [] }, .accepted)
          else (s1, .accepted)
        else if spec.removalCodes.contains p.code && p.kind == .successful then
          ({ s1 with up := false, ues := [], pending := [] }, .accepted)
        else if spec.resetCodes.contains p.code && p.kind == .initiating then
          ({ s1 with ues := resetUes s1.ues p.scope,
                     pending := if p.scope == some .all then
                       s1.pending.filter (fun x => spec.resetCodes.contains x.1) else s1.pending },
           .accepted)
        else if spec.isUeAssoc p.code p.kind then
          let r := ueStep spec s1 p
          match r.2 with
          | .accepted => r
          | .rejected e => (s, .rejected e)
        else (s1, .accepted)

/-- The link monitor as a machine: inputs are PDUs, outputs verdicts. -/
def linkMachine (spec : ApSpec) : Core.Machine LinkState Pdu Verdict where
  init := {}
  step s p := let r := linkStep spec s p; (r.1, [r.2])


/-! ## Theorems -/

/-- After a reset listing `r`, no remaining UE association is identified by
`r`. -/
theorem resetUes_removes (ues l : List UeRef) (r : UeRef) (hr : r ∈ l) :
    ∀ e ∈ resetUes ues (some (.ues l)), share e r = false := by
  intro e he
  simp only [resetUes, List.mem_filter] at he
  have := he.2
  simp only [Bool.not_eq_true', List.any_eq_false] at this
  simpa using this r hr

/-- A reset of the whole interface removes every UE association. -/
theorem resetUes_all (ues : List UeRef) : resetUes ues (some .all) = [] := rfl


theorem sh_symm (x y : Option Nat) : sh x y = sh y x := by
  cases x <;> cases y
  · simp [sh]
  · simp [sh]
  · simp [sh]
  · simp only [sh]
    rename_i a b
    by_cases h : a = b
    · subst h; simp
    · have h1 : (some a == some b) = false := by simpa using h
      have h2 : (some b == some a) = false := by simpa using Ne.symm h
      simp [h1, h2]

theorem share_symm (x y : UeRef) : share x y = share y x := by
  simp only [share, sh_symm x.a, sh_symm x.b]

theorem sh_or {x o p : Option Nat} (h : sh x (o.or p) = true) :
    sh x o = true ∨ sh x p = true := by
  cases o <;> cases p <;> cases x <;> simp_all [sh, Option.or]

theorem share_merge {x e r : UeRef} (h : share x (merge e r) = true) :
    share x e = true ∨ share x r = true := by
  simp only [share, merge, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · rcases sh_or h with h | h <;> simp [h]
  · rcases sh_or h with h | h <;> simp [h]

/-- The initial state satisfies the invariant. -/
theorem init_inv : (({} : LinkState)).Inv := by
  simp [LinkState.Inv]

theorem ueStep_pairwise (spec : ApSpec) (s : LinkState) (p : Pdu)
    (h : s.ues.Pairwise (fun x y => share x y = false)) :
    (ueStep spec s p).1.ues.Pairwise (fun x y => share x y = false) := by
  unfold ueStep
  cases hu : p.ue with
  | none => simpa using h
  | some r =>
    simp only
    cases hf : s.ues.filter (share · r) with
    | nil =>
      simp only
      split
      · simp only
        rw [List.pairwise_append]
        refine ⟨h, by simp, ?_⟩
        intro x hx y hy
        simp at hy; subst hy
        have := List.filter_eq_nil_iff.mp hf x hx
        simpa [share_symm] using this
      · simpa using h
    | cons e t =>
      cases t with
      | cons e2 t2 => simpa using h
      | nil =>
        simp only
        split
        · split
          · simp only
            exact h.sublist (List.erase_sublist)
          · simp only
            have hmem : e ∈ s.ues := by
              have : e ∈ s.ues.filter (share · r) := by rw [hf]; simp
              exact (List.mem_filter.mp this).1
            have hperm := List.perm_cons_erase hmem
            have hp := (hperm.pairwise_iff (fun {x y} (hxy : share x y = false) => by
              rwa [share_symm])).mp h
            rw [List.pairwise_cons] at hp
            rw [List.pairwise_append]
            refine ⟨hp.2, by simp, ?_⟩
            intro x hx y hy
            simp at hy; subst hy
            have hxe := hp.1 x hx
            have hxs : x ∈ s.ues := List.mem_of_mem_erase hx
            have hshe : share e r = true := by
              have : e ∈ s.ues.filter (share · r) := by rw [hf]; simp
              exact (List.mem_filter.mp this).2
            have hlen := (hperm.filter (share · r)).length_eq
            rw [hf, List.filter_cons_of_pos (by simpa using hshe)] at hlen
            have hnil : (s.ues.erase e).filter (share · r) = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro y hy
              have := (List.mem_filter.mp hy)
              simp at hlen
              have := hlen y this.1
              simp_all
            have hxr : share x r = false := by
              have := List.filter_eq_nil_iff.mp hnil x hx
              simpa using this
            cases hc : share x (merge e r)
            · rfl
            · rcases share_merge hc with h1 | h1
              · rw [share_symm] at hxe; simp_all
              · simp_all
        · simpa using h

theorem ueStep_up (spec : ApSpec) (s : LinkState) (p : Pdu) :
    (ueStep spec s p).1.up = s.up := by
  unfold ueStep
  cases hu : p.ue with
  | none => rfl
  | some r =>
    simp only
    cases hf : s.ues.filter (share · r) with
    | nil => simp only; split <;> rfl
    | cons e t =>
      cases t with
      | cons e2 t2 => rfl
      | nil => simp only; split <;> (try split) <;> rfl

theorem ueStep_nil (spec : ApSpec) (s : LinkState) (p : Pdu) (hup : s.up = false)
    (hn : s.ues = []) : (ueStep spec s p).1.ues = [] := by
  unfold ueStep
  cases hu : p.ue with
  | none => simpa using hn
  | some r =>
    simp [hn, hup]

theorem bookkeep_eq {d : ProcDesc} {s s1 : LinkState} {p : Pdu}
    (h : bookkeep d s p = some s1) : s1.up = s.up ∧ s1.ues = s.ues := by
  unfold bookkeep at h
  cases hk : p.kind <;> simp only [hk] at h
  · split at h <;> simp_all <;> (rw [← h]; simp)
  all_goals (split at h <;> simp_all <;> (rw [← h]; simp))

theorem resetUes_pairwise (ues : List UeRef) (sc : Option ResetScope)
    (h : ues.Pairwise (fun x y => share x y = false)) :
    (resetUes ues sc).Pairwise (fun x y => share x y = false) := by
  unfold resetUes
  split
  · exact h.sublist (List.filter_sublist)
  · simp

/-- The invariant is preserved by every step. -/
theorem linkStep_inv (spec : ApSpec) (s : LinkState) (p : Pdu) (h : s.Inv) :
    (linkStep spec s p).1.Inv := by
  obtain ⟨hp, hu⟩ := h
  unfold linkStep
  split
  · exact ⟨hp, hu⟩
  · split
    · exact ⟨hp, hu⟩
    · split
      · exact ⟨hp, hu⟩
      · split
        · exact ⟨hp, hu⟩
        · rename_i s1 hb
          obtain ⟨h1, h2⟩ := bookkeep_eq hb
          split
          · split <;> simp [LinkState.Inv] <;> simp_all
          · split
            · simp [LinkState.Inv]
            · split
              · refine ⟨?_, ?_⟩
                · simp only [h2]; exact resetUes_pairwise _ _ hp
                · intro hh; simp only [h1] at hh; simp [h2, hu hh, resetUes]
                  split <;> simp
              · split
                · have hs1 : s1.Inv := ⟨h2 ▸ hp, fun hh => h2 ▸ hu (h1 ▸ hh)⟩
                  show (match (ueStep spec s1 p).2 with
                    | .accepted => ueStep spec s1 p
                    | .rejected e => (s, .rejected e)).1.Inv
                  cases hr : (ueStep spec s1 p).2
                  · simp only
                    refine ⟨ueStep_pairwise spec s1 p hs1.1, fun hh => ?_⟩
                    rw [ueStep_up] at hh
                    exact ueStep_nil spec s1 p hh (hs1.2 hh)
                  · simp only; exact ⟨hp, hu⟩
                · exact ⟨h2 ▸ hp, fun hh => h2 ▸ hu (h1 ▸ hh)⟩

/-- A UE-associated PDU is accepted only on an operational interface (setup
precedes every UE-associated procedure), unless its procedure is explicitly
allowed before setup by the specification. -/
theorem accepted_ueAssoc_operational (spec : ApSpec) (s : LinkState) (p : Pdu)
    (hacc : (linkStep spec s p).2 = .accepted) (hue : spec.isUeAssoc p.code p.kind = true)
    (hfree : spec.freeCodes.contains p.code = false)
    (hsetup : spec.setupCodes.contains p.code = false) : s.up = true := by
  unfold linkStep at hacc
  cases hl : lookupCode spec.procs p.code <;> simp only [hl] at hacc
  · simp at hacc
  · split at hacc
    · simp at hacc
    · split at hacc
      · simp at hacc
      · rename_i hg
        cases hs : s.up
        · exfalso
          have h1 : p.code ∉ spec.freeCodes := by simpa using hfree
          have h2 : p.code ∉ spec.setupCodes := by simpa using hsetup
          simp [hs] at hg
          exact h1 (hg h2)
        · rfl

end FiveGLean.RanAp
