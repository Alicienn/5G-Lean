/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24302.Common

/-!
# TS 24.302 clauses 7.2.7.3.3 and 7.2.7.3.5: the UE checks a traffic flow template

The error checks a UE makes on the TFT Notify payload of a CREATE_CHILD_SA request (new
dedicated bearer) and of an INFORMATIONAL request (modification), and the invariants that an
accepted template keeps: distinct packet filter identifiers, precedence values distinct over
the PDN connection and, for a dedicated bearer, an uplink filter.

The text lists the checks in four groups without saying which error wins when several apply:
here the syntax of the operation is checked first, then the semantics of the operation, then the
packet filters (see `docs/TS24302.md`).
-/

namespace FiveGLean.TS24302.Tft

open FiveGLean.Spec

/-- A packet filter, reduced to what the checks look at. -/
structure Filter where
  id : Nat
  precedence : Nat
  /-- Applicable for the uplink direction. -/
  uplink : Bool
  /-- No conflicting components: some IP packet can fit. -/
  effective : Bool
  /-- A reserved value for a packet filter component identifier. -/
  reserved : Bool
  deriving DecidableEq, Repr

/-- The TFT operations of the TFT Notify payload. -/
inductive Op where
  | create (filters : List Filter)
  | deleteTft (filters : List Filter)
  | add (filters : List Filter)
  | replace (filters : List Filter)
  /-- Delete packet filters, by identifier; `extra` when the list also has packet filters. -/
  | delete (ids : List Nat) (extra : Bool)
  | noOp (filters : List Filter)
  deriving DecidableEq, Repr

structure Request where
  op : Op
  /-- Other syntactical errors in the coding, such as a wrong number of packet filters. -/
  miscoded : Bool
  deriving DecidableEq, Repr

/-- The private Notify error types of the responses. -/
inductive Error where
  | semanticOp | syntacticOp | semanticFilters | syntacticFilters
  deriving DecidableEq, Repr

inductive Outcome where
  /-- The new TFT of the bearer; `none` when the bearer has none left. -/
  | accept (tft : Option (List Filter))
  | error (e : Error)
  /-- The UE releases the PDN connection (clause 7.2.4.1). -/
  | releasePdn
  deriving DecidableEq, Repr

/-- The bearer being changed: its current TFT, whether it is the default bearer, and the TFTs
of the other bearers of the PDN connection with their default flag. -/
structure Bearer where
  tft : Option (List Filter)
  isDefault : Bool
  others : List (Bool × List Filter)
  deriving Repr

/-- The packet filters of the request (those a deletion carries are only identifiers). -/
def Op.filters : Op → List Filter
  | .create f | .add f | .replace f | .noOp f => f
  | .deleteTft f => f
  | .delete _ _ => []

/-- The syntax of the operation. -/
@[req "REQ-24302-7.2.7.3.5-012" "REQ-24302-7.2.7.3.5-013" "REQ-24302-7.2.7.3.5-016"
  "REQ-24302-7.2.7.3.5-017"]
def operationSyntaxError (r : Request) : Bool :=
  r.miscoded || match r.op with
  | .create f | .add f | .replace f => f.isEmpty
  | .delete ids extra => ids.isEmpty || extra
  | .deleteTft f | .noOp f => !f.isEmpty

/-- Whether two filters of a list share an identifier. -/
def duplicateIds (f : List Filter) : Bool := !decide (f.map (·.id)).Nodup

/-- The other bearers whose filters clash in precedence with `f`. -/
def clashes (others : List (Bool × List Filter)) (f : List Filter) : List (Bool × List Filter) :=
  others.filter fun o => o.2.any fun x => f.any (·.precedence == x.precedence)

/-- The checks on the resulting TFT `t` of a bearer: packet filter semantics, the uplink filter
of a dedicated bearer and the precedences of the whole PDN connection. -/
@[req "REQ-24302-7.2.7.3.5-018" "REQ-24302-7.2.7.3.5-020" "REQ-24302-7.2.7.3.5-023"
  "REQ-24302-7.2.7.3.5-024"]
def checkResult (b : Bearer) (needUplink : Bool) (t : List Filter) : Outcome :=
  if t.any (!·.effective) then .error .semanticFilters
  else if needUplink && !t.any (·.uplink) then .error .semanticFilters
  else if (clashes b.others t).any (·.1) then .releasePdn
  else if !(clashes b.others t).isEmpty then .error .syntacticFilters
  else if !decide (t.map (·.precedence)).Nodup then
    if b.isDefault then .releasePdn else .error .syntacticFilters
  else if t.any (·.reserved) then .error .syntacticFilters
  else .accept (some t)

/-- Old filters with an identifier of the new ones are deleted. -/
def override (old new : List Filter) : List Filter :=
  old.filter (fun x => new.all (·.id != x.id)) ++ new

/-- A new TFT, also over an existing one, which is deleted once the new one is accepted. -/
def activate (b : Bearer) (f : List Filter) : Outcome :=
  if duplicateIds f then .error .syntacticFilters else checkResult b (!b.isDefault) f

/-- Modification (7.2.7.3.5): semantic errors of the operation, then the packet filters. -/
@[req "REQ-24302-7.2.7.3.5-006" "REQ-24302-7.2.7.3.5-007" "REQ-24302-7.2.7.3.5-008"
  "REQ-24302-7.2.7.3.5-021"]
def modify (b : Bearer) (r : Request) : Outcome :=
  if operationSyntaxError r then .error .syntacticOp else
  match r.op, b.tft with
  | .create f, _ => activate b f
  | .deleteTft _, none => .accept none
  | .delete _ _, none => .accept none
  | .add f, none | .replace f, none => activate b f
  | .deleteTft _, some _ => if b.isDefault then .accept none else .error .semanticOp
  | .add f, some old | .replace f, some old =>
    if duplicateIds f then .error .syntacticFilters
    else checkResult b (!b.isDefault) (override old f)
  | .delete ids _, some old =>
    let rest := old.filter fun x => !ids.contains x.id
    if rest.isEmpty then
      if b.isDefault then .accept none else .error .semanticOp
    else checkResult b (!b.isDefault) rest
  | .noOp _, t => .accept t

/-- A new dedicated bearer (7.2.7.3.3): only "Create a new TFT", which needs an uplink filter. -/
@[req "REQ-24302-7.2.7.3.3-003" "REQ-24302-7.2.7.3.3-004" "REQ-24302-7.2.7.3.3-005"]
def establish (others : List (Bool × List Filter)) (r : Request) : Outcome :=
  match r.op with
  | .create f =>
    if operationSyntaxError r then .error .syntacticOp
    else if duplicateIds f then .error .syntacticFilters
    else checkResult ⟨none, false, others⟩ true f
  | _ => .error .semanticOp

/-! ## The individual checks -/

@[req "REQ-24302-7.2.7.3.3-006" "REQ-24302-7.2.7.3.3-007"]
theorem establish_filter_errors (o : List (Bool × List Filter)) (f : List Filter)
    (hne : f ≠ []) (hd : duplicateIds f = false) :
    (f.any (!·.effective) = true → establish o ⟨.create f, false⟩ = .error .semanticFilters) ∧
      (f.any (!·.effective) = false → f.any (·.uplink) = false →
        establish o ⟨.create f, false⟩ = .error .semanticFilters) := by
  have hs : operationSyntaxError ⟨.create f, false⟩ = false := by
    simp [operationSyntaxError, hne]
  refine ⟨fun h => ?_, fun h1 h2 => ?_⟩ <;> simp [establish, checkResult, *]

/-- A precedence clash with another bearer: an error unless the clash is with the default
bearer, in which case the PDN connection is released. -/
@[req "REQ-24302-7.2.7.3.3-009" "REQ-24302-7.2.7.3.3-010"]
theorem precedence_clash (o : List (Bool × List Filter)) (f : List Filter) (hne : f ≠ [])
    (hd : duplicateIds f = false) (he : f.any (!·.effective) = false)
    (hu : f.any (·.uplink) = true) (hc : (clashes o f).isEmpty = false) :
    establish o ⟨.create f, false⟩ =
      if (clashes o f).any (·.1) then .releasePdn else .error .syntacticFilters := by
  have hs : operationSyntaxError ⟨.create f, false⟩ = false := by
    simp [operationSyntaxError, hne]
  simp [establish, hs, hd, checkResult, he, hu, hc]

@[req "REQ-24302-7.2.7.3.5-022"]
theorem identical_old_ids_replaced (old new : List Filter) (x : Filter)
    (hx : x ∈ override old new) (hn : x ∉ new) : ∀ y ∈ new, y.id ≠ x.id := by
  unfold override at hx
  rcases List.mem_append.1 hx with h | h
  · intro y hy
    have := List.all_eq_true.1 (List.mem_filter.1 h).2 y hy
    simpa using this
  · exact absurd h hn

/-- A dedicated bearer may not lose its last filter or its whole TFT; the default bearer
may. -/
@[req "REQ-24302-7.2.7.3.5-009" "REQ-24302-7.2.7.3.5-010"]
theorem dedicated_keeps_tft (b : Bearer) (old : List Filter) (ids : List Nat)
    (hb : b.tft = some old) (hi : ids ≠ []) (hr : old.filter (fun x => !ids.contains x.id) = []) :
    modify b ⟨.delete ids false, false⟩ =
      if b.isDefault then .accept none else .error .semanticOp := by
  have hs : operationSyntaxError ⟨.delete ids false, false⟩ = false := by
    simp [operationSyntaxError, hi]
  simp only [modify, hs, Bool.false_eq_true, ite_false, hb, hr, List.isEmpty_nil, ite_true]

/-- Deleting a filter that does not exist is not an error, and replacing one that does not
exist includes it. -/
@[req "REQ-24302-7.2.7.3.5-014" "REQ-24302-7.2.7.3.5-015"]
theorem missing_filters_ok (old new : List Filter) (ids : List Nat)
    (h : ∀ x ∈ old, x.id ∉ ids) :
    old.filter (fun x => !ids.contains x.id) = old ∧ ∀ x ∈ new, x ∈ override old new := by
  refine ⟨?_, fun x hx => List.mem_append_right _ hx⟩
  rw [List.filter_eq_self]
  intro x hx
  simp [h x hx]

@[req "REQ-24302-7.2.7.3.5-011"]
theorem delete_tft_dedicated (b : Bearer) (old : List Filter) (hb : b.tft = some old)
    (hd : b.isDefault = false) : modify b ⟨.deleteTft [], false⟩ = .error .semanticOp := by
  simp [modify, operationSyntaxError, hb, hd]

@[req "REQ-24302-7.2.7.3.3-008"]
theorem establish_duplicates (o : List (Bool × List Filter)) (f : List Filter) (hne : f ≠ [])
    (hd : duplicateIds f = true) :
    establish o ⟨.create f, false⟩ = .error .syntacticFilters := by
  have hs : operationSyntaxError ⟨.create f, false⟩ = false := by
    simp [operationSyntaxError, hne]
  simp [establish, hs, hd]

/-- A reserved component identifier, in an otherwise acceptable template. -/
@[req "REQ-24302-7.2.7.3.3-011" "REQ-24302-7.2.7.3.5-025"]
theorem reserved_rejected (b : Bearer) (u : Bool) (t : List Filter)
    (he : t.any (!·.effective) = false) (hu : t.any (·.uplink) = true)
    (hc : clashes b.others t = []) (hp : (t.map (·.precedence)).Nodup)
    (hr : t.any (·.reserved) = true) : checkResult b u t = .error .syntacticFilters := by
  simp [checkResult, he, hu, hc, hp, hr]

/-! ## Invariants of accepted templates -/

/-- What an accepted non-empty TFT guarantees. -/
structure Good (b : Bearer) (needUplink : Bool) (t : List Filter) : Prop where
  precedences : (t.map (·.precedence)).Nodup
  noClash : clashes b.others t = []
  effective : ∀ x ∈ t, x.effective = true
  uplink : needUplink = true → ∃ x ∈ t, x.uplink = true

theorem checkResult_good (b : Bearer) (u : Bool) (t t' : List Filter)
    (h : checkResult b u t = .accept (some t')) : t' = t ∧ Good b u t := by
  unfold checkResult at h
  split at h
  · cases h
  next h1 =>
    split at h
    · cases h
    next h2 =>
      split at h
      · cases h
      split at h
      · cases h
      next h4 =>
        split at h
        · split at h <;> cases h
        next h5 =>
          split at h
          · cases h
          · injection h with h; injection h with h
            refine ⟨h.symm, ⟨by simpa using h5, by simpa using h4, ?_, ?_⟩⟩
            · intro x hx
              have := h1
              simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_eq_eq_not,
                Bool.not_true] at this
              simpa using this x hx
            · intro hu
              simp [hu] at h2
              exact h2

theorem duplicateIds_false (f : List Filter) (h : duplicateIds f = false) :
    (f.map (·.id)).Nodup := by simpa [duplicateIds] using h

theorem override_nodup (old new : List Filter) (ho : (old.map (·.id)).Nodup)
    (hn : (new.map (·.id)).Nodup) : ((override old new).map (·.id)).Nodup := by
  unfold override
  rw [List.map_append, List.nodup_append]
  refine ⟨ho.sublist (List.filter_sublist.map _), hn, ?_⟩
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
  have := List.all_eq_true.1 (List.mem_filter.1 hx).2 y hy
  simp at this
  exact this hab.symm

/-- Every accepted TFT of a modification is well formed: distinct identifiers (when the old one
had), distinct precedences over the PDN connection, effective filters and, on a dedicated
bearer, an uplink filter. -/
theorem modify_accept (b : Bearer) (r : Request) (t : List Filter)
    (ho : ∀ old, b.tft = some old → (old.map (·.id)).Nodup ∧ Good b (!b.isDefault) old)
    (h : modify b r = .accept (some t)) :
    (t.map (·.id)).Nodup ∧ Good b (!b.isDefault) t := by
  have act : ∀ f, activate b f = .accept (some t) →
      (t.map (·.id)).Nodup ∧ Good b (!b.isDefault) t := by
    intro f hf
    unfold activate at hf
    split at hf
    · cases hf
    next hd =>
      obtain ⟨rfl, g⟩ := checkResult_good _ _ _ _ hf
      exact ⟨duplicateIds_false _ (by simpa using hd), g⟩
  unfold modify at h
  split at h
  · cases h
  split at h
  · exact act _ h
  · cases h
  · cases h
  · exact act _ h
  · exact act _ h
  · split at h <;> cases h
  next f old _ hb =>
    split at h
    · cases h
    next hd =>
      obtain ⟨rfl, g⟩ := checkResult_good _ _ _ _ h
      exact ⟨override_nodup _ _ (ho old hb).1 (duplicateIds_false _ (by simpa using hd)), g⟩
  next f old _ hb =>
    split at h
    · cases h
    next hd =>
      obtain ⟨rfl, g⟩ := checkResult_good _ _ _ _ h
      exact ⟨override_nodup _ _ (ho old hb).1 (duplicateIds_false _ (by simpa using hd)), g⟩
  next ids _ old _ hb =>
    dsimp only at h
    split at h
    · split at h <;> cases h
    · obtain ⟨rfl, g⟩ := checkResult_good _ _ _ _ h
      exact ⟨(ho old hb).1.sublist (List.filter_sublist.map _), g⟩
  · injection h with h
    exact ho t h

/-- A dedicated bearer created by the UE always has distinct identifiers and an uplink
filter. -/
theorem establish_accept (o : List (Bool × List Filter)) (r : Request) (t : List Filter)
    (h : establish o r = .accept (some t)) :
    (t.map (·.id)).Nodup ∧ Good ⟨none, false, o⟩ true t := by
  unfold establish at h
  split at h
  next f _ =>
    split at h
    · cases h
    split at h
    · cases h
    next hd =>
      obtain ⟨rfl, g⟩ := checkResult_good _ _ _ _ h
      exact ⟨duplicateIds_false _ (by simpa using hd), g⟩
  · cases h

end FiveGLean.TS24302.Tft
