/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

/-!
# Signalling flows of TS 38.401 and their conformance monitor

Clauses 6, 8, 11 and 12 of TS 38.401 describe procedures as sequences of
messages between logical nodes. A procedure is a list of `Step`s; a step is
either mandatory or optional. `accepts` is the executable monitor (N4: it
replays an observed message trace), and the theorems below turn static facts
about a flow into guarantees on every accepted trace.
-/

namespace FiveGLean.TS38401

/-- A role taking part in a flow. A `t` prefix means target (or candidate, or
new) and no prefix means source (or serving, or only). -/
inductive Node where
  | ue | du | tDu | cu | tCu | cucp | tCucp | cuup | tCuup
  | amf | cn | peer | mn | sn | oam
  | relayUe | midRelayUe | lastRelayUe
  | donorDu | iabNode | tIabNode | iabMt
  deriving DecidableEq, Repr, Inhabited

/-- The protocol carrying a step. `local` is an action or decision taken inside
one node, `userPlane` is F1-U, NG-U or Xn-U (including NR user plane frames). -/
inductive Proto where
  | rrc | f1ap | e1ap | ngap | xnap | x2ap | userPlane | radio | sctp | oamIf | local
  deriving DecidableEq, Repr, Inhabited

/-- An observed or specified message (or local event). -/
structure Msg where
  src : Node
  dst : Node
  proto : Proto
  name : String
  deriving DecidableEq, Repr, Inhabited

/-- A step of a flow. Steps that the specification states with "may", or under
a condition, are optional. -/
structure Step where
  msg : Msg
  opt : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Marks a step as optional. -/
def Step.o (s : Step) : Step := { s with opt := true }

/-- A procedure: its steps in the order of the figure. -/
abbrev Flow := List Step

def rrc (a b : Node) (m : String) : Step := { msg := ⟨a, b, .rrc, m⟩ }
def f1 (a b : Node) (m : String) : Step := { msg := ⟨a, b, .f1ap, m⟩ }
def e1 (a b : Node) (m : String) : Step := { msg := ⟨a, b, .e1ap, m⟩ }
def ng (a b : Node) (m : String) : Step := { msg := ⟨a, b, .ngap, m⟩ }
def xn (a b : Node) (m : String) : Step := { msg := ⟨a, b, .xnap, m⟩ }
def x2 (a b : Node) (m : String) : Step := { msg := ⟨a, b, .x2ap, m⟩ }
def up (a b : Node) (m : String) : Step := { msg := ⟨a, b, .userPlane, m⟩ }
def radio (a b : Node) (m : String) : Step := { msg := ⟨a, b, .radio, m⟩ }
def tnl (a b : Node) (m : String) : Step := { msg := ⟨a, b, .sctp, m⟩ }
def om (a b : Node) (m : String) : Step := { msg := ⟨a, b, .oamIf, m⟩ }
def act (n : Node) (m : String) : Step := { msg := ⟨n, n, .local, m⟩ }

/-- Executable conformance monitor: does the trace follow the flow, in order,
skipping only optional steps? -/
def accepts : Flow → List Msg → Bool
  | [], t => t.isEmpty
  | s :: f, [] => s.opt && accepts f []
  | s :: f, m :: t => (s.msg == m && accepts f t) || (s.opt && accepts f (m :: t))

/-- The messages of the mandatory steps. -/
def mandatory (f : Flow) : List Msg := (f.filter (!·.opt)).map (·.msg)

/-- The complete flow, every optional step taken, is accepted. -/
theorem accepts_full (f : Flow) : accepts f (f.map (·.msg)) = true := by
  induction f with
  | nil => rfl
  | cons s f ih => simp [accepts, ih]

/-- The flow with every optional step skipped is accepted. -/
theorem accepts_mandatory_only (f : Flow) : accepts f (mandatory f) = true := by
  induction f with
  | nil => rfl
  | cons s f ih =>
    cases hs : s.opt
    · have : mandatory (s :: f) = s.msg :: mandatory f := by simp [mandatory, hs]
      simp [this, accepts, ih]
    · have : mandatory (s :: f) = mandatory f := by simp [mandatory, hs]
      rw [this]
      cases h : mandatory f with
      | nil => simp [accepts, hs, ← h, ih]
      | cons m t => simp [accepts, hs, ← h, ih]

/-- An accepted trace contains only messages of the flow, in the flow order. -/
theorem sublist_of_accepts {f : Flow} {t : List Msg} (h : accepts f t = true) :
    t.Sublist (f.map (·.msg)) := by
  induction f generalizing t with
  | nil => cases t <;> simp_all [accepts]
  | cons s f ih =>
    cases t with
    | nil => exact List.nil_sublist _
    | cons m t =>
      simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, h⟩ | ⟨_, h⟩
      · exact (ih h).cons_cons _
      · exact (ih h).cons _

/-- An accepted trace contains every mandatory message, in order. -/
theorem mandatory_sublist_of_accepts {f : Flow} {t : List Msg} (h : accepts f t = true) :
    (mandatory f).Sublist t := by
  induction f generalizing t with
  | nil => exact List.nil_sublist _
  | cons s f ih =>
    cases hs : s.opt
    · have hm : mandatory (s :: f) = s.msg :: mandatory f := by simp [mandatory, hs]
      cases t with
      | nil => simp [accepts, hs] at h
      | cons m t =>
        simp only [accepts, hs, Bool.false_and, Bool.or_false, Bool.and_eq_true,
          beq_iff_eq] at h
        obtain ⟨rfl, h⟩ := h
        rw [hm]; exact (ih h).cons_cons _
    · have hm : mandatory (s :: f) = mandatory f := by simp [mandatory, hs]
      rw [hm]
      cases t with
      | nil =>
        simp only [accepts, hs, Bool.true_and] at h
        exact ih h
      | cons m t =>
        simp only [accepts, hs, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq] at h
        rcases h with ⟨_, h⟩ | h
        · exact (ih h).cons _
        · exact ih h

/-- Static ordering check: a mandatory step carrying `a` comes before the first
step carrying `b`. -/
def precedes (f : Flow) (a b : Msg) : Bool :=
  (f.takeWhile (·.msg != b)).any (fun s => !s.opt && s.msg == a)

/-- The static check is a guarantee on every accepted trace: whenever `b`
happens, `a` has happened before it. -/
theorem before_of_precedes {f : Flow} {a b : Msg} {t : List Msg}
    (hp : precedes f a b = true) (h : accepts f t = true) (hb : b ∈ t) :
    [a, b].Sublist t := by
  induction f generalizing t with
  | nil => simp [precedes] at hp
  | cons s f ih =>
    unfold precedes at hp
    rw [List.takeWhile_cons] at hp
    split at hp
    case isFalse => simp at hp
    case isTrue hne =>
      have hsb : s.msg ≠ b := by simpa using hne
      rw [List.any_cons, Bool.or_eq_true] at hp
      cases t with
      | nil => simp at hb
      | cons m t =>
        simp only [accepts, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨rfl, h⟩ | ⟨ho, h⟩
        · have hbt : b ∈ t := by
            rcases List.mem_cons.1 hb with e | e
            · exact absurd e.symm hsb
            · exact e
          rcases hp with hp | hp
          · have ha : s.msg = a := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hp; exact hp.2
            rw [ha]
            exact (List.singleton_sublist.2 hbt).cons_cons _
          · exact (ih hp h hbt).cons _
        · rcases hp with hp | hp
          · simp [ho] at hp
          · exact ih hp h hb

end FiveGLean.TS38401
