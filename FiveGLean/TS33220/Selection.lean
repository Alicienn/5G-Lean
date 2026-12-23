/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33220.Keys

/-!
# TS 33.220 clause 4.4.8: choosing the UICC application for GBA, and clause 4.5.4

`select` follows the order of preference of the clause: the application named by
IMPI or Label, then the active applications of the preferred type, then the
applications on the card, and finally the USIM when an ISIM was asked for and none
exists. Choices left to the end user (a dialogue) are resolved as when no dialogue
is shown.
-/

namespace FiveGLean.TS33220

inductive AppType where
  | usim | isim
  deriving DecidableEq, Repr

/-- A UICC application able to run AKA. -/
structure UiccApp where
  type : AppType
  label : String
  impi : Octets
  active : Bool
  deriving DecidableEq, Repr

/-- What the Ua application asks for. -/
structure Preference where
  type : Option AppType := none
  label : Option String := none
  impi : Option Octets := none
  deriving DecidableEq, Repr

inductive SelectResult where
  | selected (app : UiccApp)
  /-- A different USIM than the active one was asked for. -/
  | rejected
  | failed
  deriving DecidableEq, Repr

/-- The application the Ua application names: by IMPI if both are given, else by
Label. -/
@[req "REQ-33220-4.4.8-003" "REQ-33220-4.4.8-004" "REQ-33220-4.4.8-005"]
def named (apps : List UiccApp) (p : Preference) : Option UiccApp :=
  match p.impi with
  | some i => apps.find? fun a => a.impi == i
  | none => p.label.bind fun l => apps.find? fun a => a.label == l

/-- Step b: a USIM other than the active one is rejected; a named ISIM that is not
active is activated, the active ones stay active. -/
@[req "REQ-33220-4.4.8-006" "REQ-33220-4.4.8-010" "REQ-33220-4.4.8-011"]
def selectNamed (apps : List UiccApp) (a : UiccApp) : SelectResult :=
  if a.type = .usim ∧ apps.any (fun b => b.type == .usim && b.active && b != a) = true then
    .rejected
  else .selected a

/-- An application passes the type preference. -/
@[req "REQ-33220-4.4.8-007" "REQ-33220-4.4.8-008" "REQ-33220-4.4.8-009"]
def ofType (t : Option AppType) (a : UiccApp) : Bool :=
  match t with
  | none => true
  | some t => a.type == t

/-- Step c: among the active applications of the preferred type; without a
preference the active USIM before an active ISIM. -/
@[req "REQ-33220-4.4.8-013" "REQ-33220-4.4.8-014" "REQ-33220-4.4.8-015"]
def chooseActive (apps : List UiccApp) (t : Option AppType) : Option UiccApp :=
  let act := apps.filter fun a => a.active && ofType t a
  match act.find? fun a => a.type == .usim with
  | some a => some a
  | none => act.head?

/-- Step d: nothing suitable is active. The only application of the card, else the
last selected one of the preferred type (the last selected USIM without
preference). -/
@[req "REQ-33220-4.4.8-016" "REQ-33220-4.4.8-017" "REQ-33220-4.4.8-012"]
def chooseInactive (apps : List UiccApp) (t : Option AppType) (last : AppType → Option UiccApp) :
    Option UiccApp :=
  match apps.filter (ofType t) with
  | [a] => some a
  | l => (last (t.getD .usim)).filter fun a => l.contains a

/-- Steps c and d for one type preference. -/
def chooseByType (apps : List UiccApp) (t : Option AppType) (last : AppType → Option UiccApp) :
    Option UiccApp :=
  match chooseActive apps t with
  | some a => some a
  | none => chooseInactive apps t last

/-- The whole selection, with step e: an ISIM may be realised by a USIM. -/
@[req "REQ-33220-4.4.8-001" "REQ-33220-4.4.8-002" "REQ-33220-4.4.8-018"]
def select (apps : List UiccApp) (p : Preference) (last : AppType → Option UiccApp) :
    SelectResult :=
  if p.impi.isSome ∨ (p.label.isSome ∧ p.type = none) then
    match named apps p with
    | some a => selectNamed apps a
    | none => .failed
  else
    match chooseByType apps p.type last with
    | some a => .selected a
    | none =>
      match p.type with
      | some .isim =>
        match chooseByType apps (some .usim) last with
        | some a => .selected a
        | none => .failed
      | _ => .failed

theorem chooseActive_sound (apps : List UiccApp) (t : Option AppType) (a : UiccApp)
    (h : chooseActive apps t = some a) : a ∈ apps ∧ a.active = true ∧ ofType t a = true := by
  have key : a ∈ apps.filter fun a => a.active && ofType t a := by
    unfold chooseActive at h
    dsimp only at h
    split at h
    · rename_i b hb
      cases h
      exact List.mem_of_find?_eq_some hb
    · exact List.mem_of_mem_head? h
  simp only [List.mem_filter, Bool.and_eq_true] at key
  exact ⟨key.1, key.2⟩

/-- With no preference and an active USIM, a USIM is selected. -/
theorem chooseActive_prefers_usim (apps : List UiccApp) (u : UiccApp) (hu : u ∈ apps)
    (ha : u.active = true) (ht : u.type = .usim) :
    ∃ v, chooseActive apps none = some v ∧ v.type = .usim := by
  unfold chooseActive
  dsimp only
  split
  · rename_i v hv
    refine ⟨v, rfl, ?_⟩
    simpa using List.find?_some hv
  · rename_i hn
    rw [List.find?_eq_none] at hn
    exact absurd (by simp [ht]) (hn u (by simp [hu, ha, ofType]))

/-- A selection made by type respects the preference, up to the USIM fall-back for
an ISIM request. -/
theorem named_impi (apps : List UiccApp) (p : Preference) (i : Octets) (a : UiccApp)
    (hp : p.impi = some i) (h : named apps p = some a) : a.impi = i := by
  simp only [named, hp] at h
  simpa using List.find?_some h

/-- Once a UICC application is selected or terminated, the rules apply again to the
new list, so the application used for GBA can change. -/
@[req "REQ-33220-4.4.8-019" "REQ-33220-4.4.8.1-001"]
def reselectAfter (apps : List UiccApp) (terminated : UiccApp) (p : Preference)
    (last : AppType → Option UiccApp) : SelectResult :=
  select (apps.filter fun a => a != terminated) p last

/-! ## Finding the BSF (clause 4.5.4) -/

/-- The identity the BSF address is derived from. -/
inductive DiscoveryIdentity where
  | imsi | impi
  deriving DecidableEq, Repr

/-- The BSF address comes from the identity of the application used: IMSI for a
USIM, IMPI for an ISIM. -/
@[req "REQ-33220-4.5.4-001" "REQ-33220-I.5.4-001" "REQ-33220-I.5.4-002" "REQ-33220-M.6.5-001"]
def discoveryIdentity (t : AppType) : DiscoveryIdentity :=
  match t with
  | .usim => .imsi
  | .isim => .impi

end FiveGLean.TS33220
