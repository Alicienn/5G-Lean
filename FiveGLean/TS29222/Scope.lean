/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.222 clause 8.5.4: the OAuth 2.0 scope of a CAPIF access token

Three encodings exist, chosen by the negotiated features:

* neither `CAPIF_Ext1` nor `CAPIF_Ext2`: `3gpp#aefId1:apiName1,apiName2;aefId2:apiName1`;
* `CAPIF_Ext1`: every API name is followed by `:type.value` scope levels, with `type` `res`
  or `op`;
* `CAPIF_Ext2` alone: space delimited strings as in IETF RFC 6749 clause 3.3.

The first two are one format, since the first has no scope levels. `parse_render` shows that a
scope whose fields avoid the delimiters is read back exactly, so a token cannot be read as
granting more than what was written into it.
-/

namespace FiveGLean.TS29222.Scope

/-- The delimiters that no field may contain, and the space. -/
def delimiters : List Char := ['#', ':', ',', ';', ' ']

/-- A field without delimiters. -/
def Clean (cs : List Char) : Prop := ∀ c ∈ cs, c ∉ delimiters

/-- `scopeLevelType`: resource level or operation level access control. -/
inductive LevelType
  | res | op
  deriving DecidableEq, Repr, Inhabited

/-- The wire text of a level type. -/
@[req "REQ-29222-8.5.4.2.6-009" "REQ-29222-8.5.4.2.7-008" "REQ-29222-8.5.4.2.8-006"]
def LevelType.text : LevelType → List Char
  | .res => ['r', 'e', 's']
  | .op => ['o', 'p']

/-- One `scopeLevelType.scopeLevelValue` pair. -/
structure Level where
  type : LevelType
  value : List Char
  deriving DecidableEq, Repr, Inhabited

/-- One API of an AEF, with its scope levels (none without `CAPIF_Ext1`). -/
structure Api where
  apiName : List Char
  levels : List Level := []
  deriving DecidableEq, Repr, Inhabited

/-- The APIs that one AEF exposes to the holder. -/
structure Section where
  aefId : List Char
  apis : List Api
  deriving DecidableEq, Repr, Inhabited

/-- A level whose value has no delimiter. -/
def Level.Valid (l : Level) : Prop := Clean l.value

/-- An API entry whose fields have no delimiter. -/
def Api.Valid (a : Api) : Prop := Clean a.apiName ∧ ∀ l ∈ a.levels, l.Valid

/-- A section with at least one API, all fields without delimiter. -/
def Section.Valid (s : Section) : Prop :=
  Clean s.aefId ∧ s.apis ≠ [] ∧ ∀ a ∈ s.apis, a.Valid

/-- The discriminator `3gpp` followed by `#`. -/
@[req "REQ-29222-8.5.4.2.6-005" "REQ-29222-8.5.4.2.7-004" "REQ-29222-8.5.4.2.8-002"]
def discriminator : List Char := ['3', 'g', 'p', 'p', '#']

/-- A level as `type.value`. -/
def renderLevel (l : Level) : List Char := l.type.text ++ '.' :: l.value

/-- An API: the name and its levels, each after a `:`. -/
@[req "REQ-29222-8.5.4.2.6-006" "REQ-29222-8.5.4.2.7-005" "REQ-29222-8.5.4.2.8-003"]
def renderApi (a : Api) : List Char :=
  [':'].intercalate (a.apiName :: a.levels.map renderLevel)

/-- An AEF section: the identifier, `:`, then the APIs separated by `,`. -/
@[req "REQ-29222-8.5.4.2.6-007" "REQ-29222-8.5.4.2.7-006" "REQ-29222-8.5.4.2.8-004"]
def renderSection (s : Section) : List Char :=
  s.aefId ++ ':' :: [','].intercalate (s.apis.map renderApi)

/-- The whole scope: the discriminator, then the sections separated by `;`. -/
@[req "REQ-29222-8.5.4.2.6-008" "REQ-29222-8.5.4.2.7-007" "REQ-29222-8.5.4.2.8-005"]
def render (s : List Section) : List Char :=
  discriminator ++ [';'].intercalate (s.map renderSection)

/-- Splits at the first occurrence of `c`. -/
def breakAt (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | d :: ds =>
    if d = c then some ([], ds)
    else (breakAt c ds).map fun p => (d :: p.1, p.2)

/-- Applies a partial reader to every element. -/
def readAll {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, readAll f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-- Reads a level type. -/
def readType (cs : List Char) : Option LevelType :=
  if cs = LevelType.res.text then some .res
  else if cs = LevelType.op.text then some .op
  else none

/-- Reads `type.value`. -/
def readLevel (cs : List Char) : Option Level :=
  match breakAt '.' cs with
  | some (t, v) => (readType t).map fun ty => ⟨ty, v⟩
  | none => none

/-- Reads an API entry. -/
def readApi (cs : List Char) : Option Api :=
  match List.splitOn ':' cs with
  | name :: levels => (readAll readLevel levels).map fun ls => ⟨name, ls⟩
  | [] => none

/-- Reads an AEF section. -/
def readSection (cs : List Char) : Option Section :=
  match breakAt ':' cs with
  | some (aefId, rest) => (readAll readApi (List.splitOn ',' rest)).map fun a => ⟨aefId, a⟩
  | none => none

/-- Reads a scope; anything that does not start with the discriminator is refused. -/
def parse (cs : List Char) : Option (List Section) :=
  match cs with
  | '3' :: 'g' :: 'p' :: 'p' :: '#' :: rest => readAll readSection (List.splitOn ';' rest)
  | _ => none

theorem breakAt_append (c : Char) (l r : List Char) (h : c ∉ l) :
    breakAt c (l ++ c :: r) = some (l, r) := by
  induction l with
  | nil => simp [breakAt]
  | cons d ds ih =>
    have hd : d ≠ c := fun e => h (e ▸ List.mem_cons_self ..)
    have hds : c ∉ ds := fun m => h (List.mem_cons_of_mem _ m)
    simp [breakAt, hd, ih hds]

theorem readAll_map {α β : Type} (f : β → Option α) (g : α → β) (l : List α)
    (h : ∀ x ∈ l, f (g x) = some x) : readAll f (l.map g) = some l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp [readAll, hx, hxs]

theorem mem_intercalate {c : Char} {sep : List Char} {ls : List (List Char)}
    (h : c ∈ sep.intercalate ls) : c ∈ sep ∨ ∃ l ∈ ls, c ∈ l := by
  induction ls with
  | nil => simp [List.intercalate] at h
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [List.intercalate, List.intersperse] at h
      exact Or.inr ⟨x, List.mem_cons_self .., h⟩
    | cons y ys =>
      have e : sep.intercalate (x :: y :: ys) = x ++ sep ++ sep.intercalate (y :: ys) := by
        simp [List.intercalate, List.intersperse]
      rw [e, List.mem_append, List.mem_append] at h
      rcases h with (h | h) | h
      · exact Or.inr ⟨x, List.mem_cons_self .., h⟩
      · exact Or.inl h
      · rcases ih h with h' | ⟨l, hl, hc⟩
        · exact Or.inl h'
        · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, hc⟩

theorem readType_text (t : LevelType) : readType t.text = some t := by
  cases t <;> decide

theorem dot_notin_text (t : LevelType) : '.' ∉ t.text := by
  cases t <;> decide

theorem text_clean (t : LevelType) : Clean t.text := by
  unfold Clean
  cases t <;> decide

theorem readLevel_render (l : Level) : readLevel (renderLevel l) = some l := by
  simp [readLevel, renderLevel, breakAt_append '.' _ _ (dot_notin_text l.type), readType_text]

/-- A rendered level contains no delimiter. -/
theorem renderLevel_clean (l : Level) (h : l.Valid) : Clean (renderLevel l) := by
  intro c hc
  simp only [renderLevel, List.mem_append, List.mem_cons] at hc
  rcases hc with hc | hc | hc
  · exact text_clean l.type c hc
  · subst hc; decide
  · exact h c hc

theorem parts_clean (a : Api) (h : a.Valid) :
    ∀ p ∈ a.apiName :: a.levels.map renderLevel, Clean p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h.1
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    exact renderLevel_clean l (h.2 l hl)

theorem readApi_render (a : Api) (h : a.Valid) : readApi (renderApi a) = some a := by
  have hsplit : List.splitOn ':' (renderApi a) = a.apiName :: a.levels.map renderLevel :=
    List.splitOn_intercalate ':' (fun p hp m => parts_clean a h p hp ':' m (by decide))
      (by simp)
  have hlv := readAll_map readLevel renderLevel a.levels fun l _ => readLevel_render l
  simp [readApi, hsplit, hlv]

/-- The only delimiter in a rendered API is `:`. -/
theorem notin_renderApi (a : Api) (h : a.Valid) (c : Char) (hd : c ∈ delimiters) (hc : c ≠ ':') :
    c ∉ renderApi a := by
  intro m
  rcases mem_intercalate m with m | ⟨p, hp, m⟩
  · exact hc (List.mem_singleton.mp m)
  · exact parts_clean a h p hp c m hd

theorem readSection_render (s : Section) (h : s.Valid) :
    readSection (renderSection s) = some s := by
  have hb : breakAt ':' (renderSection s) =
      some (s.aefId, [','].intercalate (s.apis.map renderApi)) :=
    breakAt_append ':' _ _ fun m => h.1 ':' m (by decide)
  have hsplit : List.splitOn ',' ([','].intercalate (s.apis.map renderApi)) =
      s.apis.map renderApi := by
    refine List.splitOn_intercalate ',' (fun p hp => ?_) (by simpa using h.2.1)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact notin_renderApi a (h.2.2 a ha) ',' (by decide) (by decide)
  have ha := readAll_map readApi renderApi s.apis fun a ha => readApi_render a (h.2.2 a ha)
  simp [readSection, hb, hsplit, ha]

theorem notin_renderSection (s : Section) (h : s.Valid) : ';' ∉ renderSection s := by
  intro m
  simp only [renderSection, List.mem_append, List.mem_cons] at m
  rcases m with m | m | m
  · exact h.1 ';' m (by decide)
  · exact absurd m (by decide)
  · rcases mem_intercalate m with m | ⟨p, hp, m⟩
    · exact absurd (List.mem_singleton.mp m) (by decide)
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      exact notin_renderApi a (h.2.2 a ha) ';' (by decide) (by decide) m

/-- **Reading a rendered scope gives back exactly the granted AEFs, APIs and levels.** -/
theorem parse_render (s : List Section) (hne : s ≠ []) (h : ∀ x ∈ s, x.Valid) :
    parse (render s) = some s := by
  have hsplit : List.splitOn ';' ([';'].intercalate (s.map renderSection)) =
      s.map renderSection := by
    refine List.splitOn_intercalate ';' (fun p hp => ?_) (by simpa using hne)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact notin_renderSection x (h x hx)
  have hr := readAll_map readSection renderSection s fun x hx => readSection_render x (h x hx)
  simp [parse, render, discriminator, hsplit, hr]

/-- Two scopes with the same text grant the same things. -/
theorem render_injective (s t : List Section) (hs : s ≠ []) (ht : t ≠ [])
    (vs : ∀ x ∈ s, x.Valid) (vt : ∀ x ∈ t, x.Valid) (h : render s = render t) : s = t := by
  have a := parse_render s hs vs
  have b := parse_render t ht vt
  rw [h, b] at a
  exact (Option.some.inj a).symm

/-- With `CAPIF_Ext2` alone the scope is a list of space delimited strings. -/
@[req "REQ-29222-8.5.4.2.6-010" "REQ-29222-8.5.4.2.7-009" "REQ-29222-8.5.4.2.8-007"]
def renderTokens (ts : List (List Char)) : List Char := [' '].intercalate ts

/-- The space delimited strings are read back exactly. -/
theorem splitOn_renderTokens (ts : List (List Char)) (hne : ts ≠ []) (h : ∀ t ∈ ts, ' ' ∉ t) :
    List.splitOn ' ' (renderTokens ts) = ts :=
  List.splitOn_intercalate ' ' h hne

/-- The encoding that the negotiated features select. -/
inductive Format
  /-- `3gpp#…`, with scope levels when `CAPIF_Ext1` is supported. -/
  | aefSections (withLevels : Bool)
  /-- Space delimited strings. -/
  | spaceDelimited
  /-- Both features: the clause does not say which applies. -/
  | unspecified
  deriving DecidableEq, Repr

/-- Format chosen by the features `CAPIF_Ext1` and `CAPIF_Ext2`. -/
def format (ext1 ext2 : Bool) : Format :=
  match ext1, ext2 with
  | false, false => .aefSections false
  | true, false => .aefSections true
  | false, true => .spaceDelimited
  | true, true => .unspecified

/-- The first example of the clause is read with the two AEFs it names. -/
theorem example_two_aefs :
    (parse "3gpp#aef-a:api-1,api-2;aef-b:api-3".toList).map (·.map (·.apis.length)) =
      some [2, 1] := by
  decide

end FiveGLean.TS29222.Scope
