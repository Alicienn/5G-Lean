/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.501: API versioning (clauses 4.3.1.1 to 4.3.1.6)

Computable model of the version numbers of Service Based Interface APIs:

* `ApiVersion`: the MAJOR.MINOR.PATCH fields, the optional NON-FROZEN field
  `-alpha.n` and the optional OPERATOR-SPECIFIC build metadata `+id.id...`
  (clause 4.3.1.1), with a parser and a renderer working on character lists;
* the bump rules of clause 4.3.1.2 (`applyChange`, `freeze`), with the proofs that
  a backward incompatible change resets the lower fields and that every bump
  strictly increases the version;
* the resource URI segment `v<MAJOR>` (clause 4.3.1.3);
* the support rules of clauses 4.3.1.5 and 4.3.1.6 (retirement date, withdrawal).

Declarations are computable, without `sorry`, `axiom` or `native_decide`.
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-! ## Version numbers (clause 4.3.1.1) -/

/-- An API version number. `nonFrozen = some n` stands for the field `-alpha.n`,
`build` for the OPERATOR-SPECIFIC dot-separated identifiers after `+`. -/
structure ApiVersion where
  /-- 1st field (MAJOR). -/
  major : Nat
  /-- 2nd field (MINOR). -/
  minor : Nat
  /-- 3rd field (PATCH). -/
  patch : Nat
  /-- 4th field (NON-FROZEN): the number `n` of `alpha.n`. -/
  nonFrozen : Option Nat := none
  /-- 4th field (OPERATOR-SPECIFIC): dot-separated identifiers. -/
  build : List (List Char) := []
  deriving DecidableEq, Repr

/-- An identifier of the OPERATOR-SPECIFIC field: non-empty, characters in `[0-9A-Za-z-]`. -/
def isBuildIdent (id : List Char) : Bool :=
  !id.isEmpty && id.all (fun c => c.isAlphanum || c == '-')

/-- Clause 4.3.1.1: build metadata are dot-separated identifiers of `[0-9A-Za-z-]`. -/
@[req "REQ-29501-4.3.1.2-036"]
def validBuild (v : ApiVersion) : Bool := v.build.all isBuildIdent

/-- Split a character list at every occurrence of `sep`. -/
def splitChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    let rest := splitChar sep cs
    if c == sep then [] :: rest
    else match rest with
      | [] => [[c]]
      | r :: rs => (c :: r) :: rs

/-- An unsigned integer without leading zeroes: `0` or a digit string not starting with `0`. -/
def parseNat (l : List Char) : Option Nat :=
  if l.isEmpty || !l.all Char.isDigit then none
  else if l.length > 1 && l.head? == some '0' then none
  else some (l.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

/-- The `alpha.n` field with `n` an unsigned integer without leading zeroes. -/
def parseAlpha (l : List Char) : Option Nat :=
  if l.take 6 = "alpha.".toList then parseNat (l.drop 6) else none

/-- Parse `MAJOR.MINOR.PATCH[-alpha.n][+build]`: at least three numeric fields. -/
@[req "REQ-29501-4.3.1.1-001" "REQ-29501-4.3.1.1-002"]
def parseVersion (s : String) : Option ApiVersion :=
  let coreBuild : Option (List Char × Option (List Char)) :=
    match splitChar '+' s.toList with
    | [c] => some (c, none)
    | [c, b] => some (c, some b)
    | _ => none
  match coreBuild with
  | none => none
  | some (core, build) =>
    let numsPre : Option (List Char × Option (List Char)) :=
      match splitChar '-' core with
      | [n] => some (n, none)
      | [n, p] => some (n, some p)
      | _ => none
    match numsPre with
    | none => none
    | some (nums, pre) =>
      match splitChar '.' nums with
      | [a, b, c] =>
        match parseNat a, parseNat b, parseNat c with
        | some ma, some mi, some pa =>
          let alpha : Option (Option Nat) :=
            match pre with
            | none => some none
            | some l => (parseAlpha l).map some
          match alpha with
          | none => none
          | some al =>
            let bs : List (List Char) := (build.map (splitChar '.')).getD []
            let v : ApiVersion :=
              { major := ma, minor := mi, patch := pa, nonFrozen := al, build := bs }
            if validBuild v && (build.isNone || !bs.isEmpty) then some v else none
        | _, _, _ => none
      | _ => none

/-- Render a natural number in decimal (no leading zeroes). -/
def natChars (n : Nat) : List Char := (toString n).toList

/-- The full version number `MAJOR.MINOR.PATCH[-alpha.n][+build]`. -/
@[req "REQ-29501-4.3.1.1-003"]
def renderVersion (v : ApiVersion) : String :=
  let base := natChars v.major ++ ['.'] ++ natChars v.minor ++ ['.'] ++ natChars v.patch
  let pre := match v.nonFrozen with
    | none => []
    | some n => ['-'] ++ "alpha.".toList ++ natChars n
  let b := match v.build with
    | [] => []
    | i :: is => ['+'] ++ is.foldl (fun acc x => acc ++ ['.'] ++ x) i
  String.ofList (base ++ pre ++ b)

/-! ## Bump rules (clause 4.3.1.2) -/

/-- Appends operator specific identifiers: only to a frozen version, and only valid ones. -/
@[req "REQ-29501-4.3.1.1-004" "REQ-29501-4.3.1.2-035"]
def withBuild (v : ApiVersion) (ids : List (List Char)) : Option ApiVersion :=
  if v.nonFrozen.isNone && ids.all isBuildIdent then some { v with build := ids } else none

/-- The version of a new API: `1.0.0-alpha.1` while under development, `1.0.0` at the first
publication after the freeze of the first Release that contains it. -/
@[req "REQ-29501-4.3.1.2-001" "REQ-29501-4.3.1.2-002"]
def newApiVersion (afterFreeze : Bool) : ApiVersion :=
  { major := 1, minor := 0, patch := 0, nonFrozen := if afterFreeze then none else some 1 }

/-- The first version of a new API under development. -/
def initialVersion : ApiVersion := newApiVersion false

/-- Kinds of change applied to an OpenAPI relative to the latest frozen version. -/
inductive Change where
  /-- Backward incompatible change. -/
  | incompatible
  /-- Backward compatible new feature. -/
  | feature
  /-- Backward compatible correction. -/
  | correction
  deriving DecidableEq, Repr

/-- Which field a change moves, the higher the more significant. -/
def Change.rank : Change → Nat
  | .incompatible => 2
  | .feature => 1
  | .correction => 0

/-- Increments the field of a change and resets the lower numeric fields. -/
def bumpNumbers (v : ApiVersion) : Change → ApiVersion
  | .incompatible => { major := v.major + 1, minor := 0, patch := 0 }
  | .feature => { major := v.major, minor := v.minor + 1, patch := 0 }
  | .correction => { major := v.major, minor := v.minor, patch := v.patch + 1 }

/-- The most significant change already counted since the latest frozen version. -/
def raised (frozen cur : ApiVersion) : Option Change :=
  if cur.major ≠ frozen.major then some .incompatible
  else if cur.minor ≠ frozen.minor then some .feature
  else if cur.patch ≠ frozen.patch then some .correction
  else none

/-- A change to a non-frozen OpenAPI `cur` whose latest frozen version is `frozen`: a field is
incremented once, by the first change of its kind; later changes only move `alpha.n`. -/
def applyNonFrozen (frozen cur : ApiVersion) (c : Change) : ApiVersion :=
  if (raised frozen cur).any (fun r => decide (c.rank ≤ r.rank)) then
    { cur with nonFrozen := some (cur.nonFrozen.getD 0 + 1) }
  else { bumpNumbers frozen c with nonFrozen := some 1 }

/-- A change published for a frozen OpenAPI. -/
def applyFrozen (v : ApiVersion) (c : Change) : ApiVersion := bumpNumbers v c

/-- The outcomes of a change to a non-frozen OpenAPI. -/
theorem applyNonFrozen_cases (f v : ApiVersion) (c : Change) :
    ((raised f v).any (fun r => decide (c.rank ≤ r.rank)) = true ∧
      applyNonFrozen f v c = { v with nonFrozen := some (v.nonFrozen.getD 0 + 1) }) ∨
    ((raised f v).any (fun r => decide (c.rank ≤ r.rank)) = false ∧
      applyNonFrozen f v c = { bumpNumbers f c with nonFrozen := some 1 }) := by
  unfold applyNonFrozen
  cases h : (raised f v).any (fun r => decide (c.rank ≤ r.rank)) <;> simp

/-- A change that is not counted yet leaves the lower levels as in the frozen version. -/
theorem uncounted_fields (f v : ApiVersion) (c : Change)
    (h : (raised f v).any (fun r => decide (c.rank ≤ r.rank)) = false) :
    (c = .incompatible → v.major = f.major) ∧ (c = .feature → v.major = f.major ∧ v.minor = f.minor) ∧
    (c = .correction → v.major = f.major ∧ v.minor = f.minor ∧ v.patch = f.patch) := by
  unfold raised at h
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩ <;> subst hc <;>
    by_cases h1 : v.major = f.major <;> by_cases h2 : v.minor = f.minor <;>
    by_cases h3 : v.patch = f.patch <;> simp_all [Change.rank]

/-- MAJOR moves only for a backward incompatible change. -/
@[req "REQ-29501-4.3.1.2-004"]
theorem major_only_incompatible (f v : ApiVersion) (c : Change) :
    ((applyNonFrozen f v c).major ≠ v.major → c = .incompatible) ∧
    ((applyFrozen v c).major ≠ v.major → c = .incompatible) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases applyNonFrozen_cases f v c with ⟨_, e⟩ | ⟨hu, e⟩
    · simp [e] at h
    · have := uncounted_fields f v c hu
      cases c <;> simp_all [bumpNumbers]
  · cases c <;> simp_all [applyFrozen, bumpNumbers]

/-- MINOR is incremented only for a backward compatible new feature. -/
@[req "REQ-29501-4.3.1.2-008"]
theorem minor_only_feature (f v : ApiVersion) (c : Change) :
    (v.minor < (applyNonFrozen f v c).minor → c = .feature) ∧
    (v.minor < (applyFrozen v c).minor → c = .feature) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases applyNonFrozen_cases f v c with ⟨_, e⟩ | ⟨hu, e⟩
    · simp [e] at h
    · have := uncounted_fields f v c hu
      cases c <;> simp_all [bumpNumbers]
  · cases c <;> simp_all [applyFrozen, bumpNumbers]

/-- PATCH is incremented only for a backward compatible correction. -/
@[req "REQ-29501-4.3.1.2-011"]
theorem patch_only_correction (f v : ApiVersion) (c : Change) :
    (v.patch < (applyNonFrozen f v c).patch → c = .correction) ∧
    (v.patch < (applyFrozen v c).patch → c = .correction) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases applyNonFrozen_cases f v c with ⟨_, e⟩ | ⟨_, e⟩
    · simp [e] at h
    · cases c <;> simp_all [bumpNumbers]
  · cases c <;> simp_all [applyFrozen, bumpNumbers]

/-- A new MAJOR resets MINOR and PATCH, for a frozen OpenAPI and for a non-frozen one, where
`alpha.n` also restarts at 1. -/
@[req "REQ-29501-4.3.1.2-005" "REQ-29501-4.3.1.2-006" "REQ-29501-4.3.1.2-007"]
theorem major_bump_resets (f v : ApiVersion) (c : Change) :
    ((applyNonFrozen f v c).major ≠ v.major →
      (applyNonFrozen f v c).minor = 0 ∧ (applyNonFrozen f v c).patch = 0 ∧
      (applyNonFrozen f v c).nonFrozen = some 1) ∧
    ((applyFrozen v c).major ≠ v.major →
      (applyFrozen v c).minor = 0 ∧ (applyFrozen v c).patch = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hc := (major_only_incompatible f v c).1 h
    subst hc
    rcases applyNonFrozen_cases f v .incompatible with ⟨_, e⟩ | ⟨_, e⟩
    · simp [e] at h
    · simp [e, bumpNumbers]
  · have hc := (major_only_incompatible f v c).2 h
    subst hc
    exact ⟨rfl, rfl⟩

/-- A new MINOR resets PATCH, for a frozen OpenAPI and for a non-frozen one, where `alpha.n`
also restarts at 1. -/
@[req "REQ-29501-4.3.1.2-009" "REQ-29501-4.3.1.2-010"]
theorem minor_bump_resets (f v : ApiVersion) (c : Change) :
    (v.minor < (applyNonFrozen f v c).minor →
      (applyNonFrozen f v c).patch = 0 ∧ (applyNonFrozen f v c).nonFrozen = some 1) ∧
    (v.minor < (applyFrozen v c).minor → (applyFrozen v c).patch = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hc := (minor_only_feature f v c).1 h
    subst hc
    rcases applyNonFrozen_cases f v .feature with ⟨_, e⟩ | ⟨_, e⟩
    · simp [e] at h
    · simp [e, bumpNumbers]
  · have hc := (minor_only_feature f v c).2 h
    subst hc
    rfl

/-- When PATCH is incremented, the fourth field becomes `alpha.1`. -/
@[req "REQ-29501-4.3.1.2-012"]
theorem patch_bump_resets (f v : ApiVersion) (c : Change)
    (h : v.patch < (applyNonFrozen f v c).patch) :
    (applyNonFrozen f v c).nonFrozen = some 1 := by
  rcases applyNonFrozen_cases f v c with ⟨_, e⟩ | ⟨_, e⟩
  · simp [e] at h
  · simp [e]

/-- PATCH is `0` after MAJOR or MINOR changed. -/
@[req "REQ-29501-4.3.1.2-026"]
theorem patch_reset_on_higher (f v : ApiVersion) (c : Change) :
    ((applyNonFrozen f v c).major ≠ v.major ∨ (applyNonFrozen f v c).minor ≠ v.minor →
      (applyNonFrozen f v c).patch = 0) ∧
    ((applyFrozen v c).major ≠ v.major ∨ (applyFrozen v c).minor ≠ v.minor →
      (applyFrozen v c).patch = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases applyNonFrozen_cases f v c with ⟨_, e⟩ | ⟨hu, e⟩
    · simp [e] at h
    · have := uncounted_fields f v c hu
      cases c <;> simp_all [bumpNumbers]
  · cases c <;> simp_all [applyFrozen, bumpNumbers]

/-- MAJOR is incremented by a backward incompatible change after the freeze, and by the first one
made while the Release is under development. -/
@[req "REQ-29501-4.3.1.2-014" "REQ-29501-4.3.1.2-015" "REQ-29501-4.3.1.2-016"]
theorem major_incremented (f v : ApiVersion) :
    (applyFrozen v .incompatible).major = v.major + 1 ∧
    (v.major = f.major → (applyNonFrozen f v .incompatible).major = v.major + 1) := by
  refine ⟨rfl, fun h => ?_⟩
  rcases applyNonFrozen_cases f v .incompatible with ⟨hc, _⟩ | ⟨_, e⟩
  · unfold raised at hc
    by_cases h2 : v.minor = f.minor <;> by_cases h3 : v.patch = f.patch <;>
      simp_all [Change.rank]
  · simp [e, bumpNumbers, h]

/-- While the Release is under development the fourth field is there. -/
@[req "REQ-29501-4.3.1.2-028"]
theorem nonFrozen_present (f v : ApiVersion) (c : Change) :
    (applyNonFrozen f v c).nonFrozen.isSome := by
  rcases applyNonFrozen_cases f v c with ⟨_, e⟩ | ⟨_, e⟩ <;> simp [e]

/-- After MAJOR or MINOR was incremented before the freeze, the fourth field is `alpha.1`. -/
@[req "REQ-29501-4.3.1.2-030"]
theorem alpha_one_on_bump (f v : ApiVersion) (c : Change)
    (h : (applyNonFrozen f v c).major ≠ v.major ∨ (applyNonFrozen f v c).minor ≠ v.minor) :
    (applyNonFrozen f v c).nonFrozen = some 1 := by
  rcases applyNonFrozen_cases f v c with ⟨_, e⟩ | ⟨_, e⟩
  · simp [e] at h
  · simp [e]

/-- Every further change that moves no number increments `n` of `alpha.n`, whatever its kind. -/
@[req "REQ-29501-4.3.1.2-013" "REQ-29501-4.3.1.2-031"]
theorem further_increments_alpha (f v : ApiVersion) (c r : Change) (n : Nat)
    (hn : v.nonFrozen = some n) (hr : raised f v = some r) (hle : c.rank ≤ r.rank) :
    applyNonFrozen f v c = { v with nonFrozen := some (n + 1) } := by
  simp [applyNonFrozen, hr, hle, hn]

/-- A compatible feature "mirrored" from an earlier Release does not move MINOR. -/
def applyReleaseChange (frozen cur : ApiVersion) (c : Change) (mirror : Bool) : ApiVersion :=
  if mirror && c == .feature then { cur with nonFrozen := some (cur.nonFrozen.getD 0 + 1) }
  else applyNonFrozen frozen cur c

/-- The first compatible feature of a Release that is not a mirror, with no incompatible change
before it, increments MINOR. -/
@[req "REQ-29501-4.3.1.2-021"]
theorem first_feature_increments_minor (f v : ApiVersion) (h1 : v.major = f.major)
    (h2 : v.minor = f.minor) :
    (applyReleaseChange f v .feature false).minor = v.minor + 1 ∧
    (applyReleaseChange f v .feature true).minor = v.minor := by
  refine ⟨?_, rfl⟩
  simp only [applyReleaseChange, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rcases applyNonFrozen_cases f v .feature with ⟨hc, _⟩ | ⟨_, e⟩
  · unfold raised at hc
    by_cases h3 : v.patch = f.patch <;> simp_all [Change.rank]
  · simp [e, bumpNumbers, h2]

/-- Lexicographic order on the first three fields. -/
def ApiVersion.lt3 (a b : ApiVersion) : Prop :=
  a.major < b.major ∨ (a.major = b.major ∧ (a.minor < b.minor ∨ (a.minor = b.minor ∧ a.patch < b.patch)))

instance (a b : ApiVersion) : Decidable (a.lt3 b) := by unfold ApiVersion.lt3; infer_instance

/-- A change to a frozen version strictly increases it. -/
theorem bump_increases (v : ApiVersion) (c : Change) : v.lt3 (applyFrozen v c) := by
  cases c <;> simp [applyFrozen, bumpNumbers, ApiVersion.lt3]

/-- At the OpenAPI freeze the NON-FROZEN field is removed. -/
@[req "REQ-29501-4.3.1.2-032"]
def freeze (v : ApiVersion) : ApiVersion := { v with nonFrozen := none }

/-- Freezing the first development version gives `1.0.0`. -/
theorem freeze_initial : freeze initialVersion = newApiVersion true := rfl

/-- The NON-FROZEN field is present before the freeze and absent after it. -/
def freezeConsistent (frozen : Bool) (v : ApiVersion) : Bool := v.nonFrozen.isSome == !frozen

/-- Freezing yields a consistent frozen version. -/
theorem freeze_consistent (v : ApiVersion) : freezeConsistent true (freeze v) = true := rfl

/-- The version in a new TS version of a Release under development, after its changes. -/
def nextTsVersion (frozen v : ApiVersion) (changes : List Change) (freezing : Bool) : ApiVersion :=
  let v' := changes.foldl (applyNonFrozen frozen) v
  if freezing then freeze v' else v'

/-- Without a change the number stays, except that `-alpha.n` is removed at the freeze. -/
@[req "REQ-29501-4.3.1.2-037"]
theorem no_change_same (f v : ApiVersion) (freezing : Bool) :
    nextTsVersion f v [] freezing = if freezing then freeze v else v := rfl

/-! ## Resource URI (clause 4.3.1.3) -/

/-- The API version segment of the resource URI: `v` followed by MAJOR only. -/
@[req "REQ-29501-4.3.1.3-002"]
def uriVersion (v : ApiVersion) : String := "v" ++ toString v.major

/-- The other fields are not included in the resource URI. -/
@[req "REQ-29501-4.3.1.3-003"]
theorem uriVersion_only_major (v : ApiVersion) (mi pa : Nat) (a : Option Nat) (b : List (List Char)) :
    uriVersion { v with minor := mi, patch := pa, nonFrozen := a, build := b } = uriVersion v := rfl

/-- The full version number shown in the `version` subfield of `info` of the OpenAPI file. -/
def openApiInfoVersion (v : ApiVersion) : String := renderVersion v

/-- A change of only the PATCH field of a TS version does not change the API versions it specifies. -/
def apiVersionAfterTsPatch (v : ApiVersion) : ApiVersion := v

/-! ## Support and withdrawal (clauses 4.3.1.5 and 4.3.1.6) -/

/-- The producer keeps supporting the previous major version until its retirement date, unless
all its versions, drafts published before the freeze aside, are withdrawn. -/
@[req "REQ-29501-4.3.1.5-006"]
def mustSupportPreviousMajor (now retirement : Nat) (versions withdrawn : List ApiVersion) : Bool :=
  now ≤ retirement &&
    (versions.filter (·.nonFrozen.isNone)).any (fun v => !withdrawn.contains v)

/-- After expiration of the retirement date the old major version should be deprecated. -/
@[req "REQ-29501-4.3.1.5-007"]
def shouldDeprecate (now retirement : Nat) : Bool := retirement < now

/-- Nothing both has to be supported and should be deprecated. -/
theorem support_excludes_deprecation (now retirement : Nat) (vs ws : List ApiVersion)
    (h : mustSupportPreviousMajor now retirement vs ws = true) :
    shouldDeprecate now retirement = false := by
  simp only [mustSupportPreviousMajor, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [shouldDeprecate, decide_eq_false_iff_not]
  omega

/-- Versions published before the freeze (with a fourth field) shall not be withdrawn. -/
@[req "REQ-29501-4.3.1.6-002"]
def mayBeWithdrawn (v : ApiVersion) : Bool := v.nonFrozen.isNone && v.build.isEmpty

/-- The versions to deploy among those a producer could offer. -/
def deployableVersions (offered withdrawn : List ApiVersion) : List ApiVersion :=
  offered.filter (fun v => !withdrawn.contains v)

/-- Withdrawn API versions are not deployed. -/
@[req "REQ-29501-4.3.1.6-003"]
theorem deployable_not_withdrawn (offered withdrawn : List ApiVersion) :
    ∀ v ∈ deployableVersions offered withdrawn, v ∉ withdrawn := by
  intro v hv
  simpa using (List.mem_filter.mp hv).2

end FiveGLean.TS29501
