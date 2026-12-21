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
@[req "REQ-29501-4.3.1.2-033"]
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
@[req "REQ-29501-4.3.1.1-004" "REQ-29501-4.3.1.2-035" "REQ-29501-4.3.1.2-036"]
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
@[req "REQ-29501-4.3.1.1-002"]
def parseNat (l : List Char) : Option Nat :=
  if l.isEmpty || !l.all Char.isDigit then none
  else if l.length > 1 && l.head? == some '0' then none
  else some (l.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

/-- The `alpha.n` field with `n` an unsigned integer without leading zeroes. -/
@[req "REQ-29501-4.3.1.1-003" "REQ-29501-4.3.1.2-029"]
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

/-- The first version of a new API under development. -/
@[req "REQ-29501-4.3.1.2-001"]
def initialVersion : ApiVersion := { major := 1, minor := 0, patch := 0, nonFrozen := some 1 }

/-- Reset of the 4th field to `alpha.1` when it is present. -/
@[req "REQ-29501-4.3.1.2-010" "REQ-29501-4.3.1.2-012" "REQ-29501-4.3.1.2-030"]
def resetAlpha (v : ApiVersion) : ApiVersion :=
  { v with nonFrozen := v.nonFrozen.map (fun _ => 1) }

/-- Kinds of change applied to an OpenAPI relative to the earlier, frozen version. -/
@[req "REQ-29501-4.3.1.2-015" "REQ-29501-4.3.1.2-016" "REQ-29501-4.3.1.2-021"]
inductive Change where
  /-- Backward incompatible change. -/
  | incompatible
  /-- Backward compatible new feature. -/
  | feature
  /-- Backward compatible correction. -/
  | correction
  /-- Further change to an already bumped non-frozen API (only `alpha.n` moves). -/
  | furtherNonFrozen
  deriving DecidableEq, Repr

/-- Apply a change to a version number. -/
@[req "REQ-29501-4.3.1.2-004" "REQ-29501-4.3.1.2-008" "REQ-29501-4.3.1.2-011" "REQ-29501-4.3.1.2-013"]
def applyChange (v : ApiVersion) : Change → ApiVersion
  | .incompatible => resetAlpha { v with major := v.major + 1, minor := 0, patch := 0 }
  | .feature => resetAlpha { v with minor := v.minor + 1, patch := 0 }
  | .correction => resetAlpha { v with patch := v.patch + 1 }
  | .furtherNonFrozen => { v with nonFrozen := v.nonFrozen.map (· + 1) }

/-- Lexicographic order on the first three fields. -/
def ApiVersion.lt3 (a b : ApiVersion) : Prop :=
  a.major < b.major ∨ (a.major = b.major ∧ (a.minor < b.minor ∨ (a.minor = b.minor ∧ a.patch < b.patch)))

instance (a b : ApiVersion) : Decidable (a.lt3 b) := by unfold ApiVersion.lt3; infer_instance

/-- A backward incompatible change resets MINOR and PATCH to `0` and the NON-FROZEN field to `alpha.1`. -/
@[req "REQ-29501-4.3.1.2-005" "REQ-29501-4.3.1.2-006" "REQ-29501-4.3.1.2-007"]
theorem incompatible_resets (v : ApiVersion) :
    (applyChange v .incompatible).minor = 0 ∧ (applyChange v .incompatible).patch = 0 ∧
    (v.nonFrozen.isSome → (applyChange v .incompatible).nonFrozen = some 1) := by
  refine ⟨rfl, rfl, ?_⟩
  cases h : v.nonFrozen <;> simp [applyChange, resetAlpha, h]

/-- A backward compatible new feature resets PATCH to `0` and the NON-FROZEN field to `alpha.1`. -/
@[req "REQ-29501-4.3.1.2-009"]
theorem feature_resets_patch (v : ApiVersion) :
    (applyChange v .feature).patch = 0 ∧ (applyChange v .feature).major = v.major := ⟨rfl, rfl⟩

/-- A bump of MAJOR, MINOR or PATCH strictly increases the version. -/
@[req "REQ-29501-4.3.1.2-014" "REQ-29501-4.3.1.2-020" "REQ-29501-4.3.1.2-025"]
theorem bump_increases (v : ApiVersion) (c : Change) (h : c ≠ .furtherNonFrozen) :
    v.lt3 (applyChange v c) := by
  cases c <;> simp_all [applyChange, resetAlpha, ApiVersion.lt3]

/-- The NON-FROZEN number `n` of `alpha.n` increases on every further change. -/
@[req "REQ-29501-4.3.1.2-031"]
theorem further_increments_alpha (v : ApiVersion) (n : Nat) (h : v.nonFrozen = some n) :
    (applyChange v .furtherNonFrozen).nonFrozen = some (n + 1) := by
  simp [applyChange, h]

/-- Lower fields are reset by a bump of a higher field. -/
@[req "REQ-29501-4.3.1.2-023" "REQ-29501-4.3.1.2-026"]
theorem bump_resets_lower (v : ApiVersion) :
    (applyChange v .feature).patch = 0 ∧ (applyChange v .incompatible).minor = 0 :=
  ⟨rfl, rfl⟩

/-- At the OpenAPI freeze the NON-FROZEN field is removed. -/
@[req "REQ-29501-4.3.1.2-032"]
def freeze (v : ApiVersion) : ApiVersion := { v with nonFrozen := none }

/-- First publication after the freeze of the first Release containing the API: `1.0.0`. -/
@[req "REQ-29501-4.3.1.2-002"]
theorem freeze_initial : freeze initialVersion = { major := 1, minor := 0, patch := 0 } := rfl

/-- The NON-FROZEN field is present before the freeze and absent after it. -/
@[req "REQ-29501-4.3.1.2-027" "REQ-29501-4.3.1.2-028" "REQ-29501-4.3.1.2-032"]
def freezeConsistent (frozen : Bool) (v : ApiVersion) : Bool := v.nonFrozen.isSome == !frozen

/-- Clause 4.3.1.2: freezing yields a consistent frozen version. -/
@[req "REQ-29501-4.3.1.2-032"]
theorem freeze_consistent (v : ApiVersion) : freezeConsistent true (freeze v) = true := rfl

/-- A new TS version without change keeps the number, except for the removal of `-alpha.n` at freeze. -/
@[req "REQ-29501-4.3.1.2-003" "REQ-29501-4.3.1.2-037"]
def nextTsVersion (v : ApiVersion) (changes : List Change) (freezing : Bool) : ApiVersion :=
  let v' := changes.foldl applyChange v
  if freezing then freeze v' else v'

/-- With no change and no freeze the version is unchanged. -/
@[req "REQ-29501-4.3.1.2-037"]
theorem no_change_same (v : ApiVersion) : nextTsVersion v [] false = v := rfl

/-! ## Resource URI (clause 4.3.1.3) -/

/-- The API version segment of the resource URI: `v` followed by MAJOR only. -/
@[req "REQ-29501-4.3.1.3-001" "REQ-29501-4.3.1.3-002"]
def uriVersion (v : ApiVersion) : String := "v" ++ toString v.major

/-- The other fields are not included in the resource URI. -/
@[req "REQ-29501-4.3.1.3-003"]
theorem uriVersion_only_major (v : ApiVersion) (mi pa : Nat) (a : Option Nat) (b : List (List Char)) :
    uriVersion { v with minor := mi, patch := pa, nonFrozen := a, build := b } = uriVersion v := rfl

/-- The full version number shown in the `version` subfield of `info` of the OpenAPI file. -/
@[req "REQ-29501-4.3.1.3-004"]
def openApiInfoVersion (v : ApiVersion) : String := renderVersion v

/-- A change of only the PATCH field of a TS version does not change the API versions it specifies. -/
@[req "REQ-29501-4.3.1.4-002"]
def apiVersionAfterTsPatch (v : ApiVersion) : ApiVersion := v

/-! ## Support and withdrawal (clauses 4.3.1.5 and 4.3.1.6) -/

/-- The producer keeps supporting the previous major version until its retirement date,
unless all API versions of that major version are withdrawn. -/
@[req "REQ-29501-4.3.1.5-006"]
def mustSupportPreviousMajor (now retirement : Nat) (allWithdrawn : Bool) : Bool :=
  !allWithdrawn && now ≤ retirement

/-- After expiration of the retirement date the old major version should be deprecated. -/
@[req "REQ-29501-4.3.1.5-007"]
def shouldDeprecate (now retirement : Nat) : Bool := retirement < now

/-- Support and deprecation are complementary when no version is withdrawn. -/
@[req "REQ-29501-4.3.1.5-006" "REQ-29501-4.3.1.5-007"]
theorem support_deprecate_complement (now retirement : Nat) :
    mustSupportPreviousMajor now retirement false = !shouldDeprecate now retirement := by
  simp only [mustSupportPreviousMajor, shouldDeprecate, Bool.not_false, Bool.true_and]
  by_cases h : now ≤ retirement <;> simp [h] <;> omega

/-- API versions published before the freeze (with a NON-FROZEN field) shall not be withdrawn. -/
@[req "REQ-29501-4.3.1.6-002"]
def mayBeWithdrawn (v : ApiVersion) : Bool := v.nonFrozen.isNone

/-- Withdrawn API versions should not be deployed. -/
@[req "REQ-29501-4.3.1.6-003"]
def shouldDeploy (withdrawn : Bool) : Bool := !withdrawn

end FiveGLean.TS29501
