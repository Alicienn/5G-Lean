/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331: list rules that several clauses repeat
-/

namespace FiveGLean.TS38331.ListRules

open FiveGLean.Spec

/-- A list read together with its extension: each entry with the entry of the
extension at the same position. `none` if the extension is present and does not
have the same number of entries. -/
def paired {α β : Type} (base : List α) (ext : Option (List β)) :
    Option (List (α × Option β)) :=
  match ext with
  | none => some (base.map (·, none))
  | some e => if e.length = base.length then some (base.zip (e.map some)) else none

/-- The entries of the two lists go together in the order in which they are
listed. -/
theorem paired_in_order {α β : Type} (base : List α) (ext : List β) (l : List (α × Option β))
    (h : paired base (some ext) = some l) (k : Nat) (a : α) (b : β)
    (ha : base[k]? = some a) (hb : ext[k]? = some b) : l[k]? = some (a, some b) := by
  unfold paired at h
  dsimp only at h
  split at h
  · cases h
    simp [List.getElem?_zip_eq_some, ha, hb]
  · cases h

/-- The configured grant type 1 configurations that a logical channel may use.
With `configuredGrantType1Allowed`, those of `type1` that the list of allowed
configurations names. Without it the list may not name a type 1 configuration
(`none`: not a valid configuration) and none is used. -/
@[req "REQ-38331-6.3.2-167"]
def allowedType1 (type1Allowed : Bool) (listed type1 : List Nat) : Option (List Nat) :=
  if type1Allowed then some (type1.filter listed.contains)
  else if listed.all fun g => !type1.contains g then some [] else none

#guard allowedType1 true [1, 3] [1, 2] = some [1]
#guard allowedType1 false [1] [1, 2] = none

/-- The CG-SDT configured grant type 1 configurations that a logical channel
may use. -/
@[req "REQ-38331-6.2.2-034"]
def allowedCgSdtType1 (configuredGrantType1Allowed : Bool)
    (allowedCgList cgSdtType1Configurations : List Nat) : Option (List Nat) :=
  allowedType1 configuredGrantType1Allowed allowedCgList cgSdtType1Configurations

/-- The sidelink configured grant type 1 configurations that a sidelink logical
channel may use. -/
@[req "REQ-38331-6.3.5-009"]
def allowedSidelinkType1 (slConfiguredGrantType1Allowed : Bool)
    (slAllowedCgList sidelinkType1Configurations : List Nat) : Option (List Nat) :=
  allowedType1 slConfiguredGrantType1Allowed slAllowedCgList sidelinkType1Configurations
#guard paired [1, 2] (some [3]) = none

end FiveGLean.TS38331.ListRules
