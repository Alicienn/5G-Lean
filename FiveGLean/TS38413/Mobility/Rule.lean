/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Mobility.Views

/-!
# IE handling rules of the mobility procedures (TS 38.413 clause 8.4)

A large part of clause 8.4 says what a node shall do with an optional IE it receives
("if the X IE is included in the HANDOVER REQUEST message, the target NG-RAN node shall,
if supported, store it in the UE context and use it for Y"). The *use* of such an IE belongs
to the implementation (paging, MDT, sidelink, ...), and the clause says only that the IE is
passed to that function when it is present. Each such sentence is a `Rule`: the message it
concerns, the node that acts (`Who`), the kind of action (`Handling`), whether the action is
conditional on a supported feature, and the path of the IE in the message. A node machine
applies the rules of the message it receives with `applyRules`; each rule that fires
produces a `Directive` for the environment (the part of the node that implements the
function). Whether a feature is supported is a parameter (`supports`), never fixed.
-/

namespace FiveGLean.TS38413.Mobility

open FiveGLean.ASN1 FiveGLean.TS38413

/-- The node that acts on an IE. -/
inductive Who where
  /-- The NG-RAN node (source, target or path switching). -/
  | ran
  | amf
  | smf
  deriving DecidableEq, Repr, Inhabited, BEq

/-- What the specification asks the node to do with the IE. The model does not interpret the
function; the kind is carried to the environment with the value. -/
inductive Handling where
  | use
  | store
  | replace
  | update
  | consider
  | collect
  | report
  | assignForwarding
  /-- The IE is ignored (the sentence says that the node shall ignore it). -/
  | ignore
  deriving DecidableEq, Repr, Inhabited, BEq

/-- One IE handling sentence of clause 8.4. -/
structure Rule where
  /-- Short name, unique among all rules. -/
  key : String
  ep : EP
  kind : MsgKind
  /-- Paths of the IE in the message (an IE may occur in several places, for example in
  each item of a list); the rule fires when it is present at one of them. -/
  paths : List IePath
  who : Who
  handling : Handling
  /-- The sentence says "if supported": the node acts only if it supports the feature. -/
  ifSupported : Bool
  /-- The requirement IDs of the sentences the rule formalizes. -/
  reqs : List String
  deriving Repr, Inhabited

/-- What a firing rule asks the environment to do: the rule, and the values of the IE at the
places where it was found, each with the identities of the list items that contain it (the PDU
session, DRB or QoS flow that the sentence speaks of). -/
structure Directive where
  key : String
  who : Who
  handling : Handling
  found : List (List Val × Val)
  deriving Repr, Inhabited, BEq

/-- The values of the IE, without the items that contain them. -/
def Directive.vals (d : Directive) : List Val := d.found.map (·.2)

/-- The values of the IE of a rule in a message. -/
def Rule.values (cd : Codec) (r : Rule) (m : NgMsg) : List Val :=
  r.paths.flatMap fun p => m.at cd p

/-- The rule applies to messages of this procedure and kind. -/
def Rule.applies (r : Rule) (m : NgMsg) : Bool := decide (r.ep = m.ep ∧ r.kind = m.kind)

/-- The directives of the rules of `rules` for node `w` that fire on message `m`.
`supports key` tells whether the node supports the feature of rule `key`. -/
def applyRules (cd : Codec) (supports : String → Bool) (w : Who) (rules : List Rule)
    (m : NgMsg) : List Directive :=
  rules.filterMap fun r =>
    if decide (r.who = w) && r.applies m && (!r.ifSupported || supports r.key) then
      match r.paths.flatMap (m.foundAt cd) with
      | [] => none
      | vs => some ⟨r.key, r.who, r.handling, vs⟩
    else none

theorem applyRules_mem {cd supports w rules m d} (h : d ∈ applyRules cd supports w rules m) :
    ∃ r ∈ rules, r.key = d.key ∧ r.who = w ∧ r.applies m = true ∧ d.vals ≠ [] := by
  unfold applyRules at h
  obtain ⟨r, hr, hd⟩ := List.mem_filterMap.mp h
  refine ⟨r, hr, ?_⟩
  split at hd
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    split at hd
    · simp at hd
    · next vs hvs =>
      simp at hd
      subst hd
      refine ⟨rfl, hc.1.1, hc.1.2, ?_⟩
      simpa [Directive.vals] using hvs
  · simp at hd

end FiveGLean.TS38413.Mobility
