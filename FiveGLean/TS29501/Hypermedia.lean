/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29501.Subscription

/-!
# TS 29.501: hypermedia (HATEOAS) support (clause 4.7)

Computable model of the 3GPP hypermedia documents: the `links` and `templates` attributes, the
media types, the grouping of state transitions by relation type, the `self` link, the inference of
link semantics from the relation type only, registered and extension relation types, and the
negotiation of the optional HATEOAS features.
-/

namespace FiveGLean.TS29501

open FiveGLean.Spec

/-- A link object. -/
structure Link where
  /-- URI of the linked resource. -/
  href : String
  deriving DecidableEq, Repr

/-- A 3GPP hypermedia document: the JSON attributes plus `links`, and `templates` for the extended form. -/
structure HalDoc where
  /-- The attributes of the 3GPP defined JSON object. -/
  attrs : List (String × String)
  /-- The `links` attribute: one member per relation type. -/
  links : List (String × List Link) := []
  /-- The `templates` attribute (extended documents only). -/
  templates : Option (List String) := none
  deriving DecidableEq, Repr

/-- HAL media type of basic documents. -/
def halMediaType : String := "application/3gppHal+json"

/-- HAL Forms media type of extended documents. -/
def halFormsMediaType : String := "application/3gppHalForms+json"

/-- A basic document: the attributes with the `links` attribute added. -/
@[req "REQ-29501-4.7.2.1-001"]
def basicDoc (attrs : List (String × String)) (links : List (String × List Link)) : HalDoc :=
  { attrs, links }

/-- An extended document: the attributes with `links` and `templates` added. -/
@[req "REQ-29501-4.7.2.2-001"]
def extendedDoc (attrs : List (String × String)) (links : List (String × List Link))
    (templates : List String) : HalDoc :=
  { attrs, links, templates := some templates }

/-- The `Content-Type` of a response: that of its form of hypermedia document. -/
def responseContentType (d : HalDoc) : String :=
  if d.templates.isSome then halFormsMediaType
  else if d.links.isEmpty then "application/json" else halMediaType

/-- A response with a basic hypermedia document is `application/3gppHal+json`. -/
@[req "REQ-29501-4.7.2.1-003"]
theorem basic_content_type (attrs : List (String × String))
    (links : List (String × List Link)) (h : links ≠ []) :
    responseContentType (basicDoc attrs links) = "application/3gppHal+json" := by
  have : links.isEmpty = false := by simpa [List.isEmpty_iff] using h
  simp [responseContentType, basicDoc, halMediaType, this]

/-- A consumer supporting HATEOAS advertises it in the `Accept` header; with the extended form it
also advertises the HAL Forms media type. -/
def acceptHeader (hateoas extended : Bool) : List String :=
  if !hateoas then []
  else if extended then [halMediaType, halFormsMediaType] else [halMediaType]

/-- A consumer supporting HATEOAS advertises it with the `Accept` media type
`application/3gppHal+json`. -/
@[req "REQ-29501-4.7.2.1-004"]
theorem acceptHeader_basic : acceptHeader true false = ["application/3gppHal+json"] := rfl

/-- A consumer supporting HATEOAS and the extended format advertises it with the `Accept` media type
`application/3gppHalForms+json`. -/
@[req "REQ-29501-4.7.2.2-003"]
theorem acceptHeader_extended : "application/3gppHalForms+json" ∈ acceptHeader true true := by
  simp [acceptHeader, halMediaType, halFormsMediaType]

/-- The data types added to the re-used data types of a hypermedia enabled API. -/
def reusedTypes (extended : Bool) : List String :=
  if extended then ["LinksValueSchema", "Link", "HalTemplate"] else ["LinksValueSchema"]

/-- Group the possible state transitions by relation type: one member per relation type. -/
@[req "REQ-29501-4.7.3-002"]
def groupLinks (transitions : List (String × Link)) : List (String × List Link) :=
  transitions.foldl
    (fun acc (rel, l) =>
      if acc.any (fun e => e.1 == rel) then
        acc.map (fun e => if e.1 == rel then (e.1, e.2 ++ [l]) else e)
      else acc ++ [(rel, [l])]) []

/-- The representation returned when state transitions are possible: the attributes of the resource
with a `links` property added that advertises every transition. -/
@[req "REQ-29501-4.7.3-001"]
def advertiseTransitions (attrs : List (String × String)) (transitions : List (String × Link)) :
    HalDoc :=
  basicDoc attrs (groupLinks transitions)

/-- A `self` link is included when further actions on the resource are expected. -/
@[req "REQ-29501-4.7.3-003"]
def withSelf (furtherActions : Bool) (selfUri : String) (links : List (String × List Link)) :
    List (String × List Link) :=
  if furtherActions && !links.any (fun e => e.1 == "self") then ("self", [{ href := selfUri }]) :: links
  else links

/-- Every relation type appears once. -/
def uniqueRelations (links : List (String × List Link)) : Bool :=
  (links.map (·.1)).eraseDups.length == links.length

/-- The linked resources a consumer follows for a given meaning: those of that relation type. -/
@[req "REQ-29501-4.7.4-001"]
def linksFor (d : HalDoc) (rel : String) : List Link := (d.links.lookup rel).getD []

/-- Whatever the URIs look like, the same members are read under the same relation type. -/
@[req "REQ-29501-4.7.4-002"]
theorem linksFor_uri_independent (d : HalDoc) (f : Link → Link) (rel : String) :
    linksFor { d with links := d.links.map (fun e => (e.1, e.2.map f)) } rel =
      (linksFor d rel).map f := by
  unfold linksFor
  have : ∀ l : List (String × List Link),
      (l.map (fun e => (e.1, e.2.map f))).lookup rel = (l.lookup rel).map (List.map f) := by
    intro l
    induction l with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨k, v⟩ := e
      simp only [List.map_cons, List.lookup_cons]
      split <;> simp [ih]
  rw [this]
  cases d.links.lookup rel <;> rfl

/-- A relation type, registered or extension; distinct from media types. -/
inductive RelType where
  /-- Registered relation type. -/
  | registered (name : String)
  /-- Extension relation type: a string token or a URI (RFC 8288). -/
  | extension (tokenOrUri : String)
  deriving DecidableEq, Repr

/-- Registered relation types are preferred; an extension relation type is used only when none
exists and the new one is not registered. -/
@[req "REQ-29501-4.7.5.1-003" "REQ-29501-4.7.5.1-004" "REQ-29501-4.7.5.3-001"]
def chooseRelType (registeredAvailable : Option String) (extensionName : String) : RelType :=
  match registeredAvailable with
  | some n => .registered n
  | none => .extension extensionName

/-- A registered relation type always wins over an extension one. -/
theorem registered_preferred (n e : String) : chooseRelType (some n) e = .registered n := rfl

/-- An API that uses extension relation types has a "Relation types" clause with a table of the
tokens or URIs and the semantics of each with the conditions to follow a link. -/
def extensionSpecOk (usesExtension hasClause tableListsAll semanticsGiven : Bool) : Bool :=
  !usesExtension || (hasClause && tableListsAll && semanticsGiven)

/-- The optional HATEOAS features are negotiated by supported features, with the content type. -/
def hateoasFeatureUsable (supportedFeatureNegotiated acceptsHal : Bool) : Bool :=
  supportedFeatureNegotiated && acceptsHal

end FiveGLean.TS29501
