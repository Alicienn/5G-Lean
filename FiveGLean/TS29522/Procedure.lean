/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.522 clause 4: procedures of the NEF

Two levels:

* `Step` is the structured transcription of one sentence of a procedure: who acts, how strongly,
  and every identifier the sentence names (HTTP methods, service operations, network functions,
  resources, data types, attributes, features, status codes, application errors, references).
  Free-text conditions are not modelled.
* `handle` is the request processing that clause 4.4 repeats for almost every API: authorization,
  user consent, interaction with the 5GC, then success or failure.
-/

namespace FiveGLean.TS29522.Proc

/-- Who acts in the sentence. -/
inductive Actor where
  | af
  | nef
  | other
  deriving Repr, DecidableEq

/-- Normative strength of the sentence. -/
inductive Strength where
  | shall
  | shallNot
  | should
  | may
  /-- Item of a list introduced by a normative sentence, or a definition. -/
  | stated
  deriving Repr, DecidableEq

/-- One sentence of a procedure. -/
structure Step where
  actor : Actor
  strength : Strength
  methods : List String := []
  services : List String := []
  nfs : List String := []
  resources : List String := []
  types : List String := []
  attributes : List String := []
  features : List String := []
  statuses : List Nat := []
  causes : List String := []
  /-- (TS, clause or table) pointed to. -/
  refs : List (String × String) := []
  deriving Repr

/-- A step naming features concerns an implementation supporting one of them. -/
def Step.concerns (s : Step) (supported : String → Bool) : Bool :=
  s.features.isEmpty || s.features.any supported

/-- The steps of a procedure that concern an implementation. -/
def relevant (steps : List Step) (supported : String → Bool) : List Step :=
  steps.filter (·.concerns supported)

theorem relevant_subset (steps : List Step) (supported : String → Bool) :
    ∀ s ∈ relevant steps supported, s ∈ steps := by
  intro s h
  exact (List.mem_filter.mp h).1

/-- What the 5GC function invoked by the NEF answered. -/
inductive Backend where
  | success
  /-- Error response; `cause` is the application error of its `ProblemDetails`, if any. -/
  | error (status : Nat) (cause : Option String)
  deriving Repr, DecidableEq

/-- An AF request as seen by the NEF. -/
structure Request where
  method : String
  authorized : Bool := true
  /-- `none`: no user consent is needed; `some g`: needed, and granted iff `g`. -/
  consent : Option Bool := none
  backend : Backend := .success
  deriving Repr, DecidableEq

/-- Answer of the NEF to the AF. -/
inductive Answer where
  /-- Success with the status code; `location` tells whether a `Location` header is included. -/
  | success (status : Nat) (location : Bool)
  /-- Rejection by the NEF itself. -/
  | rejected (status : Nat) (cause : String)
  /-- Relay of an application error received from the 5GC. -/
  | relayed (status : Nat) (cause : String)
  /-- Error status without application error. -/
  | failed (status : Nat)
  deriving Repr, DecidableEq

/-- Status of a successful answer, per method. -/
def successAnswer (method : String) : Answer :=
  if method == "POST" then .success 201 true
  else if method == "DELETE" then .success 204 false
  else .success 200 false

/-- The NEF processing of a request. -/
def handle (r : Request) : Answer :=
  if !r.authorized then .rejected 403 "REQUEST_NOT_AUTHORIZED"
  else if r.consent == some false then .rejected 403 "USER_CONSENT_NOT_GRANTED"
  else match r.backend with
    | .success => successAnswer r.method
    | .error s (some c) => .relayed s c
    | .error s none => .failed s

/-- Whether the request changes the resources of the NEF. -/
def commits (r : Request) : Bool :=
  r.authorized && r.consent != some false && r.backend == .success

/-- An unauthorized request is rejected with 403, whatever the 5GC would answer. -/
theorem handle_unauthorized (r : Request) (h : r.authorized = false) :
    handle r = .rejected 403 "REQUEST_NOT_AUTHORIZED" := by
  simp [handle, h]

/-- Without user consent the request is rejected with 403. -/
theorem handle_noConsent (r : Request) (ha : r.authorized = true) (hc : r.consent = some false) :
    handle r = .rejected 403 "USER_CONSENT_NOT_GRANTED" := by
  simp [handle, ha, hc]

/-- An application error of the 5GC is relayed. -/
theorem handle_relay (m : String) (s : Nat) (c : String) :
    handle { method := m, backend := .error s (some c) } = .relayed s c := rfl

/-- Any error of the 5GC gives the AF that error status. -/
theorem handle_error (m : String) (s : Nat) (c : Option String) :
    handle { method := m, backend := .error s c } =
      match c with | some c => .relayed s c | none => .failed s := by
  cases c <;> rfl

/-- A failed request creates, updates and deletes nothing. -/
theorem commits_error (m : String) (s : Nat) (c : Option String) :
    commits { method := m, backend := .error s c } = false := by
  simp [commits]

/-- A successful creation is answered `201 Created` with a `Location` header. -/
theorem handle_create : handle { method := "POST" } = .success 201 true := rfl

end FiveGLean.TS29522.Proc
