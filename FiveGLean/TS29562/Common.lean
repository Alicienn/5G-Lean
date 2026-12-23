/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29509.Common
import FiveGLean.TS29503.Common

/-!
# TS 29.562: conventions common to the Nhss APIs

The answers of the HSS (status code, `Location`, `ProblemDetails`), the
redirection to another HSS instance, and the stateless deployment of clause 5.1.
The API URI, errors, authorization and feature negotiation are the generic ones
of TS 29.500, as for the other service based APIs.
-/

namespace FiveGLean.TS29562

open FiveGLean.Spec
open FiveGLean.TS29571 (ProblemDetails)

/-- A redirection of an Nhss service request to another HSS instance. -/
abbrev HssRedirect := FiveGLean.TS29509.Redirect

/-- A redirect to a different HSS is a 307 or 308 that names it in
`3gpp-Sbi-Target-Nf-Id`. -/
def hssRedirectOk : HssRedirect → Bool := FiveGLean.TS29509.redirectOk true

theorem hssRedirect_named (r : HssRedirect) (h : hssRedirectOk r = true) :
    r.targetNfId.isSome = true := by
  simp_all [hssRedirectOk, FiveGLean.TS29509.redirectOk]

/-! ## Answers -/

/-- An answer of the HSS. -/
structure Reply (β : Type) where
  status : Nat
  /-- `Location` header. -/
  location : Option String := none
  /-- Error information of the response body. -/
  problem : Option ProblemDetails := none
  body : Option β := none

namespace Reply

variable {β : Type}

def ok (b : β) : Reply β := { status := 200, body := some b }

def created (loc : String) (b : β) : Reply β := { status := 201, location := some loc, body := some b }

def noContent : Reply β := { status := 204 }

/-- A failure: the status code and `ProblemDetails` carrying the application error. -/
def fail (status : Nat) (cause : String) : Reply β :=
  { status, problem := some { status := some (status : Int), cause := some cause } }

/-- A `307 Temporary Redirect` to another HSS instance. -/
def redirect (uri : String) : Reply β := { status := 307, location := some uri }

/-- The application error of the answer. -/
def cause (r : Reply β) : Option String := r.problem.bind (·.cause)

/-- The shape of every answer: a failure carries its error information, a
redirection or a creation carries a `Location`. -/
def WellFormed (r : Reply β) : Prop :=
  (400 ≤ r.status → r.problem.isSome) ∧ (300 ≤ r.status → r.status < 400 → r.location.isSome) ∧
    (r.status = 201 → r.location.isSome)

theorem wf_ok (b : β) : (ok b).WellFormed := by simp [WellFormed, ok]

theorem wf_created (loc : String) (b : β) : (created loc b).WellFormed := by
  simp [WellFormed, created]

theorem wf_noContent : (noContent : Reply β).WellFormed := by simp [WellFormed, noContent]

theorem wf_fail (status : Nat) (c : String) (h : 400 ≤ status) : (fail status c : Reply β).WellFormed := by
  refine ⟨fun _ => rfl, fun _ h' => ?_, fun h' => ?_⟩ <;> simp only [fail] at h' <;> omega

theorem wf_redirect (uri : String) : (redirect uri : Reply β).WellFormed := by
  simp [WellFormed, redirect]

end Reply

/-! ## Redirection wrapper -/

variable {σ β : Type}

/-- Serve a request: redirect it when another HSS instance serves it (the state is
then left alone), otherwise process it. -/
def serve (elsewhere : Option String) (s : σ) (k : σ × Reply β) : σ × Reply β :=
  match elsewhere with
  | some u => (s, Reply.redirect u)
  | none => k

theorem serve_wf {e : Option String} {s : σ} {k : σ × Reply β} (h : k.2.WellFormed) :
    (serve e s k).2.WellFormed := by
  cases e
  · exact h
  · exact Reply.wf_redirect _

theorem serve_redirect (u : String) (s : σ) (k : σ × Reply β) :
    serve (some u) s k = (s, Reply.redirect u) := rfl

theorem serve_here (s : σ) (k : σ × Reply β) : serve none s k = k := rfl

/-- What the error and redirection sentences of an operation of clause 5 ask of
its answers, `elsewhere` being the instance that serves the request. -/
def Answers (elsewhere : Option String) (s : σ) (out : σ × Reply β) : Prop :=
  out.2.WellFormed ∧ ∀ u, elsewhere = some u → out = (s, Reply.redirect u)

theorem answers_serve {e : Option String} {s : σ} {k : σ × Reply β} (h : k.2.WellFormed) :
    Answers e s (serve e s k) :=
  ⟨serve_wf h, fun u hu => by rw [hu]; rfl⟩

/-! ## Answers of a consumer to a notification -/

/-- A consumer's answer to a notification of the HSS. -/
inductive CallbackAnswer where
  | noContent
  | ok
  | redirect (uri : String)
  | failure (status : Nat) (cause : Option String)

/-- The `Reply` of a notification: success is empty, a redirection names an
alternative notification endpoint, a failure may carry error information. -/
def callbackReply : CallbackAnswer → Reply Unit
  | .noContent => .noContent
  | .ok => .ok ()
  | .redirect u => .redirect u
  | .failure s c => { status := s, problem := some { status := some (s : Int), cause := c } }

/-- A consumer answers a notification of the HSS well: an error carries its
information and a redirection a `Location`. -/
theorem callbackReply_wf (a : CallbackAnswer) (h : ∀ s c, a = .failure s c → 400 ≤ s) :
    (callbackReply a).WellFormed := by
  cases a with
  | noContent => exact Reply.wf_noContent
  | ok => exact Reply.wf_ok _
  | redirect u => exact Reply.wf_redirect u
  | failure s c =>
    have := h s c rfl
    refine ⟨fun _ => rfl, fun _ h' => ?_, fun h' => ?_⟩ <;> simp only [callbackReply] at h' <;> omega

/-! ## Lookups -/

/-- Updating the entries that have a key leaves the others alone. -/
theorem find?_update {α : Type} (l : List α) (p : α → Bool) (f : α → α) (hf : ∀ a, p (f a) = p a) :
    (l.map (fun x => if p x then f x else x)).find? p = (l.find? p).map f := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : p a = true
    · simp [List.find?, h, hf]
    · simp only [Bool.not_eq_true] at h
      simp [List.find?, h, ih]

/-! ## Stateless HSS (clause 5.1) -/

/-- An SBI capable HSS that keeps its data in the UDR (reached over Ud) and holds
only a local copy while it processes a request. -/
structure Stateless (α : Type) where
  udr : String → Option α
  local_ : Option α := none

/-- Retrieve the data of a user from the UDR, store it locally, process the
request (which may change the data and writes it back to the UDR), then delete
the local copy. -/
@[req "REQ-29562-5.1-001" "REQ-29562-5.1-002" "REQ-29562-5.1-003" "REQ-29562-5.1-004"]
def Stateless.process {α ρ : Type} (h : Stateless α) (user : String) (f : α → α × ρ) :
    Stateless α × Option ρ :=
  match ({ h with local_ := h.udr user } : Stateless α).local_ with
  | none => ({ h with local_ := none }, none)
  | some d =>
    ({ udr := fun k => if k == user then some (f d).1 else h.udr k, local_ := none }, some (f d).2)

theorem Stateless.local_deleted {α ρ : Type} (h : Stateless α) (user : String) (f : α → α × ρ) :
    (h.process user f).1.local_ = none := by
  unfold Stateless.process
  dsimp only
  cases h.udr user <;> rfl

/-- The stateless HSS answers as a stateful one holding the same data would, and
its change of the data is what the UDR now holds. -/
theorem Stateless.as_stateful {α ρ : Type} (h : Stateless α) (user : String) (f : α → α × ρ)
    (d : α) (hd : h.udr user = some d) :
    (h.process user f).2 = some (f d).2 ∧ (h.process user f).1.udr user = some (f d).1 := by
  unfold Stateless.process
  simp [hd]

end FiveGLean.TS29562
