/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.SessionHandling

/-!
# TS 23.228 clauses 5.11.5, 5.11.6 and 5.12: redirection, transfer and unregistered termination

Session redirection initiated by the S-CSCF, P-CSCF or UE, the Refer operation, three-way
sessions and the termination to an unregistered identity with services.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 5.11.5: redirection -/

/-- The node that decides to redirect: the S-CSCF of the destination, the P-CSCF or the UE. -/
@[req "REQ-23228-5.11.5.0-001" "REQ-23228-5.11.5.1-001" "REQ-23228-5.11.5.4-001"
  "REQ-23228-5.11.5.5-001"]
inductive Redirector where
  | scscf | pcscf | ue
  deriving DecidableEq, Repr

/-- Where a session can be redirected: any URI, such as a phone number, an email address or a web
page, inside IMS, to the PSTN or outside both. -/
inductive Target where
  | ims (uri : String) | pstn (number : String) | external (uri : String)
  deriving DecidableEq, Repr

/-- The user's profile and current sessions drive the service logic of the S-CSCF (such as
forwarding when busy); it may restrict the media of the redirected session. -/
structure RedirectLogic where
  decide_ : Nat → Option Target
  /-- Media allowed in a redirected session. -/
  allowedMedia : String → Bool := fun _ => true

/-- A temporary S-CSCF, assigned by the I-CSCF, serves an unregistered destination. -/
@[req "REQ-23228-5.11.5.1-003" "REQ-23228-5.11.5.2-002" "REQ-23228-5.11.5.3-002"]
def servingFor (registered : Option String) (temporary : String) : String :=
  registered.getD temporary

theorem unregistered_gets_temporary (t : String) : servingFor none t = t := rfl

/-- The redirection the S-CSCF decides from the profile information of Cx-pull and the current
sessions at the UE. -/
@[req "REQ-23228-5.11.5.1-002" "REQ-23228-5.11.5.1-004" "REQ-23228-5.11.5.1-005"
  "REQ-23228-5.11.5.1-006"]
def redirectWithMedia (l : RedirectLogic) (sessionsAtUe : Nat) (media : List String) :
    Option (Target × List String) :=
  (l.decide_ sessionsAtUe).map fun t => (t, media.filter l.allowedMedia)

theorem redirected_media_allowed (l : RedirectLogic) (n : Nat) (m : List String) (t : Target)
    (r : List String) (h : redirectWithMedia l n m = some (t, r)) :
    ∀ x ∈ r, l.allowedMedia x = true := by
  simp only [redirectWithMedia, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, _, _, rfl⟩ := h
  intro x hx
  exact (List.mem_filter.1 hx).2

/-- To the PSTN the S-CSCF may forward the INVITE itself; the originator may be a UE or any other
entity and may itself receive a redirect from a non-IMS client. -/
@[req "REQ-23228-5.11.5.2-001" "REQ-23228-5.11.5.2-003" "REQ-23228-5.11.5.2-004"
  "REQ-23228-5.11.5.2-008"]
def redirectToPstn (logicSaysPstn : Bool) (number : String) : Option Target :=
  if logicSaysPstn then some (.pstn number) else none

@[req "REQ-23228-5.11.5.2-005" "REQ-23228-5.11.5.2-006" "REQ-23228-5.11.5.2-007"]
inductive Originator where
  | ue | applicationServer | nonImsClient | otherEntity
  deriving DecidableEq, Repr

/-- For a general endpoint outside IMS and the CS domain (not a `sip:` or `tel:` URL) the S-CSCF
sends a redirect and the originator should start a new session to it. -/
@[req "REQ-23228-5.11.5.3-001" "REQ-23228-5.11.5.3-003" "REQ-23228-5.11.5.3-004"
  "REQ-23228-5.11.5.3-006"]
def redirectAway (uriScheme : String) (originator : Originator) : Option Originator :=
  if uriScheme == "sip" || uriScheme == "tel" then none else some originator

theorem sip_target_not_general (o : Originator) : redirectAway "sip" o = none := rfl

/-- The originator may also get a redirect from a non-IMS client. -/
@[req "REQ-23228-5.11.5.3-005"]
def acceptRedirectFrom (o : Originator) : Bool := o == .nonImsClient || o == .ue

/-- When the destination cannot be reached although still registered (out of coverage, empty
battery) the P-CSCF may redirect. -/
@[req "REQ-23228-5.11.5.4-002"]
def pcscfRedirects (reachable registered : Bool) : Bool := !reachable && registered

theorem unreachable_registered_redirects : pcscfRedirects false true = true := rfl

/-- With no redirection subscription or no destination the S-CSCF may end the set-up with a
failure; otherwise it supplies a destination, any URI. -/
@[req "REQ-23228-5.11.5.4-003" "REQ-23228-5.11.5.4-004"]
def scscfRedirection (subscribed : Bool) (destination : Option Target) : Except Nat Target :=
  match destination with
  | some t => if subscribed then .ok t else .error 480
  | none => .error 480

theorem no_subscription_fails (d : Option Target) : scscfRedirection false d = .error 480 := by
  cases d <;> rfl

/-- The UE redirects by its own feature logic (caller, sessions, applications), sending a redirect
through the P-CSCF to the originator's S-CSCF, optionally with a destination; if it gives none
or has no subscription, the S-CSCF may supply one or fail. -/
structure UeRedirect where
  destination : Option Target := none
  deriving DecidableEq, Repr

@[req "REQ-23228-5.11.5.5-002" "REQ-23228-5.11.5.5-003" "REQ-23228-5.11.5.5-004"
  "REQ-23228-5.11.5.5-006"]
def ueRedirect (caller : String) (busy : Bool) (forwardTo : String → Option Target) : UeRedirect :=
  { destination := if busy then forwardTo caller else none }

@[req "REQ-23228-5.11.5.5-005"]
def completeRedirect (subscribed : Bool) (r : UeRedirect) (scscfDefault : Option Target) :
    Except Nat Target :=
  match (if subscribed then r.destination else none).or scscfDefault with
  | some t => .ok t
  | none => .error 480

theorem scscf_default_used (r : UeRedirect) (t : Target) :
    completeRedirect false r (some t) = .ok t := rfl

/-! ### 5.11.5.6: redirection after bearer establishment -/

/-- The destination UE redirects after its own ringing interval or other indication; the P-CSCF
revokes the QoS authorization of the session. The redirecting and redirected ends may be a UE,
an AS or a non-IMS client. -/
@[req "REQ-23228-5.11.5.6-001" "REQ-23228-5.11.5.6-002" "REQ-23228-5.11.5.6-006"
  "REQ-23228-5.11.5.6-008"]
def redirectAfterRinging (ringingLimit rang : Nat) (authorized : List Nat) (session : Nat) :
    Bool × List Nat :=
  if ringingLimit ≤ rang then (true, authorized.filter (· != session)) else (false, authorized)

theorem redirect_revokes_authorization (l r s : Nat) (a : List Nat) (h : l ≤ r) :
    s ∉ (redirectAfterRinging l r a s).2 := by
  simp [redirectAfterRinging, h]

@[req "REQ-23228-5.11.5.6-003" "REQ-23228-5.11.5.6-004" "REQ-23228-5.11.5.6-005"]
structure RedirectEnds where
  originator : Originator
  redirecting : Originator
  redirectedTo : Originator
  deriving DecidableEq, Repr

/-- The new destination is any URI; without a destination or subscription the S-CSCF logic may
supply one or fail the attempt. -/
@[req "REQ-23228-5.11.5.6-007" "REQ-23228-5.11.5.6-009" "REQ-23228-5.11.5.6-010"]
def resolveAfterBearer := completeRedirect

/-- The originator's S-CSCF may count the redirections of the attempt and abort it when excessive,
and may use destination information saved earlier. -/
@[req "REQ-23228-5.11.5.6-011" "REQ-23228-5.11.5.6-012"]
def followRedirects (limit count : Nat) (saved : Option Target) : Option Target :=
  if limit < count then none else saved

theorem excessive_redirects_abort (l c : Nat) (s : Option Target) (h : l < c) :
    followRedirects l c s = none := by
  simp [followRedirects, h]

/-! ## 5.11.6: Refer and three-way sessions -/

/-- A referral: who refers, who receives it and the referred-to destination. -/
structure Referral where
  referrer : Originator
  receiver : Originator
  referTo : String
  deriving DecidableEq, Repr

/-- The receiving, referring and referred-to ends may be any entity; a referrer without transfer
service may be refused; the receiver then starts a new session to the Refer-To URI, which can be
a public URI or a private URI pointing to a S-CSCF. -/
@[req "REQ-23228-5.11.6.1-001" "REQ-23228-5.11.6.1-002" "REQ-23228-5.11.6.1-003"
  "REQ-23228-5.11.6.1-005"]
def acceptReferral (r : Referral) (subscribedToTransfer : Bool) : Option String :=
  if subscribedToTransfer then some r.referTo else none

@[req "REQ-23228-5.11.6.1-004"]
theorem no_transfer_service_rejects (r : Referral) : acceptReferral r false = none := rfl

/-- When one of the three sessions of a three-way call ends, the hub either clears the other two
or transfers one endpoint to the other, leaving a two party session. -/
@[req "REQ-23228-5.11.6.2.3-001"]
def onThreeWayLeg (transfer : Bool) (remaining : List Nat) : List Nat :=
  if transfer then remaining.take 1 else []

theorem transfer_leaves_two_party (l : List Nat) (h : l ≠ []) :
    (onThreeWayLeg true l).length = 1 := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

/-! ## 5.12: termination to an unregistered identity -/

/-- The HSS answer to the I-CSCF for an unregistered identity with services: select a S-CSCF from
capabilities, or use the one already allocated. -/
@[req "REQ-23228-5.12.1-001" "REQ-23228-5.12.1-002" "REQ-23228-5.12.1-004"]
def unregisteredAnswer (h : HssRecord) : QueryAnswer :=
  match h.scscf with
  | some s => .assigned s
  | none => .select h.capabilities

theorem allocated_scscf_reused (h : HssRecord) (s : String) (hs : h.scscf = some s) :
    unregisteredAnswer h = .assigned s := by
  simp [unregisteredAnswer, hs]

/-- The S-CSCF downloads the profile if it lacks it, before invoking any service logic; the HSS
stores its name and returns the user information, which the S-CSCF keeps for the identity. -/
@[req "REQ-23228-5.12.1-003" "REQ-23228-5.12.1-005" "REQ-23228-5.12.1-006"]
def unregisteredTerminate (self : String) (h : HssRecord) (cached : Option HssRecord) :
    HssRecord × HssRecord × List String :=
  let h' := { h with scscf := some self }
  let info := cached.getD h'
  (h', info, info.services)

theorem downloads_before_logic (s : String) (h : HssRecord) :
    (unregisteredTerminate s h none).2.2 = h.services := rfl

/-- The S-CSCF may deregister the identity at any time, clearing its name in the HSS
(Cx-Put). -/
@[req "REQ-23228-5.12.1-007"]
def clearScscf (h : HssRecord) : HssRecord := { h with scscf := none }

theorem cleared_needs_selection (h : HssRecord) :
    unregisteredAnswer (clearScscf h) = .select h.capabilities := rfl

end FiveGLean.TS23228
