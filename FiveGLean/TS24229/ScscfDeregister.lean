/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.ScscfRegisterAuth

/-!
# TS 24.229 clauses 5.4.1.2.3 to 5.4.1.5: abnormal cases and deregistration

Failures of an authentication attempt, user-initiated deregistration, and the
network-initiated deregistration with its NOTIFY content.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Abnormal cases, general (clause 5.4.1.2.3) -/

/-- A registration period below the minimum gets 423 with Min-Expires. -/
@[req "REQ-24229-5.4.1.2.3-001" "REQ-24229-5.4.1.2.3-002"]
def intervalTooBrief (minimum requested : Nat) : Option Msg :=
  if requested < minimum ∧ requested ≠ 0 then
    some { start := .response 423, headers := [hdr "Min-Expires" (toString minimum)] }
  else none

/-- A failed third-party REGISTER aborts the others and deregisters only when the Filter
Criteria say so. -/
@[req "REQ-24229-5.4.1.2.3-003" "REQ-24229-5.4.1.2.3-004" "REQ-24229-5.4.1.2.3-005"
  "REQ-24229-5.4.1.2.3-006"]
def onThirdPartyFailure (instruction : Option Bool) : Bool := instruction.getD false

/-- Among several Contact addresses the one with the highest "q" (else a local choice) is
stored. -/
@[req "REQ-24229-5.4.1.2.3-007" "REQ-24229-5.4.1.2.3-008" "REQ-24229-5.4.1.2.3-009"
  "REQ-24229-5.4.1.2.3-010"]
def bestContact (contacts : List (String × Nat)) : Option (String × Nat) :=
  contacts.foldl (fun best c => match best with
    | none => some c
    | some b => if b.2 < c.2 then some c else some b) none

/-- A new initial REGISTER while waiting for an answer restarts the authentication. -/
@[req "REQ-24229-5.4.1.2.3-011" "REQ-24229-5.4.1.2.3-012" "REQ-24229-5.4.1.2.3-013"]
def onNewInitial (s : ChallengeState) (rand : String) : ChallengeState :=
  { s with rand := rand, regAwaitAuth := true }

/-- An error response echoes the charging data with a "term-ioi". -/
@[req "REQ-24229-5.4.1.2.3-014" "REQ-24229-5.4.1.2.3-015"]
def errorVector (origIoi : Option String) (network icid : String) : Header :=
  { name := "P-Charging-Vector"
    params := (origIoi.map (pv "orig-ioi")).toList ++
      [pv "term-ioi" network, pv "icid-value" icid] }

/-- An invalid RFC 6140 Contact (both "bnc" and "user") gets 400. -/
@[req "REQ-24229-5.4.1.2.3-016"]
def checkContactUri (bnc user : Bool) : Option Nat := if bnc && user then some 400 else none

/-! ## Abnormal cases, IMS AKA and SIP digest -/

/-- What the S-CSCF does with a wrong answer. -/
inductive ScscfFailureAction where
  | forbid
  | rechallenge (stale : Bool)
  | unknownUser500
  /-- S-CSCF restoration procedures apply. -/
  | restore
  deriving DecidableEq, Repr

/-- A wrong AKA answer: 403, the attempt fails and the registration state is unchanged. -/
@[req "REQ-24229-5.4.1.2.3A-001" "REQ-24229-5.4.1.2.3A-002" "REQ-24229-5.4.1.2.3A-003"
  "REQ-24229-5.4.1.2.3A-004"]
def akaFailure (registered : Bool) : ScscfFailureAction × Bool := (.forbid, registered)

theorem akaFailure_state (r : Bool) : (akaFailure r).2 = r := rfl

/-- Resynchronisation asks the HSS with "auts" and the stored RAND; then a new challenge or
403, without touching the registration. -/
@[req "REQ-24229-5.4.1.2.3A-005" "REQ-24229-5.4.1.2.3A-006" "REQ-24229-5.4.1.2.3A-007"
  "REQ-24229-5.4.1.2.3A-008"]
def resynchronise (auts rand : String) (abandon : Bool) : (String × String) × ScscfFailureAction :=
  ((auts, rand), if abandon then .forbid else .rechallenge false)

/-- Unknown user with "integrity-protected" "yes" (or digest ones): 500, unless restoration is
supported. -/
@[req "REQ-24229-5.4.1.2.3A-009" "REQ-24229-5.4.1.2.3A-010" "REQ-24229-5.4.1.2.3A-011"
  "REQ-24229-5.4.1.2.3B-008"]
def unknownUser (restoration : Bool) : ScscfFailureAction :=
  if restoration then .restore else .unknownUser500

/-- SIP digest: a wrong answer is refused or challenged again; a stale nonce or nonce-count
gets a fresh challenge with "stale". -/
@[req "REQ-24229-5.4.1.2.3B-001" "REQ-24229-5.4.1.2.3B-002" "REQ-24229-5.4.1.2.3B-003"
  "REQ-24229-5.4.1.2.3B-004"]
def digestFailure (rechallenge : Bool) : ScscfFailureAction :=
  if rechallenge then .rechallenge false else .forbid

@[req "REQ-24229-5.4.1.2.3B-005" "REQ-24229-5.4.1.2.3B-006" "REQ-24229-5.4.1.2.3B-007"
  "REQ-24229-5.4.1.2.3B-009"]
def staleNonce (validResponse : Bool) : Option ScscfFailureAction :=
  if validResponse then some (.rechallenge true) else none

/-- While the HSS reports overload with registration timer extension, Expires may be
extended. -/
@[req "REQ-24229-5.4.1.2.3F-001" "REQ-24229-5.4.1.2.3F-002"]
def extendedExpires (supported extensionActive : Bool) (requested extended : Nat) : Nat :=
  if supported && extensionActive then extended else requested

/-! ## User-initiated deregistration (clause 5.4.1.4) -/

/-- What authentication state a deregistration needs. -/
inductive DeregMechanism where
  | aka | digest | nass | authDone
  deriving DecidableEq, Repr

/-- Whether a deregistration may proceed with these protections. -/
@[req "REQ-24229-5.4.1.4.1-004" "REQ-24229-5.4.1.4.1-006" "REQ-24229-5.4.1.4.1-007"
  "REQ-24229-5.4.1.4.1-012"]
def mayDeregister (mech : DeregMechanism) (integrity : Option String)
    (authenticated : Bool) (lineIdentifiers : List String) : Bool :=
  match mech with
  | .aka => integrity == some "yes"
  | .digest => integrity == some "tls-yes" || integrity == some "ip-assoc-yes" || authenticated
  | .nass => integrity.isNone && !lineIdentifiers.isEmpty
  | .authDone => integrity == some "auth-done"

/-- No matching contact or flow: 481. -/
@[req "REQ-24229-5.4.1.4.1-001" "REQ-24229-5.4.1.4.1-002" "REQ-24229-5.4.1.4.1-003"
  "REQ-24229-5.4.1.4.1-005"]
def deregistrationResponse (found : Bool) : Option Nat := if found then none else some 481

/-- Remove the bindings of the identities (with the implicit set): a wildcard contact removes
all of the UE's; "reg-id" removes one flow; else the listed contacts. -/
@[req "REQ-24229-5.4.1.4.1-008" "REQ-24229-5.4.1.4.1-009"]
def removeBindings (bs : List ScscfBinding) (privateId : String) (identities : List String)
    (contacts : List String) (star : Bool) (regId : Option Nat) : List ScscfBinding :=
  bs.filter fun b => !(b.privateId == privateId && identities.contains b.impu &&
    (star || (match regId with
      | some r => b.regId == some r
      | none => contacts.contains b.contact)))

/-- Contacts of another private identity stay. -/
theorem removeBindings_other (bs : List ScscfBinding) (p : String) (i c : List String)
    (s : Bool) (r : Option Nat) (b : ScscfBinding) (h : b ∈ bs) (hp : b.privateId ≠ p) :
    b ∈ removeBindings bs p i c s r := by
  refine List.mem_filter.mpr ⟨h, ?_⟩
  simp [beq_eq_false_iff_ne.mpr hp]

/-- The 200 (OK) lists current and deregistered contacts, the latter with expiry zero and
their "reg-id". -/
@[req "REQ-24229-5.4.1.4.1-010" "REQ-24229-5.4.1.4.1-011"]
def deregisterOk (current removed : List ScscfBinding) : List Header :=
  let entry (expires : String) (b : ScscfBinding) : Header :=
    { name := "Contact", value := b.contact
      params := [pv "expires" expires] ++ (b.regId.map fun r => pv "reg-id" (toString r)).toList }
  current.map (entry "600000") ++ removed.map (entry "0")

/-- Data of the deregistered identities is updated, and the AS addresses dropped when nothing
is left and no session is ongoing; the HSS keeps this S-CSCF while emergency contacts are
registered. -/
@[req "REQ-24229-5.4.1.4.1-013" "REQ-24229-5.4.1.4.1-014"]
def cleanUp (contactsLeft : Nat) (sessions emergencyContacts keepByPolicy : Bool) :
    Bool × Bool :=
  (contactsLeft == 0 && !sessions, emergencyContacts || keepByPolicy)

@[req "REQ-24229-5.4.1.4.2-001" "REQ-24229-5.4.1.4.2-002"]
def deregisterUnknownUser (restoration : Bool) : ScscfFailureAction := unknownUser restoration

/-! ## Network-initiated deregistration (clause 5.4.1.5) -/

/-- Which sessions are released before the deregistration: with "rejected" all that use the
contact, with "deactivated" only those currently including it. -/
@[req "REQ-24229-5.4.1.5-001" "REQ-24229-5.4.1.5-002" "REQ-24229-5.4.1.5-003"
  "REQ-24229-5.4.1.5-004"]
def sessionsToRelease (rejected : Bool) (associated current : List String) : List String :=
  if rejected then associated else associated.filter current.contains

theorem sessionsToRelease_deactivated (a c : List String) :
    ∀ s ∈ sessionsToRelease false a c, s ∈ c := by
  intro s hs
  simp only [sessionsToRelease, Bool.false_eq_true, ite_false, List.mem_filter] at hs
  exact List.contains_iff_mem.mp hs.2

/-- The contact events of the NOTIFY. -/
def deregistrationEvent (unregistered expectReregister : Bool) : String :=
  if unregistered then "unregistered"
  else if expectReregister then "deactivated"
  else "rejected"

/-- A contact element of the NOTIFY body. -/
structure NotifyBodyContact where
  uri : String
  state : String
  event : Option String := none
  deriving DecidableEq, Repr

/-- A registration element of the NOTIFY body, for the contacts kept and removed: terminated
when nothing is left. -/
@[req "REQ-24229-5.4.1.5-010" "REQ-24229-5.4.1.5-011" "REQ-24229-5.4.1.5-012"
  "REQ-24229-5.4.1.5-013"]
def registrationElement (kept removed : List String) (event : String) :
    String × List NotifyBodyContact :=
  (if kept.isEmpty then "terminated" else "active",
    kept.map (fun u => { uri := u, state := "active" }) ++
      removed.map (fun u => { uri := u, state := "terminated", event := some event }))

/-- Elements only for non-barred identities. -/
@[req "REQ-24229-5.4.1.5-016"]
def notifiable (ids : List HssIdentity) : List HssIdentity := ids.filter (!·.barred)

/-- The NOTIFY: to the saved route, with event "reg", the charging vector without
"term-ioi", and "terminated" when nothing is registered any more. -/
@[req "REQ-24229-5.4.1.5-005" "REQ-24229-5.4.1.5-006" "REQ-24229-5.4.1.5-007"
  "REQ-24229-5.4.1.5-008"]
def deregistrationNotify (uri : String) (route : List String) (icid network body : String)
    (allTerminated : Bool) : Msg :=
  let vector : Header :=
    { name := "P-Charging-Vector", params := [pv "icid-value" icid, pv "orig-ioi" ("Type 1" ++ network)] }
  { start := .request "NOTIFY" uri,
    headers := route.map (hdr "Route") ++ [hdr "Event" "reg", vector] ++
      (if allTerminated then [hdr "Subscription-State" "terminated"] else []),
    bodies := [("application/reginfo+xml", body)] }

@[req "REQ-24229-5.4.1.5-009" "REQ-24229-5.4.1.5-014" "REQ-24229-5.4.1.5-015"
  "REQ-24229-5.4.1.5-017"]
theorem deregistrationNotify_terminated (u i n b : String) (r : List String) :
    hdr "Subscription-State" "terminated" ∈ (deregistrationNotify u r i n b true).headers := by
  simp [deregistrationNotify]

/-- Third-party REGISTER for the deregistration, identities with no contact left are
deregistered, and data is updated after the HSS notification. -/
@[req "REQ-24229-5.4.1.5-018" "REQ-24229-5.4.1.5-019" "REQ-24229-5.4.1.5-020"
  "REQ-24229-5.4.1.5-021"]
def deregisteredIdentities (bs : List ScscfBinding) (identities : List String) : List String :=
  identities.filter fun i => bs.all (·.impu != i)

@[req "REQ-24229-5.4.1.5-022" "REQ-24229-5.4.1.5-023"]
def removeIdentities (bs : List ScscfBinding) (identities : List String) :
    List ScscfBinding := bs.filter fun b => !identities.contains b.impu

#guard bestContact [("a", 1), ("b", 5), ("c", 3)] = some ("b", 5)
#guard deregistrationResponse false = some 481
#guard (intervalTooBrief 60 0).isNone

/-! ## Content of the NOTIFY -/

/-- A registration that keeps some contact stays "active" in the document. -/
@[req "REQ-24229-5.4.1.5-024"]
def registrationState (remaining : Nat) : String :=
  if remaining = 0 then "terminated" else "active"

#guard registrationState 1 = "active"

/-- The NOTIFY, sent on deregistration as on a shortened registration, has the "icid-value"
of the subscription and a type 1 "orig-ioi". -/
@[req "REQ-24229-5.4.1.5-025" "REQ-24229-5.4.1.6-017"]
theorem deregistrationNotify_vector (u i n b : String) (r : List String) (t : Bool) :
    { name := "P-Charging-Vector",
      params := [pv "icid-value" i, pv "orig-ioi" ("Type 1" ++ n)] } ∈
      (deregistrationNotify u r i n b t).headers := by
  simp [deregistrationNotify]

end FiveGLean.TS24229
