/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clauses 5.7.2 to 5.7.5: the roles of an AS

Terminating UA and redirect server, originating UA, SIP proxy and third party call control
(routeing and initiating B2BUA).
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Shared charging rules -/

/-- A request the AS generates: "icid-value" and a type 3 "orig-ioi", no "term-ioi". -/
@[req "REQ-24229-5.7.2-004" "REQ-24229-5.7.2-005" "REQ-24229-5.7.3-002"]
def asRequestVector (icid provider : String) : Header :=
  { name := "P-Charging-Vector",
    params := [pv "icid-value" icid, pv "orig-ioi" ("Type 3" ++ provider)] }

@[req "REQ-24229-5.7.3-008" "REQ-24229-5.7.2-006"]
theorem asRequestVector_noTerm (i p : String) :
    (asRequestVector i p).hasParam "term-ioi" = false := by
  simp [asRequestVector, Header.hasParam, Header.param?, pv]

@[req "REQ-24229-5.7.3-003" "REQ-24229-5.7.3-004" "REQ-24229-5.7.3-006" "REQ-24229-5.7.3-007"]
theorem asRequestVector_params (i p : String) :
    (asRequestVector i p).params = [pv "icid-value" i, pv "orig-ioi" ("Type 3" ++ p)] := rfl

/-- A response: the received "orig-ioi" and "icid-value", a type 3 "term-ioi". -/
@[req "REQ-24229-5.7.2-008" "REQ-24229-5.7.2-009" "REQ-24229-5.7.5.1-011"]
def asRoleResponseVector (origIoi icid : Option String) (provider : String) : Header :=
  { name := "P-Charging-Vector",
    params := (origIoi.map fun o => [pv "orig-ioi" o]).getD [] ++
      [pv "term-ioi" ("Type 3" ++ provider)] ++
      (icid.map fun i => [pv "icid-value" i]).getD [] }

@[req "REQ-24229-5.7.5.1-012"]
theorem asRoleResponseVector_values (o i p : String) :
    (asRoleResponseVector (some o) (some i) p).params =
      [pv "orig-ioi" o, pv "term-ioi" ("Type 3" ++ p), pv "icid-value" i] := rfl

/-- "fe-identifier" stored by policy and completed with "as-addr" and "as-id". -/
@[req "REQ-24229-5.7.2-011" "REQ-24229-5.7.3-009" "REQ-24229-5.7.4-015"]
def asFeIdentifier (stored : Option String) (address appId : String) : List Param :=
  (stored.map fun s => [pv "fe-identifier" s]).getD [] ++
    [pv "fe-identifier" ("as-addr=" ++ address), pv "fe-identifier" ("as-id=" ++ appId)]

/-! ## Terminating UA, redirect server (clause 5.7.2) -/

/-- It behaves like a UE of clause 5.1.4 without registration; a redirect server keeps the
IM CN subsystem XML body. -/
@[req "REQ-24229-5.7.2-003"]
def asRedirect (targets : List String) (received : Msg) : Msg :=
  { start := .response 302,
    headers := targets.map (hdr "Contact"),
    bodies := received.bodies.filter (·.1 == "application/3gpp-ims+xml") }

@[req "REQ-24229-5.7.2-012" "REQ-24229-5.7.3-026" "REQ-24229-5.7.5.1-014"]
def asDialogPriority (required : Option String) (m : Msg) : Msg :=
  match required with
  | some p => (m.remove "Resource-Priority").add [hdr "Resource-Priority" p]
  | none => m

@[req "REQ-24229-5.7.2-013" "REQ-24229-5.7.3-027" "REQ-24229-5.7.5.1-015"]
def asLatestPriority (previous latest : Option String) : Option String := latest.or previous

/-! ## Originating UA (clause 5.7.3) -/

@[req "REQ-24229-5.7.3-005" "REQ-24229-5.7.3-010"]
def asReadResponse (m : Msg) : Option String × List String :=
  ((m.header? "P-Charging-Vector").bind (·.paramValue? "term-ioi"),
    m.values "P-Charging-Function-Addresses")

@[req "REQ-24229-5.7.3-011"]
def asNoFork (m : Msg) : Msg := m.add [hdr "Request-Disposition" "no-fork"]

/-- Who an initial request of the AS is sent for. -/
inductive AsSender where
  | psi (identity : String)
  | publicUser (identity : String)
  | toServed (identity asIdentity : String)
  deriving DecidableEq, Repr

/-- The request of the AS: on behalf of a PSI or a user the Route gets "orig" unless sent
directly; towards a served user it never does. -/
@[req "REQ-24229-5.7.3-012" "REQ-24229-5.7.3-014" "REQ-24229-5.7.3-016"
  "REQ-24229-5.7.3-017"]
def asInitialRequest (sender : AsSender) (target route : String) (direct : Bool) : Msg :=
  let routing : List Header :=
    if direct then [] else
      [{ name := "Route", value := route,
         params := match sender with | .toServed .. => [] | _ => [flag "orig"] }]
  match sender with
  | .psi i | .publicUser i =>
    { start := .request "INVITE" target, headers := hdr "P-Asserted-Identity" i :: routing }
  | .toServed served asId =>
    { start := .request "INVITE" served,
      headers := hdr "P-Asserted-Identity" asId :: routing }

@[req "REQ-24229-5.7.3-019"]
theorem asInitialRequest_orig (i t r : String) :
    (asInitialRequest (.publicUser i) t r false).header? "Route" =
      some { name := "Route", value := r, params := [flag "orig"] } := rfl

@[req "REQ-24229-5.7.3-023" "REQ-24229-5.7.3-024"]
theorem asInitialRequest_served (s a t r : String) :
    (asInitialRequest (.toServed s a) t r false).header? "Route" =
      some { name := "Route", value := r } := rfl

/-- With privacy the From is anonymous (TS 23.003). -/
def asAnonymousFrom : Header :=
  { name := "From", value := "\"Anonymous\" <sip:anonymous@anonymous.invalid>" }

/-! ## SIP proxy (clause 5.7.4) -/

/-- The proxy removes itself from the Route, keeps the XML body, and does not fork a
"no-fork" request. -/
@[req "REQ-24229-5.7.4-002"]
def asProxyRoute (own : String) (m : Msg) : Msg :=
  { m with headers := m.headers.eraseP fun h => h.name == "Route" && h.value == own }

@[req "REQ-24229-5.7.4-004"]
def asProxyLogs (policy : Bool) (m : Msg) : Bool :=
  policy && m.headers.any fun h => h.name == "Session-ID" && h.hasParam "logme"

@[req "REQ-24229-5.7.4-006"]
def asMayFork (m : Msg) : Bool := !m.hasValue "Request-Disposition" "no-fork"

/-- "orig-ioi" is stored and replaced by the type 3 one of this AS. -/
@[req "REQ-24229-5.7.4-009" "REQ-24229-5.7.4-010" "REQ-24229-5.7.4-011"
  "REQ-24229-5.7.4-012"]
def asProxyForwardVector (provider : String) (v : Header) : Option String × Header :=
  let kept := v.params.filter fun p => p.name != "orig-ioi" && p.name != "term-ioi"
  (v.paramValue? "orig-ioi",
    { v with params := kept ++ [pv "orig-ioi" ("Type 3" ++ provider)] })

/-- Responses carry only the stored "orig-ioi" and an own type 3 "term-ioi". -/
@[req "REQ-24229-5.7.4-013" "REQ-24229-5.7.4-014"]
def asProxyResponseVector (stored : Option String) (provider : String) (v : Header) : Header :=
  let kept := v.params.filter fun p => p.name != "orig-ioi" && p.name != "term-ioi"
  let old : List Param := (stored.map fun o => [pv "orig-ioi" o]).getD []
  { v with params := kept ++ old ++ [pv "term-ioi" ("Type 3" ++ provider)] }

/-! ## Third party call control (clause 5.7.5) -/

/-- Replaces and Target-Dialog refer to the matching dialog of the outgoing side when the AS
is a routeing B2BUA for it, else Replaces is copied. -/
@[req "REQ-24229-5.7.5.1-003" "REQ-24229-5.7.5.1-004" "REQ-24229-5.7.5.1-005"]
def mapDialog (pairs : List (String × String)) (dialog : String) : String :=
  ((pairs.find? (·.1 == dialog)).map (·.2)).getD dialog

/-- A routeing B2BUA copies the remaining Route, removes "orig-ioi" and keeps unmodified
signalling elements. -/
@[req "REQ-24229-5.7.5.1-006" "REQ-24229-5.7.5.1-007" "REQ-24229-5.7.5.1-008"]
def b2buaForward (m : Msg) : Option String × Msg :=
  let stored := (m.header? "P-Charging-Vector").bind (·.paramValue? "orig-ioi")
  let headers := m.headers.map fun h =>
    if h.name == "P-Charging-Vector" then
      { h with params := h.params.filter (·.name != "orig-ioi") }
    else h
  (stored, { m with headers })

@[req "REQ-24229-5.7.5.1-009" "REQ-24229-5.7.5.1-010"]
def b2buaKeepContact (own : String) (capabilityTag : Bool) (contact : Header) (m : Msg) : Msg :=
  if capabilityTag then m.add [contact, hdr "Record-Route" own] else m

@[req "REQ-24229-5.7.5.1-016"]
def b2buaLogs (policy : Bool) (m : Msg) : Bool := asProxyLogs policy m

/-- Initial INVITE of a routeing B2BUA: own Route entry removed, the rest and the identity
copied; without Route the request goes to the S-CSCF, entry point or directly. -/
@[req "REQ-24229-5.7.5.2.1-002" "REQ-24229-5.7.5.2.1-008"]
def b2buaInvite (own : String) (direct : Bool) (next : String) (m : Msg) : Msg :=
  let out := asProxyRoute own m
  if out.has "Route" || direct then out else out.add [hdr "Route" next]

@[req "REQ-24229-5.7.5.2.1-009"]
theorem b2buaInvite_direct (o n : String) (m : Msg) :
    b2buaInvite o true n m = asProxyRoute o m := by
  simp [b2buaInvite]

/-- An initiating B2BUA follows the originating UA rules and may keep or change the
"icid-value". -/
@[req "REQ-24229-5.7.5.2.1-011" "REQ-24229-5.7.5.5-002"]
def initiatingIcid (keep : Bool) (received fresh : String) : String :=
  if keep then received else fresh

@[req "REQ-24229-5.7.5.5-001" "REQ-24229-5.7.5.5-003"]
def initiatingRequests (n : Nat) (sender : AsSender) (target route : String) : List Msg :=
  List.replicate n (asInitialRequest sender target route false)

/-- Session liveness: periodic UPDATE without SDP offer. -/
@[req "REQ-24229-5.7.5.2.2-002"]
def aliveUpdate (uri : String) : Msg := { start := .request "UPDATE" uri }

/-- Release: BYE on both dialogs at once. -/
@[req "REQ-24229-5.7.5.3-001" "REQ-24229-5.7.5.3-002"]
def b2buaRelease (left right : String) : List Msg :=
  [{ start := .request "BYE" left }, { start := .request "BYE" right }]

/-- Transcoding at an MRFC (RFC 4117): proactively on INVITE or reactively after 488; the AS is
a B2BUA with a third dialog to the MRFC. -/
@[req "REQ-24229-5.7.5.6-001" "REQ-24229-5.7.5.6-002"]
def invokesTranscoding (mrfcSupports proactive : Bool) (calleeResponse : Option Nat) : Bool :=
  mrfcSupports && (proactive || calleeResponse == some 488)

#guard invokesTranscoding true false (some 488) = true
#guard (b2buaRelease "a" "b").length = 2

/-- An initial request to a served user has its identity as Request-URI and asserts the AS. -/
@[req "REQ-24229-5.7.3-020" "REQ-24229-5.7.3-021" "REQ-24229-5.7.3-022"]
theorem asInitialRequest_toServed (served asId target route : String) (direct : Bool) :
    (asInitialRequest (.toServed served asId) target route direct).start =
      .request "INVITE" served ∧
    hdr "P-Asserted-Identity" asId ∈
      (asInitialRequest (.toServed served asId) target route direct).headers := by
  simp [asInitialRequest]

/-- A proxying AS passes the message bodies on. -/
@[req "REQ-24229-5.7.4-008"]
theorem asProxyRoute_bodies (own : String) (m : Msg) : (asProxyRoute own m).bodies = m.bodies :=
  rfl

/-- A routeing B2BUA passes on the bodies and every header field but P-Charging-Vector. -/
@[req "REQ-24229-5.7.5.1-002" "REQ-24229-5.7.5.1-013"]
theorem b2buaForward_transparent (m : Msg) :
    (b2buaForward m).2.bodies = m.bodies ∧
    ∀ h ∈ m.headers, h.name ≠ "P-Charging-Vector" → h ∈ (b2buaForward m).2.headers := by
  refine ⟨rfl, fun h hh hn => ?_⟩
  simp only [b2buaForward, List.mem_map]
  exact ⟨h, hh, by simp [hn]⟩

/-- The new INVITE keeps every header field except the own Route entry. -/
@[req "REQ-24229-5.7.5.2.1-005" "REQ-24229-5.7.5.2.1-006"]
theorem b2buaInvite_keeps (own : String) (direct : Bool) (next : String) (m : Msg) :
    ∀ h ∈ m.headers, ¬(h.name = "Route" ∧ h.value = own) →
      h ∈ (b2buaInvite own direct next m).headers := by
  intro h hh hn
  have key : h ∈ (asProxyRoute own m).headers := by
    refine (List.mem_eraseP_of_neg ?_).2 hh
    simpa using hn
  unfold b2buaInvite
  simp only []
  split
  · exact key
  · simp [Msg.add, key]

/-- On behalf of a hosted PSI the Request-URI is the target of the service logic, and a
routed request has the "orig" parameter in its Route header field. -/
@[req "REQ-24229-5.7.3-013" "REQ-24229-5.7.3-015"]
theorem asInitialRequest_psi (i t r : String) :
    (asInitialRequest (.psi i) t r false).start = .request "INVITE" t ∧
      (asInitialRequest (.psi i) t r false).header? "Route" =
        some { name := "Route", value := r, params := [flag "orig"] } := ⟨rfl, rfl⟩

/-- On behalf of a public user identity the request asserts that identity. -/
@[req "REQ-24229-5.7.3-018"]
theorem asInitialRequest_publicUser_identity (i t r : String) (d : Bool) :
    (asInitialRequest (.publicUser i) t r d).header? "P-Asserted-Identity" =
      some (hdr "P-Asserted-Identity" i) := by
  cases d <;> rfl

end FiveGLean.TS24229
