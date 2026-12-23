/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clause 5.12: the LRF

The LRF answers emergency requests as a redirect server giving PSAP addresses, a reference
identifier and location information, and subscribes to dialog state and UE location.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

def lrfIgnoresDomainRule : Bool := true

@[req "REQ-24229-5.12.1-002"]
def lrfMustLog (policy : Bool) (m : Msg) : Bool :=
  policy && m.headers.any fun h => h.name == "Session-ID" && h.hasParam "logme"

@[req "REQ-24229-5.12.1-003"]
def lrfResponseSource (policy : Bool) (feParam : String) (m : Msg) : Msg :=
  let source : Header :=
    { name := "Response-Source", params := [pv "fe" ("urn:3gpp:fe:lrf" ++ feParam)] }
  if policy then m.add [source] else m

/-! ## Redirect answer (clause 5.12.2) -/

/-- What the LRF knows about a request. -/
structure LrfRequest where
  geoRouting : Option String
  userLocation : Option String
  networkLocation : Option String
  proSeRelay : Bool
  orig : Option String
  icid : Option String
  deriving DecidableEq, Repr

/-- The location used to select PSAPs: the Geolocation one only when Geolocation-Routing
allows, the user provided PANI one not used for a mismatching ProSe relay. -/
@[req "REQ-24229-5.12.2-004" "REQ-24229-5.12.2-005"]
def selectionLocation (r : LrfRequest) (geo : Option String) : Option String :=
  let fromGeo := if r.geoRouting == some "yes" then geo else none
  let user := if r.proSeRelay && r.userLocation != r.networkLocation then none
    else r.userLocation
  fromGeo.or (user.or r.networkLocation)

theorem selectionLocation_noGeo (r : LrfRequest) (g : Option String)
    (h : r.geoRouting ≠ some "yes") :
    selectionLocation r g = selectionLocation r none := by
  simp [selectionLocation, h]

/-- The type 3 vector of the 300 response. -/
def lrfVector (orig icid : Option String) (provider : String) : Header :=
  { name := "P-Charging-Vector",
    params := (orig.map fun o => [pv "orig-ioi" o]).getD [] ++
      [pv "term-ioi" ("Type 3" ++ provider)] ++
      (icid.map fun i => [pv "icid-value" i]).getD [] }

/-- A 300 with the PSAP contacts, each with the reference identifier as P-Asserted-Identity. -/
@[req "REQ-24229-5.12.2-002" "REQ-24229-5.12.2-003" "REQ-24229-5.12.2-006" "REQ-24229-5.12.2-001"]
def lrfRedirect (r : LrfRequest) (psaps : List String) (reference : Option String)
    (provider : String) : Msg :=
  let asserted : List Param := (reference.map fun x => [pv "P-Asserted-Identity" x]).getD []
  let contacts := psaps.map fun p =>
    ({ name := "Contact", value := p, params := asserted } : Header)
  { start := .response 300, headers := contacts ++ [lrfVector r.orig r.icid provider] }

@[req "REQ-24229-5.12.2-007"]
theorem lrfRedirect_vector (o i p : String) :
    (lrfVector (some o) (some i) p).params =
      [pv "orig-ioi" o, pv "term-ioi" ("Type 3" ++ p), pv "icid-value" i] := rfl

/-- The reference identifier is kept, and it is never the non-dialable callback number. -/
@[req "REQ-24229-5.12.2-008" "REQ-24229-5.12.2-009"]
def newReference (callback : String) (candidates : List String) (stored : List String) :
    Option (String × List String) :=
  (candidates.find? fun c => c != callback && !stored.contains c).map
    fun c => (c, c :: stored)

theorem newReference_not_callback (cb : String) (cs s : List String) (c : String)
    (s' : List String) (h : newReference cb cs s = some (c, s')) : c ≠ cb := by
  simp only [newReference, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨x, hx, rfl, -⟩ := h
  have := List.find?_some hx
  simp only [Bool.and_eq_true, bne_iff_ne] at this
  exact this.1

/-- A location by reference in a message/external-body MIME type. -/
@[req "REQ-24229-5.12.2-010" "REQ-24229-5.12.2-011" "REQ-24229-5.12.2-012"]
def externalLocation (url : Option String) : Option (String × List Param) :=
  url.map fun u => ("message/external-body", [pv "access-type" "URL", pv "URL" u])

/-- Geographical information as header fields of the Contact URI: by reference or by value
with a body header field. -/
@[req "REQ-24229-5.12.2-013"]
def contactGeo (byReference : Bool) (value : String) : List Param :=
  [pv "Geolocation-Routing" "yes", pv "Geolocation" value] ++
    (if byReference then []
     else [pv "body" value, pv "Content-Type" "multipart/mixed"])

/-! ## Subscriptions (clause 5.12.3) -/

private def lrfVectorOrig (icid provider : String) : Header :=
  { name := "P-Charging-Vector",
    params := [pv "icid-value" icid, pv "orig-ioi" ("Type 3" ++ provider)] }

/-- A subscription to all dialogs of an E-CSCF (600 000 s). -/
@[req "REQ-24229-5.12.3.1-001" "REQ-24229-5.12.3.1-002" "REQ-24229-5.12.3.1-003"]
def subscribeAllDialogs (ecscf icid provider : String) : Msg :=
  { start := .request "SUBSCRIBE" ecscf,
    headers := [hdr "Event" "dialog", hdr "Expires" "600000", lrfVectorOrig icid provider] }

/-- A subscription to one dialog, addressed by the P-Asserted-Identity of the request, with a
Route to the E-CSCF, the call-id and to-tag in Event and 86400 s. -/
@[req "REQ-24229-5.12.3.1-005" "REQ-24229-5.12.3.1-006" "REQ-24229-5.12.3.1-007"
  "REQ-24229-5.12.3.1-008"]
def subscribeDialog (asserted route callId toTag icid provider : String) : Msg :=
  let event : Header :=
    { name := "Event", value := "dialog", params := [pv "call-id" callId, pv "to-tag" toTag] }
  { start := .request "SUBSCRIBE" asserted,
    headers := [hdr "Route" route, event, hdr "Expires" "86400", lrfVectorOrig icid provider] }

/-- The E-CSCF address: the configured one, else the last Via entry, else the source. -/
def ecscfAddress (configured lastVia : Option String) (source : String) : String :=
  configured.getD (lastVia.getD source)

@[req "REQ-24229-5.12.3.1-010"]
theorem subscribeDialog_noTerm (a r c t i p : String) :
    ∀ h ∈ (subscribeDialog a r c t i p).headers, h.hasParam "term-ioi" = false := by
  intro h hh
  simp only [subscribeDialog, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl <;>
    simp [Header.hasParam, Header.param?, hdr, pv, lrfVectorOrig]

/-- A "terminated" NOTIFY ends the subscription; the others update the record. -/
@[req "REQ-24229-5.12.3.1-011" "REQ-24229-5.12.3.1-012"]
def onDialogNotify (state : String) (record : List (String × String)) (dialog info : String) :
    Bool × List (String × String) :=
  (state == "terminated", (dialog, info) :: record.filter (·.1 != dialog))

/-- A subscription to the UE location: Target-Dialog with the call-id and remote tag, 86400 s
or 0 s. -/
@[req "REQ-24229-5.12.3.2-001" "REQ-24229-5.12.3.2-002" "REQ-24229-5.12.3.2-003"
  "REQ-24229-5.12.3.2-004"]
def subscribeLocation (ecscf callId remoteTag : String) (once : Bool) (icid provider : String) :
    Msg :=
  let dialog : Header :=
    { name := "Target-Dialog", value := callId, params := [pv "remote-tag" remoteTag] }
  { start := .request "SUBSCRIBE" ecscf,
    headers := [hdr "Event" "presence", dialog, hdr "Expires" (if once then "0" else "86400"),
      lrfVectorOrig icid provider] }

@[req "REQ-24229-5.12.3.2-005" "REQ-24229-5.12.3.2-009"]
theorem subscribeLocation_noLocalTag (e c t : String) (o : Bool) (i p : String) :
    ∀ h ∈ (subscribeLocation e c t o i p).headers,
      h.hasParam "local-tag" = false ∧ h.hasParam "term-ioi" = false := by
  intro h hh
  simp only [subscribeLocation, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl <;>
    simp [Header.hasParam, Header.param?, hdr, pv, lrfVectorOrig]

/-- The record of the dialog is updated with the notified location. -/
@[req "REQ-24229-5.12.3.2-010"]
def onLocationNotify (record : List (String × String)) (dialog location : String) :
    List (String × String) := (dialog, location) :: record.filter (·.1 != dialog)

#guard ecscfAddress none (some "v") "s" = "v"

/-! ## The subscription to all dialogs of an E-CSCF -/

/-- SUBSCRIBE to the dialog state of every session of the E-CSCF. -/
def subscribeAll (ecscf icid provider : String) : Msg :=
  { start := .request "SUBSCRIBE" ecscf,
    headers := [hdr "Event" "dialog", hdr "Expires" "600000", lrfVectorOrig icid provider] }

@[req "REQ-24229-5.12.3.1-013" "REQ-24229-5.12.3.1-014"]
theorem subscribeAll_event (e i p : String) :
    (subscribeAll e i p).header? "Event" = some (hdr "Event" "dialog") ∧
      (hdr "Event" "dialog").params = [] ∧
      (subscribeAll e i p).header? "Expires" = some (hdr "Expires" "600000") := ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-5.12.3.1-015" "REQ-24229-5.12.3.1-016"]
theorem subscribeAll_vector (e i p : String) :
    ∃ v, (subscribeAll e i p).header? "P-Charging-Vector" = some v ∧
      v.paramValue? "icid-value" = some i ∧ v.paramValue? "orig-ioi" = some ("Type 3" ++ p) :=
  ⟨lrfVectorOrig i p, rfl, rfl, rfl⟩

/-- The subscription has the ICID and a type 3 "orig-ioi" of the sending provider. -/
@[req "REQ-24229-5.12.3.2-007" "REQ-24229-5.12.3.2-008"]
theorem subscribeDialog_vector (asserted route callId toTag icid provider : String) :
    ({ name := "P-Charging-Vector",
       params := [pv "icid-value" icid, pv "orig-ioi" ("Type 3" ++ provider)] } : Header) ∈
      (subscribeDialog asserted route callId toTag icid provider).headers := by
  simp [subscribeDialog, lrfVectorOrig]

/-- The subscription of the LRF to all dialogs carries no "term-ioi". -/
@[req "REQ-24229-5.12.3.1-004"]
theorem subscribeAllDialogs_no_term_ioi (e i p : String) :
    ∀ h ∈ (subscribeAllDialogs e i p).headers, h.hasParam "term-ioi" = false := by
  intro h hh
  simp only [subscribeAllDialogs, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl <;> simp [lrfVectorOrig, Header.hasParam, Header.param?, hdr, pv]

end FiveGLean.TS24229
