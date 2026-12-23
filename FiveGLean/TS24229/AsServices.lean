/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clauses 5.7.1.10 to 5.7.1.24: AS services

Carrier selection, original destination, CPC/OLI, emergency requests, location and MRB
information, load control, resource and priority sharing, service interaction, access number
translation and re-INVITE collisions.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Carrier selection (clause 5.7.1.10) -/

/-- A "cic" from the UE that is invalid is removed; policy may insert one. -/
@[req "REQ-24229-5.7.1.10-002" "REQ-24229-5.7.1.10-003" "REQ-24229-5.7.1.10-004"
  "REQ-24229-5.7.1.10-005"]
def carrierSelect (valid : String → Bool) (inserted : Option String) (params : List Param) :
    List Param :=
  match params.find? (·.name == "cic") with
  | some p =>
    if valid (p.value.getD "") then params else params.filter (·.name != "cic")
  | none => params ++ (inserted.map fun c => [pv "cic" c]).getD []

theorem carrierSelect_insert (v : String → Bool) (c : String) :
    carrierSelect v (some c) [] = [pv "cic" c] := rfl

/-- A dial string SIP URI is converted and replaces the Request-URI. -/
@[req "REQ-24229-5.7.1.10-007"]
def convertDialString (converted : Option String) (ruri : String) : String :=
  converted.getD ruri

/-! ## Original destination and CPC (clauses 5.7.1.12 and 5.7.1.13) -/

@[req "REQ-24229-5.7.1.12-001"]
def addHistoryMp (needed : Bool) (target : String) (m : Msg) : Msg :=
  let entry : Header := { name := "History-Info", value := target, params := [flag "mp"] }
  if needed then m.add [entry] else m

@[req "REQ-24229-5.7.1.13-001"]
def cpcOli (cpc oli : Option String) : List Param :=
  (cpc.map fun c => [pv "cpc" c]).getD [] ++ (oli.map fun o => [pv "oli" o]).getD []

/-! ## Emergency requests of an AS (clause 5.7.1.14) -/

/-- What the AS knows about the emergency request it generates. -/
structure AsEmergency where
  served : String
  ecscf : String
  subService : Option String := none
  trusted : Bool
  gruu : Option String := none
  location : Option String := none
  icid : String
  attest : Option (String × String) := none
  priority : Option String := none
  deriving DecidableEq, Repr

/-- The request: an "sos" service URN, a Route to the E-CSCF, the identity asserted by a
trusted AS and preferred otherwise, GRUU, location, charging, attestation and an "esnet"
Resource-Priority when required. -/
@[req "REQ-24229-5.7.1.14-005" "REQ-24229-5.7.1.14-006"]
def asEmergencyRequest (e : AsEmergency) : Msg :=
  let identity := hdr (if e.trusted then "P-Asserted-Identity" else "P-Preferred-Identity")
    e.served
  let contact : List Header := (e.gruu.map fun g => [hdr "Contact" g]).getD []
  let geo : List Header := (e.location.map fun l => [hdr "Geolocation" l]).getD []
  let charging : Header := { name := "P-Charging-Vector", params := [pv "icid-value" e.icid] }
  let attestation : List Header := (e.attest.map fun a =>
    [hdr "Attestation-Info" a.1, hdr "Origination-Id" a.2]).getD []
  let priority : List Header :=
    (e.priority.map fun p => [hdr "Resource-Priority" ("esnet." ++ p)]).getD []
  { start := .request "INVITE"
      ("urn:service:sos" ++ (e.subService.map fun s => "." ++ s).getD ""),
    headers := hdr "Route" e.ecscf :: identity :: contact ++ geo ++ [charging] ++ attestation ++
      priority }

theorem asEmergencyRequest_route (e : AsEmergency) :
    (asEmergencyRequest e).header? "Route" = some (hdr "Route" e.ecscf) := rfl

/-- No answer, 3xx or 480 makes the AS pick another E-CSCF. -/
@[req "REQ-24229-5.7.1.14-007"]
def asNextEcscf (response : Option Nat) (others : List String) : Option String :=
  match response with
  | none => others.head?
  | some c => if (300 ≤ c && c < 400) || c == 480 then others.head? else none

/-! ## Miscellaneous (clauses 5.7.1.15 to 5.7.1.18) -/

/-- A 3xx towards the served UE may lose its Contact or be turned into a 5xx. -/
def sanitizeRedirect (drop : Bool) (replace : Option Nat) (m : Msg) : Msg :=
  match m.code? with
  | some c =>
    if 300 ≤ c ∧ c < 400 then
      match replace with
      | some r => { m.remove "Contact" with start := .response r }
      | none => if drop then m.remove "Contact" else m
    else m
  | none => m

/-- With local breakout the "icid-value" of the INVITE is kept. -/
def preservedIcid (received : String) (_computed : String) : String := received

/-- Network provided location is inserted only when none is there yet, with a Geographical
Identifier if deducible. -/
@[req "REQ-24229-5.7.1.17-002" "REQ-24229-5.7.1.17-003"]
def addNetworkLocation (cell : String) (gi : Option String) (m : Msg) : Msg :=
  if m.headers.any (fun h => h.name == "P-Access-Network-Info" && h.hasParam "network-provided")
  then m
  else
    let info : Header :=
      { name := "P-Access-Network-Info", value := cell,
        params := flag "network-provided" ::
          (gi.map fun g => [pv "operator-specific-GI" g]).getD [] }
    m.add [info]

/-- The visited MRB URI is stored and forwarded. -/
@[req "REQ-24229-5.7.1.18-001"]
def mrbUri (m : Msg) : Option String :=
  (m.header? "Feature-Caps").bind (·.paramValue? "+g.3gpp.mrb")

/-! ## Load control subscriptions (clause 5.7.1.19) -/

@[req "REQ-24229-5.7.1.19.1-001" "REQ-24229-5.7.1.19.1-004" "REQ-24229-I.5.2-002"
  "REQ-24229-I.5.2-004"]
def asLoadControlSubscribe (target : String) (expires : Nat) : Msg :=
  { start := .request "SUBSCRIBE" target,
    headers := [hdr "Event" "load-control", hdr "Expires" (toString expires)] }

/-- Refresh 600 s before the end of a long subscription, else at half time. -/
@[req "REQ-24229-5.7.1.19.1-005"]
def loadControlRefreshAfter (initial remaining : Nat) : Nat :=
  if 1200 < initial then remaining - 600 else remaining / 2

#guard loadControlRefreshAfter 3600 3600 = 3000
#guard loadControlRefreshAfter 1200 1200 = 600

/-- Answer to an incoming subscription: 403 for an unauthorised source, else 200 with an
Expires not above the requested one, then NOTIFY with the filters. -/
@[req "REQ-24229-5.7.1.19.2-002" "REQ-24229-5.7.1.19.2-003" "REQ-24229-5.7.1.19.2-004"]
def onLoadControlSubscribe (authorised : Bool) (requested limit : Nat) (contact : String)
    (filters : String) : List Msg :=
  if authorised then
    [{ start := .response 200,
       headers := [hdr "Expires" (toString (min requested limit)), hdr "Contact" contact] },
     { start := .request "NOTIFY" contact, bodies := [("application/load-control+xml", filters)] }]
  else [{ start := .response 403 }]

theorem loadControl_unauthorised (r l : Nat) (c f : String) :
    onLoadControlSubscribe false r l c f = [{ start := .response 403 }] := rfl

/-! ## Resource sharing (clause 5.7.1.20) -/

/-- The UE is identified by its registration token; Resource-Share goes only to the served
user. -/
@[req "REQ-24229-5.7.1.20.1-002"]
def resourceShareFilter (toServedUser : Bool) (m : Msg) : Msg :=
  if toServedUser then m else m.remove "Resource-Share"

theorem resourceShareFilter_clean (m : Msg) :
    (resourceShareFilter false m).has "Resource-Share" = false := Msg.remove_has _ _

/-- The decision about the media of an SDP offer or answer. -/
inductive Sharing where
  | noMediaSharing
  | share (key : String) (existing : List String)
  deriving DecidableEq, Repr

/-- The sharing key: reuse the key of a compatible session of the targeted UE, else a new
unique one; with forking to several UEs the keys of existing sessions are listed. -/
@[req "REQ-24229-5.7.1.20.2-005" "REQ-24229-5.7.1.20.2-006" "REQ-24229-5.7.1.20.3.1-004"]
def chooseSharing (shareable : Bool) (existing : Option String) (fresh : String)
    (forkKeys : List String) : Sharing :=
  if !shareable then .noMediaSharing
  else match existing with
    | some k => .share k []
    | none => .share fresh forkKeys

theorem chooseSharing_none (e : Option String) (f : String) (k : List String) :
    chooseSharing false e f k = .noMediaSharing := rfl

/-- The Resource-Share header field: origin "session-initiator" or "session-receiver". -/
@[req "REQ-24229-5.7.1.20.3.1-003" "REQ-24229-5.7.1.20.3.2-003" "REQ-24229-5.7.1.20.2-004"]
def resourceShareHeader (initiator : Bool) : Sharing → Header
  | .noMediaSharing => hdr "Resource-Share" "no-media-sharing"
  | .share k l =>
    { name := "Resource-Share", value := "media-sharing",
      params := pv "origin" (if initiator then "session-initiator" else "session-receiver") ::
        pv "sharing-key" k :: l.map (pv "existing-sharing-key") }

@[req "REQ-24229-5.7.1.20.3.1-005" "REQ-24229-5.7.1.20.3.1-008"]
theorem chooseSharing_reuse (k f : String) (l : List String) :
    chooseSharing true (some k) f l = .share k [] := rfl

theorem chooseSharing_reuse_no_list (k f : String) (l : List String) :
    chooseSharing true (some k) f l ≠ .noMediaSharing := by
  simp [chooseSharing]

@[req "REQ-24229-5.7.1.20.3.1-009" "REQ-24229-5.7.1.20.3.1-007"]
theorem chooseSharing_new (f : String) (l : List String) :
    chooseSharing true none f l = .share f l := rfl

@[req "REQ-24229-5.7.1.20.3.2-002" "REQ-24229-5.7.1.20.3.2-004" "REQ-24229-5.7.1.20.3.2-005"
  "REQ-24229-5.7.1.20.3.2-006"]
def sharingForAnswer (shareable : Bool) (existing : Option String) (fresh : String) : Header :=
  resourceShareHeader false (chooseSharing shareable existing fresh [])

@[req "REQ-24229-5.7.1.20.4-001"]
def updateSharing (initiator : Bool) (s : Sharing) (m : Msg) : Msg :=
  (m.remove "Resource-Share").add [resourceShareHeader initiator s]

/-- "no-media-sharing" from the served user, or a conflicting offer, stops sharing for that
UE. -/
@[req "REQ-24229-5.7.1.20.5-001"]
def stopSharing (sharing : List String) (ue : String) (conflict refused : Bool) : List String :=
  if conflict || refused then sharing.filter (· != ue) else sharing

/-! ## Service interaction, access numbers and priority sharing -/

/-- Executed service identities are added; unknown received ones are ignored. -/
@[req "REQ-24229-5.7.1.21-001" "REQ-24229-5.7.1.21-002" "REQ-24229-5.7.1.21-003"
  "REQ-24229-5.7.1.21-004"]
def serviceInteract (known : String → Bool) (received executed conflicting : List String) :
    List String × Header :=
  (received.filter known, hdr "Service-Interact-Info" (",".intercalate (executed ++ conflicting)))

/-- A translated service access number carries "cause=380" in the Request-URI and in
History-Info. -/
@[req "REQ-24229-5.7.1.22-001" "REQ-24229-5.7.1.22-002" "REQ-24229-5.7.1.22-003"]
def accessNumberRequest (target : String) : Msg :=
  let uri := target ++ ";cause=380"
  { start := .request "INVITE" uri, headers := [hdr "History-Info" uri] }

/-- Priority sharing: "allowed" or "not-allowed" only towards the served user. -/
@[req "REQ-24229-5.7.1.23.1-002" "REQ-24229-5.7.1.23.2-004" "REQ-24229-5.7.1.23.2-002"
  "REQ-24229-5.7.1.23.2-003"]
def priorityShare (supported allowed toServedUser : Bool) (m : Msg) : Msg :=
  let m := m.remove "Priority-Share"
  if supported && toServedUser then
    m.add [hdr "Priority-Share" (if allowed then "allowed" else "not-allowed")]
  else m

theorem priorityShare_outside (s a : Bool) (m : Msg) :
    (priorityShare s a false m).has "Priority-Share" = false := by
  unfold priorityShare
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  exact Msg.remove_has _ _

/-! ## re-INVITE collisions (clause 5.7.1.24) -/

/-- After a 491 the delay range in units of 10 ms: the owner of the Call-ID waits 2.1 to 4 s,
the other side 0 to 2 s; towards the remote user the originating side owns it, towards the
served user the terminating side. -/
@[req "REQ-24229-5.7.1.24-002" "REQ-24229-5.7.1.24-003" "REQ-24229-5.7.1.24-004"]
def retryRange (originatingSide towardsServed : Bool) : Nat × Nat :=
  if originatingSide != towardsServed then (210, 400) else (0, 200)

@[req "REQ-24229-5.7.1.24-005" "REQ-24229-5.7.1.24-006" "REQ-24229-5.7.1.24-007"]
theorem retryRange_served :
    retryRange true true = (0, 200) ∧ retryRange false true = (210, 400) := ⟨rfl, rfl⟩

#guard retryRange true false = (210, 400)

/-- When resource sharing cannot be applied the header field says "no-media-sharing". -/
@[req "REQ-24229-5.7.1.20.2-007" "REQ-24229-5.7.1.20.3.1-012"]
theorem resourceShareHeader_none (initiator : Bool) :
    resourceShareHeader initiator .noMediaSharing =
      hdr "Resource-Share" "no-media-sharing" := rfl

/-- With sharing, Resource-Share names the origin and the sharing key. -/
@[req "REQ-24229-5.7.1.20.2-003" "REQ-24229-5.7.1.20.3.1-002"]
theorem resourceShareHeader_share (initiator : Bool) (k : String) (l : List String) :
    (resourceShareHeader initiator (.share k l)).value = "media-sharing" ∧
    pv "sharing-key" k ∈ (resourceShareHeader initiator (.share k l)).params := by
  simp [resourceShareHeader]

/-- When priority sharing stops being allowed the served user is told "not-allowed". -/
@[req "REQ-24229-5.7.1.23.3-002"]
theorem priorityShare_not_allowed (m : Msg) :
    hdr "Priority-Share" "not-allowed" ∈ (priorityShare true false true m).headers := by
  simp [priorityShare, Msg.add]

/-- A load control subscription is a SUBSCRIBE request for the load-control event package. -/
@[req "REQ-24229-5.7.1.19.1-002"]
theorem load_control_event (target : String) (expires : Nat) :
    (asLoadControlSubscribe target expires).start = .request "SUBSCRIBE" target ∧
      hdr "Event" "load-control" ∈ (asLoadControlSubscribe target expires).headers :=
  ⟨rfl, by simp [asLoadControlSubscribe]⟩

/-- The S-CSCF subscribes to the load-control event package in the same way. -/
@[req "REQ-24229-5.4.2.1A-002"]
def scscfLoadControlSubscription (target : String) (expires : Nat) : Msg :=
  asLoadControlSubscribe target expires

/-- A new sharing key is carried in the Resource-Share header field. -/
@[req "REQ-24229-5.7.1.20.3.1-010"]
theorem chooseSharing_new_in_header (initiator : Bool) (f : String) (l : List String) :
    pv "sharing-key" f ∈
      (resourceShareHeader initiator (chooseSharing true none f l)).params := by
  simp [chooseSharing, resourceShareHeader]

end FiveGLean.TS24229
