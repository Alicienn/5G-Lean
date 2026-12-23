/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.PcscfGeneral

/-!
# TS 24.229 clauses 5.2.12 to 5.2.14: resource sharing, priority sharing and access update

The MESSAGE request by which the P-CSCF tells the S-CSCF (or the holder of the in-call access
update URI) that the UE changed access or PLMN.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- Resource sharing and priority sharing follow the access technology annexes. -/
def sharingByAnnex (supported : Bool) : Option String :=
  if supported then some "access technology specific annex" else none

/-- What the MESSAGE request is built from. -/
structure AccessUpdate where
  requestUri : String
  pcscfFqdn : String
  defaultIdentity : String
  icid : String
  network : String
  accessInfo : String
  visitedNetwork : String
  handover : Option String := none
  route : Option String := none
  deriving DecidableEq, Repr

/-- The MESSAGE request. -/
@[req "REQ-24229-5.2.14-002" "REQ-24229-5.2.14-003" "REQ-24229-5.2.14-004"
  "REQ-24229-5.2.14-005"]
def accessUpdateMessage (a : AccessUpdate) : Msg :=
  { start := .request "MESSAGE" a.requestUri,
    headers := [hdr "From" a.pcscfFqdn, hdr "To" a.requestUri,
      hdr "P-Asserted-Identity" a.defaultIdentity,
      { name := "P-Charging-Vector", value := "",
        params := [pv "icid-value" a.icid, pv "orig-ioi" ("Type 1" ++ a.network)] },
      { name := "P-Access-Network-Info", value := a.accessInfo,
        params := [flag "network-provided"] },
      hdr "P-Visited-Network-ID" a.visitedNetwork] ++
      (a.handover.map (hdr "Handover-Info")).toList ++ (a.route.map (hdr "Route")).toList }

/-- "orig-ioi" is a type 1 value naming the sending network and there is no "term-ioi". -/
@[req "REQ-24229-5.2.14-007" "REQ-24229-5.2.14-008" "REQ-24229-5.2.14-019" "REQ-24229-5.2.14-018"]
theorem accessUpdate_ioi (a : AccessUpdate) :
    ((accessUpdateMessage a).header? "P-Charging-Vector").all
      (fun h => h.paramValue? "orig-ioi" == some ("Type 1" ++ a.network) &&
        !h.hasParam "term-ioi") = true := by
  simp [accessUpdateMessage, Msg.header?, hdr, pv, Header.paramValue?, Header.hasParam,
    Header.param?]

/-- A PLMN change needing another encryption is reported to the S-CSCF of the Service-Route,
with "authentication-needed" by configuration. -/
@[req "REQ-24229-5.2.14-001" "REQ-24229-5.2.14-010" "REQ-24229-5.2.14-011"]
def onPlmnChange (changed policyNeedsOther askAuthentication : Bool) (a : AccessUpdate) :
    Option Msg :=
  if changed && policyNeedsOther then
    some (accessUpdateMessage
      { a with handover := if askAuthentication then some "authentication-needed" else none })
  else none

/-- During a call, with the in-call access update capability: the MESSAGE goes to the stored
capability URI, through the S-CSCF with a Route when needed. -/
@[req "REQ-24229-5.2.14-012" "REQ-24229-5.2.14-013" "REQ-24229-5.2.14-014"
  "REQ-24229-5.2.14-015"]
def onInCallChange (inCall supported changed : Bool) (indicator : Option String)
    (serviceRoute : Option String) (viaScscf : Bool) (a : AccessUpdate) : Option Msg :=
  match indicator with
  | some uri =>
    if inCall && supported && changed then
      some (accessUpdateMessage
        { a with requestUri := uri, route := if viaScscf then serviceRoute else none })
    else none
  | none => none

theorem inCallChange_to_indicator (u : String) (r : Option String) (v : Bool)
    (a : AccessUpdate) :
    (onInCallChange true true true (some u) r v a).map (·.start) =
      some (.request "MESSAGE" u) := rfl

/-- After a re-authentication over unencrypted signalling, "handover-completed" is sent. -/
@[req "REQ-24229-5.2.14-022"]
def afterReauthentication (reauthenticated encrypted : Bool) (a : AccessUpdate) : Option Msg :=
  if reauthenticated && !encrypted then
    some (accessUpdateMessage { a with handover := some "handover-completed" })
  else none

/-- The access update carries network-provided access information. -/
@[req "REQ-24229-5.2.14-009" "REQ-24229-5.2.14-020"]
theorem accessUpdateMessage_access (a : AccessUpdate) :
    ({ name := "P-Access-Network-Info", value := a.accessInfo,
       params := [flag "network-provided"] } : Header) ∈ (accessUpdateMessage a).headers := by
  simp [accessUpdateMessage]

/-- The access update asserts the default identity and names the visited network. -/
@[req "REQ-24229-5.2.14-016" "REQ-24229-5.2.14-021"]
theorem accessUpdateMessage_identity (a : AccessUpdate) :
    hdr "P-Asserted-Identity" a.defaultIdentity ∈ (accessUpdateMessage a).headers ∧
    hdr "P-Visited-Network-ID" a.visitedNetwork ∈ (accessUpdateMessage a).headers := by
  simp [accessUpdateMessage]

end FiveGLean.TS24229
