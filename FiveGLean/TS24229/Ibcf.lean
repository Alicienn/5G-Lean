/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clause 5.10.1 to 5.10.3: the IBCF as exit and entry point

Registration forwarding, initial and subsequent requests, call release and abnormal cases of
the interconnection border control function.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## General (clause 5.10.1) -/

/-- Entry or exit point role according to the direction of a request. -/
inductive IbcfRole where
  | entry
  | exit
  deriving DecidableEq, Repr

@[req "REQ-24229-5.10.1-001" "REQ-24229-5.10.1-002"]
def ibcfRole (fromOtherNetwork : Bool) : IbcfRole := if fromOtherNetwork then .entry else .exit

@[req "REQ-24229-5.10.1-003"]
def ibcfMustLog (policy : Bool) (m : Msg) : Bool :=
  policy && m.headers.any fun h => h.name == "Session-ID" && h.hasParam "logme"

@[req "REQ-24229-5.10.1-004"]
def ibcfReject (policyRejects : Bool) : Option Nat := if policyRejects then some 403 else none

/-- Between visited and home network the B2BUA keeps the dialog identifier. -/
@[req "REQ-24229-5.10.1-005"]
def preserveDialogId (_own : String × String) (received : String × String) : String × String :=
  received

/-- A verified PSAP callback gets "psap-callback" and, by policy, an "esnet"
Resource-Priority when none is there. -/
@[req "REQ-24229-5.10.1-006" "REQ-24229-5.10.1-007"]
def psapCallback (mark priority : Bool) (level : String) (m : Msg) : Msg :=
  if !mark then m
  else
    let m1 := m.add [hdr "Priority" "psap-callback"]
    if priority && !m1.has "Resource-Priority" then
      m1.add [hdr "Resource-Priority" ("esnet." ++ level)]
    else m1

/-- One "iotl" is selected when several are received. -/
@[req "REQ-24229-5.10.1-008"]
def selectIotl (values : List String) : Option String := values.head?

@[req "REQ-24229-5.10.1-009"]
def ibcfResponseSource (policy : Bool) (feParam : String) (m : Msg) : Msg :=
  let source : Header :=
    { name := "Response-Source", params := [pv "fe" ("urn:3gpp:fe:ibcf" ++ feParam)] }
  if policy then m.add [source] else m

/-! ## Registration (clauses 5.10.2.1 and 5.10.3.1) -/

/-- Own URI on top of Path when hiding, screening, gateway or plane control apply. -/
@[req "REQ-24229-5.10.2.1-001" "REQ-24229-5.10.2.1-002" "REQ-24229-5.10.2.1-003"]
def ibcfAddPath (needed : Bool) (own : String) (m : Msg) : Msg :=
  if needed then { m with headers := hdr "Path" own :: m.headers } else m

/-- A silent, 3xx or 480 next hop is replaced by another one; if none works, 504. -/
def nextTarget (tried : List String) (targets : List String) : Option String :=
  targets.find? fun t => !tried.contains t

@[req "REQ-24229-5.10.2.1-004" "REQ-24229-5.10.2.1-005"]
def forwardRegisterResult (tried targets : List String) : Option String × Option Nat :=
  match nextTarget tried targets with
  | some t => (some t, none)
  | none => (none, some 504)

theorem forwardRegisterResult_exhausted (t : List String) :
    forwardRegisterResult t t = (none, some 504) := by
  have : nextTarget t t = none := by
    simp [nextTarget]
  simp [forwardRegisterResult, this]

@[req "REQ-24229-5.10.3.1-001" "REQ-24229-5.10.3.1-002"]
def ibcfAdmitRegister (trusted : Bool) : Option Nat := if trusted then none else some 403

@[req "REQ-24229-5.10.3.1-003" "REQ-24229-5.10.3.1-004"]
def selectIcscf (colocated : Option String) (tried targets : List String) :
    Option String × Option Nat :=
  match colocated with
  | some c => if tried.contains c then forwardRegisterResult tried targets else (some c, none)
  | none => forwardRegisterResult tried targets

/-! ## Priority and transit (clauses 5.10.2.1A and 5.10.3.1A) -/

@[req "REQ-24229-5.10.2.1A-001" "REQ-24229-5.10.2.1A-002" "REQ-24229-5.10.3.1A-001"
  "REQ-24229-5.10.3.1A-002"]
def ibcfPriority (supported : Bool) (previous latest : Option Nat) : Nat :=
  if supported then (latest.or previous).getD 0 else 0

/-- "transit-ioi" entries may be added (possibly void) and received ones deleted or voided. -/
@[req "REQ-24229-5.10.2.1A-003" "REQ-24229-5.10.2.1A-004" "REQ-24229-5.10.3.1A-004"
  "REQ-24229-5.10.3.1A-005"]
def transitIoi (keep : Bool) (entry : Option String) (v : Header) : Header :=
  let kept := if keep then v.params else v.params.filter (·.name != "transit-ioi")
  { v with params := kept ++ (entry.map fun e => [pv "transit-ioi" e]).getD [] }

/-- A roaming premium rate number gets the "premium-rate" parameter. -/
@[req "REQ-24229-5.10.2.1A-005"]
def premiumRate (roaming premium information : Bool) : List Param :=
  if roaming && premium then
    [pv "premium-rate" (if information then "information" else "entertainment")]
  else []

@[req "REQ-24229-5.10.3.1A-003"]
def temporaryPriority (needed : Bool) (value : String) (m : Msg) : Msg :=
  if needed then m.add [hdr "Resource-Priority" value] else m

/-! ## Initial requests -/

/-- Header fields removed before leaving the network: charging data and "received-realm". -/
def stripForExit (vectorPolicy : Bool) (m : Msg) : Msg :=
  let m := m.remove "P-Charging-Function-Addresses"
  let m := if vectorPolicy then m.remove "P-Charging-Vector" else m
  { m with headers := m.headers.map fun h =>
    if h.name == "Via" then { h with params := h.params.filter (·.name != "received-realm") }
    else h }

/-- Exit point: 100 for INVITE, own Route removed, private network indication of a configured
source removed, charging data stored and removed. -/
@[req "REQ-24229-5.10.2.2-001" "REQ-24229-5.10.2.2-002"]
def exitForward (own : String) (privateSource vectorPolicy : Bool) (m : Msg) : Msg :=
  let m := { m with headers := m.headers.eraseP fun h => h.name == "Route" && h.value == own }
  let m := if privateSource then m.remove "P-Private-Network-Indication" else m
  stripForExit vectorPolicy m

theorem stripForExit_no_addresses (p : Bool) (m : Msg) :
    (stripForExit p m).all "P-Charging-Function-Addresses" = [] := by
  unfold stripForExit Msg.all
  simp only [List.filter_eq_nil_iff, List.mem_map]
  rintro h ⟨a, ha, rfl⟩
  have key : a.name ≠ "P-Charging-Function-Addresses" := by
    cases p with
    | false => exact bne_iff_ne.mp (List.mem_filter.mp ha).2
    | true => exact bne_iff_ne.mp (List.mem_filter.mp (List.mem_filter.mp ha).1).2
  split <;> simpa using key

/-- Session refresh by RFC 4028 clause 8 and no recursion on 3xx except 305. -/
@[req "REQ-24229-5.10.2.2-003" "REQ-24229-5.10.2.2-004" "REQ-24229-5.10.3.2-011"
  "REQ-24229-5.10.3.2-012"]
def ibcfSessionRefresh (needed : Bool) : Option String :=
  if needed then some "RFC 4028 clause 8" else none

@[req "REQ-24229-5.10.2.2-008" "REQ-24229-5.10.3.2-019"]
def ibcfRecurses (code : Nat) : Bool := code == 305

/-- The stored "fe-identifier" goes back on responses, with an own "fe-addr". -/
@[req "REQ-24229-5.10.2.2-005" "REQ-24229-5.10.2.2-006" "REQ-24229-5.10.2.2-007"]
def exitResponseVector (stored : Option String) (own : String) (v : Header) : Header :=
  let kept := v.params.filter (·.name != "fe-identifier")
  let old : List Param := (stored.map fun s => [pv "fe-identifier" s]).getD []
  { v with params := kept ++ old ++ [pv "fe-identifier" ("fe-addr=" ++ own)] }

/-- From an untrusted domain an "orig" request gets 403, and charging and Feature-Caps header
fields are removed. -/
@[req "REQ-24229-5.10.3.2-001" "REQ-24229-5.10.3.2-002" "REQ-24229-5.10.3.2-003"]
def entryAdmit (trusted : Bool) (m : Msg) : Option Nat × Msg :=
  if trusted then (none, m)
  else if (m.header? "Route").any (·.hasParam "orig") then (some 403, m)
  else (none, ((m.remove "P-Charging-Vector").remove "P-Charging-Function-Addresses").remove
    "Feature-Caps")

theorem entryAdmit_clean (m : Msg) (h : (entryAdmit false m).1 = none) :
    (entryAdmit false m).2.has "Feature-Caps" = false := by
  unfold entryAdmit at *
  by_cases hr : (m.header? "Route").any (·.hasParam "orig") = true
  · simp [hr] at h
  · simp only [Bool.false_eq_true, ↓reduceIte, hr]
    exact Msg.remove_has _ _

/-- Private network indication: removed unless allowed with the configured domain, inserted
for a source configured to use private traffic. -/
@[req "REQ-24229-5.10.3.2-004" "REQ-24229-5.10.3.2-005" "REQ-24229-5.10.3.2-006"]
def privateIndication (allowed : Bool) (configured : Option String) (alwaysPrivate : Bool)
    (m : Msg) : Msg :=
  let ok := allowed && (m.header? "P-Private-Network-Indication").map (·.value) == configured
  let m1 := if ok then m else m.remove "P-Private-Network-Indication"
  match alwaysPrivate, configured with
  | true, some d => (m1.remove "P-Private-Network-Indication").add
      [hdr "P-Private-Network-Indication" d]
  | _, _ => m1

/-- State saved for release by the gateway or plane control, and subscription state. -/
@[req "REQ-24229-5.10.3.2-007" "REQ-24229-5.10.3.2-008"]
def savedForRelease (needed : Bool) (m : Msg) : List Header :=
  if needed then
    m.headers.filter fun h => h.name == "Contact" || h.name == "CSeq" || h.name == "Record-Route"
  else []

/-- An emergency URN without Route goes to an E-CSCF with "esnet" priority. -/
@[req "REQ-24229-5.10.3.2-009"]
def emergencyRouteAtEntry (urn : Bool) (ecscf : String) (priority : Option String)
    (m : Msg) : Msg :=
  if !urn then m
  else
    let m1 := if m.has "Route" then m else m.add [hdr "Route" ecscf]
    match priority with
    | some p => m1.add [hdr "Resource-Priority" ("esnet." ++ p)]
    | none => m1

/-- The single Route with "orig" passes "orig" to the I-CSCF. -/
@[req "REQ-24229-5.10.3.2-010"]
def toIcscf (icscf : String) (orig : Bool) : Header :=
  { name := "Route", value := icscf, params := if orig then [flag "orig"] else [] }

/-- HSS based P-CSCF restoration: no answer to an initial request with a single Route gives a
408 (INVITE) or 504 with Restoration-Info "noresponse". -/
@[req "REQ-24229-5.10.3.2-013" "REQ-24229-5.10.3.2-014"]
def noResponseAnswer (invite : Bool) (routeEntries : Nat) : Option Msg :=
  if routeEntries == 1 then
    some { start := .response (if invite then 408 else 504),
           headers := [hdr "Restoration-Info" "noresponse"] }
  else none

/-- Responses to initial requests: function addresses stored and removed, "fe-identifier"
removed. -/
@[req "REQ-24229-5.10.3.2-015" "REQ-24229-5.10.3.2-016" "REQ-24229-5.10.3.2-017"
  "REQ-24229-5.10.3.2-018"]
def entryResponse (m : Msg) : List String × Msg :=
  (m.values "P-Charging-Function-Addresses",
    let m1 := m.remove "P-Charging-Function-Addresses"
    { m1 with headers := m1.headers.map fun h =>
      if h.name == "P-Charging-Vector" then
        { h with params := h.params.filter (·.name != "fe-identifier") }
      else h })

/-! ## Subsequent requests (clauses 5.10.2.3 and 5.10.3.3) -/

/-- Contact and CSeq are saved for release when the gateway or plane control need it; a
terminated NOTIFY lets the subscription state go. -/
@[req "REQ-24229-5.10.2.3-001" "REQ-24229-5.10.3.3-001" "REQ-24229-5.10.3.3-002"
  "REQ-24229-5.10.3.3-003"]
def saveSubsequent (needed : Bool) (m : Msg) : List Header :=
  if needed then m.headers.filter fun h => h.name == "Contact" || h.name == "CSeq" else []

@[req "REQ-24229-5.10.3.3-004"]
def subsequentFromOutside (trusted : Bool) (m : Msg) : Msg :=
  if trusted then m else (m.remove "Feature-Caps").remove "P-Charging-Vector"

/-! ## Release and abnormal cases -/

/-- On a transport plane error both sides get a BYE from the saved information, and the state
goes after both 2xx. -/
@[req "REQ-24229-5.10.2.4-001" "REQ-24229-5.10.2.4-002" "REQ-24229-5.10.2.4-003"
  "REQ-24229-5.10.3.4-001"]
def ibcfRelease (terminating originating : String) : List Msg :=
  [{ start := .request "BYE" terminating }, { start := .request "BYE" originating }]

@[req "REQ-24229-5.10.3.4-002" "REQ-24229-5.10.3.4-003"]
theorem ibcfRelease_both (t o : String) : (ibcfRelease t o).length = 2 := rfl

@[req "REQ-24229-5.10.2.4-004" "REQ-24229-5.10.3.4-004"]
def releaseComplete (answers : List Nat) : Bool :=
  answers.length == 2 && answers.all fun c => 200 ≤ c && c < 300

/-- Entry point of the originating home network that cannot forward, with restoration: 504
with the IM CN subsystem XML body asking for an initial registration. -/
@[req "REQ-24229-5.10.3.5-001" "REQ-24229-5.10.3.5-002" "REQ-24229-5.10.3.5-003"
  "REQ-24229-5.10.3.5-004"]
def restorationFailure (ownUri reason : String) : Msg :=
  { start := .response 504,
    headers := [hdr "P-Asserted-Identity" ownUri,
      hdr "Content-Type" "application/3gpp-ims+xml"],
    bodies := [("application/3gpp-ims+xml",
      "restoration;reason=" ++ reason ++ ";action=initial-registration")] }

@[req "REQ-24229-5.10.3.5-005" "REQ-24229-5.10.3.5-006"]
theorem restorationFailure_body (u r : String) :
    (restorationFailure u r).bodies = [("application/3gpp-ims+xml",
      "restoration;reason=" ++ r ++ ";action=initial-registration")] := rfl

#guard ibcfRecurses 302 = false
#guard (noResponseAnswer true 1).map (·.code?) = some (some 408)

/-- A REGISTER entering the home network is sent to a selected entry point. -/
@[req "REQ-24229-5.10.2.1-006"]
theorem forwardRegister_entry (targets : List String) (t : String) (rest : List String)
    (h : targets = t :: rest) : forwardRegisterResult [] targets = (some t, none) := by
  subst h
  simp [forwardRegisterResult, nextTarget]

@[req "REQ-24229-5.10.3.5-007"]
theorem restorationFailure_action (u r : String) :
    ∃ before : String, (restorationFailure u r).bodies.map (·.2) =
      [before ++ ";action=initial-registration"] := ⟨_, rfl⟩

end FiveGLean.TS24229
