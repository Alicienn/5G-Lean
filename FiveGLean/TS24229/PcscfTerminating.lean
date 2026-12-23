/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.PcscfOriginating

/-!
# TS 24.229 clause 5.2.6.4: UE-terminated requests at the P-CSCF

Restoration checks, early media authorisation, the Via and Record-Route lists saved for a
request destined to the UE, and the verification and rewriting of the responses.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## General for all requests and responses (clauses 5.2.6.4.1 and 5.2.6.4.2) -/

/-- What the P-CSCF does with an incoming request for a UE it may not know. -/
inductive Incoming where
  | proceed
  /-- Reject with 404, after starting PCRF based restoration when `restore` is an IMSI. -/
  | notFound (restore : Option String)
  deriving DecidableEq, Repr

/-- PCRF based and HSS based P-CSCF restoration (TS 23.380). -/
@[req "REQ-24229-5.2.6.4.1-002" "REQ-24229-5.2.6.4.1-003" "REQ-24229-5.2.6.4.1-004"
  "REQ-24229-5.2.6.4.1-006"]
def incoming (pcrf hss bound : Bool) (restorationInfo : Option String) : Incoming :=
  match restorationInfo with
  | some imsi =>
    if bound then .proceed
    else if pcrf then .notFound (some imsi)
    else if hss then .notFound none
    else .proceed
  | none => if hss && !bound then .notFound none else .proceed

@[req "REQ-24229-5.2.6.4.1-005"]
def removeRestorationInfo (pcrf : Bool) (m : Msg) : Msg :=
  if pcrf then m.remove "Restoration-Info" else m

/-- Requests marked "logme" may be logged, and the marking of a dialog follows the start and
stop triggers as for requests from the UE. -/
@[req "REQ-24229-5.2.6.4.2-001"]
def terminatingLogging (inProgress startTrigger stopTrigger : Bool) : Bool :=
  logging inProgress startTrigger stopTrigger

/-- Without authorisation, no media flows before the 200 (OK) to the initial INVITE. -/
@[req "REQ-24229-5.2.6.4.1-007" "REQ-24229-5.2.6.4.2-003"]
def mediaAllowed (earlyMediaAuthorised finalOk : Bool) : Bool :=
  earlyMediaAuthorised || finalOk

/-- P-Early-Media of the terminating UE: without authorisation removed or set to
"inactive"; with it, kept in an UPDATE and in a 18x. -/
@[req "REQ-24229-5.2.6.4.1-008" "REQ-24229-5.2.6.4.1-009" "REQ-24229-5.2.6.4.2-004"
  "REQ-24229-5.2.6.4.2-005"]
def earlyMediaFromUe (authorised setInactive : Bool) (value : Option String) :
    Option String :=
  if authorised then value
  else if setInactive then value.map fun _ => "inactive"
  else none

theorem earlyMedia_unauthorised_not_active (b : Bool) (v : Option String) :
    earlyMediaFromUe false b v = none ∨ earlyMediaFromUe false b v = some "inactive" := by
  cases b <;> cases v <;> simp [earlyMediaFromUe]

/-! ## Requests to the UE (clauses 5.2.6.4.3, 5.2.6.4.5, 5.2.6.4.7, 5.2.6.4.9) -/

/-- What the P-CSCF saves from a request destined to the UE. -/
structure TerminatingDialog where
  via : List String
  recordRoute : List String
  route : List String
  calledParty : Option String := none
  icid : Option String := none
  origIoi : Option String := none
  feIdentifier : Option String := none
  chargingAddresses : List String := []
  contact : Option String := none
  cseq : Option Nat := none
  /-- Flow token and "ob" of the Route entry that led here. -/
  flow : Option String := none
  deriving DecidableEq, Repr

/-- A lost signalling bearer rejects the request with 500. -/
def bearerLost (lost : Bool) : Option Nat := if lost then some 500 else none

/-- The port in the own Via and Record-Route entries: the protected server port with a
security association or TLS session, else an unprotected one. -/
def ueSidePort (protectedPort : Option Nat) (plainPort : Nat) : Nat :=
  protectedPort.getD plainPort

/-- Initial or stand-alone request: the Record-Route list becomes the Route list, the P-CSCF
puts its own entries first, and charging data and P-Called-Party-ID are stored. -/
def storeRequest (own via : String) (localPolicyFe : Bool) (req : Msg) : TerminatingDialog :=
  { via := via :: req.values "Via",
    recordRoute := own :: req.values "Record-Route",
    route := req.values "Record-Route",
    calledParty := (req.header? "P-Called-Party-ID").map (·.value),
    icid := (req.header? "P-Charging-Vector").bind (·.paramValue? "icid-value"),
    origIoi := (req.header? "P-Charging-Vector").bind (·.paramValue? "orig-ioi"),
    feIdentifier := if localPolicyFe then
      (req.header? "P-Charging-Vector").bind (·.paramValue? "fe-identifier") else none,
    chargingAddresses := req.values "P-Charging-Function-Addresses",
    contact := (req.header? "Contact").map (·.value) }

/-- A UE that always exchanges private network traffic with this source gets the request
without P-Private-Network-Indication. -/
def removePrivateNetwork (alwaysPrivate : Bool) (m : Msg) : Msg :=
  if alwaysPrivate then m.remove "P-Private-Network-Indication" else m

/-- A static mode network is reached over a TLS session, set up first when there is none. -/
@[req "REQ-24229-5.2.6.4.3-002" "REQ-24229-5.2.6.4.7-002"]
def needsTlsSetup (staticMode associationExists : Bool) : Bool :=
  staticMode && !associationExists

/-- A target refresh request: own entries on top of Via and Record-Route with the port of
the association, and the saved Contact, CSeq and "orig-ioi" replaced. -/
@[req "REQ-24229-5.2.6.4.5-002" "REQ-24229-5.2.6.4.5-003"]
def refreshDialog (own via : String) (cseq : Nat) (req : Msg) (d : TerminatingDialog) :
    TerminatingDialog :=
  { d with
    via := via :: req.values "Via",
    recordRoute := own :: req.values "Record-Route",
    contact := ((req.header? "Contact").map (·.value)).or d.contact,
    cseq := some cseq,
    origIoi := ((req.header? "P-Charging-Vector").bind (·.paramValue? "orig-ioi")).or
      d.origIoi }

/-- Any other request of the dialog only adds the own Via entry and updates CSeq and
"orig-ioi". -/
@[req "REQ-24229-5.2.6.4.9-002" "REQ-24229-5.2.6.4.9-003"]
def subsequentToUe (via : String) (cseq : Nat) (req : Msg) (d : TerminatingDialog) :
    TerminatingDialog :=
  { d with
    via := via :: req.values "Via", cseq := some cseq,
    origIoi := ((req.header? "P-Charging-Vector").bind (·.paramValue? "orig-ioi")).or
      d.origIoi }

/-! ## Responses of the UE -/

/-- What becomes of a response. -/
inductive ResponseCheck where
  | forward (values : List String)
  | discard
  deriving DecidableEq, Repr

/-- The Via list must be the saved one, value by value; else the response is discarded or the
list is replaced by the saved one. -/
@[req "REQ-24229-5.2.6.4.4-022" "REQ-24229-5.2.6.4.4-023" "REQ-24229-5.2.6.4.4-024"
  "REQ-24229-5.2.6.4.4-025"]
def checkVia (saved got : List String) (discardOnFailure : Bool) : ResponseCheck :=
  if got = saved then .forward got
  else if discardOnFailure then .discard
  else .forward saved

@[req "REQ-24229-5.2.6.4.4-026" "REQ-24229-5.2.6.4.6-002"]
theorem checkVia_forward (s g l : List String) (b : Bool) (h : checkVia s g b = .forward l) :
    l = s := by
  unfold checkVia at h
  split at h
  · rename_i hg
    cases h
    exact hg
  · split at h
    · cases h
    · cases h; rfl

@[req "REQ-24229-5.2.6.4.6-016" "REQ-24229-5.2.6.4.6-017" "REQ-24229-5.2.6.4.6-018"
  "REQ-24229-5.2.6.4.6-014"]
def checkViaOther (saved got : List String) (discardOnFailure : Bool) : ResponseCheck :=
  checkVia saved got discardOnFailure

@[req "REQ-24229-5.2.6.4.8-002" "REQ-24229-5.2.6.4.8-003" "REQ-24229-5.2.6.4.8-004"
  "REQ-24229-5.2.6.4.8-005"]
def checkViaStandalone (saved got : List String) (discardOnFailure : Bool) : ResponseCheck :=
  checkVia saved got discardOnFailure

@[req "REQ-24229-5.2.6.4.10-002" "REQ-24229-5.2.6.4.10-003" "REQ-24229-5.2.6.4.10-004"
  "REQ-24229-5.2.6.4.10-005"]
def checkViaSubsequent (saved got : List String) (discardOnFailure : Bool) : ResponseCheck :=
  checkVia saved got discardOnFailure

@[req "REQ-24229-5.2.6.4.10-006"]
theorem checkViaSubsequent_forward (s g l : List String) (b : Bool)
    (h : checkViaSubsequent s g b = .forward l) : l = s :=
  checkVia_forward s g l b h

/-- The Record-Route list of the request must appear in order in that of the response; else
discard it, or restore the list of the request with the own entry first. -/
@[req "REQ-24229-5.2.6.4.4-005" "REQ-24229-5.2.6.4.4-006" "REQ-24229-5.2.6.4.4-007"]
def checkRecordRoute (request : List String) (own : String) (response : List String)
    (discardOnFailure : Bool) : ResponseCheck :=
  if request.isSublist response then .forward response
  else if discardOnFailure then .discard
  else .forward (own :: request)

/-- A response that fails the check is never forwarded unchanged. -/
@[req "REQ-24229-5.2.6.4.4-008"]
theorem checkRecordRoute_failure (q r : List String) (o : String) (b : Bool)
    (h : q.isSublist r = false) :
    checkRecordRoute q o r b = if b then .discard else .forward (o :: q) := by
  simp [checkRecordRoute, h]

/-- An own Record-Route entry: a FQDN or IP address with the port awaiting requests, without
"comp", with the flow token and "ob" of the Route entry of the request. -/
structure RouteEntry where
  host : String
  port : Nat
  token : Option String := none
  params : List Param := []
  deriving DecidableEq, Repr

@[req "REQ-24229-5.2.6.4.4-013" "REQ-24229-5.2.6.4.4-014" "REQ-24229-5.2.6.4.4-010"
  "REQ-24229-5.2.6.4.4-011"]
def rewriteEntry (host : String) (port : Nat) (flow : Option String) (e : RouteEntry) :
    RouteEntry :=
  { host := host, port := port, token := flow.or e.token,
    params := e.params.filter (·.name != "comp") }

/-- The host of the rewritten entry: the FQDN of the P-CSCF only if it resolves to its IP
address, else that IP address. -/
@[req "REQ-24229-5.2.6.4.4-015" "REQ-24229-5.2.6.4.4-016" "REQ-24229-5.2.6.4.4-017"]
def recordRouteHost (resolve : String → Option String) (fqdn : Option String)
    (ip : String) : String :=
  match fqdn with
  | some f => if resolve f == some ip then f else ip
  | none => ip

@[req "REQ-24229-5.2.6.4.4-018"]
theorem rewriteEntry_no_comp (h : String) (p : Nat) (f : Option String) (e : RouteEntry) :
    (rewriteEntry h p f e).params.all (·.name != "comp") = true ∧
      (rewriteEntry h p f e).host = h ∧ (rewriteEntry h p f e).port = p := by
  refine ⟨?_, rfl, rfl⟩
  simp [rewriteEntry, List.all_eq_true]

/-- The rewritten entry names the host given, a FQDN or an IP address of the P-CSCF. -/
theorem rewriteEntry_flow (h : String) (p : Nat) (f : String) (e : RouteEntry) :
    (rewriteEntry h p (some f) e).token = some f := rfl

/-- The charging vector of a response: the icid of the request (or of the initial request of
the dialog), the received "orig-ioi", a type 1 "term-ioi", and stored "fe-identifier" data
with the own "fe-addr". -/
@[req "REQ-24229-5.2.6.4.4-027" "REQ-24229-5.2.6.4.4-028" "REQ-24229-5.2.6.4.4-029"
  "REQ-24229-5.2.6.4.6-011"]
def responseVector (d : TerminatingDialog) (network : String) (feAddr : Option String) :
    Header :=
  { name := "P-Charging-Vector", value := "",
    params := (d.icid.map (pv "icid-value")).toList ++ (d.origIoi.map (pv "orig-ioi")).toList ++
      [pv "term-ioi" ("Type 1" ++ network)] ++ (d.feIdentifier.map (pv "fe-identifier")).toList ++
      (if d.feIdentifier.isSome then (feAddr.map (pv "fe-addr")).toList else []) }

@[req "REQ-24229-5.2.6.4.6-019" "REQ-24229-5.2.6.4.6-020" "REQ-24229-5.2.6.4.6-021"
  "REQ-24229-5.2.6.4.6-010"]
def dialogResponseChargingVector (d : TerminatingDialog) (network : String) : Header :=
  responseVector d network none

@[req "REQ-24229-5.2.6.4.10-007" "REQ-24229-5.2.6.4.10-008" "REQ-24229-5.2.6.4.10-009"]
def subsequentResponseVector (d : TerminatingDialog) (network : String) : Header :=
  responseVector d network none

/-- A response to a request in a dialog with a wrong Via list is discarded or repaired. -/
@[req "REQ-24229-5.2.6.4.6-004" "REQ-24229-5.2.6.4.6-005" "REQ-24229-5.2.6.4.4-003"
  "REQ-24229-5.2.6.4.4-004"]
theorem checkVia_failure (s g : List String) (b : Bool) (h : g ≠ s) :
    checkVia s g b = if b then .discard else .forward s := by
  simp [checkVia, h]

/-- The charging vector of a response in a dialog carries a type 1 "term-ioi". -/
@[req "REQ-24229-5.2.6.4.6-012"]
theorem responseVector_term (d : TerminatingDialog) (n : String) :
    pv "term-ioi" ("Type 1" ++ n) ∈ (dialogResponseChargingVector d n).params := by
  simp [dialogResponseChargingVector, responseVector]

/-- The originator of a response is the P-Called-Party-ID saved from the request, unless the
UE is a privileged sender, which keeps its own P-Asserted-Identity. -/
def assertResponder (privileged : Bool) (d : TerminatingDialog) (displayName : Option String)
    (m : Msg) : Msg :=
  let m := m.remove "P-Preferred-Identity"
  if privileged then m
  else
    let m := m.remove "P-Asserted-Identity"
    match d.calledParty with
    | some c => m.add [hdr "P-Asserted-Identity" (match displayName with
        | some n => n ++ " <" ++ c ++ ">"
        | none => c)]
    | none => m

/-- A 1xx or 2xx to a target refresh request: the saved Contact follows the response, and a
GRUU in it is saved. -/
@[req "REQ-24229-5.2.6.4.6-007"]
def onRefreshResponse (d : TerminatingDialog) (resp : Msg) : TerminatingDialog :=
  { d with contact := ((resp.header? "Contact").map (·.value)).or d.contact }

/-- Feature-Caps inserted in the initial request are inserted again in the response. -/
@[req "REQ-24229-5.2.6.4.6-009"]
def echoFeatureCaps (inserted : List Header) (resp : Msg) : Msg := resp.add inserted

#guard incoming true false false (some "imsi") = .notFound (some "imsi")
#guard incoming false true true none = .proceed
#guard checkVia ["a"] ["b"] false = .forward ["a"]
#guard checkRecordRoute ["a"] "me" ["me", "a"] true = .forward ["me", "a"]

/-! ## The P-CSCF entry in Record-Route and Via -/

/-- The host of the P-CSCF entry: the FQDN that resolves to the address of the security
association or TLS session, or that address itself. -/
inductive PcscfHost where
  | fqdn (name : String)
  | address (ip : String)
  deriving DecidableEq, Repr

def PcscfHost.text : PcscfHost → String
  | .fqdn n => n
  | .address a => a

/-- Host and port of the entry: the protected server port when an association or TLS session
exists, otherwise the unprotected server port. -/
def pcscfSentBy (host : PcscfHost) (protectedServer : Option Nat) (unprotected : Nat) :
    String := host.text ++ ":" ++ toString (ueSidePort protectedServer unprotected)

/-- The Record-Route list of the request is what is saved as the Route list. -/
@[req "REQ-24229-5.2.6.4.3-004"]
theorem storeRequest_route (own via : String) (fe : Bool) (req : Msg) :
    (storeRequest own via fe req).route = req.values "Record-Route" := rfl

@[req "REQ-24229-5.2.6.4.3-005" "REQ-24229-5.2.6.4.3-006"]
theorem pcscfRecordRoute_protected (h : PcscfHost) (p u : Nat) (via : String) (fe : Bool)
    (req : Msg) :
    (storeRequest ("sip:" ++ pcscfSentBy h (some p) u) via fe req).recordRoute.head? =
      some ("sip:" ++ h.text ++ ":" ++ toString p) := by
  simp [storeRequest, pcscfSentBy, ueSidePort, String.append_assoc]

@[req "REQ-24229-5.2.6.4.3-007" "REQ-24229-5.2.6.4.3-008" "REQ-24229-5.2.6.4.7-004"
  "REQ-24229-5.2.6.4.7-005"]
theorem pcscfVia_protected (h : PcscfHost) (p u : Nat) (own : String) (fe : Bool)
    (req : Msg) :
    (storeRequest own (pcscfSentBy h (some p) u) fe req).via.head? =
      some (h.text ++ ":" ++ toString p) := rfl

/-! ## Own entry and "orig-ioi" of target refresh, stand-alone and subsequent requests -/

@[req "REQ-24229-5.2.6.4.5-004" "REQ-24229-5.2.6.4.5-005"]
theorem refreshDialog_entry (h : PcscfHost) (p u : Nat) (via : String) (cseq : Nat)
    (req : Msg) (d : TerminatingDialog) :
    (refreshDialog ("sip:" ++ pcscfSentBy h (some p) u) via cseq req d).recordRoute.head? =
      some ("sip:" ++ h.text ++ ":" ++ toString p) := by
  simp [refreshDialog, pcscfSentBy, ueSidePort, String.append_assoc]

@[req "REQ-24229-5.2.6.4.5-006"]
theorem refreshDialog_origIoi (own via o : String) (cseq : Nat) (req : Msg)
    (d : TerminatingDialog)
    (h : (req.header? "P-Charging-Vector").bind (·.paramValue? "orig-ioi") = some o) :
    (refreshDialog own via cseq req d).origIoi = some o := by
  simp [refreshDialog, h]

theorem standaloneRequest_entry (h : PcscfHost) (p u : Nat) (via : String) (fe : Bool)
    (req : Msg) :
    (storeRequest ("sip:" ++ pcscfSentBy h (some p) u) via fe req).recordRoute.head? =
      some ("sip:" ++ h.text ++ ":" ++ toString p) :=
  pcscfRecordRoute_protected h p u via fe req

@[req "REQ-24229-5.2.6.4.9-004"]
theorem subsequentToUe_origIoi (via o : String) (cseq : Nat) (req : Msg)
    (d : TerminatingDialog)
    (h : (req.header? "P-Charging-Vector").bind (·.paramValue? "orig-ioi") = some o) :
    (subsequentToUe via cseq req d).origIoi = some o := by
  simp [subsequentToUe, h]

/-- A wrong Via list in a response is replaced by the one of the request. -/
@[req "REQ-24229-5.2.6.4.6-006" "REQ-24229-5.2.6.4.8-006"]
theorem checkVia_replaces (saved got : List String) (h : got ≠ saved) :
    checkVia saved got false = .forward saved := by
  simp [checkVia, h]

/-- A failed Via verification leads to discarding the response or to forwarding it with the
saved values. -/
@[req "REQ-24229-5.2.6.4.4-002"]
theorem checkVia_failure_either (s g : List String) (b : Bool) (h : g ≠ s) :
    checkVia s g b = .discard ∨ checkVia s g b = .forward s := by
  cases b <;> simp [checkVia, h]

/-- The Via header field values are compared one by one. -/
@[req "REQ-24229-5.2.6.4.6-003" "REQ-24229-5.2.6.4.6-015"]
theorem checkVia_per_value (s g : List String) (b : Bool) :
    ((∀ i : Nat, g[i]? = s[i]?) → checkVia s g b = .forward g) ∧
      ((∃ i : Nat, g[i]? ≠ s[i]?) → checkVia s g b = if b then .discard else .forward s) := by
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => checkVia_failure s g b fun e => hi (by rw [e])⟩
  simp [checkVia, List.ext_getElem? h]

end FiveGLean.TS24229
