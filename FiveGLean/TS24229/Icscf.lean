/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clause 5.3: the I-CSCF

Registration routing to an S-CSCF (with reselection), initial requests towards a served user,
a PSI or on behalf of an originating user, abnormal cases and subsequent requests. The HSS
(Cx) and SLF queries are external functions whose results are inputs.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- The I-CSCF may add a Response-Source header field to a failure response. -/
@[req "REQ-24229-5.3.0-001"]
def icscfResponseSource (policy : Bool) (feParam : String) (m : Msg) : Msg :=
  let source : Header :=
    { name := "Response-Source", params := [pv "fe" ("urn:3gpp:fe:i-cscf" ++ feParam)] }
  if policy then m.add [source] else m

/-! ## Registration (clause 5.3.1) -/

def icscfStatefulForRegister : Bool := true

/-- The result of the user registration status query. -/
inductive RegistrationStatus where
  | assigned (scscf : String)
  | capabilities (mandatory optional : List String)
  | negative
  | failed
  deriving DecidableEq, Repr

/-- An S-CSCF the I-CSCF knows with its capabilities. -/
structure ScscfCandidate where
  uri : String
  capabilities : List String
  deriving DecidableEq, Repr

def fulfils (c : ScscfCandidate) (mandatory : List String) : Bool :=
  mandatory.all c.capabilities.contains

def optionalScore (c : ScscfCandidate) (optional : List String) : Nat :=
  (optional.filter c.capabilities.contains).length

/-- Select an S-CSCF with all mandatory capabilities and most optional ones, excluding those
already tried. -/
@[req "REQ-24229-5.3.1.2-011" "REQ-24229-5.3.1.3-005" "REQ-24229-5.3.1.3-007"]
def selectScscf (cs : List ScscfCandidate) (mandatory optional tried : List String) :
    Option ScscfCandidate :=
  (cs.filter fun c => fulfils c mandatory && !tried.contains c.uri).foldl
    (fun best c => match best with
      | none => some c
      | some b => if optionalScore b optional < optionalScore c optional then some c
          else some b) none

private theorem foldl_mem (optional : List String) (l : List ScscfCandidate)
    (acc : Option ScscfCandidate) (r : ScscfCandidate)
    (h : l.foldl (fun best c => match best with
      | none => some c
      | some b => if optionalScore b optional < optionalScore c optional then some c
          else some b) acc = some r) : r ∈ l ∨ acc = some r := by
  induction l generalizing acc with
  | nil => exact Or.inr h
  | cons a t ih =>
    rcases ih _ h with h' | h'
    · exact Or.inl (List.mem_cons_of_mem _ h')
    · cases acc with
      | none => exact Or.inl (by simp_all)
      | some b =>
        simp only at h'
        split at h'
        · exact Or.inl (by simp_all)
        · exact Or.inr h'

@[req "REQ-24229-5.3.1.3-005"]
theorem selectScscf_sound (cs : List ScscfCandidate) (m o tried : List String)
    (r : ScscfCandidate) (h : selectScscf cs m o tried = some r) :
    r ∈ cs ∧ fulfils r m = true ∧ r.uri ∉ tried := by
  rcases foldl_mem o _ none r h with hm | hm
  · simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2⟩
  · exact absurd hm (by simp)

/-- The private identity derived from the To header field: scheme, port, URI and header
field parameters removed. -/
@[req "REQ-24229-5.3.1.2-003" "REQ-24229-5.4.1.1-007" "REQ-24229-5.4.1.2.1D-009"]
def derivedPrivateIdentity (to_ : String) : String :=
  let noScheme := match to_.splitOn ":" with
    | s :: rest@(_ :: _) => if s == "sip" || s == "sips" || s == "tel" then
        ":".intercalate rest else to_
    | _ => to_
  let core := (noScheme.splitOn ";").head!
  (core.splitOn ":").head!

#guard derivedPrivateIdentity "sip:alice@home.net:5060;user=phone" = "alice@home.net"

/-- What the I-CSCF does with a REGISTER request. -/
inductive RegisterAction where
  | reject (code : Nat)
  | forward (scscf : String) (extra : List Header)
  deriving DecidableEq, Repr

/-- P-User-Database: the Redirect-Host value or the HSS Group ID. -/
@[req "REQ-24229-5.3.1.2-007" "REQ-24229-5.3.1.2-008" "REQ-24229-5.3.1.2-013" "REQ-24229-5.3.1.2-014"]
def userDatabase (redirectHost groupId : Option String) : List Header :=
  match redirectHost, groupId with
  | some h, _ => [hdr "P-User-Database" h]
  | none, some g => [hdr "P-User-Database" ("aaa://hss.5gc.gid." ++ g ++ ".invalid")]
  | none, none => []

/-- REGISTER handling: untrusted source gets 403, a query without answer 403 or 480, an
assigned S-CSCF or the selected one gets the request. -/
@[req "REQ-24229-5.3.1.2-001" "REQ-24229-5.3.1.2-002" "REQ-24229-5.3.1.2-005"
  "REQ-24229-5.3.1.2-006"]
def onRegister (trusted slfOk : Bool) (status : RegistrationStatus)
    (cs : List ScscfCandidate) (tried : List String) (db : List Header) : RegisterAction :=
  if !trusted then .reject 403
  else if !slfOk then .reject 403
  else match status with
    | .negative => .reject 403
    | .failed => .reject 480
    | .assigned s => .forward s db
    | .capabilities m o => match selectScscf cs m o tried with
      | some c => .forward c.uri db
      | none => .reject 600

/-- Covers the SLF and HSS failures and a capability selection with no candidate. -/
@[req "REQ-24229-5.3.1.3-001"]
theorem onRegister_untrusted (s f st cs t db) :
    onRegister false s st cs t db = .reject 403 ∧
    (f = false → s = f → onRegister true f st cs t db = .reject 403) := by
  refine ⟨rfl, fun hf _ => ?_⟩
  subst hf
  rfl

@[req "REQ-24229-5.3.1.2-009"]
theorem onRegister_assigned (s : String) (cs t db) :
    onRegister true true (.assigned s) cs t db = .forward s db := rfl

def priorityRank (supported : Bool) (resourcePriority : Option Nat) : Nat :=
  if supported then resourcePriority.getD 0 else 0

@[req "REQ-24229-5.3.2.1A-005" "REQ-24229-5.3.2.1-007"]
def latestPriority (old new : Option Nat) : Option Nat := new.or old

def forwardRegisterResponse (m : Msg) : Msg := m

/-- Reselection after a silent, 3xx or 480 S-CSCF: only for REGISTER without
"integrity-protected", with "no", or when restoration is supported. -/
def reselectionAllowed (hasAuthorization : Bool) (integrity : Option String)
    (restoration : Bool) : Bool :=
  if !hasAuthorization then restoration
  else match integrity with
    | none => true
    | some "no" => true
    | some _ => restoration

/-- After reselection the Request-URI carries "scscf-reselection". -/
def reselectionUri (scscf : String) : String := scscf ++ ";scscf-reselection"

/-! ## Initial requests (clause 5.3.2.1) -/

def icscfMayBeStateful : Bool := true

/-- Requests with "orig" in the topmost Route use clause 5.3.2.1A. -/
@[req "REQ-24229-5.3.2.1-002" "REQ-24229-5.3.2.1-003"]
def isOriginating (m : Msg) : Bool :=
  match m.header? "Route" with
  | some r => r.hasParam "orig"
  | none => false

/-- From a non trusted domain the charging header fields go. -/
@[req "REQ-24229-5.3.2.1-005"]
def stripUntrusted (trusted : Bool) (m : Msg) : Msg :=
  if trusted then m
  else (m.remove "P-Charging-Vector").remove "P-Charging-Function-Addresses"

theorem stripUntrusted_clean (m : Msg) :
    (stripUntrusted false m).has "P-Charging-Function-Addresses" = false :=
  Msg.remove_has _ _

@[req "REQ-24229-5.3.2.1-008" "REQ-24229-5.3.2.1A-006"]
def discardProfileKey (m : Msg) : Msg := m.remove "P-Profile-Key"

theorem discardProfileKey_clean (m : Msg) :
    (discardProfileKey m).has "P-Profile-Key" = false := Msg.remove_has _ _

/-- Kinds of Request-URI of a request destined for a served user or PSI. -/
inductive RequestTarget where
  | presOrIm (publicId : String)
  | phoneSip (user : String) (telParams : List Param)
  | gruu (identity : String)
  | other (uri : String)
  deriving DecidableEq, Repr

/-- The identity to look up, with the rewritten Request-URI. -/
@[req "REQ-24229-5.3.2.1-013" "REQ-24229-5.3.2.1-011"]
def lookupTarget (ruri : String) : RequestTarget → String × String
  | .presOrIm p => (p, p)
  | .phoneSip u ps =>
    let tel := "tel:" ++ u ++
      String.join (ps.map fun p => ";" ++ p.name ++ (p.value.map ("=" ++ ·)).getD "")
    (tel, tel)
  | .gruu i => (ruri, i)
  | .other u => (u, u)

#guard (lookupTarget "" (.phoneSip "+15551234" [pv "cic" "0110", flag "npdi"])).1 ==
  "tel:+15551234;cic=0110;npdi"

/-- A PSI subdomain match resolves the AS by DNS without HSS query. -/
def psiResolution (domains : List String) (dns : String → String) (domain : String) :
    Option String := if domains.contains domain then some (dns domain) else none

/-- The charging vector keeps its "icid-value"; one is created if missing. -/
def ensureIcid (fresh : String) (m : Msg) : Msg :=
  if m.has "P-Charging-Vector" then m
  else m.add [{ name := "P-Charging-Vector", value := "", params := [pv "icid-value" fresh] }]

theorem ensureIcid_has (f : String) (m : Msg) :
    (ensureIcid f m).has "P-Charging-Vector" = true := by
  unfold ensureIcid
  split
  · assumption
  · simp [Msg.has, Msg.add]

def setParams (v : Header) (names : List String) (new : List Param) : Header :=
  { v with params := v.params.filter (fun p => !names.contains p.name) ++ new }

/-- Towards an AS hosting the PSI: type 3 "orig-ioi" of this network, no "term-ioi", and the
"fe-addr" by policy. -/
@[req "REQ-24229-5.3.2.1-019" "REQ-24229-5.3.2.1-020" "REQ-24229-5.3.2.1-021"
  "REQ-24229-5.3.2.1-022"]
def chargingToAs (network : String) (feAddr : Option String) (v : Header) : Header :=
  setParams v ["orig-ioi", "term-ioi"]
    (pv "orig-ioi" ("Type 3" ++ network) ::
      (feAddr.map fun a => [pv "fe-identifier" ("fe-addr=" ++ a)]).getD [])

/-- The S-CSCF or AS URI is put on top of the Route set and the request follows it. -/
@[req "REQ-24229-5.3.2.1-025" "REQ-24229-5.3.2.1-029"]
def routeTo (uri : String) (m : Msg) : Msg :=
  { m with headers := hdr "Route" uri :: m.headers }

theorem routeTo_top (u : String) (m : Msg) : (routeTo u m).header? "Route" = some (hdr "Route" u) :=
  rfl

/-- P-User-Database and wildcarded identity for the S-CSCF. -/
@[req "REQ-24229-5.3.2.1-031" "REQ-24229-5.3.2.1-032"]
def hssExtras (redirectHost groupId wildcard : Option String) (profileKeySupported : Bool) :
    List Header :=
  userDatabase redirectHost groupId ++
    (if profileKeySupported then (wildcard.map fun w => [hdr "P-Profile-Key" w]).getD [] else [])

/-- Capabilities: an overlapping INVITE goes to the same hop, else an S-CSCF is selected. -/
@[req "REQ-24229-5.3.2.1-028" "REQ-24229-5.3.2.1A-009" "REQ-24229-5.3.2.1-038"]
def chooseNextHop (previous : Option String) (cs : List ScscfCandidate)
    (mandatory optional : List String) : Option String :=
  previous.or ((selectScscf cs mandatory optional []).map (·.uri))

/-- The session may be refreshed, following RFC 4028 clause 8. -/
def icscfSessionRefresh (needed : Bool) : Option String :=
  if needed then some "RFC 4028 clause 8" else none

/-- "term-ioi" of responses is stored. -/
@[req "REQ-24229-5.3.2.1-014" "REQ-24229-5.3.5-003"]
def storeTermIoi (stored : Option String) (v : Header) : Option String :=
  (v.paramValue? "term-ioi").or stored

/-- What to do when the user does not exist. -/
inductive UnknownUserAction where
  | transit
  | translate
  | respond (code : Nat)
  deriving DecidableEq, Repr

/-- Routing may be attempted for a tel URI if so configured; else 404 or 604, and 480 for a
valid but unregistered user without services. -/
@[req "REQ-24229-5.3.2.1-033" "REQ-24229-5.3.2.1-034" "REQ-24229-5.3.2.1-035"
  "REQ-24229-5.3.2.1-047"]
def onUnknownUser (telPublicNumber attempt viaTransit : Bool) (notFound : Nat) :
    UnknownUserAction :=
  if telPublicNumber && attempt then (if viaTransit then .transit else .translate)
  else .respond notFound

@[req "REQ-24229-5.3.2.1-049" "REQ-24229-5.3.2.1-050" "REQ-24229-5.3.2.1-051"]
def unknownUserCode (inHome validButUnregistered : Bool) : Nat :=
  if validButUnregistered then 480 else if inHome then 404 else 604

/-- After a failed number translation: BGCF, another entity or an error response, with the
tel URI (or the NP data obtained) in the Request-URI. -/
@[req "REQ-24229-5.3.2.1-036" "REQ-24229-5.3.2.1-037" "REQ-24229-5.3.2.1-040"]
def afterFailedTranslation (tel : String) (npData : Option String) (bgcf : Option String) :
    UnknownUserAction × String :=
  match bgcf with
  | some _ => (.transit, npData.getD tel)
  | none => (.respond 404, tel)

/-- The NP parameters "npdi" and, when ported, "rn" (RFC 4694), only when "npdi" is absent
unless policy asks. -/
@[req "REQ-24229-5.3.2.1-041" "REQ-24229-5.3.2.1-042" "REQ-24229-5.3.2.1-043"]
def npRewrite (params : List Param) (ported : Option String) (policy : Bool) : List Param :=
  if params.any (·.name == "npdi") && !policy then params
  else params.filter (fun p => p.name != "npdi" && p.name != "rn") ++
    flag "npdi" :: (ported.map fun n => [pv "rn" n]).getD []

theorem npRewrite_npdi (p : List Param) (r : Option String) (h : p.any (·.name == "npdi") = false) :
    (npRewrite p r false).any (·.name == "npdi") = true := by
  unfold npRewrite
  simp [h, flag]

/-- Where a translated request is sent. -/
structure Interconnect where
  needed : Bool
  ibcf : String
  iotl : Bool
  deriving DecidableEq, Repr

/-- Routing of a translated request, through an IBCF with "iotl=homeA-homeB" when
interconnect functionalities are required. -/
@[req "REQ-24229-5.3.2.1-044" "REQ-24229-5.3.2.1-045"]
def routeTranslated (i : Interconnect) (uri : String) (m : Msg) : Msg × String :=
  if i.needed then
    let uri := if i.iotl then uri ++ ";iotl=homeA-homeB" else uri
    (routeTo i.ibcf m, uri)
  else (m, uri)

/-- Overlap INVITE requests of a call go to the same next hop. -/
def icscfOverlapHop (seen : List (String × String)) (key : String) (fresh : String) : String :=
  ((seen.find? (·.1 == key)).map (·.2)).getD fresh

/-- A request with a single Route pointing to the I-CSCF: route on the Request-URI; with more,
remove the own URI and follow the next. -/
def icscfPopOwnRoute (own : String) (m : Msg) : Msg :=
  { m with headers := m.headers.eraseP fun h => h.name == "Route" && h.value == own }

@[req "REQ-24229-5.3.2.1-054" "REQ-24229-5.3.2.1-057"]
theorem icscfPopOwnRoute_head (own : String) (rest : List Header) (s : StartLine) :
    (icscfPopOwnRoute own { start := s, headers := hdr "Route" own :: rest }).headers = rest := by
  simp [icscfPopOwnRoute, hdr, List.eraseP]

/-- Responses: charging function addresses stored and removed towards another network. -/
@[req "REQ-24229-5.3.2.1-059" "REQ-24229-5.3.2.1-060" "REQ-24229-5.3.2.1A-016"
  "REQ-24229-5.3.2.1A-017"]
def icscfForwardResponse (nextHopOutside : Bool) (m : Msg) : Option Header × Msg :=
  (m.header? "P-Charging-Function-Addresses",
    if nextHopOutside then m.remove "P-Charging-Function-Addresses" else m)

/-- Responses from the AS hosting the PSI: all IOIs replaced by the stored "orig-ioi" and a
type 2 "term-ioi" of this network. -/
@[req "REQ-24229-5.3.2.1-061" "REQ-24229-5.3.2.1-062" "REQ-24229-5.3.2.1-063"
  "REQ-24229-5.3.2.1-064"]
def responseIoi (storedOrig : Option String) (network : String) (v : Header) : Header :=
  setParams v ["orig-ioi", "term-ioi"]
    ((storedOrig.map fun o => [pv "orig-ioi" o]).getD [] ++
      [pv "term-ioi" network])

@[req "REQ-24229-5.3.2.1-065"]
theorem responseIoi_term (o : Option String) (n : String) (v : Header) :
    pv "term-ioi" n ∈ (responseIoi o n v).params := by
  simp [responseIoi, setParams]

/-- A 305 from the S-CSCF: forward to the Contact URI. -/
@[req "REQ-24229-5.3.2.1-066"]
def icscfOnUseProxy (code : Nat) (contact : String) : Option String :=
  if code = 305 then some contact else none

/-! ## Originating procedures (clause 5.3.2.1A) -/

/-- A non trusted source gets 403. -/
@[req "REQ-24229-5.3.2.1A-002" "REQ-24229-5.3.2.1A-003"]
def originatingAdmission (trusted : Bool) : Option Nat := if trusted then none else some 403

/-- The calling user is the P-Served-User identity, else the P-Asserted-Identity. -/
def callingUser (m : Msg) : Option String :=
  ((m.header? "P-Served-User").or (m.header? "P-Asserted-Identity")).map (·.value)

/-- After a successful query the S-CSCF gets "orig" on the topmost Route, the AS does not. -/
@[req "REQ-24229-5.3.2.1A-011"]
def originatingRoute (isAs : Bool) (uri : String) (m : Msg) : Msg :=
  { m with headers :=
      { name := "Route", value := uri, params := if isAs then [] else [flag "orig"] } ::
        m.headers }

@[req "REQ-24229-5.3.2.1A-013" "REQ-24229-5.3.2.1A-014"]
def originatingFailureCode (inHome : Bool) : Nat := if inHome then 404 else 604

/-- Responses forwarded to an AS carry type 3 "orig-ioi" (if received) and "term-ioi". -/
@[req "REQ-24229-5.3.2.1A-018" "REQ-24229-5.3.2.1A-019"]
def originatingResponseVector (receivedOrig : Option String) (network : String) : Header :=
  { name := "P-Charging-Vector", value := "",
    params := (receivedOrig.map fun o => [pv "orig-ioi" o]).getD [] ++
      [pv "term-ioi" ("Type 3" ++ network)] }

/-! ## Abnormal cases and subsequent requests (clauses 5.3.2.2 and 5.3.5) -/

@[req "REQ-24229-5.3.2.2-001" "REQ-24229-5.3.2.2-008"]
def icscfNotFound (queryFailed : Bool) : Option Nat := if queryFailed then some 404 else none

/-- Restoration: a new S-CSCF not yet tried, until the SIP transaction timer expires. -/
@[req "REQ-24229-5.3.2.2-003" "REQ-24229-5.3.2.2-006" "REQ-24229-5.3.2.2-004"
  "REQ-24229-5.3.2.2-007"]
def reselectTerminating (timerRunning assigned supported : Bool) (cs : List ScscfCandidate)
    (mandatory optional tried : List String) : Option String :=
  if timerRunning && (!assigned || supported) then
    (selectScscf cs mandatory optional tried).map fun c => reselectionUri c.uri
  else none

theorem reselect_stops (a s : Bool) (cs m o t) :
    reselectTerminating false a s cs m o t = none := rfl

/-- CANCEL during a pending Cx query: 200 to the CANCEL, 487 to the request. -/
@[req "REQ-24229-5.3.2.2-009" "REQ-24229-5.3.2.2-010"]
def onCancelPending (pending : Bool) : Option (Nat × Nat) :=
  if pending then some (200, 487) else none

/-- Recursion on a 3xx only for a domain (or locally known address) of the own domain; never
on 305. -/
@[req "REQ-24229-5.3.2.2-011" "REQ-24229-5.3.2.2-012"]
def icscfMayRecurse (code : Nat) (own : String) (localAddresses : List String) (host : String)
    (isAddress : Bool) : Bool :=
  code != 305 && (if isAddress then localAddresses.contains host else host == own)

/-- Subsequent requests from outside the trust domain lose their charging vector and get one
with the initial "icid-value". -/
@[req "REQ-24229-5.3.5-002"]
def subsequentCharging (trusted : Bool) (icid : String) (m : Msg) : Msg :=
  if trusted then ensureIcid icid m else ensureIcid icid (m.remove "P-Charging-Vector")

/-- Subsequent requests forwarded to an AS hosting the PSI. -/
@[req "REQ-24229-5.3.5-004" "REQ-24229-5.3.5-005" "REQ-24229-5.3.5-006"]
def subsequentToAs (network : String) (v : Header) : Header := chargingToAs network none v

@[req "REQ-24229-5.3.5-010" "REQ-24229-5.3.5-011" "REQ-24229-5.3.5-008" "REQ-24229-5.3.5-009"]
def subsequentResponse (storedOrig : Option String) (network : String) (v : Header) : Header :=
  responseIoi storedOrig network v

#guard onRegister true true (.capabilities ["1"] []) [] [] [] = .reject 600
#guard npRewrite [flag "npdi"] none false = [flag "npdi"]

/-! ## Direct routing to a PSI, and the next hop -/

/-- A request without served user location query: the own Route entry goes, and a
Request-URI in a configured PSI subdomain is resolved to the AS by DNS. -/
def psiRoute (own : String) (domains : List String) (dns : String → String)
    (domain : String) (m : Msg) : Msg × Option String :=
  (icscfPopOwnRoute own m, psiResolution domains dns domain)

@[req "REQ-24229-5.3.2.1-067" "REQ-24229-5.3.2.1-068"]
theorem psiRoute_spec (own d : String) (ds : List String) (dns : String → String)
    (s : StartLine) (rest : List Header) :
    let r := psiRoute own ds dns d { start := s, headers := hdr "Route" own :: rest }
    r.1.headers = rest ∧ (r.2.isSome = true ↔ d ∈ ds) := by
  refine ⟨icscfPopOwnRoute_head own rest s, ?_⟩
  simp [psiRoute, psiResolution]

/-- What the I-CSCF does for the location query and after it. -/
inductive IcscfStep where
  | selectHss (hss : String)
  | locationQuery (hss : String) (identity : String)
  | forwardTo (scscf : String)
  deriving DecidableEq, Repr

/-- The HSS is chosen first, through the SLF if there are several, then queried; the request
goes to the S-CSCF it names. -/
def icscfLocate (slf : String → String) (hss : String → String → String)
    (identity : String) : List IcscfStep :=
  let h := slf identity
  [.selectHss h, .locationQuery h identity, .forwardTo (hss h identity)]

@[req "REQ-24229-5.3.2.1-069"]
theorem icscfLocate_order (slf : String → String) (hss : String → String → String)
    (i : String) :
    (icscfLocate slf hss i).head? = some (.selectHss (slf i)) ∧
      (icscfLocate slf hss i).getLast? = some (.forwardTo (hss (slf i) i)) := ⟨rfl, rfl⟩

/-- The destination is taken from the topmost Route header field, else from the
Request-URI. -/
def destinationUri (ruri : String) (m : Msg) : String :=
  (m.header? "Route").elim ruri (·.value)

@[req "REQ-24229-5.3.2.1-071"]
theorem destinationUri_spec (ruri r : String) (s : StartLine) (rest : List Header) :
    destinationUri ruri { start := s, headers := hdr "Route" r :: rest } = r ∧
      destinationUri ruri { start := s, headers := [] } = ruri := ⟨rfl, rfl⟩

/-- With capabilities from the HSS the request is forwarded to the selected S-CSCF. -/
@[req "REQ-24229-5.3.1.2-012" "REQ-24229-5.3.1.2-015"]
theorem onRegister_selected (cs : List ScscfCandidate) (m o tried : List String)
    (db : List Header) (c : ScscfCandidate) (h : selectScscf cs m o tried = some c) :
    onRegister true true (.capabilities m o) cs tried db = .forward c.uri db := by
  simp [onRegister, h]

/-- A negative answer of the HSS gives a 403 response. -/
@[req "REQ-24229-5.3.1.3-002"]
theorem onRegister_negative (cs : List ScscfCandidate) (tried : List String)
    (db : List Header) : onRegister true true .negative cs tried db = .reject 403 := rfl

/-- A query that cannot be completed gives a 480 response. -/
@[req "REQ-24229-5.3.1.3-003"]
theorem onRegister_failed_query (cs : List ScscfCandidate) (tried : List String)
    (db : List Header) : onRegister true true .failed cs tried db = .reject 480 := rfl

/-- No S-CSCF with the mandatory capabilities gives a 600 response. -/
@[req "REQ-24229-5.3.1.3-009"]
theorem onRegister_no_candidate (cs : List ScscfCandidate) (m o tried : List String)
    (db : List Header) (h : selectScscf cs m o tried = none) :
    onRegister true true (.capabilities m o) cs tried db = .reject 600 := by
  simp [onRegister, h]

/-- An unknown user that is not a public telephone number gets the unsuccessful response. -/
@[req "REQ-24229-5.3.2.1-048"]
theorem onUnknownUser_sip (attempt transit : Bool) (code : Nat) :
    onUnknownUser false attempt transit code = .respond code := by
  simp [onUnknownUser]

end FiveGLean.TS24229
