/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clause 5.6: the BGCF

Choice of the next hop (MGCF, another network or IBCF), local numbers, carrier routeing,
traffic leg indication and loopback routeing. Route databases are external.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

@[req "REQ-24229-5.6.1-001"]
def bgcfUsesPath : Bool := false

@[req "REQ-24229-5.6.1-002" "REQ-24229-5.6.1-003"]
def bgcfPriority (supported : Bool) (previous latest : Option Nat) : Nat :=
  if supported then (latest.or previous).getD 0 else 0

/-- Saved charging header fields may be inserted again (not function addresses on ACK or
CANCEL). -/
@[req "REQ-24229-5.6.1-004" "REQ-24229-5.6.1-005"]
def bgcfInsertsSaved (method : String) (addresses : Bool) : Bool :=
  !addresses || (method != "ACK" && method != "CANCEL")

/-- Recursion on a 3xx only within the own domain or a known address, never for 305. -/
@[req "REQ-24229-5.6.1-006" "REQ-24229-5.6.1-007"]
def bgcfMayRecurse (code : Nat) (own : String) (known : List String) (host : String)
    (isAddress : Bool) : Bool :=
  code != 305 && (if isAddress then known.contains host else host == own)

@[req "REQ-24229-5.6.1-008"]
def bgcfMustLog (policy : Bool) (m : Msg) : Bool :=
  policy && m.headers.any fun h => h.name == "Session-ID" && h.hasParam "logme"

@[req "REQ-24229-5.6.1-009"]
def bgcfResponseSource (policy : Bool) (feParam : String) (m : Msg) : Msg :=
  let source : Header :=
    { name := "Response-Source", params := [pv "fe" ("urn:3gpp:fe:bgcf" ++ feParam)] }
  if policy then m.add [source] else m

/-! ## Common procedures (clause 5.6.2) -/

/-- Where the BGCF forwards a request. -/
inductive BgcfHop where
  | mgcf
  | otherNetwork
  | ibcf
  deriving DecidableEq, Repr

/-- Own network destinations go to an MGCF; others to another network, through an IBCF when
policy needs it or beyond an Ici interface. -/
@[req "REQ-24229-5.6.2-005" "REQ-24229-5.6.2-006" "REQ-24229-5.6.2-007" "REQ-24229-5.6.2-008"]
def bgcfHop (inOwnNetwork needsIbcf beyondIci : Bool) : BgcfHop :=
  if inOwnNetwork then .mgcf else if needsIbcf || beyondIci then .ibcf else .otherNetwork

@[req "REQ-24229-5.6.2-009" "REQ-24229-5.6.2-001"]
theorem bgcfHop_ici (n : Bool) : bgcfHop false n true = .ibcf := by
  cases n <;> rfl

/-- NP data may be retrieved, "npdi" and "rn" added. -/
@[req "REQ-24229-5.6.2-002" "REQ-24229-5.6.2-003" "REQ-24229-5.6.2-004"]
def bgcfNpData (params : List Param) (retrieved : Bool) (ported : Option String) :
    List Param :=
  if !retrieved then params
  else params.filter (fun p => p.name != "npdi" && p.name != "rn") ++
    flag "npdi" :: (ported.map fun n => [pv "rn" n]).getD []

/-- The Request-URI may stay unchanged; P-Served-User goes unless the next hop is a BGCF or
has the additional routeing functionality. -/
@[req "REQ-24229-5.6.2-010" "REQ-24229-5.6.2-011"]
def bgcfForward (nextIsRouter : Bool) (m : Msg) : Msg :=
  if nextIsRouter then m else m.remove "P-Served-User"

theorem bgcfForward_clean (m : Msg) : (bgcfForward false m).has "P-Served-User" = false :=
  Msg.remove_has _ _

/-- Result for a local number that policy keeps in the network. -/
inductive LocalNumberAction where
  | translate
  | ownEntity
  | reject (code : Nat)
  | forwardOutside
  deriving DecidableEq, Repr

/-- A local number is not forwarded outside unless policy requires it: translate with annex I,
else forward to a capable entity of the network or answer an error. -/
@[req "REQ-24229-5.6.2-012" "REQ-24229-5.6.2-013" "REQ-24229-5.6.2-015" "REQ-24229-5.6.2-016"]
def onLocalNumber (forwardOutsideAllowed annexI ownEntity : Bool) : LocalNumberAction :=
  if forwardOutsideAllowed then .forwardOutside
  else if annexI then .translate
  else if ownEntity then .ownEntity
  else .reject 404

@[req "REQ-24229-5.6.2-014" "REQ-24229-5.6.2-017"]
def translationFailed (code : Nat) : LocalNumberAction := .reject code

/-- Privacy procedures are not applied towards an MGCF. -/
@[req "REQ-24229-5.6.2-018"]
def bgcfAppliesPrivacy (nextIsMgcf : Bool) : Bool := !nextIsMgcf

/-- The charging vector keeps "icid-value" and the function addresses are stored. -/
@[req "REQ-24229-5.6.2-019" "REQ-24229-5.6.2-020"]
def bgcfStore (m : Msg) : Option String × List String :=
  ((m.header? "P-Charging-Vector").bind (·.paramValue? "icid-value"),
    m.values "P-Charging-Function-Addresses")

/-- Carrier routeing: the "cic" parameter is added for a preassigned or freephone carrier,
unless present. -/
@[req "REQ-24229-5.6.2-021" "REQ-24229-5.6.2-022" "REQ-24229-5.6.2-023" "REQ-24229-5.6.2-024"]
def addCic (params : List Param) (carrier : Option String) : List Param :=
  if params.any (·.name == "cic") then params
  else params ++ (carrier.map fun c => [pv "cic" c]).getD []

theorem addCic_present (p : List Param) (c : Option String) (h : p.any (·.name == "cic") = true) :
    addCic p c = p := by
  simp [addCic, h]

/-- "iotl=homeA-homeB": a tel URI is first converted to a SIP URI with user=phone. -/
@[req "REQ-24229-5.6.2-025" "REQ-24229-5.6.2-026" "REQ-24229-5.6.2-027"]
def bgcfIotl (policy isTel present : Bool) (uri domain : String) : String :=
  if !policy || present then uri
  else if isTel then "sip:" ++ uri ++ "@" ++ domain ++ ";user=phone;iotl=homeA-homeB"
  else uri ++ ";iotl=homeA-homeB"

/-! ## INVITE (clause 5.6.3) -/

/-- Feature-Caps indicators of loopback routeing. -/
structure LoopbackCaps where
  homeVisited : Option String := none
  trf : Option String := none
  loopback : Option String := none
  deriving DecidableEq, Repr

/-- Loopback routeing: the decision is by policy when "+g.3gpp.home-visited" is present. -/
@[req "REQ-24229-5.6.3-001"]
def loopbackDecision (caps : LoopbackCaps) (policy : Bool) : Bool :=
  caps.homeVisited.isSome && policy

/-- Without loopback both indicators are removed. With it the Route set is replaced by the TRF
(from the request, else locally configured for the visited network), both indicators are
removed and "+g.3gpp.loopback" inserted, possibly with the home network identifier. -/
@[req "REQ-24229-5.6.3-002" "REQ-24229-5.6.3-003" "REQ-24229-5.6.3-004"]
def applyLoopback (apply : Bool) (localTrf : String → String) (homeId : Option String)
    (caps : LoopbackCaps) (routes : List String) : LoopbackCaps × List String :=
  if apply then
    ({ loopback := some (homeId.getD "") },
      [(caps.trf.getD (localTrf (caps.homeVisited.getD "")))])
  else ({ loopback := caps.loopback }, routes)

theorem applyLoopback_routes (f : String → String) (h : Option String) (c : LoopbackCaps)
    (r : List String) (t : String) (ht : c.trf = some t) :
    (applyLoopback true f h c r).2 = [t] := by
  simp [applyLoopback, ht]

/-- A type 1 "orig-ioi" of the home network replaces any, without "term-ioi"; "fe-addr" by
policy. -/
@[req "REQ-24229-5.6.3-005" "REQ-24229-5.6.3-006" "REQ-24229-5.6.3-011"
  "REQ-24229-5.6.4-003"]
def bgcfVector (network : String) (feAddr : Option String) (v : Header) : Header :=
  let kept := v.params.filter fun p => p.name != "orig-ioi" && p.name != "term-ioi"
  let address : List Param := (feAddr.map fun x => [pv "fe-identifier" ("fe-addr=" ++ x)]).getD []
  { v with params := kept ++ pv "orig-ioi" ("Type 1" ++ network) :: address }

@[req "REQ-24229-5.6.4-004"]
theorem bgcfVector_noTerm (n : String) (v : Header) :
    ∀ p ∈ (bgcfVector n none v).params, p.name ≠ "term-ioi" := by
  intro p hp
  have h : p ∈ v.params.filter (fun p => p.name != "orig-ioi" && p.name != "term-ioi") ++
      [pv "orig-ioi" ("Type 1" ++ n)] := hp
  rcases List.mem_append.mp h with h | h
  · have := (List.mem_filter.mp h).2
    simp only [Bool.and_eq_true, bne_iff_ne] at this
    exact this.2
  · rw [List.mem_singleton.mp h]
    simp [pv]

/-- With its own Record-Route the BGCF may require session refresh (RFC 4028 clause 8);
overlapping INVITEs keep their next hop. -/
@[req "REQ-24229-5.6.3-007" "REQ-24229-5.6.3-008" "REQ-24229-5.6.3-009"]
def bgcfOverlapHop (previous : Option String) (fresh : String) : String := previous.getD fresh

/-- Parameters inserted in Feature-Caps of the initial request are repeated in target refresh
requests and their responses. -/
@[req "REQ-24229-5.6.3-010"]
def bgcfRefreshCaps (inserted : LoopbackCaps) : LoopbackCaps := inserted

/-! ## Subsequent requests (clause 5.6.4) -/

@[req "REQ-24229-5.6.4-001" "REQ-24229-5.6.4-002"]
def bgcfSubsequent (loopbackApplied : Bool) (network : String) (v : Header) : Header :=
  if loopbackApplied then bgcfVector network none v else v

#guard onLocalNumber false false false = .reject 404
#guard addCic [] (some "0001") = [pv "cic" "0001"]

/-! ## Feature-Caps of the outgoing request -/

/-- With loopback applied, the outgoing request carries "+g.3gpp.loopback" and neither
"+g.3gpp.home-visited" nor "+g.3gpp.trf". -/
@[req "REQ-24229-5.6.3-012" "REQ-24229-5.6.3-013"]
theorem applyLoopback_caps (f : String → String) (h : Option String) (c : LoopbackCaps)
    (r : List String) :
    (applyLoopback true f h c r).1.homeVisited = none ∧
      (applyLoopback true f h c r).1.trf = none ∧
      (applyLoopback true f h c r).1.loopback = some (h.getD "") := ⟨rfl, rfl, rfl⟩

/-- The received "orig-ioi" is replaced by the type 1 one of this network. -/
@[req "REQ-24229-5.6.3-014"]
theorem bgcfVector_orig (n : String) (fe : Option String) (v : Header) :
    ∀ p ∈ (bgcfVector n fe v).params, p.name = "orig-ioi" → p = pv "orig-ioi" ("Type 1" ++ n) := by
  intro p hp hn
  simp only [bgcfVector, List.mem_append, List.mem_filter, List.mem_cons] at hp
  rcases hp with ⟨_, hk⟩ | rfl | ha
  · simp [hn] at hk
  · rfl
  · cases fe with
    | none => simp at ha
    | some x =>
      simp only [Option.map_some, Option.getD_some, List.mem_singleton] at ha
      subst ha
      simp [pv] at hn

/-- The decision is left to a further BGCF only when configuration says there is one, and then
the loopback indicators are retained. -/
def deferLoopback (furtherBgcf : Option String) (c : LoopbackCaps) :
    Option (String × LoopbackCaps) := furtherBgcf.map fun b => (b, c)

@[req "REQ-24229-5.6.3-015"]
theorem deferLoopback_configured (n : Option String) (c : LoopbackCaps) :
    (deferLoopback n c).isSome = n.isSome ∧
      ∀ x ∈ deferLoopback n c, x.2 = c := by
  cases n <;> simp [deferLoopback]

end FiveGLean.TS24229
