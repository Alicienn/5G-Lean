/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.Match

/-!
# TS 24.526 clauses 4.2.2 to 4.2.4: choosing a route for some traffic

The UE (or 5G-RG, or W-AGF acting for an FN-RG) walks the matching non-default URSP rules by
precedence, then local configuration, then the default rule, and in each rule walks the route
selection descriptors by precedence: first looking for a route that already exists, then
trying to set one up. The NAS layer is an oracle `est` that accepts or rejects a PDU session
request. Choices the specification leaves to the implementation (which existing session,
which S-NSSAI or DNN first) follow list order; the order of the input lists is the
implementation's.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS24526

open FiveGLean.Core FiveGLean.Spec
open FiveGLean.TS24501.IE FiveGLean.TS24501.IE.Sm
open FiveGLean.TS24501.IE.Common2 (AccessType)

/-- Who is evaluating the rules. -/
inductive Kind where
  | ue
  /-- 5G-RG for its own applications. -/
  | rg
  /-- 5G-RG on behalf of an AUN3 device or a connectivity group. -/
  | rgAun3
  /-- W-AGF acting on behalf of an FN-RG. -/
  | wagf
  deriving Repr, DecidableEq

/-- What the route selection descriptors are checked against. -/
structure Ctx where
  kind : Kind := .ue
  pduTypes : List PduSessionType := [.ipv4, .ipv6, .ipv4v6, .unstructured, .ethernet]
  sscModes : List SscMode := [.mode1, .mode2, .mode3]
  atsss : Bool := false
  proseRemote : Bool := false
  /-- Non-3GPP access outside of a PDU session is available. -/
  nsoAvailable : Bool := false
  /-- A layer-3 UE-to-network relay connection is available or could be established. -/
  relayAvailable : Bool := false
  timeMatches : TimeWindow → Bool := fun _ => true
  locationMatches : Location → Bool := fun _ => true
  /-- SSC modes the network rejected (5GSM cause #68) for this DNN and S-NSSAI. -/
  sscRejected : Option Bytes → Option SNssai → SscMode → Bool := fun _ _ _ => false
  allowed : List SNssai := []
  partiallyAllowed : List SNssai := []
  onDemand : List SNssai := []

/-- The PDU session attributes the URSP layer asks the NAS layer for. -/
structure Request where
  ssc : Option SscMode
  snssai : Option SNssai
  dnn : Option Bytes
  pduType : Option PduSessionType
  access : Option AccessType
  multiAccess : Bool
  pairId : Option Nat
  rsn : Option Rsn
  deriving Repr, DecidableEq

/-- An established PDU session, with the parameters requested when it was set up. -/
structure Session where
  id : Nat
  /-- Selected PDU session type. -/
  pduType : PduSessionType
  /-- 5GSM cause #50 (IPv4 only) or #51 (IPv6 only) was received in the accept. -/
  only : Option PduSessionType
  ssc : SscMode
  /-- The S-NSSAI, already replaced by the mapped one when roaming. -/
  snssai : Option SNssai
  dnn : Option Bytes
  pairId : Option Nat
  rsn : Option Rsn
  requested : Request
  deriving Repr, DecidableEq

/-- How the traffic is to be sent. -/
inductive Route where
  | offload
  | relay
  | existing (session : Nat) (multiPath : Bool)
  | new (req : Request)
  deriving Repr, DecidableEq

/-- Rejection of a PDU session request, by the component that can be changed. -/
inductive Reject where
  | snssai
  | dnn
  | other
  deriving Repr, DecidableEq

/-- The NAS layer: `none` accepts the request. -/
abbrev Nas := Request → Option Reject

/-! ## Reading a route selection descriptor -/

def Rsd.ssc (r : Rsd) : Option SscMode :=
  r.comps.findSome? fun c => match c with | .sscMode m => some m | _ => none

def Rsd.pduType (r : Rsd) : Option PduSessionType :=
  r.comps.findSome? fun c => match c with | .pduType t => some t | _ => none

def Rsd.snssais (r : Rsd) : List SNssai :=
  r.comps.filterMap fun c => match c with | .snssai s => some s | _ => none

def Rsd.dnns (r : Rsd) : List Bytes :=
  r.comps.filterMap fun c => match c with | .dnn d => some d | _ => none

def Rsd.pairId (r : Rsd) : Option Nat :=
  r.comps.findSome? fun c => match c with | .pairId p => some p | _ => none

def Rsd.rsn (r : Rsd) : Option Rsn :=
  r.comps.findSome? fun c => match c with | .rsn x => some x | _ => none

/-- The time window and location criteria of the descriptor hold. -/
@[req "REQ-24526-4.2.2.2-022" "REQ-24526-4.2.2.2-023" "REQ-24526-4.2.2.3-010"
  "REQ-24526-4.2.2.3-011"]
def Rsd.conditionsHold (x : Ctx) (r : Rsd) : Bool :=
  r.comps.all fun c => match c with
    | .timeWindow w => x.timeMatches w
    | .location l => x.locationMatches l
    | _ => true

/-- The PDU session type and SSC mode are supported (the SSC mode only matters to a UE). -/
@[req "REQ-24526-4.2.2.2-021" "REQ-24526-4.2.2.3-009"]
def Rsd.supported (x : Ctx) (r : Rsd) : Bool :=
  r.pduType.all x.pduTypes.contains && (x.kind != .ue || r.ssc.all x.sscModes.contains)

/-- The multi-access preference needs ATSSS. -/
@[req "REQ-24526-4.2.2.2-024" "REQ-24526-4.2.2.3-012"]
def Rsd.atsssOk (x : Ctx) (r : Rsd) : Bool := !r.has 0x11 || x.atsss

/-- The multi-path preference needs the layer-3 remote UE function. -/
@[req "REQ-24526-4.2.2.2-020"]
def Rsd.multiPathOk (x : Ctx) (r : Rsd) : Bool := !r.has 0x84 || x.proseRemote

/-- A 5G-RG or W-AGF ignores a descriptor with a PDU session pair ID, an RSN or the
multi-path preference. -/
@[req "REQ-24526-4.2.2.3-005"]
def Rsd.forKind (x : Ctx) (r : Rsd) : Bool :=
  x.kind == .ue || !(r.has 0x82 || r.has 0x83 || r.has 0x84)

/-! ## Step I: routes that already exist -/

/-- The PDU session type matches; `ipv4v6` also matches a session narrowed to one family by
the network. -/
def typeMatches (t : PduSessionType) (s : Session) : Bool :=
  t == s.pduType ||
  (t == .ipv4v6 && (s.pduType == .ipv4 || s.pduType == .ipv6) &&
    (s.only == some s.pduType || s.requested.pduType == some .ipv4v6))

/-- The session's parameters satisfy the descriptor (preferences on access excepted), and the
session was not set up with a parameter the descriptor does not give, except the DNN that is
the application's own and the only allowed S-NSSAI. -/
@[req "REQ-24526-4.2.2.2-012" "REQ-24526-4.2.2.3-006"]
def sessionMatches (x : Ctx) (a : AppInfo) (r : Rsd) (s : Session) : Bool :=
  r.ssc.all (· == s.ssc) &&
  r.pduType.all (typeMatches · s) &&
  (r.snssais.isEmpty || s.snssai.any r.snssais.contains) &&
  (r.dnns.isEmpty || s.dnn.any r.dnns.contains) &&
  r.pairId.all (fun p => s.pairId == some p) &&
  r.rsn.all (fun v => s.rsn == some v) &&
  (s.requested.ssc.isNone || r.ssc.isSome) &&
  (s.requested.pduType.isNone || r.pduType.isSome) &&
  (s.requested.snssai.isNone || !r.snssais.isEmpty || x.allowed.length == 1) &&
  (s.requested.dnn.all fun d => !r.dnns.isEmpty || a.dnn == some d) &&
  (s.requested.pairId.isNone || r.pairId.isSome) &&
  (s.requested.rsn.isNone || r.rsn.isSome)

/-- The route a descriptor gives with what is already there. -/
@[req "REQ-24526-4.2.2.2-008" "REQ-24526-4.2.2.2-009" "REQ-24526-4.2.2.2-010"
  "REQ-24526-4.2.2.2-011"]
def existingRoute (x : Ctx) (a : AppInfo) (sessions : List Session) (r : Rsd) : Option Route :=
  if r.has 0x20 && x.nsoAvailable && x.kind == .ue then some .offload
  else if r.has 0x81 && x.relayAvailable && x.kind == .ue then some .relay
  else (sessions.find? (sessionMatches x a r)).map fun s =>
    .existing s.id (r.has 0x84 && x.relayAvailable)

/-! ## Step II: setting up a route -/

/-- The S-NSSAIs that can be requested: those in the allowed or partially allowed NSSAI,
otherwise those on demand. `[none]` when the descriptor names none; `[]` when none can be
used, so the descriptor is abandoned. -/
@[req "REQ-24526-4.2.2.2-026" "REQ-24526-4.2.2.3-014"]
def snssaiChoices (x : Ctx) (r : Rsd) : List (Option SNssai) :=
  if r.snssais.isEmpty then [none]
  else
    let ok := r.snssais.filter fun s => x.allowed.contains s ||
      (x.kind == .ue && x.partiallyAllowed.contains s)
    if ok.isEmpty then
      if x.kind == .ue then (r.snssais.filter x.onDemand.contains).map some else []
    else ok.map some

/-- The DNNs that can be requested; when the descriptor names none, the application's DNN is
used if the traffic descriptor selected on DNN. -/
def dnnChoices (a : AppInfo) (rule : Rule) (r : Rsd) : List (Option Bytes) :=
  if r.dnns.isEmpty then
    [if rule.effectiveTd.any (·.typ == 0x88) then a.dnn else none]
  else r.dnns.map some

/-- The candidate requests of a descriptor, without those whose SSC mode the network has
rejected. -/
@[req "REQ-24526-4.2.2.2-025" "REQ-24526-4.2.2.3-013"]
def requests (x : Ctx) (a : AppInfo) (rule : Rule) (r : Rsd) : List Request :=
  (snssaiChoices x r).flatMap fun s => (dnnChoices a rule r).filterMap fun d =>
    if r.ssc.any (x.sscRejected d s) then none
    else some ⟨r.ssc, s, d, r.pduType, r.access, r.has 0x11, r.pairId, r.rsn⟩

/-- Tries the requests in turn. After a rejection that another value of the rejected
component can avoid, the other combinations of the same descriptor are tried; otherwise the
descriptor is abandoned. -/
@[req "REQ-24526-4.2.2.2-031" "REQ-24526-4.2.2.2-032" "REQ-24526-4.2.2.2-033"]
def tryRequests (est : Nas) : List Request → Option Request
  | [] => none
  | q :: rest =>
    match est q with
    | none => some q
    | some .snssai => tryRequests est (rest.filter fun p => p.snssai != q.snssai)
    | some .dnn => tryRequests est (rest.filter fun p => p.dnn != q.dnn)
    | some .other => none
  termination_by l => l.length
  decreasing_by
    all_goals
      simp only [List.length_cons, List.unattach, List.length_map]
      refine Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) ?_)
      simp

/-- The route a descriptor can set up: offload, relay, or a new PDU session. -/
@[req "REQ-24526-4.2.2.2-014" "REQ-24526-4.2.2.2-015" "REQ-24526-4.2.2.2-016"
  "REQ-24526-4.2.2.3-008"]
def newRoute (x : Ctx) (a : AppInfo) (rule : Rule) (est : Nas) (r : Rsd) : Option Route :=
  if r.has 0x20 then
    if x.kind == .ue && x.nsoAvailable then some .offload else none
  else if r.has 0x81 then
    if x.kind == .ue && x.proseRemote && x.relayAvailable then some .relay else none
  else if r.supported x && r.conditionsHold x && r.atsssOk x && r.multiPathOk x then
    (tryRequests est (requests x a rule r)).map .new
  else none

/-- Whether a relay connection is there for the traffic: it already exists, or discovery
and establishment over PC5 succeed. A UE that does not support acting as a layer-3 remote
UE has none and moves on to the next descriptor. -/
@[req "REQ-24526-4.2.2.2-017" "REQ-24526-4.2.2.2-018" "REQ-24526-4.2.2.2-019"]
def relayObtained (supported connected discoveryOk : Bool) : Bool :=
  supported && (connected || discoveryOk)

/-- After a successful establishment with the multi-path preference, the relay without N3IWF
support and the preference are given to the upper layers when the connection is there or can
be set up. -/
@[req "REQ-24526-4.2.2.2-028" "REQ-24526-4.2.2.2-029" "REQ-24526-4.2.2.2-030"]
def multiPathInfo (r : Rsd) (supported connected discoveryOk : Bool) : Bool :=
  r.has 0x84 && relayObtained supported connected discoveryOk

/-- What the NAS layer reports for an established session: its attributes, with the
parameters that were requested. -/
@[req "REQ-24526-4.2.2.2-027" "REQ-24526-4.2.2.3-015"]
def establishedSession (q : Request) (id : Nat) (pduType : PduSessionType)
    (only : Option PduSessionType) (ssc : SscMode) (snssai : Option SNssai)
    (dnn : Option Bytes) : Session :=
  ⟨id, pduType, only, ssc, snssai, dnn, q.pairId, q.rsn, q⟩

/-! ## A rule -/

/-- Descriptors by increasing precedence value. -/
def sortRsds (l : List Rsd) : List Rsd := l.mergeSort fun a b => a.precedence.toNat ≤ b.precedence.toNat

/-- The descriptors of a rule that the device takes into account, in evaluation order. -/
def Rule.orderedRsds (x : Ctx) (r : Rule) : List Rsd :=
  sortRsds (r.usableRsds.filter (·.forKind x))

/-- One rule: first a route that already exists, then one that can be set up, each time
in increasing precedence value of the route selection descriptors. -/
@[req "REQ-24526-4.2.2.2-013" "REQ-24526-4.2.2.2-034" "REQ-24526-4.2.2.3-007"
  "REQ-24526-4.2.2.3-019"]
def ruleRoute (x : Ctx) (a : AppInfo) (sessions : List Session) (est : Nas) (r : Rule) :
    Option Route :=
  match (r.orderedRsds x).findSome? (existingRoute x a sessions) with
  | some route => some route
  | none => (r.orderedRsds x).findSome? (newRoute x a r est)

/-! ## Local configuration -/

/-- Local configuration of an application: which existing session serves it, and what to
request otherwise. -/
structure LocalConfig where
  serves : Session → Bool
  request : Request

/-- The route from local configuration: an existing session it designates, otherwise a new
one if the NAS layer establishes it. -/
@[req "REQ-24526-4.2.2.2-039" "REQ-24526-4.2.2.3-023" "REQ-24526-4.2.2.3-024"]
def LocalConfig.route (c : LocalConfig) (sessions : List Session) (est : Nas) : Option Route :=
  match sessions.find? c.serves with
  | some s => some (.existing s.id false)
  | none => (tryRequests est [c.request]).map .new

/-- The same for the W-AGF and for a 5G-RG acting for an AUN3 device or connectivity group. -/
@[req "REQ-24526-4.2.2.3-032" "REQ-24526-4.2.2.3-033" "REQ-24526-4.2.2.3-037"
  "REQ-24526-4.2.2.3-038"]
def LocalConfig.routeForOthers := LocalConfig.route

/-! ## A set of rules -/

/-- Rules by increasing precedence value. -/
def sortRules (l : List Rule) : List Rule := l.mergeSort fun a b => a.precedence.toNat ≤ b.precedence.toNat

/-- The non-default rules that apply to the traffic, in evaluation order. -/
@[req "REQ-24526-4.2.2.2-004" "REQ-24526-4.2.2.3-002"]
def candidates (re : Bytes → Bytes → Bool) (a : AppInfo) (u : List Rule) : List Rule :=
  sortRules (u.filter fun r => !r.isDefault && r.applies re a)

/-- The default rules of a URSP (a valid URSP has at most one). -/
def defaults (re : Bytes → Bytes → Bool) (a : AppInfo) (u : List Rule) : List Rule :=
  sortRules (u.filter fun r => r.isDefault && r.applies re a)

/-- One step of the search: the non-default rules of a rule set, local configuration, or the
default rule of a rule set. -/
inductive Stage where
  | rules (u : List Rule)
  | localConfig
  | default (u : List Rule)

/-- Everything a selection depends on besides the stages. -/
structure Env where
  ctx : Ctx
  app : AppInfo
  re : Bytes → Bytes → Bool
  sessions : List Session
  nas : Nas
  /-- Local configuration of the application, `none` when there is none or it fails. -/
  localRoute : Option Route

/-- The route of one stage. -/
@[req "REQ-24526-4.2.2.2-035" "REQ-24526-4.2.2.2-037" "REQ-24526-4.2.2.2-041"
  "REQ-24526-4.2.2.3-020"]
def Env.stageRoute (e : Env) : Stage → Option Route
  | .rules u => (candidates e.re e.app u).findSome? (ruleRoute e.ctx e.app e.sessions e.nas)
  | .localConfig => e.localRoute
  | .default u => (defaults e.re e.app u).findSome? (ruleRoute e.ctx e.app e.sessions e.nas)

/-- Walks the stages until one gives a route. `none` means the upper layers are told of the
failure. -/
@[req "REQ-24526-4.2.2.2-036" "REQ-24526-4.2.2.2-042" "REQ-24526-4.2.2.3-021"
  "REQ-24526-4.2.2.3-029"]
def Env.select (e : Env) (stages : List Stage) : Option Route := stages.findSome? e.stageRoute

/-- Local configuration that forces offload or relay: the rules are not evaluated. -/
@[req "REQ-24526-4.2.2.2-001" "REQ-24526-4.2.2.2-002" "REQ-24526-4.2.2.2-003"]
def Env.route (e : Env) (forced : Option Route) (stages : List Stage) : Option Route :=
  match forced with
  | some r => some r
  | none => e.select stages

/-! ## Which rule sets, in which order -/

/-- A UE that has only one URSP. -/
@[req "REQ-24526-4.2.2.2-038" "REQ-24526-4.2.2.2-040"]
def stagesUe (u : List Rule) : List Stage := [.rules u, .localConfig, .default u]

/-- The 5G-RG for its own applications: rules, local configuration, default rule. -/
@[req "REQ-24526-4.2.2.3-022" "REQ-24526-4.2.2.3-025" "REQ-24526-4.2.2.3-028"]
def stagesRg (u : List Rule) : List Stage := [.rules u, .localConfig, .default u]

/-- A W-AGF, or a 5G-RG acting for an AUN3 device or connectivity group, tries the default
rule before local configuration. -/
@[req "REQ-24526-4.2.2.3-026" "REQ-24526-4.2.2.3-027" "REQ-24526-4.2.2.3-030"
  "REQ-24526-4.2.2.3-035"]
def stagesWagf (u : List Rule) : List Stage := [.rules u, .default u, .localConfig]

/-- When the W-AGF, or the 5G-RG acting for another device, finds no route at all, the upper
layers are told of the failure. -/
@[req "REQ-24526-4.2.2.3-031" "REQ-24526-4.2.2.3-034" "REQ-24526-4.2.2.3-036"
  "REQ-24526-4.2.2.3-039"]
def failureReported (result : Option Route) : Bool := result.isNone

/-- The stages of a device kind. -/
@[req "REQ-24526-4.2.2.3-001"]
def stagesFor (k : Kind) (u : List Rule) : List Stage :=
  match k with
  | .ue => stagesUe u
  | .rg => stagesRg u
  | .rgAun3 | .wagf => stagesWagf u

/-- With VPS URSP: the VPS URSP of the registered PLMN, then of its equivalent PLMN, then
the PG URSP, local configuration, and the default rules in the same order. `vps` and `eq`
are empty when the registered PLMN is not a visited PLMN. -/
@[req "REQ-24526-4.2.2.2-052" "REQ-24526-4.2.2.2-054" "REQ-24526-4.2.2.3-040"
  "REQ-24526-4.2.2.2-053"]
def stagesVps (vps eq pg : List Rule) : List Stage :=
  [.rules vps, .rules eq, .rules pg, .localConfig, .default vps, .default eq, .default pg]

/-- A 5G-RG with VPS URSP: the same order as a UE. -/
@[req "REQ-24526-4.2.2.3-041" "REQ-24526-4.2.2.3-042" "REQ-24526-4.2.2.2-055"]
def stagesVpsRg (vps eq pg : List Rule) : List Stage := stagesVps vps eq pg

/-- With VPS URSP in S1 mode only the PG URSP is used. -/
@[req "REQ-24526-4.4.2-003"]
def stagesVpsS1 (pg : List Rule) : List Stage := stagesUe pg

/-- A UE registered to a non-subscribed SNPN with credentials from a credentials holder:
the non-subscribed SNPN's rules, then the holder's, local configuration, and the default
rules in the same order. -/
@[req "REQ-24526-4.2.2.2-060" "REQ-24526-4.2.2.2-061" "REQ-24526-4.2.2.2-064"
  "REQ-24526-4.2.2.2-065"]
def stagesSnpn (nsnpn holder : List Rule) : List Stage :=
  [.rules nsnpn, .rules holder, .localConfig, .default nsnpn, .default holder]

/-- The order when the credentials holder is an SNPN or a PLMN: its signalled rules are the
second set of the non-subscribed SNPN search. -/
@[req "REQ-24526-4.2.2.2-062" "REQ-24526-4.2.2.2-063"]
def stagesSnpnHolder (nsnpn snpnRules plmnRules : List Rule) (holderIsSnpn : Bool) : List Stage :=
  stagesSnpn nsnpn (if holderIsSnpn then snpnRules else plmnRules)

/-- The URSPs a UE holds for one network. -/
structure Stored where
  signalled : Option (List Rule) := none
  /-- Pre-configured in the USIM (HPLMN). -/
  usim : Option (List Rule) := none
  /-- Pre-configured in the ME. -/
  me : Option (List Rule) := none

/-- The URSP in use: signalled before pre-configured, and the USIM before the ME. -/
@[req "REQ-24526-4.1-001" "REQ-24526-4.2.2.2-051" "REQ-24526-4.2.2.3-045"
  "REQ-24526-4.2.2.2-057"]
def Stored.active (s : Stored) : List Rule :=
  match s.signalled with
  | some u => u
  | none => match s.usim with
    | some u => u
    | none => s.me.getD []

/-! ## Enforcement reports (clause 4.2.4) -/

/-- The connection capabilities of a rule. -/
def Rule.connCaps (r : Rule) : List UInt8 :=
  r.td.flatMap fun c => match c with | .connCaps l => l | _ => []

/-- The connection capabilities to report when a rule is enforced, if a report is due. -/
@[req "REQ-24526-4.2.4-001"]
def enforcementReport (supported : Bool) (r : Rule) : Option (List UInt8) :=
  if supported && r.report == some true && !r.connCaps.isEmpty then some r.connCaps else none

/-- In EPS a report is held back until the UE is in 5GS. -/
@[req "REQ-24526-4.4.3-001"]
def reportNow (inEps : Bool) (pending : List (List UInt8)) : List (List UInt8) :=
  if inEps then [] else pending

end FiveGLean.TS24526
