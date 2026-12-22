/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.GxxSession

/-!
# TS 29.212 clause 4a.5.6 and 4a.5.7: session linking and multiple BBERFs

Which Gx session a Gateway Control session belongs to, which BBERF is primary, and how QoS
rules follow a BBERF relocation or an IP flow mobility routing rule.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The identity a session is established with. -/
structure SessionKey where
  careOfAddress : Option Nat := none
  framedAddress : Option Nat := none
  subscription : Option String := none
  apn : Option String := none
  ipCanType : Option String := none
  equipment : Option String := none
  deriving DecidableEq, Repr

/-- Whether two optional values agree; a missing value does not contradict. -/
def agreeWhenPresent {α : Type} [DecidableEq α] (a b : Option α) : Bool :=
  a.isNone || b.isNone || a == b

/-- APN matching follows TS 29.213 annex H; here it is the given relation. -/
@[req "REQ-29212-4.6-102"]
def apnMatches (matching : String → String → Bool) (a b : Option String) : Bool :=
  match a, b with
  | some x, some y => matching x y
  | _, _ => false

/-- A Gateway Control session without a PDN identifier and an IP-CAN session correspond if the
care-of address of the IP-CAN session is the address of the Gateway Control session and, if
both give it, the subscription matches. -/
@[req "REQ-29212-4.6-097" "REQ-29212-4.6-098" "REQ-29212-4.6-099" "REQ-29212-4.6-100"]
def linksWithoutApn (gateway ipCan : SessionKey) : Bool :=
  gateway.apn.isNone && ipCan.careOfAddress.isSome &&
  ipCan.careOfAddress == gateway.framedAddress &&
  agreeWhenPresent ipCan.subscription gateway.subscription

/-- With a PDN identifier, the APN, the subscription and the IP-CAN type have to match. -/
@[req "REQ-29212-4.6-103" "REQ-29212-4.6-104" "REQ-29212-4.6-105"]
def linksWithApn (matching : String → String → Bool) (gateway ipCan : SessionKey) : Bool :=
  apnMatches matching gateway.apn ipCan.apn && ipCan.subscription.isSome &&
  ipCan.subscription == gateway.subscription && ipCan.ipCanType == gateway.ipCanType

/-- Without a subscription identifier the linking uses the equipment identity. -/
@[req "REQ-29212-4.6-207"]
def linkIdentity (k : SessionKey) : Option String := k.subscription.orElse (fun _ => k.equipment)

/-- A session with a PDN identifier is linked to one Gx session only; one without may get
several. -/
@[req "REQ-29212-4.6-101" "REQ-29212-4.6-106"]
def linkedSessions (matching : String → String → Bool) (gateway : SessionKey)
    (gx : List (Nat × SessionKey)) : List Nat :=
  if gateway.apn.isNone then (gx.filter (fun s => linksWithoutApn gateway s.2)).map Prod.fst
  else ((gx.filter (fun s => linksWithApn matching gateway s.2)).map Prod.fst).take 1

theorem linkedSessions_apn_single (m : String → String → Bool) (g : SessionKey)
    (s : List (Nat × SessionKey)) (h : g.apn.isSome = true) : (linkedSessions m g s).length ≤ 1 := by
  have : g.apn.isNone = false := by
    cases hg : g.apn
    · simp [hg] at h
    · rfl
  simp only [linkedSessions, this, Bool.false_eq_true, ite_false, List.length_take]
  exact Nat.min_le_left _ _

/-- The linking decision at establishment. -/
inductive LinkDecision where
  | linkNow
  | onModification
  | pending
  deriving DecidableEq, Repr

/-- Without a PDN identifier the Gx session is determined at the next IP-CAN modification; with
one, at once, unless the indicator defers it. -/
@[req "REQ-29212-4.6-107" "REQ-29212-4.6-108" "REQ-29212-4.6-110" "REQ-29212-4.6-111"]
def linkDecision (hasPdn : Bool) (deferred : Option Bool) : LinkDecision :=
  if !hasPdn then .onModification
  else if deferred == some true then .pending else .linkNow

/-- A deferred session stays pending until a Gx establishment or modification carries the same
subscription, APN and IP-CAN type; then it is linked. -/
@[req "REQ-29212-4.6-112" "REQ-29212-4.6-113"]
def completesDeferred (gateway ipCan : SessionKey) : Bool :=
  gateway.subscription == ipCan.subscription && gateway.apn == ipCan.apn &&
  gateway.ipCanType == ipCan.ipCanType

/-- The conditions for a later modification are those of the establishment. -/
@[req "REQ-29212-4.6-109"]
def linksOnModification (matching : String → String → Bool) (gateway ipCan : SessionKey) : Bool :=
  linksWithoutApn gateway ipCan || linksWithApn matching gateway ipCan

/-- A Gateway Control session: the order of establishment and the IP-CAN type it reported. -/
structure GwSessionInfo where
  order : Nat
  ipCanType : String
  deriving DecidableEq, Repr

/-- The primary BBERF: among the sessions reporting the IP-CAN type the PCEF reported, the one
established last. -/
@[req "REQ-29212-4.6-114" "REQ-29212-4.6-115" "REQ-29212-4.6-116" "REQ-29212-4.6-117"]
def primarySession (pcefType : String) (sessions : List GwSessionInfo) : Option GwSessionInfo :=
  (sessions.filter (fun s => s.ipCanType == pcefType)).foldl
    (fun best s => match best with
      | none => some s
      | some b => if b.order ≤ s.order then some s else some b) none

/-- All other BBERF connections are non-primary. -/
@[req "REQ-29212-4.6-118"]
def nonPrimarySessions (pcefType : String) (sessions : List GwSessionInfo) : List GwSessionInfo :=
  sessions.filter (fun s => primarySession pcefType sessions != some s)

/-- The BBERFs are classified again when the PCEF reports a changed IP-CAN type and access
gateway. -/
@[req "REQ-29212-4.6-134" "REQ-29212-4.6-135"]
def reclassify (ipCanChanged anGwChanged : Bool) (newType : String) (sessions : List GwSessionInfo) :
    Option GwSessionInfo :=
  if ipCanChanged && anGwChanged then primarySession newType sessions else none

/-- Bearer control mode of a BBERF. -/
inductive Bbcm where
  | ueOnly | ueNw
  deriving DecidableEq, Repr

/-- A rule as linked to the IP-CAN session: its name, whether it is network initiated, whether
the default bearer carries it, and whether it needs a change at the PCEF to fit a non-primary
access. -/
structure LinkedRule where
  name : String
  networkInitiated : Bool
  defaultBearer : Bool
  needsPccChange : Bool
  deriving DecidableEq, Repr

/-- The rules provisioned in the answer to the initial request. -/
@[req "REQ-29212-4.6-120" "REQ-29212-4.6-121" "REQ-29212-4.6-122" "REQ-29212-4.6-123"]
def initialRules (mode : Bbcm) (primary : Bool) (rules : List LinkedRule) : List LinkedRule :=
  let applicable := if primary then rules else rules.filter (fun r => !r.needsPccChange)
  match mode with
  | .ueNw => applicable
  | .ueOnly => applicable.filter (·.defaultBearer)

theorem initialRules_nonPrimary (m : Bbcm) (rules : List LinkedRule) :
    ∀ r ∈ initialRules m false rules, r.needsPccChange = false := by
  intro r hr
  cases m <;> simp_all [initialRules, List.mem_filter]

/-- A non-primary BBERF's UE-initiated request is granted only if the PCC rules need no change;
otherwise it is refused with `TRAFFIC_MAPPING_INFO_REJECTED`. -/
@[req "REQ-29212-4.6-124" "REQ-29212-4.6-125" "REQ-29212-4.6-126"]
def nonPrimaryModification (alignedRulesUnchanged : Bool) (created : List LinkedRule) :
    Except Nat (List LinkedRule) :=
  if alignedRulesUnchanged then .ok created else .error 5144

/-- Other events from the primary BBERF are answered with rule changes. -/
@[req "REQ-29212-4.6-127" "REQ-29212-4.6-128"]
def updateAnswerChangesRules (primary : Bool) (requestType : GwRequestType) : Bool :=
  primary && requestType == .updateRequest

/-- Unsolicited rules go to the BBERFs in network-initiated mode, with the network-initiated
rules. -/
@[req "REQ-29212-4.6-129"]
def unsolicitedRules (mode : Bbcm) (rules : List LinkedRule) : List LinkedRule :=
  match mode with
  | .ueNw => rules.filter (·.networkInitiated)
  | .ueOnly => []

/-- A failed installation at the primary BBERF removes the rules everywhere else; at a
non-primary one it has no further effect. -/
@[req "REQ-29212-4.6-130" "REQ-29212-4.6-131" "REQ-29212-4.6-132" "REQ-29212-4.6-133"]
def removalsAfterFailure (primaryFailed : Bool) (others : List Nat) (rules : List String) :
    List (Nat × List String) :=
  if primaryFailed then others.map (fun o => (o, rules)) else []

theorem removalsAfterFailure_nonPrimary (o : List Nat) (r : List String) :
    removalsAfterFailure false o r = [] := rfl

/-- Events the PCEF subscribes to are provisioned in the primary BBERF only. -/
@[req "REQ-29212-4.6-136" "REQ-29212-4.6-149" "REQ-29212-4.6-150"]
def primaryOnlySubscriptions (primary : Bool) (pcefEvents : List String) : List String :=
  if primary then pcefEvents else []

/-- A routing rule of IP flow mobility received from the PCEF. -/
structure FlowRoute where
  filters : List Filter
  precedence : Nat
  bbf : Nat
  deriving DecidableEq, Repr

/-- The PCRF stores the routing rules of the session. -/
@[req "REQ-29212-4.6-137" "REQ-29212-4.6-138"]
def storeRoutes (stored new : List FlowRoute) : List FlowRoute := stored ++ new

/-- The BBF of a service data flow: that of the routing rule, lowest precedence value first, one
of whose filters is among the filters of the flow; else the default route. -/
@[req "REQ-29212-4.6-139" "REQ-29212-4.6-141" "REQ-29212-4.6-142"]
def routeOf (routes : List FlowRoute) (defaultBbf : Nat) (flow : List Filter) : Nat :=
  ((routes.mergeSort (fun a b => decide (a.precedence ≤ b.precedence))).find?
    (fun r => r.filters.any (fun f => flow.contains f))).map (·.bbf) |>.getD defaultBbf

theorem routeOf_no_routes (d : Nat) (f : List Filter) : routeOf [] d f = d := by
  simp [routeOf]

/-- When the BBF is a BBERF, it gets the QoS rules. -/
@[req "REQ-29212-4.6-140"]
def needsQosRules (isBberf : Nat → Bool) (bbf : Nat) : Bool := isBberf bbf

/-- What the PCRF does when a flow moves from one BBF to another: rules are removed at a source
BBERF and installed at a target BBERF. -/
@[req "REQ-29212-4.6-144"]
def moveFlow (isBberf : Nat → Bool) (source target : Nat) : List (Nat × String) :=
  if source = target then []
  else (if isBberf source then [(source, "QoS-Rule-Remove")] else []) ++
    (if isBberf target then [(target, "QoS-Rule-Install")] else [])

theorem moveFlow_same (b : Nat → Bool) (s : Nat) : moveFlow b s s = [] := by
  simp [moveFlow]

/-- With IFOM, a changed IP-CAN type reported with a routing rule change adds the type to the
session. -/
@[req "REQ-29212-4.6-145"]
def ipCanTypesAfter (current : List String) (received : String) (routingRuleChange : Bool) :
    List String :=
  if received ∈ current then current
  else if routingRuleChange then current ++ [received] else [received]

/-- The PCRF may select a different bearer control mode for each BBF. -/
@[req "REQ-29212-4.6-143"]
def modeFor (modes : List (Nat × Bbcm)) (bbf : Nat) : Bbcm :=
  (modes.find? (fun m => m.1 == bbf)).map Prod.snd |>.getD .ueOnly

/-- A new BBERF may get updated rules to fit the target access. -/
@[req "REQ-29212-4.6-119"]
def rulesForAccess (supports : String → Bool) (rules : List LinkedRule) : List LinkedRule :=
  rules.filter (fun r => supports r.name)

end FiveGLean.TS29212
