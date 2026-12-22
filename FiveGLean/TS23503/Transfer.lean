/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.503 clauses 6.1.2.3, 6.1.2.4 and 6.1.2.7: PFD management and data transfer policies

Packet flow descriptions provided by an application service provider through the NEF (PFDF),
and the negotiation of time windows for background data transfer (BDT) and planned data
transfer with QoS requirements (PDTQ).
-/

namespace FiveGLean.TS23503.Transfer

open FiveGLean.Spec

/-! ## PFD management (6.1.2.3) -/

/-- The source of a packet flow description. -/
inductive PfdSource where
  | asp | nwdaf
  deriving DecidableEq, Repr

/-- A packet flow description of an application identifier; there may be several types. -/
@[req "REQ-23503-6.1.2.3.2-001" "REQ-23503-6.1.2.3.2-002"]
structure Pfd where
  appId : String
  pfdId : Nat
  kind : String
  content : String
  source : PfdSource := .asp
  deriving DecidableEq, Repr

/-- The PFDs of one repository. -/
abbrev Pfds := List Pfd

/-- Provide or replace a PFD: the newest one with an identifier overwrites any other. -/
@[req "REQ-23503-6.1.2.3.1-001" "REQ-23503-6.1.2.3.1-002" "REQ-23503-6.1.2.3.1-013"]
def provide (p : Pfds) (x : Pfd) : Pfds :=
  x :: p.filter fun y => !(y.appId == x.appId && y.pfdId == x.pfdId)

/-- Remove some or all PFDs of an application identifier. -/
def removePfds (p : Pfds) (app : String) (ids : List Nat) : Pfds :=
  p.filter fun y => !(y.appId == app && (ids.isEmpty || ids.contains y.pfdId))

theorem provide_latest (p : Pfds) (x : Pfd) :
    ∀ y ∈ provide p x, y.appId = x.appId → y.pfdId = x.pfdId → y = x := by
  intro y hy h1 h2
  unfold provide at hy
  rcases List.mem_cons.1 hy with rfl | hy
  · rfl
  · have := (List.mem_filter.1 hy).2
    simp [h1, h2] at this

theorem removePfds_all (p : Pfds) (app : String) : ∀ y ∈ removePfds p app [], y.appId ≠ app := by
  intro y hy
  have := (List.mem_filter.1 hy).2
  simpa using this

/-- When the removal or change of PFDs leaves a running application instance impossible to
stop, the SMF may report the application stop to the PCF. -/
@[req "REQ-23503-6.1.2.3.1-003"]
def reportStop (detectable : Pfds → Bool) (p : Pfds) (running : Bool) : Bool :=
  running && !detectable p

/-- A request of the application service provider with the delay it allows. -/
structure PfdRequest where
  asp : String
  externalAppId : String
  allowedDelay : Nat
  deriving DecidableEq, Repr

/-- What the NEF knows about authorization: authorized providers, the minimum delay of the
SLA, the internal identifiers of external ones and its default caching time. -/
structure NefConfig where
  authorized : List String
  minimumDelay : Nat := 0
  internalId : String → Option String
  defaultCaching : Nat
  caching : List (String × Nat) := []

/-- The NEF checks that the provider may manage the PFDs and may ask for the delay, against
the minimum of the SLA, and translates the external identifier to the internal one. -/
@[req "REQ-23503-6.1.2.3.1-004" "REQ-23503-6.1.2.3.1-005" "REQ-23503-6.1.2.3.1-006"
  "REQ-23503-6.1.2.3.1-007"]
def nefAccept (c : NefConfig) (r : PfdRequest) : Option (String × Nat) :=
  if c.authorized.contains r.asp && c.minimumDelay ≤ r.allowedDelay then
    (c.internalId r.externalAppId).map (·, r.allowedDelay)
  else none

theorem nefAccept_authorized {c r x} (h : nefAccept c r = some x) :
    r.asp ∈ c.authorized ∧ c.minimumDelay ≤ r.allowedDelay ∧
      c.internalId r.externalAppId = some x.1 := by
  unfold nefAccept at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hc
    cases hi : c.internalId r.externalAppId with
    | none => simp [hi] at h
    | some i =>
      simp only [hi, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨hc.1, hc.2, rfl⟩
  · cases h

/-- The two ways the SMF gets PFDs: it pulls them, or the NEF pushes them. -/
@[req "REQ-23503-6.1.2.3.1-008" "REQ-23503-6.1.2.3.1-009"]
inductive Retrieval where
  | pull (cachingSeconds : Option Nat) | push
  deriving DecidableEq, Repr

/-- When only pull is used and the allowed delay is shorter than the caching time, the NEF
may still store the PFDs, and it then tells the provider that they were stored with the
caching time, because the delay could not be met. -/
@[req "REQ-23503-6.1.2.3.1-010" "REQ-23503-6.1.2.3.1-011"]
def pullOnlyAnswer (c : NefConfig) (app : String) (allowedDelay : Nat) : Option Nat :=
  let caching := (c.caching.lookup app).getD c.defaultCaching
  if allowedDelay < caching then some caching else none

theorem pullOnlyAnswer_met {c a d} (h : pullOnlyAnswer c a d = none) :
    (c.caching.lookup a).getD c.defaultCaching ≤ d := by
  simp only [pullOnlyAnswer] at h
  split at h
  · cases h
  · omega

/-- The SMF pushes an updated PFD set to the UPF while rules for the application are active. -/
@[req "REQ-23503-6.1.2.3.1-012"]
def provisionUpf (activeRules : Bool) (upf updated : Pfds) : Pfds :=
  if activeRules then updated else upf

/-- The SMF manages preconfigured PFDs and those of the NEF at the UPF, the NEF ones
overriding preconfigured ones with the same identifier. -/
@[req "REQ-23503-6.1.2.3.1-014"]
def upfPfds (preconfigured fromNef : Pfds) : Pfds := fromNef.foldl provide preconfigured

/-- Whether the SMF retrieves PFDs for an application is up to its configuration. -/
@[req "REQ-23503-6.1.2.3.1-015"]
def retrievalNeeded (config : String → Bool) (app : String) : Bool := config app

/-- An AF request with an application identifier may make the PCF activate or provision a
rule in the SMF. -/
@[req "REQ-23503-6.1.2.3.1-016"]
def ruleForAfRequest (operatorActivates : Bool) (appId : String) : Option String :=
  if operatorActivates then some ("rule:" ++ appId) else none

/-! ### PFDs determined from analytics -/

/-- The NEF may subscribe to PFD determination analytics, and create PFDs with NWDAF as the
source. -/
@[req "REQ-23503-6.1.2.3.1-017" "REQ-23503-6.1.2.3.1-018"]
def createFromAnalytics (p : Pfds) (app : String) (found : List (Nat × String)) : Pfds :=
  found.foldl (fun acc f => provide acc ⟨app, f.1, "analytics", f.2, .nwdaf⟩) p

/-- Whether the NEF may modify or delete a PFD on the basis of analytics: only one it created
from analytics, unless the provider's owner agreed that changes to its PFDs are permitted. -/
@[req "REQ-23503-6.1.2.3.1-019" "REQ-23503-6.1.2.3.1-020"]
def mayChangeFromAnalytics (agreed : Bool) (p : Pfd) : Bool := p.source == .nwdaf || agreed

theorem analytics_cannot_touch_asp (p : Pfd) (h : p.source = .asp) :
    mayChangeFromAnalytics false p = false := by
  simp [mayChangeFromAnalytics, h]

/-- When the NEF unsubscribes it deletes all PFDs of the application that came from the
analytics. -/
@[req "REQ-23503-6.1.2.3.1-021"]
def onUnsubscribe (p : Pfds) (app : String) : Pfds :=
  p.filter fun y => !(y.appId == app && y.source == .nwdaf)

theorem onUnsubscribe_keeps_asp (p : Pfds) (a : String) (x : Pfd) (h : x ∈ p)
    (hs : x.source = .asp) : x ∈ onUnsubscribe p a :=
  List.mem_filter.2 ⟨h, by simp [hs]⟩

/-- Updates from analytics are distributed in the same way, push or pull, as those of the
provider. -/
@[req "REQ-23503-6.1.2.3.1-022"]
theorem analytics_updates_distributed (updated upf : Pfds) :
    provisionUpf true upf updated = updated := rfl

/-! ## Data transfer policies (6.1.2.4 and 6.1.2.7) -/

/-- The two kinds of negotiated data transfer. -/
inductive TransferKind where
  | bdt | pdtq
  deriving DecidableEq, Repr

/-- A time window. -/
structure Window where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- The request of an AF for a transfer: the provider, the desired windows, the QoS or the
volume, and optionally network area information and a notification request. -/
@[req "REQ-23503-6.1.2.4-001" "REQ-23503-6.1.2.4-002" "REQ-23503-6.1.2.7-001"
  "REQ-23503-6.1.2.7-002"]
structure TransferRequest where
  kind : TransferKind
  aspId : String
  volumePerUe : Nat := 0
  ueCount : Nat
  windows : List Window
  externalGroup : Option String := none
  qosReference : Option String := none
  qosParameters : Option (List (String × Nat)) := none
  alternativeRequirements : List String := []
  area : Option (List Nat) := none
  serverAddress : Option String := none
  notify : Bool := false
  energy : Bool := false
  deriving Repr

/-- A request is complete when it names the provider, how many UEs, the windows and, for a
PDTQ, a QoS reference or individual parameters. -/
def TransferRequest.complete (r : TransferRequest) : Bool :=
  r.aspId != "" && r.ueCount != 0 && !r.windows.isEmpty &&
    (r.kind != .pdtq || (r.qosReference.isSome || r.qosParameters.isSome))

/-- The area of a request: a geographical area, or a list of tracking areas, NG-RAN nodes or
cells. -/
@[req "REQ-23503-6.1.2.7-003"]
inductive NetworkArea where
  | geographic (shape : String)
  | areaOfInterest (tais : List Nat) (ranNodes : List Nat) (cells : List Nat)
  deriving DecidableEq, Repr

/-- The NEF may map the provider identifier to a DNN and S-NSSAI, and the PCF may do the
mapping itself if the NEF did not. -/
@[req "REQ-23503-6.1.2.4-003" "REQ-23503-6.1.2.4-008"]
def mapAsp (fromNef : Option (String × String)) (pcfConfig : String → Option (String × String))
    (asp : String) : Option (String × String) :=
  fromNef.or (pcfConfig asp)

theorem mapAsp_nef (p : String × String) (c a) : mapAsp (some p) c a = some p := rfl

/-- The server address may come from the AF or local configuration; it is used for both the
URSP rule of the application and the PCC rule of its traffic. -/
@[req "REQ-23503-6.1.2.4-004"]
def serverRules (fromAf : Option String) (configured : Option String) :
    Option (String × String) :=
  (fromAf.or configured).map fun a => ("URSP rule for " ++ a, "PCC rule for " ++ a)

/-- A transfer policy: a time window and, for PDTQ, the QoS that applies in it. -/
structure TransferPolicy where
  id : Nat
  window : Window
  deriving DecidableEq, Repr

/-- The PCF first retrieves the stored policies of all providers from the UDR, may retrieve
analytics, then determines one or more policies from the request, the analytics and the
other information. -/
@[req "REQ-23503-6.1.2.4-005" "REQ-23503-6.1.2.4-006" "REQ-23503-6.1.2.4-007"
  "REQ-23503-6.1.2.7-004"]
def determine (stored : List TransferPolicy) (congested : Window → Bool)
    (r : TransferRequest) : List TransferPolicy :=
  (r.windows.filter fun w => !congested w).zipIdx.map fun p => ⟨stored.length + p.2, p.1⟩

/-- The analytics the PCF may subscribe to, and how it may be told. -/
@[req "REQ-23503-6.1.2.7-005" "REQ-23503-6.1.2.7-006"]
inductive Reporting where
  | threshold | periodic
  deriving DecidableEq, Repr

/-- The PCF determines the policies from the request and analytics. -/
@[req "REQ-23503-6.1.2.7-007"]
theorem determine_from_request {s c r p} (h : p ∈ determine s c r) : p.window ∈ r.windows := by
  unfold determine at h
  obtain ⟨⟨w, i⟩, hw, rfl⟩ := List.mem_map.1 h
  have := (List.mem_zipIdx' hw).2
  rw [this]
  exact (List.mem_filter.1 (List.getElem_mem _)).1

/-- The PCF answers with the candidate list and a reference identifier. -/
@[req "REQ-23503-6.1.2.4-009" "REQ-23503-6.1.2.7-008"]
structure Offer where
  referenceId : Nat
  candidates : List TransferPolicy
  deriving DecidableEq, Repr

/-- The AF selects one candidate and tells the PCF. With one candidate there is nothing to
choose. -/
@[req "REQ-23503-6.1.2.4-010" "REQ-23503-6.1.2.7-009"]
def select (o : Offer) (choice : Option Nat) : Option TransferPolicy :=
  match o.candidates with
  | [p] => some p
  | _ => choice.bind fun i => o.candidates.find? (·.id == i)

theorem select_offered {o c p} (h : select o c = some p) : p ∈ o.candidates := by
  unfold select at h
  split at h
  · rename_i q hq
    simp only [Option.some.injEq] at h
    subst h; rw [hq]; simp
  · cases c with
    | none => simp at h
    | some i => exact List.mem_of_find?_eq_some h

/-- A PCF serving the UE may get the reference identifier from the application data in the
UDR, by reading it or subscribing to its changes. -/
@[req "REQ-23503-6.1.2.4-011"]
def referenceFromUdr (data : List (Nat × Nat)) (ue : Nat) : Option Nat := data.lookup ue

/-- When the PCF updates the UE: at once, on entering the area of the policy, or when its
window approaches. -/
@[req "REQ-23503-6.1.2.4-012"]
inductive UpdateTiming where
  | immediately | onEnteringArea | nearWindow
  deriving DecidableEq, Repr

/-- The route selection validation criteria of the UE: a PDU session is set up only when the
time and location hold. -/
@[req "REQ-23503-6.1.2.4-013"]
def criteriaHold (w : Window) (area : Option (List Nat)) (now tai : Nat) : Bool :=
  decide (w.start ≤ now ∧ now < w.stop) && area.all (·.contains tai)

/-- The PCF may reject an SM policy association for the S-NSSAI and DNN of a policy whose
validation criteria are not met, and may release the session later when they stop to be
met. It rejects a request corresponding to an invalid policy. -/
@[req "REQ-23503-6.1.2.4-014" "REQ-23503-6.1.2.4-015" "REQ-23503-6.1.2.4-019"]
def admitTransferSession (valid : Bool) (criteria : Bool) : Bool := valid && criteria

theorem invalid_policy_rejected (c : Bool) : admitTransferSession false c = false := rfl

/-- The PCF may subscribe to network performance for the area and window of a policy, with a
reporting threshold. -/
@[req "REQ-23503-6.1.2.4-016" "REQ-23503-6.1.2.7-010"]
def subscriptionFor (p : TransferPolicy) (threshold : Option Nat) (periodic : Bool) :
    Window × Option Nat × Bool := (p.window, threshold, periodic)

/-- A renegotiation after analytics: with a new candidate and an AF that accepts
renegotiation the policy may be replaced; otherwise the previous one is kept and the
provider is not contacted. -/
@[req "REQ-23503-6.1.2.4-017" "REQ-23503-6.1.2.4-018" "REQ-23503-6.1.2.7-011"
  "REQ-23503-6.1.2.7-014"]
def renegotiate (old : TransferPolicy) (candidate : Option TransferPolicy)
    (afAccepts : Bool) : TransferPolicy × Bool :=
  match candidate with
  | some c => if afAccepts then (c, true) else (old, false)
  | none => (old, false)

theorem renegotiate_keeps (old : TransferPolicy) (c : Option TransferPolicy) (a : Bool)
    (h : c = none ∨ a = false) : renegotiate old c a = (old, false) := by
  rcases h with rfl | rfl
  · rfl
  · cases c <;> rfl

/-- With periodic reporting the PCF decides from the latest analytics and the selected
policy whether to update it, and may then try to renegotiate. -/
@[req "REQ-23503-6.1.2.7-012" "REQ-23503-6.1.2.7-013"]
def onPeriodic (stillSuitable : TransferPolicy → Bool) (selected : TransferPolicy)
    (candidate : Option TransferPolicy) (afAccepts : Bool) : TransferPolicy :=
  if stillSuitable selected then selected
  else (renegotiate selected candidate afAccepts).1

theorem onPeriodic_suitable (f : TransferPolicy → Bool) (s c a) (h : f s = true) :
    onPeriodic f s c a = s := by
  simp [onPeriodic, h]

/-- When told of new candidates the AF may select one and tell the PCF; if it selects none,
the previous policy is kept. -/
@[req "REQ-23503-6.1.2.4-020" "REQ-23503-6.1.2.7-015" "REQ-23503-6.1.2.7-016"]
def afReselect (previous : TransferPolicy) (offer : Offer) (choice : Option Nat) :
    TransferPolicy :=
  (choice.bind fun i => offer.candidates.find? (·.id == i)).getD previous

theorem afReselect_none (p : TransferPolicy) (o : Offer) : afReselect p o none = p := rfl

end FiveGLean.TS23503.Transfer
