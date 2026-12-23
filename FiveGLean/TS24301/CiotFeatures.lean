/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 clauses 5.3.15 to 5.3.17, 5.3.20 and 5.3.23.1: optional features

Computable model of the CIoT EPS optimizations, enhanced coverage restriction, service gap
control, the UE radio capability ID signalling and access technology restriction. Every `@[req]`
declaration cites at most four requirements, all of which it encodes.
-/

namespace FiveGLean.TS24301.Ciot

open FiveGLean.Spec

/-! ## CIoT EPS optimizations -/

/-- What one side supports. -/
structure Support where
  cp : Bool
  up : Bool
  noPdn : Bool
  s1u : Bool
  headerCompression : Bool
  overheadReduction : Bool
  smsWithoutCombined : Bool
  mtEdtCp : Bool
  mtEdtUp : Bool
  deriving DecidableEq, Repr

/-- The dependencies between the indications. -/
@[req "REQ-24301-5.3.15-007", req "REQ-24301-5.3.15-010", req "REQ-24301-5.3.15-016",
  req "REQ-24301-5.3.15-025"]
def Support.consistent (s : Support) : Bool :=
  (!s.overheadReduction || s.cp) && (!s.up || s.s1u)

/-- The indications a UE may send in the attach request, with its preference. -/
structure Indication where
  support : Support
  preferCpEps : Option Bool
  preferCp5g : Option Bool
  esmDummy : Bool
  deriving DecidableEq, Repr

/-- Support, SMS request and separate EPS and 5GS preferences. -/
@[req "REQ-24301-5.3.15-001", req "REQ-24301-5.3.15-002", req "REQ-24301-5.3.15-003",
  req "REQ-24301-5.3.15-004"]
def indicate (s : Support) (eps five : Option Bool) : Indication :=
  ⟨s, eps, five, false⟩

/-- Without a PDN connection the attach may carry an ESM DUMMY MESSAGE. -/
@[req "REQ-24301-5.3.15-015"]
def withEsmDummy (i : Indication) (wanted : Bool) : Indication :=
  { i with esmDummy := wanted && i.support.noPdn }

/-- Radio access mode. -/
inductive Mode where
  | nbS1
  | wbS1
  deriving DecidableEq, Repr

/-- Overhead reduction is optional per mode, for UE and network alike. -/
@[req "REQ-24301-5.3.15-005", req "REQ-24301-5.3.15-006", req "REQ-24301-5.3.15-008",
  req "REQ-24301-5.3.15-009"]
def overheadIn (supportsNb supportsWb : Bool) : Mode → Bool
  | .nbS1 => supportsNb
  | .wbS1 => supportsWb

/-- Data transfer procedures with overhead reduction. -/
inductive Transfer where
  | serviceRequest
  | emmDataTransport
  deriving DecidableEq, Repr

/-- UE initiated transfer when both support the reduction. -/
@[req "REQ-24301-5.3.15-011", req "REQ-24301-5.3.15-012", req "REQ-24301-5.3.15-013"]
def ueTransfers (ue net : Support) : List Transfer :=
  if ue.overheadReduction && net.overheadReduction then [.serviceRequest, .emmDataTransport]
  else []

/-- Network initiated transfer uses EMM data transport. -/
@[req "REQ-24301-5.3.15-014"]
def netTransfers (ue net : Support) : List Transfer :=
  if ue.overheadReduction && net.overheadReduction then [.emmDataTransport] else []

/-- A UE with control plane optimization may indicate MT-EDT; the network may then use it. -/
@[req "REQ-24301-5.3.15-017", req "REQ-24301-5.3.15-018"]
def cpMtEdt (ue : Support) (cpAccepted data : Bool) : Bool :=
  ue.cp && ue.mtEdtCp && cpAccepted && data

/-- The user plane counterpart. -/
@[req "REQ-24301-5.3.15-019", req "REQ-24301-5.3.15-020"]
def upMtEdt (ue : Support) (upAccepted data : Bool) : Bool :=
  ue.up && ue.mtEdtUp && upAccepted && data

/-- The type of PDN connection the MME chooses. -/
inductive PdnKind where
  | scefNonIp
  | sgi
  deriving DecidableEq, Repr

/-- The "Control plane only" indication: always for SCEF, for SGi following the existing SGi
connections. -/
@[req "REQ-24301-5.3.15-021", req "REQ-24301-5.3.15-022", req "REQ-24301-5.3.15-023",
  req "REQ-24301-5.3.15-024"]
def controlPlaneOnly (k : PdnKind) (existingSgiWithIndication : Bool) : Bool :=
  match k with
  | .scefNonIp => true
  | .sgi => existingSgiWithIndication

/-- Use only what the broadcast says is supported. -/
@[req "REQ-24301-5.3.15-026", req "REQ-24301-5.3.15-027"]
def mayUse (broadcast : Option Support) (cpWanted upWanted : Bool) : Bool × Bool :=
  match broadcast with
  | some b => (cpWanted && b.cp, upWanted && b.up)
  | none => (cpWanted, upWanted)

/-- What the UE passes to the lower layers when requesting an RRC connection. -/
structure Lower where
  noPdn : Bool
  cp : Bool
  up : Bool
  deriving DecidableEq, Repr

/-- In NB-S1 mode EMM-REGISTERED without PDN connection and user plane optimization are passed
(S1-U data transfer counts as the latter); in WB-S1 mode control plane optimization too. -/
@[req "REQ-24301-5.3.15-028", req "REQ-24301-5.3.15-029", req "REQ-24301-5.3.15-030"]
def passToLower (m : Mode) (noPdn cp up s1u : Bool) : Lower :=
  ⟨noPdn, m = .wbS1 && cp, up || s1u⟩

/-! ## Restriction of enhanced coverage -/

/-- The UE indicates support for the restriction. -/
@[req "REQ-24301-5.3.16-002", req "REQ-24301-5.3.16-003"]
def indicatesRestriction (m : Mode) (ceModeA ceModeB : Bool) : Bool :=
  match m with
  | .nbS1 => true
  | .wbS1 => ceModeA || ceModeB

/-- The operator may forbid enhanced coverage, in the registered and equivalent PLMNs. -/
@[req "REQ-24301-5.3.16-001", req "REQ-24301-5.3.16-004"]
def mayUseEnhanced (restricted : Bool) (registered : Nat) (equivalent : List Nat) (plmn : Nat) :
    Bool :=
  !(restricted && (plmn = registered || plmn ∈ equivalent))

/-- NAS timers are computed by the network per the coverage class of clause 4.8. -/
@[req "REQ-24301-5.3.16-005"]
def timerValue (base extension : Nat) (coverageExtended : Bool) : Nat :=
  if coverageExtended then base + extension else base

/-! ## Service gap control -/

/-- The MME holds SGC active when it supports it and has a value; it gives T3447 to supporting
UEs. -/
@[req "REQ-24301-5.3.17-001", req "REQ-24301-5.3.17-002", req "REQ-24301-5.3.17-003"]
def t3447InAccept (netSupports ueSupports : Bool) (contextValue : Option Nat) : Option Nat :=
  if netSupports && ueSupports then contextValue else none

/-- What established the connection. -/
structure Origin where
  paging : Bool
  attachWithoutPdn : Bool
  tauWithoutActive : Bool
  deriving DecidableEq, Repr

/-- The connections after which no service gap starts. -/
@[req "REQ-24301-5.3.17-007", req "REQ-24301-5.3.17-008", req "REQ-24301-5.3.17-009"]
def Origin.exempt (o : Origin) : Bool := o.paging || o.attachWithoutPdn || o.tauWithoutActive

/-- The UE stores the value and starts T3447 at release. -/
@[req "REQ-24301-5.3.17-004", req "REQ-24301-5.3.17-005", req "REQ-24301-5.3.17-006"]
def ueStarts (supports : Bool) (stored : Option Nat) (o : Origin) : Option Nat :=
  match stored with
  | some v => if supports && v ≠ 0 && !o.exempt then some v else none
  | none => none

/-- The network's value: four minutes less when a supporting UE received it. -/
@[req "REQ-24301-5.3.17-010", req "REQ-24301-5.3.17-011", req "REQ-24301-5.3.17-012"]
def netStarts (value : Nat) (ueSupports sentNonZero : Bool) (o : Origin) : Option Nat :=
  if o.exempt then none
  else if ueSupports && sentNonZero then some (value - 240) else some value

/-- A running timer and the value to use at the next start. -/
structure Gap where
  running : Option Nat
  value : Nat
  deriving DecidableEq, Repr

/-- After the move from N1 to S1 mode a running T3447 stays; the received value is used next. -/
@[req "REQ-24301-5.3.17-013", req "REQ-24301-5.3.17-014", req "REQ-24301-5.3.17-015"]
def onReceivedAfterInterworking (g : Gap) (received : Nat) : Gap := { g with value := received }

/-- Going back to connected mode does not stop the timer. -/
@[req "REQ-24301-5.3.17-016"]
def onConnected (g : Gap) : Gap := g

/-- Remaining time after switch off, `t1` left and `t` elapsed if known. -/
@[req "REQ-24301-5.3.17-018", req "REQ-24301-5.3.17-019", req "REQ-24301-5.3.17-020"]
def resume (t1 : Nat) : Option Nat → Option Nat
  | some t => if t < t1 then some (t1 - t) else none
  | none => some t1

/-- After switch on with the same USIM the timer resumes. -/
@[req "REQ-24301-5.3.17-017"]
def afterSwitchOn (sameUsim : Bool) (t1 : Nat) (t : Option Nat) : Option Nat :=
  if sameUsim then resume t1 t else none

/-! ## UE radio capability ID signalling -/

/-- The procedure in which the UE signals availability. -/
inductive Procedure where
  | attach
  | tau
  deriving DecidableEq, Repr

/-- What the UE puts in a request. -/
structure Request where
  racsBit : Bool
  available : Bool
  updateNeeded : Bool
  urcida : Bool
  deriving DecidableEq, Repr

/-- A RACS UE sets the bit and reports an applicable ID. -/
@[req "REQ-24301-5.3.20-001", req "REQ-24301-5.3.20-002", req "REQ-24301-5.3.20-003",
  req "REQ-24301-5.3.20-011"]
def request (racs applicableId : Bool) (_p : Procedure) : Request :=
  ⟨racs, racs && applicableId, false, false⟩

/-- A new radio configuration: a tracking area update saying so, with availability if any. -/
@[req "REQ-24301-5.3.20-005", req "REQ-24301-5.3.20-006"]
def onNewConfiguration (applicableId : Bool) : Request :=
  ⟨true, applicableId, true, applicableId⟩

/-- The ID is sent in SECURITY MODE COMPLETE when the network asks. -/
@[req "REQ-24301-5.3.20-004"]
def inSecurityModeComplete (requested : Bool) (id : Option Nat) : Option Nat :=
  if requested then id else none

/-- A stored assignment: PLMN, radio configuration and ID. -/
abbrev Entry := Nat × Nat × Nat

/-- Store at least the last 16 assignments with their PLMN and configuration. -/
@[req "REQ-24301-5.3.20-007", req "REQ-24301-5.3.20-008"]
def store (l : List Entry) (plmn config id : Nat) : List Entry :=
  ((plmn, config, id) :: l.filter fun e => !(e.1 = plmn && e.2.1 = config)).take 16

/-- An assigned ID is used only in the assigning PLMN, never in an equivalent one. -/
@[req "REQ-24301-5.3.20-009"]
def lookup (l : List Entry) (plmn config : Nat) : Option Nat :=
  (l.find? fun e => e.1 = plmn && e.2.1 = config).map (·.2.2)

/-- A deletion indication removes the serving network's IDs and starts a tracking area update. -/
@[req "REQ-24301-5.3.20-010", req "REQ-24301-5.3.20-016"]
def onDeletion (l : List Entry) (plmn : Nat) : List Entry × Bool :=
  (l.filter fun e => e.1 ≠ plmn, true)

/-- What the network does with a request. -/
inductive NetAction where
  | mustRetrieve
  | mayRetrieve
  | nothing
  deriving DecidableEq, Repr

/-- Retrieval by security mode control. -/
@[req "REQ-24301-5.3.20-012", req "REQ-24301-5.3.20-013", req "REQ-24301-5.3.20-014"]
def netRetrieval (p : Procedure) (r : Request) (idInContext : Bool) : NetAction :=
  if !r.available then .nothing
  else match p with
    | .attach => .mustRetrieve
    | .tau => if r.urcida && !idInContext then .mustRetrieve else .mayRetrieve

/-- The network may assign an ID to a RACS UE. -/
@[req "REQ-24301-5.3.20-015"]
def assign (racs : Bool) (id : Nat) : Option Nat := if racs then some id else none

/-! ## Access technology restriction -/

/-- A restriction of an access technology subject to utilization comes from subscription data or,
without it, local configuration; other technologies are untouched unless configuration says so. -/
@[req "REQ-24301-5.3.23.1-001", req "REQ-24301-5.3.23.1-002"]
def restricted (subscription : Option Bool) (subjectInSubscription subjectInConfig config : Bool) :
    Bool :=
  match subscription with
  | some s => (subjectInSubscription || subjectInConfig) && s
  | none => config

/-- The UE passes the updated restriction list to the lower layers. -/
@[req "REQ-24301-5.3.23.1-003"]
def toLowerLayers (_old new : List (Nat × Nat)) : List (Nat × Nat) := new

end FiveGLean.TS24301.Ciot
