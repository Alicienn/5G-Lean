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

/-- A UE supporting control plane optimization may indicate support for control plane MT-EDT. -/
@[req "REQ-24301-5.3.15-017"]
def withCpMtEdt (ue : Support) (wanted : Bool) : Support := { ue with mtEdtCp := ue.cp && wanted }

/-- A UE supporting user plane optimization may indicate support for user plane MT-EDT. -/
@[req "REQ-24301-5.3.15-019"]
def withUpMtEdt (ue : Support) (wanted : Bool) : Support := { ue with mtEdtUp := ue.up && wanted }

/-- With control plane MT-EDT supported and control plane optimization accepted, the network may
deliver downlink data with it. -/
@[req "REQ-24301-5.3.15-018"]
def cpMtEdt (ue : Support) (cpAccepted data : Bool) : Bool :=
  ue.cp && ue.mtEdtCp && cpAccepted && data

/-- The user plane counterpart. -/
@[req "REQ-24301-5.3.15-020"]
def upMtEdt (ue : Support) (upAccepted data : Bool) : Bool :=
  ue.up && ue.mtEdtUp && upAccepted && data

/-- The type of PDN connection the MME chooses. -/
inductive PdnKind where
  | scefNonIp
  | sgi
  deriving DecidableEq, Repr

/-- The "Control plane only" indication of the PDN connection kind the MME decided on, when the UE
and the network support both control plane optimization and S1-U data transfer: always for SCEF;
for SGi following the existing SGi connections, and by local choice when there is none. `none`
when the UE and the network do not support both. -/
@[req "REQ-24301-5.3.15-022", req "REQ-24301-5.3.15-023", req "REQ-24301-5.3.15-024"]
def controlPlaneOnly (ue net : Support) (k : PdnKind) (existingSgiWithIndication : Option Bool)
    (localChoice : Bool) : Option Bool :=
  if ue.cp && ue.s1u && net.cp && net.s1u then
    some (match k with
      | .scefNonIp => true
      | .sgi => existingSgiWithIndication.getD localChoice)
  else none

/-- The optimizations the UE uses. -/
structure InUse where
  cp : Bool
  up : Bool
  noPdn : Bool
  deriving DecidableEq, Repr

/-- The UE uses only what the broadcast information, when there is any, says is supported. -/
@[req "REQ-24301-5.3.15-026", req "REQ-24301-5.3.15-027"]
def mayUse (broadcast : Option Support) (wanted : InUse) : InUse :=
  match broadcast with
  | some b => ⟨wanted.cp && b.cp, wanted.up && b.up, wanted.noPdn && b.noPdn⟩
  | none => wanted

/-- What the UE passes to the lower layers when requesting an RRC connection. -/
structure Lower where
  noPdn : Bool
  cp : Bool
  up : Bool
  deriving DecidableEq, Repr

/-- In NB-S1 mode EMM-REGISTERED without PDN connection and user plane optimization are passed,
where S1-U data transfer counts as the latter; in WB-S1 mode control plane optimization too. -/
@[req "REQ-24301-5.3.15-028", req "REQ-24301-5.3.15-029", req "REQ-24301-5.3.15-030"]
def passToLower (m : Mode) (noPdn cp up s1u : Bool) : Lower :=
  ⟨noPdn, m = .wbS1 && cp, up || (m = .nbS1 && s1u)⟩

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

/-- For a UE supporting CE mode B, unless both enhanced coverage and CE mode B are restricted for
it, the network uses the NAS timer value calculated for coverage enhancement per clause 4.8. -/
@[req "REQ-24301-5.3.16-005"]
def networkTimer (normalValue ceValue : Nat) (supportsModeB enhancedRestricted modeBRestricted : Bool) :
    Nat :=
  if supportsModeB && (!enhancedRestricted || !modeBRestricted) then ceValue else normalValue

/-! ## Service gap control -/

/-- The MME considers service gap control active for the UE. -/
@[req "REQ-24301-5.3.17-002"]
def sgcActive (netSupports : Bool) (contextValue : Option Nat) : Bool :=
  netSupports && contextValue.isSome

/-- The T3447 value in the ATTACH ACCEPT or TRACKING AREA UPDATE ACCEPT message. -/
@[req "REQ-24301-5.3.17-003"]
def t3447InAccept (netSupports ueSupports : Bool) (contextValue : Option Nat) : Option Nat :=
  if ueSupports && sgcActive netSupports contextValue then contextValue else none

/-- A supporting UE stores the received value. -/
@[req "REQ-24301-5.3.17-004"]
def ueStores (supports : Bool) (stored received : Option Nat) : Option Nat :=
  if supports && received.isSome then received else stored

/-- What established the connection. -/
structure Origin where
  paging : Bool
  attachWithoutPdn : Bool
  tauWithoutActive : Bool
  deriving DecidableEq, Repr

/-- The connections after which no service gap starts. -/
@[req "REQ-24301-5.3.17-007", req "REQ-24301-5.3.17-008", req "REQ-24301-5.3.17-009"]
def Origin.exempt (o : Origin) : Bool := o.paging || o.attachWithoutPdn || o.tauWithoutActive

/-- The UE starts T3447 when the NAS signalling connection is released, if it supports the
feature, has a value other than zero and the connection was not established for an exempt reason. -/
@[req "REQ-24301-5.3.17-005", req "REQ-24301-5.3.17-006"]
def ueStarts (released supports : Bool) (stored : Option Nat) (o : Origin) : Option Nat :=
  match stored with
  | some v => if released && supports && v ≠ 0 && !o.exempt then some v else none
  | none => none

/-- With service gap control active, the network starts T3447 when the UE goes to EMM-IDLE mode
after a connection that is not exempt: with the context value minus four minutes if a supporting UE
was sent a non-zero value, with the context value if the UE does not support the feature. -/
@[req "REQ-24301-5.3.17-010", req "REQ-24301-5.3.17-011", req "REQ-24301-5.3.17-012"]
def netStarts (active toIdle : Bool) (value : Nat) (ueSupports sentNonZero : Bool) (o : Origin) :
    Option Nat :=
  if !active || !toIdle || o.exempt then none
  else if !ueSupports then some value
  else if sentNonZero then some (value - 240) else none

/-- A running timer and the value to use at the next start. -/
structure Gap where
  running : Option Nat
  value : Nat
  deriving DecidableEq, Repr

/-- After the move from N1 to S1 mode, a supporting UE with T3447 running that receives a value in
the accept message keeps the timer running and replaces the stored value. -/
@[req "REQ-24301-5.3.17-013", req "REQ-24301-5.3.17-014"]
def onReceivedAfterInterworking (supports : Bool) (g : Gap) (received : Option Nat) : Gap :=
  match received with
  | some v => if supports && g.running.isSome then { g with value := v } else g
  | none => g

/-- Once the running timer expired, T3447 is started again with the new value. -/
@[req "REQ-24301-5.3.17-015"]
def startAfterExpiry (g : Gap) : Gap :=
  if g.running.isNone then { g with running := some g.value } else g

/-- Going back to connected mode does not stop the timer. -/
def onConnected (g : Gap) : Gap := g

/-- Remaining time after switch off, `t1` left and `t` elapsed if known. -/
@[req "REQ-24301-5.3.17-019", req "REQ-24301-5.3.17-020"]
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

/-- RACS is in use by a side that supports it, and never in NB-S1 mode. -/
def racsInUse (supports wbS1 : Bool) : Bool := supports && wbS1

/-- A RACS UE in WB-S1 mode sets the bit and reports an applicable ID. -/
@[req "REQ-24301-5.3.20-001", req "REQ-24301-5.3.20-002", req "REQ-24301-5.3.20-003"]
def request (racs wbS1 applicableId : Bool) (_p : Procedure) : Request :=
  ⟨racsInUse racs wbS1, racsInUse racs wbS1 && applicableId, false, false⟩

/-- A procedure the UE initiates, with what it puts in the request. -/
structure Initiation where
  procedure : Procedure
  request : Request
  deriving DecidableEq, Repr

/-- A new radio configuration of a RACS UE: a tracking area update saying so, with availability if
there is an applicable ID for it. -/
@[req "REQ-24301-5.3.20-005", req "REQ-24301-5.3.20-006"]
def onNewConfiguration (racs wbS1 changed applicableId : Bool) : Option Initiation :=
  if racsInUse racs wbS1 && changed then some ⟨.tau, ⟨true, applicableId, true, applicableId⟩⟩ else none

/-- A RACS UE in WB-S1 mode sends the ID in SECURITY MODE COMPLETE when the network asks. -/
@[req "REQ-24301-5.3.20-004"]
def inSecurityModeComplete (racs wbS1 requested : Bool) (id : Option Nat) : Option Nat :=
  if racsInUse racs wbS1 && requested then id else none

/-- A stored assignment: PLMN, radio configuration and ID. -/
abbrev Entry := Nat × Nat × Nat

/-- Store at least the last 16 assignments with their PLMN and configuration. -/
@[req "REQ-24301-5.3.20-008"]
def store (l : List Entry) (plmn config id : Nat) : List Entry :=
  ((plmn, config, id) :: l.filter fun e => !(e.1 = plmn && e.2.1 = config)).take 16

/-- A RACS UE in WB-S1 mode stores a received network-assigned ID for the serving PLMN and the
current radio configuration. -/
@[req "REQ-24301-5.3.20-007"]
def onAssigned (racs wbS1 : Bool) (l : List Entry) (plmn config : Nat) (received : Option Nat) :
    List Entry :=
  match received with
  | some id => if racsInUse racs wbS1 then store l plmn config id else l
  | none => l

/-- An assigned ID is used only in the assigning PLMN, never in an equivalent one. -/
@[req "REQ-24301-5.3.20-009"]
def lookup (l : List Entry) (plmn config : Nat) : Option Nat :=
  (l.find? fun e => e.1 = plmn && e.2.1 = config).map (·.2.2)

/-- The messages in which the network assigns or deletes UE radio capability IDs. -/
inductive Carrier where
  | attachAccept
  | tauAccept
  | gutiReallocationCommand
  deriving DecidableEq, Repr

/-- A received deletion indication removes the serving network's network-assigned IDs and starts a
tracking area update, which reports an applicable manufacturer-assigned ID. -/
@[req "REQ-24301-5.3.20-010", req "REQ-24301-5.3.20-011"]
def onDeletion (racs wbS1 indicated : Bool) (_c : Carrier) (l : List Entry) (plmn : Nat)
    (manufacturerId : Bool) : List Entry × Option Initiation :=
  if racsInUse racs wbS1 && indicated then
    (l.filter fun e => e.1 ≠ plmn, some ⟨.tau, ⟨true, manufacturerId, false, false⟩⟩)
  else (l, none)

/-- A network supporting RACS may ask for the deletion in any of the carrying messages. -/
@[req "REQ-24301-5.3.20-016"]
def netDeletionIndication (netRacs wbS1 wanted : Bool) (_c : Carrier) : Bool :=
  racsInUse netRacs wbS1 && wanted

/-- What the network does with a request. -/
inductive NetAction where
  | mustRetrieve
  | mayRetrieve
  | nothing
  deriving DecidableEq, Repr

/-- Retrieval by security mode control, by a network supporting RACS. -/
@[req "REQ-24301-5.3.20-012", req "REQ-24301-5.3.20-013", req "REQ-24301-5.3.20-014"]
def netRetrieval (netRacs wbS1 : Bool) (p : Procedure) (r : Request) (idInContext : Bool) :
    NetAction :=
  if !racsInUse netRacs wbS1 || !r.available then .nothing
  else match p with
    | .attach => .mustRetrieve
    | .tau => if r.urcida && !idInContext then .mustRetrieve else .mayRetrieve

/-- A network supporting RACS may assign an ID to a RACS UE in WB-S1 mode, in any of the carrying
messages; it need not. -/
@[req "REQ-24301-5.3.20-015"]
def assign (netRacs ueRacs wbS1 : Bool) (wanted : Option Nat) (_c : Carrier) : Option Nat :=
  if racsInUse netRacs wbS1 && ueRacs then wanted else none

/-! ## Access technology restriction -/

/-- A restriction of an access technology subject to utilization comes from subscription data or,
without it, local configuration; other technologies are untouched unless configuration says so. -/
@[req "REQ-24301-5.3.23.1-001", req "REQ-24301-5.3.23.1-002"]
def restricted (subscription : Option Bool) (subjectInSubscription subjectInConfig config : Bool) :
    Bool :=
  match subscription with
  | some s => (subjectInSubscription || subjectInConfig) && s
  | none => subjectInConfig && config

/-- The UE passes the updated restriction list to the lower layers. -/
def toLowerLayers (_old new : List (Nat × Nat)) : List (Nat × Nat) := new

end FiveGLean.TS24301.Ciot
