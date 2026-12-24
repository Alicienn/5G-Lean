/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: AMF services (clause 5.2.2)

The rules that the service operations and the UE context of the AMF impose, as
executable functions. Optional content is given by the items that are present.
-/

namespace FiveGLean.TS23502.AmfServices

open FiveGLean.Spec

/-- The AMF selects AUSF and UDM instances that serve the subscriber from the home network
identifier and the Routing Indicator, and may also use the Home Network Public Key
identifier. -/
@[req "REQ-23502-5.2.2.2.2-001"]
def routeToAusfUdm (homeNetwork routingIndicator : Nat) (publicKeyId : Option Nat)
    (useKeyId : Bool) (serves : Nat → Nat → Option Nat → Nat → Bool) (instances : List Nat) :
    Option Nat :=
  instances.find? (serves homeNetwork routingIndicator
    (if useKeyId then publicKeyId else none))

/-- Time of the next Periodic Registration Update: with the strictly periodic indication it
follows the schedule, not the last signalling of the UE. -/
@[req "REQ-23502-5.2.2.2.2-002"]
def nextPeriodicUpdate (strictlyPeriodic : Bool) (period lastScheduled lastSignalling : Nat) :
    Nat :=
  if strictlyPeriodic then lastScheduled + period else lastSignalling + period

/-- An entry of the Allowed CAG list, possibly with a validity window. -/
structure CagEntry where
  cag : Nat
  validity : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- The CAG part of the Mobility Restrictions of the UE context: possibly the Allowed CAG list and,
optionally, the indication whether the UE is only allowed to access 5GS via CAG cells. -/
structure CagRestrictions where
  allowedCagList : Option (List CagEntry)
  onlyViaCag : Option Bool
  deriving DecidableEq, Repr

/-- Builds that part of the Mobility Restrictions from what the AMF holds for the UE. -/
@[req "REQ-23502-5.2.2.2.2-003"]
def cagRestrictions (allowedCags : List CagEntry) (onlyViaCag : Option Bool) : CagRestrictions :=
  { allowedCagList := if allowedCags.isEmpty then none else some allowedCags,
    onlyViaCag := onlyViaCag }

/-- Access with the Allowed CAG list and the optional indication that the UE may only use
CAG cells: a CAG cell needs a listed CAG, another cell needs the absence of the
indication. -/
def cellAllowed (allowedCags : List CagEntry) (onlyViaCag : Option Bool) (cellCags : List Nat) :
    Bool :=
  if cellCags.isEmpty then !(onlyViaCag.getD false)
  else allowedCags.any fun e => cellCags.contains e.cag

/-- A CAG entry may carry validity conditions, here a time window. -/
@[req "REQ-23502-5.2.2.2.2-004"]
def cagEntryValid (e : CagEntry) (now : Nat) : Bool :=
  e.validity.all fun w => w.1 ≤ now && now ≤ w.2

/-- The TA list of each S-NSSAI of the Partially Allowed NSSAI defines where it may be
used. -/
@[req "REQ-23502-5.2.2.2.2-005"]
def usableInTa (partiallyAllowed : List (Nat × List Nat)) (snssai tai : Nat) : Bool :=
  partiallyAllowed.any fun e => e.1 == snssai && e.2.contains tai

/-- With Network Slice replacement, the context may hold alternative S-NSSAIs for one or
more S-NSSAIs: (S-NSSAI, alternative). -/
@[req "REQ-23502-5.2.2.2.2-006"]
def alternativeSnssais (replacement : Bool) (sessionSnssais : List Nat)
    (alternative : Nat → Option Nat) : List (Nat × Nat) :=
  if replacement then sessionSnssais.filterMap fun s => (alternative s).map fun a => (s, a)
  else []

/-- The current access types of a PDU Session, two of them possible for a MA PDU
Session. -/
@[req "REQ-23502-5.2.2.2.2-007"]
def currentAccessTypes (multiAccess : Bool) (access : Nat) (second : Option Nat) : List Nat :=
  if multiAccess then access :: second.toList else [access]

/-- The registration status update tells the AMF whether its AM and UE policy association
information is used: it is not when the new AMF selected a different PCF:
(receiver, operation, AM information used, UE information used). -/
@[req "REQ-23502-5.2.2.2.3-001"]
def statusUpdateRequest (newPcfForAm newPcfForUe : Bool) : String × String × Bool × Bool :=
  ("AMF", "Namf_Communication_RegistrationStatusUpdate", !newPcfForAm, !newPcfForUe)

/-- A subscription to UE associated N1 messages needs the SUPI. -/
@[req "REQ-23502-5.2.2.2.5-001"]
def acceptN1Subscription (ueAssociated : Bool) (supi : Option Nat) : Bool :=
  !ueAssociated || supi.isSome

/-- N2 SM information is withheld outside its area of validity. -/
@[req "REQ-23502-5.2.2.2.7-001"]
def sendN2 (area : Option (List Nat)) (tai : Nat) : Bool :=
  match area with
  | some a => a.contains tai
  | none => true

/-- The last message indication lets the AMF know no further downlink N1 message follows. -/
@[req "REQ-23502-5.2.2.2.7-002"]
def lastMessage (knownLast : Bool) : Option Bool := if knownLast then some true else none

/-- A failed transfer sets a cause in the result. -/
@[req "REQ-23502-5.2.2.2.7-003"]
def transferResult (ok : Bool) (cause : Nat) (altSmf : Option Nat) : Option Nat × Option Nat :=
  if ok then (none, altSmf) else (some cause, altSmf)

/-- A Namf_Communication_N1N2MessageTransfer request. -/
structure N1N2Request where
  nfId : Nat
  n1 : Option Nat
  n2 : Option Nat
  alternativeHsmf : Option Nat
  deriving DecidableEq, Repr

/-- The request may provide the selected alternative H-SMF ID. -/
@[req "REQ-23502-5.2.2.2.7-004"]
def n1n2Request (nfId : Nat) (n1 n2 selectedHsmf : Option Nat) (provide : Bool) : N1N2Request :=
  ⟨nfId, n1, n2, if provide then selectedHsmf else none⟩

/-- The items of the UE context of Table 5.2.2.2.2-1 that a request to another AMF may include.
`smPduSessions` lists each PDU Session ID with the SMF handling it. -/
structure UeContextItems where
  supi : Option Nat
  drxParameters : Option Nat
  amPolicy : Option Nat
  radioCapabilityId : Option Nat
  pcfId : Option Nat
  ueNetworkCapability : Option Nat
  n1SecurityContext : Option Nat
  eventSubscriptions : List Nat
  smPduSessions : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- The UE context of a CreateUEContext request, with the N2 information: the source to target RAN
transparent container and the endpoint of the source AMF for the handover complete notification
(N2 notify URI). -/
structure CreateUeContextData where
  items : UeContextItems
  sourceToTargetContainer : Option Nat
  n2NotifyUri : Option String
  deriving DecidableEq, Repr

/-- Builds the UE context of a CreateUEContext request from what the source AMF holds. -/
@[req "REQ-23502-5.2.2.2.11-001"]
def createUeContextData (held : UeContextItems) (container : Option Nat)
    (notifyUri : Option String) : CreateUeContextData :=
  { items := held, sourceToTargetContainer := container, n2NotifyUri := notifyUri }

/-- The PWS Result Data, sent when parts of the message were not understood, were missing
or had logical errors, may contain the Unknown Tracking Area List of the PWS response. -/
@[req "REQ-23502-5.2.2.2.17-001"]
def pwsResultData (problem : Bool) (responseUnknownTas : Option (List Nat)) :
    Option (Option (List Nat)) :=
  if problem then some responseUnknownTas else none

/-- A PDU Session of a UE context being relocated, as the initial AMF holds it. -/
structure RelocatedSession where
  id : Nat
  smf : Nat
  vplmnSnssai : Nat
  hplmnSnssai : Nat
  homeRouted : Bool
  deriving DecidableEq, Repr

/-- The UE context of a RelocateUEContext request. `sessions` holds, for each PDU Session, its ID,
the SMF handling it, the S-NSSAI of the VPLMN and, for a home routed session, that of the HPLMN. -/
structure RelocateUeContextData where
  items : UeContextItems
  allowedNssaiFromNssf : List Nat
  sessions : List (Nat × Nat × Nat × Option Nat)
  deriving DecidableEq, Repr

/-- Builds the UE context of a RelocateUEContext request from what the initial AMF holds. -/
@[req "REQ-23502-5.2.2.2.21-001"]
def relocateUeContextData (held : UeContextItems) (allowedNssai : List Nat)
    (sessions : List RelocatedSession) : RelocateUeContextData :=
  { items := { held with smPduSessions := sessions.map fun s => (s.id, s.smf) },
    allowedNssaiFromNssf := allowedNssai,
    sessions := sessions.map fun s =>
      (s.id, s.smf, s.vplmnSnssai, if s.homeRouted then some s.hplmnSnssai else none) }

/-- The optional information the relocated UE context may contain. -/
structure RelocationOptionalInformation where
  allocatedEbi : List Nat
  msClassmark2 : Option Nat
  stnSr : Option Nat
  cMsisdn : Option Nat
  supportedCodecs : Option (List Nat)
  deriving DecidableEq, Repr

/-- Builds that optional information from what the initial AMF holds. -/
@[req "REQ-23502-5.2.2.2.21-002"]
def relocationOptionalInformation (ebis : List Nat) (msClassmark2 stnSr cMsisdn : Option Nat)
    (codecs : List Nat) : RelocationOptionalInformation :=
  { allocatedEbi := ebis, msClassmark2 := msClassmark2, stnSr := stnSr, cMsisdn := cMsisdn,
    supportedCodecs := if codecs.isEmpty then none else some codecs }

/-- Tracking areas targeted by an event subscription. -/
inductive TaiTarget where
  | list (tais : List Nat)
  | anyTai
  deriving DecidableEq, Repr

/-- The report of the "S-NSSAIs per TAI mapping" event for a TAI, when a list of TAIs or
any TAI is targeted, restricted by an optional list of S-NSSAIs. -/
@[req "REQ-23502-5.2.2.3.1-001"]
def snssaisForTai (target : TaiTarget) (filter : Option (List Nat)) (tai : Nat)
    (supported : List Nat) : Option (List Nat) :=
  let targeted := match target with
    | .list tais => tais.contains tai
    | .anyTai => true
  if targeted then some (supported.filter fun s => filter.all (·.contains s)) else none

/-- With the indication to adjust the Area of Interest, the AMF may adapt it to the current
Registration Area; without it the area is unchanged. -/
@[req "REQ-23502-5.2.2.3.1-002"]
def areaOfInterest (adjustIndication : Option Bool) (amfAdjusts : Bool)
    (adjust : List Nat → List Nat → List Nat) (received registrationArea : List Nat) : List Nat :=
  if adjustIndication == some true && amfAdjusts then adjust received registrationArea
  else received

/-- A request targeting any UE may include the UE identities to consider. -/
@[req "REQ-23502-5.2.2.3.1-003"]
def ueIdentityFilter (targetAnyUe include_ : Bool) (identities : List Nat) : Option (List Nat) :=
  if targetAnyUe && include_ then some identities else none

/-- A segment of an assigned trajectory, identified by a geographical area. -/
structure Segment where
  area : Nat
  supplier : Nat
  information : Nat
  deriving DecidableEq, Repr

/-- A trajectory may have several segments, for example of different UAV Service
Suppliers, and the information of each segment is provided: (area, information). -/
@[req "REQ-23502-5.2.2.3.1-004" "REQ-23502-5.2.2.3.1-005"]
def trajectoryInformation (segments : List Segment) : List (Nat × Nat) :=
  segments.map fun s => (s.area, s.information)

/-- The information of no segment is left out. -/
theorem trajectoryInformation_complete (s : List Segment) (x : Segment) (h : x ∈ s) :
    (x.area, x.information) ∈ trajectoryInformation s := by
  simp only [trajectoryInformation, List.mem_map]
  exact ⟨x, h, rfl⟩

/-- A filter may name AN types, which subscribes to the event per Access Type. -/
@[req "REQ-23502-5.2.2.3.2-001"]
def matchesAccessTypes (anTypes : List Nat) (access : Nat) : Bool :=
  anTypes.isEmpty || anTypes.contains access

/-- The Event receiving NF ID identifies the NF that receives the reports. -/
@[req "REQ-23502-5.2.2.3.2-002"]
def reportReceiver (eventReceivingNf : Option Nat) (consumer : Nat) : Nat :=
  eventReceivingNf.getD consumer

/-- Events are notified to the consumers whose filters match, among them a filter on one or
more AN types: (consumer, AN types). -/
@[req "REQ-23502-5.2.2.3.4-001"]
def consumersToNotify (subs : List (Nat × List Nat)) (access : Nat) : List Nat :=
  (subs.filter fun s => matchesAccessTypes s.2 access).map (·.1)

/-- For a UE in CM-IDLE the AMF may page and answers once the UE is in CM-CONNECTED; a
connected UE is answered at once: (paged, answered). -/
@[req "REQ-23502-5.2.2.4.2-001"]
def enableReachability (idle page nowConnected : Bool) : Bool × Bool :=
  if idle then (page, page && nowConnected) else (false, true)

/-- A failed operation sets its cause in the result indication: (success, cause). -/
@[req "REQ-23502-5.2.2.4.2-002"]
def reachabilityResult (failure : Option Nat) : Bool × Option Nat :=
  match failure with
  | some cause => (false, some cause)
  | none => (true, none)

end FiveGLean.TS23502.AmfServices
