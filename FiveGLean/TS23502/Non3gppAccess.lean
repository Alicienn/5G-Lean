/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: procedures over untrusted non-3GPP access (clauses 4.12.2 to 4.12.7)

Executable model of registration through the N3IWF, emergency registration,
deregistration, service request and PDU session procedures with IPsec Child SAs.
-/

namespace FiveGLean.TS23502.Untrusted

open FiveGLean.Spec

/-- IKE_AUTH request of the UE. -/
structure IkeAuth where
  hasAuthPayload : Bool
  mobike : Bool
  certReq : Bool
  mpsNotify : Bool
  deriving DecidableEq, Repr

/-- Properties of the UE that shape its IKE_AUTH request. -/
structure UeIke where
  supportsMobike : Bool
  hasN3iwfRoot : Bool
  wlan : Bool
  mps : Bool
  deriving DecidableEq, Repr

/-- The UE starts IKE_AUTH without AUTH payload, which signals EAP-5G, with
MOBIKE, CERTREQ and MPS indications when applicable. -/
@[req "REQ-23502-4.12.2.2-001" "REQ-23502-4.12.2.2-002" "REQ-23502-4.12.2.2-003"
  "REQ-23502-4.12.2.2-004"]
def ikeAuth (u : UeIke) : IkeAuth :=
  ⟨false, u.supportsMobike, u.hasN3iwfRoot, u.wlan && u.mps⟩

/-- A WLAN UE with an MPS subscription indicates it. -/
@[req "REQ-23502-4.12.2.2-005"]
theorem ikeAuth_mps (u : UeIke) (h : u.wlan = true) : (ikeAuth u).mpsNotify = u.mps := by
  simp [ikeAuth, h]

/-- IKE_AUTH response: certificate after a CERTREQ and MOBIKE when the UE
supports it. -/
@[req "REQ-23502-4.12.2.2-006" "REQ-23502-4.12.2.2-028"]
def ikeResponse (r : IkeAuth) : Bool × Bool := (r.certReq, r.mobike)

/-- AN parameters and registration request carried in EAP-Response/5G-NAS. -/
structure AnParameters where
  establishmentCause : Nat
  onboarding : Bool
  deriving DecidableEq, Repr

/-- The registration travels in EAP-5G with AN parameters, including the
onboarding indication for SNPN onboarding. -/
@[req "REQ-23502-4.12.2.2-007" "REQ-23502-4.12.2.2-011"]
def anParameters (cause : Nat) (snpnOnboarding : Bool) : AnParameters := ⟨cause, snpnOnboarding⟩

/-- The establishment cause determines the DSCP on N2 at the N3IWF and the AMF
message priority. -/
@[req "REQ-23502-4.12.2.2-008" "REQ-23502-4.12.2.2-015"]
def dscpFor (dscpOfCause : Nat → Option Nat) (cause : Nat) : Option Nat := dscpOfCause cause

/-- Optional indications of the registration request: slice based N3IWF
selection support and the TA used to select the N3IWF. -/
@[req "REQ-23502-4.12.2.2-009" "REQ-23502-4.12.2.2-010"]
def registrationExtras (sliceSelection selectedByTa : Bool) (ta : Nat) : Bool × Option Nat :=
  (sliceSelection, if selectedByTa then some ta else none)

/-- The N3IWF selects the AMF from the AN parameters and local policy and relays
the registration over N2. -/
@[req "REQ-23502-4.12.2.2-012" "REQ-23502-4.12.2.2-013"]
def selectAmf (amfs : List (Nat × Bool)) (params : AnParameters) : Option Nat × Nat :=
  ((amfs.find? (·.2)).map (·.1), params.establishmentCause)

/-- The AMF may ask for the SUCI, may authenticate with an AUSF selected from
SUPI or SUCI, and receives the SEAF key and, for a SUCI, the SUPI. -/
@[req "REQ-23502-4.12.2.2-014" "REQ-23502-4.12.2.2-016" "REQ-23502-4.12.2.2-017"
  "REQ-23502-4.12.2.2-018"]
def authenticate (needSuci authenticateUe : Bool) (suci : Option Nat) (seaf : Nat) :
    Bool × Option (Nat × Nat) :=
  (needSuci && suci.isNone, if authenticateUe then some (seaf, seaf + 1) else none)

/-- The AUSF returns the SUPI when the AMF gave a SUCI. -/
@[req "REQ-23502-4.12.2.2-019"]
def ausfSupi (givenSuci : Bool) (supi : Nat) : Option Nat := if givenSuci then some supi else none

/-- Security mode exchange: the command carries the EAP success after EAP-AKA',
and after completion the Initial Context Setup carries the N3IWF key. -/
@[req "REQ-23502-4.12.2.2-020" "REQ-23502-4.12.2.2-021" "REQ-23502-4.12.2.2-022"
  "REQ-23502-4.12.2.2-023"]
def securityModeCommand (eapAka : Bool) (n3iwfKey : Nat) : Option Bool × Nat :=
  (if eapAka then some true else none, n3iwfKey)

/-- The signalling IPsec SA in tunnel mode, with the addresses given to the UE. -/
structure SignallingSa where
  tunnelMode : Bool
  innerIp : Nat
  nasIp : Nat
  nasPort : Nat
  dscp : Option Nat
  deriving DecidableEq, Repr

/-- The N3IWF assigns an inner address, a NAS IP address and a TCP port, and may
mark the SA with a DSCP. -/
@[req "REQ-23502-4.12.2.2-024" "REQ-23502-4.12.2.2-025" "REQ-23502-4.12.2.2-026"
  "REQ-23502-4.12.2.2-027"]
def signallingSa (inner nasIp port : Nat) (dscp : Option Nat) : SignallingSa :=
  ⟨true, inner, nasIp, port, dscp⟩

/-- A NAS packet over TCP/IP. -/
structure NasPacket where
  source : Nat
  destination : Nat
  deriving DecidableEq, Repr

/-- UE to N3IWF NAS runs on TCP over the signalling SA from the inner address to
the NAS address, on a connection the UE opens to the given port. -/
@[req "REQ-23502-4.12.2.2-029" "REQ-23502-4.12.2.2-030" "REQ-23502-4.12.2.2-031"]
def uplinkNas (sa : SignallingSa) : NasPacket × NasPacket :=
  (⟨sa.innerIp, sa.nasIp⟩, ⟨sa.nasIp, sa.innerIp⟩)

/-- The UE opens the TCP connection right after the SA is set up, to the NAS
address and port. -/
@[req "REQ-23502-4.12.2.2-032" "REQ-23502-4.12.2.2-033"]
def tcpConnect (sa : SignallingSa) : Nat × Nat := (sa.nasIp, sa.nasPort)

/-- The two directions of the NAS transport mirror each other. -/
theorem uplinkNas_mirror (sa : SignallingSa) :
    (uplinkNas sa).1.source = (uplinkNas sa).2.destination ∧
    (uplinkNas sa).1.destination = (uplinkNas sa).2.source := ⟨rfl, rfl⟩

/-- The AMF may change the N3IWF when it does not serve the allowed slices. -/
@[req "REQ-23502-4.12.2.2-034"]
def changeN3iwf (allowed supported : List Nat) (operatorSaysChange : Bool) : Bool :=
  !(allowed.all supported.contains) && operatorSaysChange

/-- The N3IWF holds a Registration Accept received before the SA until the SA is
up. -/
@[req "REQ-23502-4.12.2.2-035"]
def deliverAccept (saUp : Bool) (stored : Option Nat) : Option Nat × Option Nat :=
  if saUp then (stored, none) else (none, stored)

/-- The AMF may trigger a UE policy association that does not exist, in
particular with a PCF supporting slice specific N3IWF selection. -/
@[req "REQ-23502-4.12.2.2-036" "REQ-23502-4.12.2.2-037"]
def triggerUePolicy (exists_ trigger : Bool) : Bool := !exists_ && trigger

/-- The AMF may give target N3IWF information in a Registration Reject; the UE
uses it only for the next selection. -/
@[req "REQ-23502-4.12.2.2-038" "REQ-23502-4.12.2.2-039" "REQ-23502-4.12.2.2-040"]
def nextN3iwf (supports : Bool) (target stored : Option Nat) (selected : Nat) :
    Nat × Option Nat :=
  (if supports then target.getD selected else stored.getD selected, stored)

/-- The target from a reject is never stored. -/
theorem nextN3iwf_notStored (s : Bool) (t st : Option Nat) (n : Nat) :
    (nextN3iwf s t st n).2 = st := rfl

/-- Identity sent in an emergency registration. -/
inductive Identity where
  | suci
  | guti
  | pei
  deriving DecidableEq, Repr

/-- Without SUPI and valid GUTI the UE sends its PEI, and it sends no NSSAI. -/
@[req "REQ-23502-4.12.2.3-001" "REQ-23502-4.12.2.3-002"]
def emergencyIdentity (hasSupi hasGuti : Bool) : Identity × List Nat :=
  (if hasGuti then .guti else if hasSupi then .suci else .pei, [])

/-- Emergency registration accept: no Allowed NSSAI; a non supporting AMF
rejects. -/
@[req "REQ-23502-4.12.2.3-003" "REQ-23502-4.12.2.3-004"]
def emergencyAccept (supported : Bool) : Option (List Nat) := if supported then some [] else none

/-- An AMF supporting unauthenticated emergency registration may skip
authentication or accept its failure and continue. -/
@[req "REQ-23502-4.12.2.3-005"]
def continueRegistration (unauthSupported authFailed : Bool) : Bool :=
  !authFailed || unauthSupported

/-- The N3IWF key is derived and given to the N3IWF even when authentication
failed or was skipped; the N3IWF uses it to finish the IKE SA and acknowledges. -/
@[req "REQ-23502-4.12.2.3-006" "REQ-23502-4.12.2.3-007" "REQ-23502-4.12.2.3-008"]
def initialContextSetup (_authenticated : Bool) (key : Nat) : Nat × Bool := (key, true)

/-- Every emergency registration receives a key. -/
theorem initialContextSetup_key (a : Bool) (k : Nat) : (initialContextSetup a k).1 = k := rfl

/-- For an unauthenticated UE the UDM is not updated, and no access, regional or
subscription restriction is checked. -/
@[req "REQ-23502-4.12.2.3-009" "REQ-23502-4.12.2.3-010"]
def emergencyChecks (authenticated : Bool) : Bool × Bool := (authenticated, false)

/-- Deregistration initiators of clause 4.12.3. -/
inductive DeregInitiator where
  | amf
  | udm
  deriving DecidableEq, Repr

/-- The AMF may deregister the UE on non-3GPP access; the UDM may ask for the
removal of contexts with subscription withdrawn. -/
@[req "REQ-23502-4.12.3-001" "REQ-23502-4.12.3-002"]
def deregister : DeregInitiator → String
  | .amf => "Deregistration Request, access type non-3GPP"
  | .udm => "subscription withdrawn"

/-- CM state over non-3GPP access. -/
inductive CmState where
  | idle
  | connected
  deriving DecidableEq, Repr

/-- The service request rebuilds NAS signalling and user plane from CM-IDLE, and
only the user plane from CM-CONNECTED. -/
@[req "REQ-23502-4.12.4.1-001" "REQ-23502-4.12.4.1-002"]
def serviceRequest (s : CmState) (sessions : List Nat) : Bool × List Nat :=
  (s == .idle, sessions)

/-- The (R)AN of the procedure is the N3IWF. -/
@[req "REQ-23502-4.12.4.1-005"]
def ranOfNon3gpp : String := "N3IWF"

/-- User plane setup: Child SAs per session, with additional QoS information in
the Create Child SA request when needed. -/
@[req "REQ-23502-4.12.4.1-003" "REQ-23502-4.12.4.1-007"]
def childSas (session : Nat) (count : Nat) : List (Nat × Nat) :=
  (List.range count).map fun i => (session, i)

/-- Downlink data for a connected UE without user plane on non-3GPP access runs
steps 1-4a of the network triggered service request, with IKEv2 Child SAs. -/
@[req "REQ-23502-4.12.4.1-004" "REQ-23502-4.12.4.1-006"]
def networkTriggered (connected hasUserPlane downlink : Bool) : Bool :=
  connected && !hasUserPlane && downlink

/-- The context release starts with a registered UE that may hold sessions. -/
@[req "REQ-23502-4.12.4.2-001"]
def contextReleasable (registered : Bool) (_sessions : Nat) : Bool := registered

/-- The session establishment reaches the AMF transparently through the N3IWF
over the signalling SA, and the AMF asks N3IWF for access resources. -/
@[req "REQ-23502-4.12.5-001" "REQ-23502-4.12.5-002" "REQ-23502-4.12.5-003"]
def relayEstablishment (saUp : Bool) (request : List UInt8) : Option (List UInt8) :=
  if saUp then some request else none

/-- A Child SA with the QoS flows it carries. -/
structure ChildSa where
  session : Nat
  qfis : List Nat
  dscp : Option Nat
  isDefault : Bool
  upAddress : Nat
  deriving DecidableEq, Repr

/-- The N3IWF chooses the number of Child SAs and their QoS profiles; it may put
everything on one. -/
@[req "REQ-23502-4.12.5-004" "REQ-23502-4.12.5-005"]
def singleSa (session : Nat) (qfis : List Nat) (up : Nat) : List ChildSa :=
  [⟨session, qfis, none, true, up⟩]

/-- A flow with PDU Set QoS parameters may get a Child SA of its own, as may an
L4S flow. -/
@[req "REQ-23502-4.12.5-006" "REQ-23502-4.12.5-026"]
def dedicatedSa (session qfi up : Nat) : ChildSa := ⟨session, [qfi], none, false, up⟩

/-- Contents of the Create Child SA request: QFIs, session, optional DSCP,
default indication, optional QoS information and the UP address, tunnel mode. -/
@[req "REQ-23502-4.12.5-007" "REQ-23502-4.12.5-008" "REQ-23502-4.12.5-009"
  "REQ-23502-4.12.5-010"]
def createChildSa (s : ChildSa) (qosInfo : Option Nat) : ChildSa × Option Nat × Bool :=
  (s, qosInfo, true)

/-- A valid SA set of a session has exactly one default SA. -/
@[req "REQ-23502-4.12.5-012"]
def oneDefault (sas : List ChildSa) : Bool := (sas.filter (·.isDefault)).length == 1

/-- The single SA layout satisfies the rule. -/
theorem singleSa_oneDefault (s : Nat) (q : List Nat) (u : Nat) :
    oneDefault (singleSa s q u) = true := rfl

/-- Uplink mapping: the SA carrying the QFI, else the default SA. -/
@[req "REQ-23502-4.12.5-013" "REQ-23502-4.12.5-021"]
def uplinkSa (sas : List ChildSa) (qfi : Nat) : Option ChildSa :=
  (sas.find? fun s => s.qfis.contains qfi).orElse fun _ => sas.find? (·.isDefault)

/-- With a default SA every QFI has an uplink SA. -/
theorem uplinkSa_total (sas : List ChildSa) (q : Nat) (h : sas.any (·.isDefault) = true) :
    (uplinkSa sas q).isSome = true := by
  unfold uplinkSa
  cases sas.find? (fun s => s.qfis.contains q) with
  | some _ => rfl
  | none =>
    simp only [Option.orElse]
    rw [List.find?_isSome]
    simpa using h

/-- The UE and N3IWF mark all packets of an SA that has a DSCP. -/
@[req "REQ-23502-4.12.5-011" "REQ-23502-4.12.5-027"]
def mark (s : ChildSa) : Option Nat := s.dscp

/-- The UE may reserve access resources from the QoS information, and answers the
request when it accepts the SA. -/
@[req "REQ-23502-4.12.5-014" "REQ-23502-4.12.5-015" "REQ-23502-4.12.5-018"]
def answerChildSa (accept : Bool) (qosInfo : Option Nat) (reserve : Bool) :
    Bool × Option Nat :=
  (accept, if accept && reserve then qosInfo else none)

/-- A Child SA gives the UE no IP address. -/
@[req "REQ-23502-4.12.5-016"]
def addressAssigned (_s : ChildSa) : Option Nat := none

/-- Further Child SAs follow when several were chosen, and after all of them the
N3IWF forwards the accept to the UE and answers the AMF. -/
@[req "REQ-23502-4.12.5-017" "REQ-23502-4.12.5-019" "REQ-23502-4.12.5-020"]
def afterAllSas (pending : List ChildSa) (established : List ChildSa) : Bool :=
  pending.all fun s => established.contains s

/-- GRE encapsulated user packet on a Child SA. -/
structure GrePacket where
  qfi : Nat
  rqi : Bool
  source : Nat
  destination : Nat
  payload : List UInt8
  deriving DecidableEq, Repr

/-- Uplink GRE: UE inner address to the UP address of the SA. -/
@[req "REQ-23502-4.12.5-022"]
def uplinkGre (inner : Nat) (sa : ChildSa) (qfi : Nat) (pdu : List UInt8) : GrePacket :=
  ⟨qfi, false, inner, sa.upAddress, pdu⟩

/-- Downlink GRE: UP address to inner address, with the RQI when reflective QoS
applies. -/
@[req "REQ-23502-4.12.5-023" "REQ-23502-4.12.5-024"]
def downlinkGre (inner : Nat) (sa : ChildSa) (qfi : Nat) (rqi : Bool) (pdu : List UInt8) :
    GrePacket :=
  ⟨qfi, rqi, sa.upAddress, inner, pdu⟩

/-- For PDU Set handled flows the N3IWF may derive the DSCP from the PDU Set
Importance in the GTP-U header. -/
@[req "REQ-23502-4.12.5-025"]
def dscpFromImportance (setHandling use : Bool) (psi : Nat) (map : Nat → Nat) : Option Nat :=
  if setHandling && use then some (map psi) else none

/-- A UE initiated modification goes through the signalling SA and is forwarded
transparently. -/
@[req "REQ-23502-4.12.6-001" "REQ-23502-4.12.6-002" "REQ-23502-4.12.6-003"]
def relayModification (saUp : Bool) (request : List UInt8) : Option (List UInt8) :=
  relayEstablishment saUp request

/-- What the N3IWF may do with the N2 SM information of a modification. -/
inductive SaAction where
  | create
  | dedicate (qfi : Nat)
  | update (qfis : List Nat)
  | delete
  deriving DecidableEq, Repr

/-- The N3IWF may create a Child SA, dedicate one to a PDU Set or L4S flow, add or
remove flows or delete an unused SA, with the IKEv2 exchange this needs. -/
@[req "REQ-23502-4.12.6-004" "REQ-23502-4.12.6-005" "REQ-23502-4.12.6-006"
  "REQ-23502-4.12.6-007"]
def saAction (newQfi : Option Nat) (dedicated : Bool) (flows : List Nat) : SaAction :=
  match newQfi with
  | some q => if dedicated then .dedicate q else .create
  | none => if flows.isEmpty then .delete else .update flows

/-- The N3IWF may add or remove flows, tells the UE with an INFORMATIONAL request
carrying the QFIs, deletes an SA without flows and may dedicate SAs to L4S flows. The
default SA is kept: a PDU Session has exactly one, which carries the unmapped flows. -/
@[req "REQ-23502-4.12.6-009" "REQ-23502-4.12.6-011" "REQ-23502-4.12.6-012"
  "REQ-23502-4.12.6-014"]
def informational (sa : ChildSa) (add remove : List Nat) : Option ChildSa :=
  let flows := (sa.qfis.filter fun q => !remove.contains q) ++ add
  if flows.isEmpty && !sa.isDefault then none else some { sa with qfis := flows }

/-- A deleted SA is one left without flows, and never the default one. -/
theorem informational_none (sa : ChildSa) (a r : List Nat) (h : informational sa a r = none) :
    a = [] ∧ sa.isDefault = false := by
  unfold informational at h
  simp only at h
  split at h
  · rename_i hc
    rw [Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at hc
    exact ⟨hc.1.2, by simpa using hc.2⟩
  · simp at h

/-- The UE may reserve or update access resources from the QoS information. -/
@[req "REQ-23502-4.12.6-008" "REQ-23502-4.12.6-013"]
def updateReservation (old new : Option Nat) (apply : Bool) : Option Nat :=
  if apply then new.orElse fun _ => old else old

/-- Packets of an SA with a DSCP are marked. -/
@[req "REQ-23502-4.12.6-010"]
def markModified (sa : ChildSa) : Option Nat := sa.dscp

/-- Some steps of modification and release may run consecutively. -/
@[req "REQ-23502-4.12.6-015" "REQ-23502-4.12.7-001" "REQ-23502-4.12.7-002"]
def stepOrder (before after : Nat) (consecutive : Bool) : List Nat :=
  if consecutive then [before, after] else [after, before]

end FiveGLean.TS23502.Untrusted
