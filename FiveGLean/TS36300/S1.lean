/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.Signalling

/-!
# TS 36.300 clause 19.2: S1 functions and procedures (stage 2)

The message formats and detailed procedures are in the S1AP model (TS 36.413); here are the
stage 2 rules: when a handover goes over X2 or S1, what happens to the configuration data on a
successful or failed update, and the NAS, warning, removal and relocation behaviour.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## UE context and NAS node selection (19.2.1) -/

/-- The UE context of a suspended UE stays in the eNB, so a resume does not establish it
again. -/
@[req "REQ-36300-19.2.1.3-001"]
def resumeContext (stored : List (Nat × Nat)) (resumeId : Nat) : Option Nat := stored.lookup resumeId

structure Gummei where
  value : Nat
  mapped : Bool
  deriving DecidableEq, Repr

/-- The NNSF may treat a GUMMEI mapped from P-TMSI and RAI differently from a native one. -/
@[req "REQ-36300-19.2.1.7-001"]
def mmeForGummei (nativePool mappedPool : Gummei → Option Nat) (g : Gummei) : Option Nat :=
  if g.mapped then mappedPool g else nativePool g

/-- An operator announces MME capacity changes by the MME initiated configuration update; with a
single MME in the pool UEs may all go to it. -/
@[req "REQ-36300-19.2.1.9-001" "REQ-36300-19.2.1.9-002"]
def balancedChoice (mmes : List (Nat × Nat)) (draw : Nat) : Option Nat :=
  match mmes with
  | [] => none
  | [(m, _)] => some m
  | l => (l.filter fun m => 0 < m.2)[draw % (l.filter fun m => 0 < m.2).length]?.map Prod.fst

theorem single_mme_chosen (m c d : Nat) : balancedChoice [(m, c)] d = some m := rfl

/-! ## Paging and UE context release (19.2.2.1, 19.2.2.2) -/

structure PagingMessage where
  sTmsi : Option Nat
  deriving DecidableEq, Repr

/-- With extended DRX the PAGING message carries the S-TMSI. -/
@[req "REQ-36300-19.2.2.1-001"]
def mmePaging (edrx : Bool) (sTmsi : Nat) : PagingMessage :=
  ⟨if edrx then some sTmsi else none⟩

/-- The EPC releases UE contexts, possibly on a request of the serving eNB. -/
inductive ReleaseSource where | epc | enbRequest
  deriving DecidableEq, Repr

@[req "REQ-36300-19.2.2.2.0-001"]
def epcInitiatesRelease : ReleaseSource → Bool := fun _ => true

/-- After a radio link failure the eNB waits long enough, for NAS recovery, before asking for the
release. -/
@[req "REQ-36300-19.2.2.2.2-001"]
def releaseRequestAllowed (radioLinkFailure : Bool) (elapsedMs recoveryTimeMs : Nat) : Bool :=
  !radioLinkFailure || decide (recoveryTimeMs ≤ elapsedMs)

/-! ## Initial context setup and E-RAB procedures (19.2.2.3, 19.2.2.4) -/

/-- What an Initial Context Setup may carry. -/
structure ContextSetup where
  securityContext : Bool
  restrictions : Bool
  capability : Bool
  erabs : List (Nat × Nat)
  correlationId : Option Nat
  nasPdus : List (Nat × Nat)
  deriving Repr

@[req "REQ-36300-19.2.2.3-001" "REQ-36300-19.2.2.4.1-001"]
def mkContextSetup (lipaOrSipto : Bool) (correlationId : Nat) (erabs : List (Nat × Nat))
    (nas : List (Nat × Nat)) : ContextSetup :=
  { securityContext := true, restrictions := true, capability := true, erabs,
    correlationId := if lipaOrSipto then some correlationId else none, nasPdus := nas }

/-- The NAS PDUs stay in the order in which NAS gave them, from the E-RAB list of the S1AP
message into the RRC message: for context setup, E-RAB setup and E-RAB modification. -/
@[req "REQ-36300-19.2.2.3-002" "REQ-36300-19.2.2.3-003" "REQ-36300-19.2.2.4.1-002"
  "REQ-36300-19.2.2.4.1-003"]
def rrcNasOrder (erabListNas : List (Nat × Nat)) : List Nat := erabListNas.map Prod.snd

theorem rrc_keeps_s1_order (l : List (Nat × Nat)) (i : Nat) :
    (rrcNasOrder l)[i]? = l[i]?.map Prod.snd := by
  simp [rrcNasOrder]

@[req "REQ-36300-19.2.2.4.2-001" "REQ-36300-19.2.2.4.2-003"]
theorem modification_order (l m : List (Nat × Nat)) (h : l.Sublist m) :
    (rrcNasOrder l).Sublist (rrcNasOrder m) := h.map Prod.snd

/-- What the eNB does for a UE served by a CSG or hybrid cell that loses its membership. -/
inductive CsgLossAction where | handover | requestRelease | serveAsNonMember | keep
  deriving DecidableEq, Repr

@[req "REQ-36300-19.2.2.3-004" "REQ-36300-19.2.2.3-005" "REQ-36300-19.2.2.3-006"]
def csgLoss (hybrid member handoverPossible : Bool) : CsgLossAction :=
  if member then .keep
  else if hybrid then .serveAsNonMember
  else if handoverPossible then .handover
  else .requestRelease

theorem non_member_leaves_csg (h : Bool) : csgLoss false false h = .handover ∨
    csgLoss false false h = .requestRelease := by
  cases h <;> simp [csgLoss]

/-- The eNB asks for the context release when the UE does not answer an E-RAB setup or
modification. -/
@[req "REQ-36300-19.2.2.4.1-004" "REQ-36300-19.2.2.4.2-004"]
def releaseOnNoResponse (ueResponded : Bool) : Bool := !ueResponded

/-- The new S-GW transport information may be included when the S-GW moves without UE
mobility. -/
@[req "REQ-36300-19.2.2.4.2-002"]
def newSgwTransport (relocationWithoutMobility : Bool) (address : Nat) : Option Nat :=
  if relocationWithoutMobility then some address else none

/-- On an E-RAB release the eNB asks for the context release if the UE does not answer, refuses
or a bearer cannot be released, unless an X2 handover is already running. -/
@[req "REQ-36300-19.2.2.4.3-001"]
def releaseAfterErabRelease (responded accepted allReleased x2HandoverStarted : Bool) : Bool :=
  (!responded || !accepted || !allReleased) && !x2HandoverStarted

theorem no_release_during_x2 (a b c : Bool) : releaseAfterErabRelease a b c true = false := by
  simp [releaseAfterErabRelease]

/-! ## Handover via S1 or X2 (19.2.2.5.0) -/

/-- What decides the interface of an inter-eNB handover. -/
structure HoConditions where
  interRat : Bool
  sourceIsRn : Bool
  x2ToTarget : Bool
  denbX2ToTargetOrRn : Bool
  ueMmeInTargetPools : Bool
  s1ToChangeEpcNode : Bool
  x2Refused : Bool
  deriving DecidableEq, Repr

/-- Inter-RAT handovers go over S1. Inter-eNB ones go over X2 unless a condition of the list
holds. -/
@[req "REQ-36300-19.2.2.5.0-001" "REQ-36300-19.2.2.5.0-002" "REQ-36300-19.2.2.5.0-008"]
def useS1 (c : HoConditions) : Bool :=
  c.interRat ||
  (!c.sourceIsRn && !c.x2ToTarget) ||
  (c.sourceIsRn && !c.denbX2ToTargetOrRn) ||
  (c.sourceIsRn && !c.ueMmeInTargetPools) ||
  c.s1ToChangeEpcNode || c.x2Refused

@[req "REQ-36300-19.2.2.5.0-003" "REQ-36300-19.2.2.5.0-004"]
theorem no_x2_means_s1 (c : HoConditions) (h : (c.sourceIsRn = false ∧ c.x2ToTarget = false) ∨
    (c.sourceIsRn = true ∧ c.denbX2ToTargetOrRn = false)) : useS1 c = true := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [useS1, a, b]

@[req "REQ-36300-19.2.2.5.0-005" "REQ-36300-19.2.2.5.0-006" "REQ-36300-19.2.2.5.0-007"]
theorem other_s1_reasons (c : HoConditions)
    (h : (c.sourceIsRn = true ∧ c.ueMmeInTargetPools = false) ∨ c.s1ToChangeEpcNode = true ∨
      c.x2Refused = true) : useS1 c = true := by
  rcases h with ⟨a, b⟩ | h | h
  · simp [useS1, a, b]
  · simp [useS1, h]
  · simp [useS1, h]

/-- With an X2 link from an ordinary eNB and no special reason, X2 is used. -/
theorem x2_by_default : useS1 ⟨false, false, true, false, false, false, false⟩ = false := rfl

/-- The source keeps the Source to Target Transparent Container within what the interfaces can
carry. -/
@[req "REQ-36300-19.2.2.5.1-001"]
def containerFits (containerSize : Nat) (limits : List Nat) : Bool :=
  limits.all fun l => containerSize ≤ l

/-- A HANDOVER REQUEST towards a relay node reaches the DeNB, which reads the target cell
identity and forwards it to the matching relay node. -/
@[req "REQ-36300-19.2.2.5.2-001"]
def denbForwardRequest (rnOfCell : List (Nat × Nat)) (targetCell : Nat) : Option Nat :=
  rnOfCell.lookup targetCell

/-- With SIPTO@LN and a stand-alone gateway, HANDOVER NOTIFY, PATH SWITCH and the NAS transport
messages carry the LHN identity; collocated L-GW and LIPA messages carry the L-GW address. -/
structure CoreUplink where
  lhnId : Option Nat
  lgwAddress : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-36300-19.2.2.5.3-001" "REQ-36300-19.2.2.5.5-001" "REQ-36300-19.2.2.6-003"
  "REQ-36300-19.2.2.6-006"]
def lhnInfo (siptoStandAlone : Bool) (lhn : Nat) : Option Nat :=
  if siptoStandAlone then some lhn else none

@[req "REQ-36300-19.2.2.6-001" "REQ-36300-19.2.2.6-002" "REQ-36300-19.2.2.6-004"
  "REQ-36300-19.2.2.6-005"]
def coreUplink (lipaHenb siptoCollocated siptoStandAlone : Bool) (lhn address : Nat) :
    CoreUplink :=
  ⟨lhnInfo siptoStandAlone lhn, if lipaHenb || siptoCollocated then some address else none⟩

theorem lipa_carries_address (s t : Bool) (l a : Nat) :
    (coreUplink true s t l a).lgwAddress = some a := by
  simp [coreUplink]

/-! ## NAS transport (19.2.2.6) -/

structure DownlinkNas where
  nas : List Nat
  ueId : Nat
  capability : Option (List Nat)
  deliveryIndicationRequested : Bool
  deriving Repr

@[req "REQ-36300-19.2.2.6-007" "REQ-36300-19.2.2.6-008" "REQ-36300-19.2.2.6-010"]
def mkDownlinkNas (nas : List Nat) (ueId : Nat) (capability : Option (List Nat))
    (wantIndication : Bool) : DownlinkNas := ⟨nas, ueId, capability, wantIndication⟩

/-- When the eNB does not start delivering a NAS message it says so, with the message and a
cause. -/
@[req "REQ-36300-19.2.2.6-009"]
def nonDelivery (deliveryStarted : Bool) (nas : List Nat) (cause : Nat) :
    Option (List Nat × Nat) := if deliveryStarted then none else some (nas, cause)

theorem undelivered_returned (n : List Nat) (c : Nat) : nonDelivery false n c = some (n, c) := rfl

/-- On REROUTE NAS REQUEST both ends drop the UE associated logical connection. -/
@[req "REQ-36300-19.2.2.6-011"]
def afterReroute (connection : Option Nat) : Option Nat := connection.filter fun _ => false

theorem reroute_removes (c : Option Nat) : afterReroute c = none := by
  cases c <;> rfl

/-! ## S1 removal, setup and configuration updates (19.2.2.7 to 19.2.2.10) -/

inductive RemovalReply where
  | response
  | failure (cause : Nat)
  deriving DecidableEq, Repr

/-- The MME refuses with a cause when it cannot accept to remove the interface. -/
@[req "REQ-36300-19.2.2.7.3-003"]
def mmeRemovalReply (accept : Bool) (cause : Nat) : RemovalReply :=
  if accept then .response else .failure cause

/-- After the response the eNB removes the TNL association and may free all resources; the MME
may do the same. -/
structure Interface1 where
  association : Bool := true
  resources : List Nat := []
  deriving Repr

@[req "REQ-36300-19.2.2.7.3-001" "REQ-36300-19.2.2.7.3-002"]
def Interface1.afterResponse (i : Interface1) (reply : RemovalReply) : Interface1 :=
  match reply with
  | .response => { association := false, resources := [] }
  | .failure _ => i

theorem failure_keeps_interface (i : Interface1) (c : Nat) :
    i.afterResponse (.failure c) = i := rfl

/-- At S1 Setup both may agree to keep the existing UE contexts; contexts that could not be kept
connected, or that a node decides to remove, are reset. -/
@[req "REQ-36300-19.2.2.8-001" "REQ-36300-19.2.2.8-002"]
def contextsAfterSetup (keepAgreed : Bool) (contexts : List (Nat × Bool)) : List Nat × List Nat :=
  if keepAgreed then
    ((contexts.filter fun c => c.2).map Prod.fst, (contexts.filter fun c => !c.2).map Prod.fst)
  else ([], contexts.map Prod.fst)

theorem setup_partition (k : Bool) (l : List (Nat × Bool)) :
    ((contextsAfterSetup k l).1 ++ (contextsAfterSetup k l).2).length = l.length := by
  cases k
  · simp [contextsAfterSetup]
  · simp only [contextsAfterSetup, ite_true, List.length_append, List.length_map]
    induction l with
    | nil => rfl
    | cons a t ih =>
      cases h : a.2 <;> simp [h] <;> omega

/-- The configuration data each node keeps about the other. -/
structure PeerConfig where
  tas : List Nat
  capacity : Nat
  data : List (Nat × Nat) := []
  deriving DecidableEq, Repr

structure ConfigUpdate where
  tas : Option (List Nat) := none
  capacity : Option Nat := none
  data : Option (List (Nat × Nat)) := none
  deriving Repr

/-- The receiver overwrites the data it gets, the whole TA list included, and keeps the rest. -/
def PeerConfig.apply (c : PeerConfig) (u : ConfigUpdate) : PeerConfig :=
  { tas := u.tas.getD c.tas, capacity := u.capacity.getD c.capacity, data := u.data.getD c.data }

inductive UpdateResult where
  | acknowledge (config : PeerConfig)
  | failure (cause : Nat) (config : PeerConfig)
  deriving Repr

def UpdateResult.config : UpdateResult → PeerConfig
  | .acknowledge c | .failure _ c => c

/-- The MME handles an eNB CONFIGURATION UPDATE: overwrite and store, or answer with the failure
message and a cause and keep the existing data. -/
@[req "REQ-36300-19.2.2.9-002" "REQ-36300-19.2.2.9-003" "REQ-36300-19.2.2.9-004"
  "REQ-36300-19.2.2.9-005"]
def mmeConfigUpdate (accept : Bool) (cause : Nat) (c : PeerConfig) (u : ConfigUpdate) :
    UpdateResult := if accept then .acknowledge (c.apply u) else .failure cause c

theorem mme_failure_unchanged (cause : Nat) (c : PeerConfig) (u : ConfigUpdate) :
    (mmeConfigUpdate false cause c u).config = c := rfl

theorem mme_replaces_tas (cause : Nat) (c : PeerConfig) (l : List Nat) :
    (mmeConfigUpdate true cause c { tas := some l }).config.tas = l := rfl

/-- An eNB that changes a supported TA sends the whole list. -/
@[req "REQ-36300-19.2.2.9-001"]
def enbTaUpdate (supported : List Nat) : ConfigUpdate := { tas := some supported }

/-- The eNB handles an MME CONFIGURATION UPDATE the same way, capacity values included. -/
@[req "REQ-36300-19.2.2.10-001" "REQ-36300-19.2.2.10-002" "REQ-36300-19.2.2.10-003"]
def enbConfigUpdate (accept : Bool) (cause : Nat) (c : PeerConfig) (u : ConfigUpdate) :
    UpdateResult := if accept then .acknowledge (c.apply u) else .failure cause c

theorem enb_failure_unchanged (cause : Nat) (c : PeerConfig) (u : ConfigUpdate) :
    (enbConfigUpdate false cause c u).config = c := rfl

/-! ## Location reporting (19.2.2.11.1) -/

structure LocationReporting where
  active : Bool := false
  deriving DecidableEq, Repr

inductive LocationEvent where
  | control (reportOnCellChange : Bool)
  | failed
  | contextReleaseCommand
  deriving DecidableEq, Repr

inductive LocationOutput where | none_ | failureIndication
  deriving DecidableEq, Repr

/-- The MME starts reporting; a failure, for example from a running handover, is reported with
the failure indication; a release command ends the reporting. -/
@[req "REQ-36300-19.2.2.11.1-001" "REQ-36300-19.2.2.11.1-002" "REQ-36300-19.2.2.11.1-003"]
def LocationReporting.step (_s : LocationReporting) :
    LocationEvent → LocationReporting × LocationOutput
  | .control _ => (⟨true⟩, .none_)
  | .failed => (⟨false⟩, .failureIndication)
  | .contextReleaseCommand => (⟨false⟩, .none_)

theorem release_stops_reporting (s : LocationReporting) :
    (s.step .contextReleaseCommand).1.active = false := rfl

/-! ## Warnings and tunnelling (19.2.2.13 to 19.2.2.17) -/

structure WarningRequest where
  messageId : Nat
  serialNumber : Nat
  area : List Nat
  broadcastInfo : Nat
  contents : List Nat
  deriving Repr

/-- The MME starts the Write-Replace Warning with at least identifier, area, broadcast
instructions and contents. -/
@[req "REQ-36300-19.2.2.13-001"]
def writeReplace (messageId serial : Nat) (area : List Nat) (info : Nat) (contents : List Nat) :
    WarningRequest := ⟨messageId, serial, area, info, contents⟩

/-- A Kill Request names the message by identifier and serial number, and the area. -/
@[req "REQ-36300-19.2.2.17-001"]
def killWarning (ongoing : List (Nat × Nat × List Nat)) (id serial : Nat) (area : List Nat) :
    List (Nat × Nat × List Nat) :=
  ongoing.map fun w =>
    if w.1 = id ∧ w.2.1 = serial then (w.1, w.2.1, w.2.2.filter (!area.contains ·)) else w

theorem kill_stops_area (l : List (Nat × Nat × List Nat)) (i s : Nat) (a : List Nat)
    (w : Nat × Nat × List Nat) (hw : w ∈ killWarning l i s a) (hi : w.1 = i) (hs : w.2.1 = s) :
    ∀ c ∈ w.2.2, c ∉ a := by
  simp only [killWarning, List.mem_map] at hw
  obtain ⟨x, _, rfl⟩ := hw
  split at hi <;> rename_i h
  · simp only [h.1, h.2, and_self, ite_true]
    intro c hc
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hc
    exact hc.2
  · simp_all

/-- A CDMA2000 message goes transparently through eNB and MME, with extra information to help
them. -/
@[req "REQ-36300-19.2.2.16-001"]
def tunnelCdma (message : List Nat) (assistance : Option Nat) : List Nat × Option Nat :=
  (message, assistance)

theorem tunnel_transparent (m : List Nat) (a : Option Nat) : (tunnelCdma m a).1 = m := rfl

/-! ## Connection establishment and relocation indications (19.2.2.25 to 19.2.2.31) -/

structure ConnectionEstablishmentIndication where
  capability : Option (List Nat)
  nasSecurity : Option Nat
  deriving Repr

/-- The MME may give the UE Radio Capability and, after an eNB CP Relocation Indication for an
NB-IoT UE using control plane CIoT, NAS level security information. -/
@[req "REQ-36300-19.2.2.25-001" "REQ-36300-19.2.2.25-002" "REQ-36300-19.2.2.25-004"]
def connectionEstablishmentIndication (capability : Option (List Nat)) (afterCpRelocation : Bool)
    (authenticated : Bool) (security : Nat) : ConnectionEstablishmentIndication :=
  ⟨capability, if afterCpRelocation && authenticated then some security else none⟩

/-- If the capability is missing the eNB may ask the UE and report it to the MME. -/
@[req "REQ-36300-19.2.2.25-003"]
def fetchCapabilityFromUe (i : ConnectionEstablishmentIndication) : Bool := i.capability.isNone

/-- When the MME cannot authenticate the request, no security information is sent and the eNB
fails the re-establishment; both should release the S1 resources. -/
@[req "REQ-36300-19.2.2.30-001" "REQ-36300-19.2.2.30-002"]
def cpRelocationOutcome (i : ConnectionEstablishmentIndication) : Bool × Bool :=
  (i.nasSecurity.isSome, i.nasSecurity.isNone)

theorem unauthenticated_fails (c : Option (List Nat)) (s : Nat) :
    (cpRelocationOutcome (connectionEstablishmentIndication c true false s)).1 = false ∧
    (cpRelocationOutcome (connectionEstablishmentIndication c true false s)).2 = true := ⟨rfl, rfl⟩

/-- Before releasing the MME may run MME CP Relocation to get back the NAS PDUs that were not
delivered. -/
@[req "REQ-36300-19.2.2.30-003"]
def relocateBeforeRelease (undelivered : List Nat) : Bool := !undelivered.isEmpty

/-- On MME CP RELOCATION INDICATION the old eNB stops delivering downlink NAS and reports every
undelivered PDU. -/
@[req "REQ-36300-19.2.2.31-001"]
def oldEnbOnRelocation (pending : List (List Nat)) : List (List Nat) × List (List Nat) :=
  ([], pending)

theorem all_pending_reported (p : List (List Nat)) : (oldEnbOnRelocation p).2 = p ∧
    (oldEnbOnRelocation p).1 = [] := ⟨rfl, rfl⟩

end FiveGLean.TS36300
