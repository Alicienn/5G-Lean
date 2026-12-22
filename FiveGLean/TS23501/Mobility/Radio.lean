/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Mobility.Reachability

/-!
# TS 23.501: UE capability handling (clause 5.4.4)

UE Radio Capability storage in the AMF, Radio Capabilities Signalling
optimisation (RACS) with UE Radio Capability IDs, and the UE MM and SM Core
Network Capabilities.
-/

namespace FiveGLean.TS23501.Mobility

open FiveGLean.Spec

/-! ## Clause 5.4.4.1: UE radio capability information -/

/-- A UE Radio Capability ID: PLMN-assigned ones carry the UCMF Version ID. -/
inductive RadioCapabilityId where
  | manufacturer (id : Nat)
  | plmnAssigned (plmn version id : Nat)
  deriving DecidableEq, Repr

/-- The AMF's radio capability information of a UE. -/
structure RadioContext where
  capability : Option (List Nat) := none
  forPaging : Option (List Nat) := none
  id : Option RadioCapabilityId := none
  deriving DecidableEq, Repr

/-- The AMF keeps the capability while the UE is RM-REGISTERED, also in
CM-IDLE, and sends its latest version to the RAN in N2 requests. -/
@[req "REQ-23501-5.4.4.1-001"]
def toRanInRequest (c : RadioContext) (rmRegistered : Bool) : Option (List Nat) :=
  if rmRegistered then c.capability else none

/-- What a UE does when its radio capability changes, depending on its state. -/
inductive CapabilityChangeStep where
  | releaseToIdle
  | newRrcConnection
  | registerMobilityWithCapabilityUpdate
  deriving DecidableEq, Repr

inductive UeCmState where
  | idle
  | idleSuspended
  | connected
  deriving DecidableEq, Repr

/-- It always performs a Mobility Registration Update with "UE Radio Capability
Update": from CM-CONNECTED after entering CM-IDLE first, from suspension with a
new RRC connection rather than a resume. -/
@[req "REQ-23501-5.4.4.1-002" "REQ-23501-5.4.4.1-004" "REQ-23501-5.4.4.1-005"
  "REQ-23501-5.4.4.1-031"]
def onCapabilityChange : UeCmState → List CapabilityChangeStep
  | .idle => [.registerMobilityWithCapabilityUpdate]
  | .idleSuspended => [.newRrcConnection, .registerMobilityWithCapabilityUpdate]
  | .connected => [.releaseToIdle, .registerMobilityWithCapabilityUpdate]

theorem onCapabilityChange_registers (s : UeCmState) :
    .registerMobilityWithCapabilityUpdate ∈ onCapabilityChange s := by
  cases s <;> simp [onCapabilityChange]

/-- The ID the UE signals: the PLMN-assigned one for this PLMN before the
manufacturer one; none when it has no ID for the updated capability. A UE can
change its capability set over time and signal the matching ID. -/
@[req "REQ-23501-5.4.4.1-023" "REQ-23501-5.4.4.1-024" "REQ-23501-5.4.4.1-030"
  "REQ-23501-5.4.4.1-033"]
def signalledId (plmnAssigned manufacturer : Option RadioCapabilityId) :
    Option RadioCapabilityId :=
  plmnAssigned.or manufacturer

/-- The AMF's update on a registration with "UE Radio Capability Update": it
deletes what it stored, then stores the ID if one is given. -/
@[req "REQ-23501-5.4.4.1-003" "REQ-23501-5.4.4.1-032"]
def RadioContext.onUpdate (_old : RadioContext) (id : Option RadioCapabilityId) : RadioContext :=
  { id := id }

theorem onUpdate_deletes (c : RadioContext) (i : Option RadioCapabilityId) : (c.onUpdate i).capability = none := rfl

/-- UCMF configuration for PLMN-assigned IDs. -/
@[req "REQ-23501-5.4.4.1-006"]
structure UcmfConfig where
  versionId : Nat
  deriving DecidableEq, Repr

/-- RAN mode of operation of RACS: mode A shares one format, mode B transcodes. -/
inductive RacsMode where
  | a
  | b
  deriving DecidableEq, Repr

/-- Radio capability formats. -/
inductive RrcFormat where
  | lte
  | nr
  deriving DecidableEq, Repr

/-- The two formats are distinguishable; the AMF stores the NR (TS 38.331)
format only. -/
@[req "REQ-23501-5.4.4.1-007" "REQ-23501-5.4.4.1-015"]
def amfStores (formats : List (RrcFormat × List Nat)) : Option (List Nat) :=
  (formats.find? (·.1 == .nr)).map (·.2)

/-- A PLMN supporting RACS only in 5GS uses mode B. -/
@[req "REQ-23501-5.4.4.1-008"]
def requiredMode (racsOnlyIn5gs : Bool) (configured : RacsMode) : RacsMode :=
  if racsOnlyIn5gs then .b else configured

/-- With mode B the UCMF must transcode and produce the RAT specific paging
capability; in mode A both RANs run mode A and no transcoding is needed. -/
@[req "REQ-23501-5.4.4.1-009" "REQ-23501-5.4.4.1-010"]
def ucmfMustTranscode (ngRan eutran : RacsMode) : Option Bool :=
  match ngRan, eutran with
  | .b, .b => some true
  | .a, .a => some false
  | .a, .b => none
  | .b, .a => some false

theorem modeA_needs_both (x : RacsMode) (h : x ≠ .a) : ucmfMustTranscode .a x = none := by
  cases x <;> first | rfl | exact absurd rfl h

/-- A local dictionary of ID to capability. -/
abbrev Dictionary := List (RadioCapabilityId × List Nat)

/-- A node may keep a local copy; on a miss it retrieves the entry and stores
it. An AMF with RACS keeps the entries of the UEs it serves. -/
@[req "REQ-23501-5.4.4.1-011" "REQ-23501-5.4.4.1-012" "REQ-23501-5.4.4.1-013"]
def resolve (d : Dictionary) (retrieve : RadioCapabilityId → Option (List Nat))
    (id : RadioCapabilityId) : Dictionary × Option (List Nat) :=
  match d.lookup id with
  | some c => (d, some c)
  | none =>
    match retrieve id with
    | some c => ((id, c) :: d, some c)
    | none => (d, none)

/-- After a resolution the entry is in the dictionary. -/
theorem resolve_stores (d r id c) (h : (resolve d r id).2 = some c) :
    (resolve d r id).1.lookup id = some c := by
  unfold resolve at h ⊢
  cases hd : d.lookup id with
  | some v => simp [hd] at h ⊢; exact h
  | none =>
    cases hr : r id with
    | some v => simp [hd, hr] at h ⊢; exact h
    | none => simp [hd, hr] at h

/-- What the AMF gives the UCMF: the capabilities obtained from the NG-RAN, in
the formats the RAN is configured for. -/
@[req "REQ-23501-5.4.4.1-014"]
def toUcmf (configured : List RrcFormat) (obtained : List (RrcFormat × List Nat)) :
    List (RrcFormat × List Nat) :=
  obtained.filter fun p => configured.contains p.1

/-- UCMF answer to a resolution request. -/
inductive UcmfAnswer where
  | capability (c : List Nat)
  | versionNotCurrent (newId : RadioCapabilityId)
  | unknown
  deriving DecidableEq, Repr

/-- An old Version ID is answered with an error and a new ID is assigned. -/
@[req "REQ-23501-5.4.4.1-018"]
def ucmfResolve (cfg : UcmfConfig) (d : Dictionary) (plmn version n fresh : Nat) : UcmfAnswer :=
  if version ≠ cfg.versionId then .versionNotCurrent (.plmnAssigned plmn cfg.versionId fresh)
  else match d.lookup (.plmnAssigned plmn version n) with
    | some c => .capability c
    | none => .unknown

/-- Old IDs may be used until purged from caches; when one is removed from the
AMF, the AMF assigns a new one to the affected UEs by UE Configuration Update or
at registration. -/
@[req "REQ-23501-5.4.4.1-016" "REQ-23501-5.4.4.1-017"]
def onPurge (ues : List (Nat × RadioCapabilityId)) (removed : RadioCapabilityId) : List Nat :=
  (ues.filter (·.2 == removed)).map (·.1)

/-- Without a valid ID or stored capability the AMF may have the RAN upload the
capability and ask the UCMF for an ID. -/
@[req "REQ-23501-5.4.4.1-019"]
def mustRetrieve (c : RadioContext) : Bool := c.capability.isNone && c.id.isNone

/-- The RAN caches PLMN-assigned IDs per PLMN ID. -/
@[req "REQ-23501-5.4.4.1-020"]
abbrev RanCache := Nat → Dictionary

/-- The network may use PLMN-assigned IDs for UEs that do not know them, and
passes the ID in path switch and N2 handover signalling. -/
@[req "REQ-23501-5.4.4.1-021" "REQ-23501-5.4.4.1-022"]
def handoverContext (c : RadioContext) : Option RadioCapabilityId := c.id

/-- The PLMN-assigned IDs stored by a UE, newest first, with their PLMN. -/
abbrev UeIdStore := List RadioCapabilityId

/-- The UE keeps at least the latest sixteen PLMN-assigned IDs; manufacturer
assigned ones are stored separately. -/
@[req "REQ-23501-5.4.4.1-028" "REQ-23501-5.4.4.1-029"]
def UeIdStore.add (capacity : Nat) (s : UeIdStore) (id : RadioCapabilityId) : UeIdStore :=
  (id :: s.filter (· != id)).take (max capacity 16)

theorem UeIdStore.add_keeps_new (n s id) : id ∈ UeIdStore.add n s id := by
  unfold UeIdStore.add
  have : max n 16 = (max n 16 - 1) + 1 := by omega
  rw [this, List.take_succ_cons]
  exact List.mem_cons_self

/-- On the indication to delete all PLMN-assigned IDs of a PLMN, the UE does so. -/
@[req "REQ-23501-5.4.4.1-025"]
def UeIdStore.deleteAll (s : UeIdStore) (plmn : Nat) : UeIdStore :=
  s.filter fun
    | .plmnAssigned p _ _ => p != plmn
    | .manufacturer _ => true

/-- The UCMF does not re-assign an ID already listed in the "UE Manufacturer
Assigned operation requested list". -/
@[req "REQ-23501-5.4.4.1-026"]
def assignableIds (candidates requestedList : List RadioCapabilityId) :
    List RadioCapabilityId :=
  candidates.filter fun c => !requestedList.contains c

/-- At inter-PLMN mobility the new AMF drops the received ID unless operator
policy says the old PLMN's IDs are valid. -/
@[req "REQ-23501-5.4.4.1-027"]
def idAfterInterPlmn (received : Option RadioCapabilityId) (oldIdsValid : Bool) :
    Option RadioCapabilityId :=
  if oldIdsValid then received else none

/-- The NG-RAN may filter the capability it retrieves. -/
@[req "REQ-23501-5.4.4.1-034"]
def rrcFilter (wanted : Nat → Bool) (capability : List Nat) : List Nat := capability.filter wanted

/-! ## Clauses 5.4.4.2 and 5.4.4.3: capability matching and core capabilities -/

/-- The AMF may ask the NG-RAN to match the radio capability for IMS voice. -/
@[req "REQ-23501-5.4.4.2-001"]
def needsCapabilityMatch (enoughInformation : Bool) : Bool := !enoughInformation

/-- The NG-RAN checks that the capability for paging is complete for all its
RATs and sends an update to the AMF otherwise. -/
@[req "REQ-23501-5.4.4.3-001" "REQ-23501-5.4.4.3-002"]
def pagingCapabilityUpdate (ratsServed ratsCovered : List Nat) : Option (List Nat) :=
  if ratsServed.all ratsCovered.contains then none else some ratsServed

/-- The AMF always keeps the latest UE MM Core Network Capability received; it
is refreshed at registration to cover changes made out of coverage. -/
@[req "REQ-23501-5.4.4.3-003" "REQ-23501-5.4.4.3-004"]
def storedMmCapability {α : Type} (old received : Option α) : Option α := received.or old

/-- A change of MM Core Network Capability triggers a Mobility Registration
Update at the next NG-RAN coverage. -/
@[req "REQ-23501-5.4.4.3-005"]
def registerOnMmChange (changed inCoverage : Bool) : Bool := changed && inCoverage

/-- UE 5GMM Core Network Capability indications. -/
@[req "REQ-23501-5.4.4.3-006"]
inductive MmCapability where
  | epsHandoverAttach
  | epsNas
  | smsOverNas
  | lcs
  | srvccToUtran
  | racs
  | nssaa
  | sliceReplacement
  | ciotBehaviour
  | wusAssistance
  | pagingSubgrouping
  | lpWusDisabling
  | lpWusSubgrouping
  | cag
  | cagValidity
  | nssrg
  | nsag
  | partialSliceSupport
  | mint
  | mintEps
  | connectionRelease
  | pagingCauseVoice
  | rejectPaging
  | pagingRestriction
  deriving DecidableEq, Repr

/-- The capabilities inherited from EPC interworking and legacy services. -/
@[req "REQ-23501-5.4.4.3-007" "REQ-23501-5.4.4.3-008" "REQ-23501-5.4.4.3-009"
  "REQ-23501-5.4.4.3-010"]
def legacyMmCapabilities : List MmCapability := [.epsHandoverAttach, .epsNas, .smsOverNas, .lcs]

@[req "REQ-23501-5.4.4.3-011" "REQ-23501-5.4.4.3-012" "REQ-23501-5.4.4.3-013"
  "REQ-23501-5.4.4.3-014"]
def serviceMmCapabilities : List MmCapability := [.srvccToUtran, .racs, .nssaa, .sliceReplacement]

@[req "REQ-23501-5.4.4.3-015" "REQ-23501-5.4.4.3-016" "REQ-23501-5.4.4.3-017"
  "REQ-23501-5.4.4.3-018"]
def powerMmCapabilities : List MmCapability :=
  [.ciotBehaviour, .wusAssistance, .pagingSubgrouping, .lpWusDisabling]

@[req "REQ-23501-5.4.4.3-019" "REQ-23501-5.4.4.3-020" "REQ-23501-5.4.4.3-021"
  "REQ-23501-5.4.4.3-022"]
def accessControlMmCapabilities : List MmCapability :=
  [.lpWusSubgrouping, .cag, .cagValidity, .nssrg]

@[req "REQ-23501-5.4.4.3-023" "REQ-23501-5.4.4.3-024" "REQ-23501-5.4.4.3-025"
  "REQ-23501-5.4.4.3-026"]
def sliceAndMintMmCapabilities : List MmCapability := [.nsag, .partialSliceSupport, .mint, .mintEps]

/-- The Multi-USIM features. -/
@[req "REQ-23501-5.4.4.3-028" "REQ-23501-5.4.4.3-029" "REQ-23501-5.4.4.3-030"
  "REQ-23501-5.4.4.3-031"]
def multiUsimFeatures : List MmCapability :=
  [.connectionRelease, .pagingCauseVoice, .rejectPaging, .pagingRestriction]

/-- A UE indicates a Multi-USIM feature only when it runs two or more USIMs,
supports it and intends to use it. -/
@[req "REQ-23501-5.4.4.3-027" "REQ-23501-5.4.4.3-032" "REQ-23501-5.4.4.3-033"]
def indicatedMultiUsim (usims : Nat) (supported intended : List MmCapability) :
    List MmCapability :=
  if 2 ≤ usims then
    multiUsimFeatures.filter fun f => supported.contains f && intended.contains f
  else []

theorem single_usim_no_feature (s i) : indicatedMultiUsim 1 s i = [] := rfl

/-- UE 5GSM Core Network Capability indications. -/
@[req "REQ-23501-5.4.4.3-034"]
inductive SmCapability where
  | ethernetInEpc
  | reflectiveQos
  | multiHomedIpv6
  | atsss
  | portManagementContainers
  | secondaryAuthOverEpc
  | rtpMultiplexedMediaFilters
  deriving DecidableEq, Repr

@[req "REQ-23501-5.4.4.3-035" "REQ-23501-5.4.4.3-036" "REQ-23501-5.4.4.3-038"
  "REQ-23501-5.4.4.3-039"]
def basicSmCapabilities : List SmCapability :=
  [.ethernetInEpc, .reflectiveQos, .atsss, .portManagementContainers]

@[req "REQ-23501-5.4.4.3-040" "REQ-23501-5.4.4.3-041"]
def otherSmCapabilities : List SmCapability := [.secondaryAuthOverEpc, .rtpMultiplexedMediaFilters]

/-- Multi-homed IPv6 is only indicated for an IPv6 or IPv4v6 request. -/
@[req "REQ-23501-5.4.4.3-037"]
def mayIndicateMultiHoming (requestedType : String) : Bool :=
  requestedType == "IPv6" || requestedType == "IPv4v6"

end FiveGLean.TS23501.Mobility
