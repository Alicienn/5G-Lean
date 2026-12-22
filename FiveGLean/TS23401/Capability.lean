/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Location

/-!
# TS 23.401 clause 5.11: UE capability handling

UE radio capability, UE core network capability, radio capability signalling optimisation
(RACS) and radio capability for paging.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## UE radio capability (clauses 5.11.1 and 5.11.2) -/

/-- Some paging related features are critically dependent on the capability for paging. -/
@[req "REQ-23401-5.11.1-001"]
def pagingDependsOnCapability (critical present : Bool) : Bool := !critical || present

/-- The situations in which the stored capability is discarded. -/
inductive CapabilityEvent where
  | attach | firstTauAfterGeranUtran | radioCapabilityUpdate | other
  deriving DecidableEq, Repr

def CapabilityEvent.resets : CapabilityEvent → Bool
  | .other => false
  | _ => true

/-- Capability the MME sends in Initial Context Setup or Radio Capability Match: the stored
one, except on attach, first TAU after GERAN/UTRAN attach and capability update, which delete
it. -/
@[req "REQ-23401-5.11.2-001" "REQ-23401-5.11.2-002"]
def capabilityToSend (e : CapabilityEvent) (stored : Option Nat) : Option Nat :=
  if e.resets then none else stored

theorem no_capability_on_reset (e : CapabilityEvent) (h : e.resets = true) (s : Option Nat) :
    capabilityToSend e s = none := by simp [capabilityToSend, h]

/-- A capability larger than one RRC message is fetched per RAT and combined into one IE,
excluding UTRAN and NB-IoT, then uploaded. -/
@[req "REQ-23401-5.11.2-003" "REQ-23401-5.11.2-004" "REQ-23401-5.11.2-005"]
def combineCapability (subsets : List (String × Nat)) : List (String × Nat) :=
  subsets.filter fun s => s.1 != "UTRAN" && s.1 != "NB-IoT"

#guard combineCapability [("LTE", 1), ("UTRAN", 2)] = [("LTE", 1)]

/-- For CIoT, when no Initial Context Setup is sent, the MME asks for the capability by
Downlink NAS Transport or Connection Establishment Indication. -/
@[req "REQ-23401-5.11.2-006"]
def cciotCapabilityRequest (icsSent downlinkNas : Bool) : Option String :=
  if icsSent then none
  else if downlinkNas then some "Downlink NAS Transport"
  else some "Connection Establishment Indication"

/-- Parts that would make the source to target container too large are omitted, and the omission
is made detectable by any later source node. -/
structure Container where
  parts : List (Nat × Nat)
  omitted : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-5.11.2-007" "REQ-23401-5.11.2-008" "REQ-23401-5.11.2-009" "REQ-23401-5.11.2-010"]
def fitContainer (parts : List (Nat × Nat)) (limit : Nat) : Container :=
  let kept := parts.foldl (fun acc p =>
    if (acc.map (·.2)).sum + p.2 ≤ limit then acc ++ [p] else acc) []
  ⟨kept, kept.length != parts.length⟩

#guard (fitContainer [(1, 5), (2, 9)] 10).omitted
#guard !(fitContainer [(1, 5)] 10).omitted

/-- The MME stores the capability per TS 23.008 so that future technologies fit. -/
@[req "REQ-23401-5.11.2-011"]
def storeCapability (stored new : Option Nat) : Option Nat := new.orElse fun _ => stored

/-- A change in ECM-IDLE leads to a TAU "UE radio capability update" on return to E-UTRAN;
with stored AS information a new RRC connection is set up rather than resumed. -/
@[req "REQ-23401-5.11.2-012" "REQ-23401-5.11.2-013"]
def capabilityUpdateTau (changedInIdle backInEutran asStored : Bool) : Option (String × Bool) :=
  if changedInIdle && backInEutran then some ("UE radio capability update", asStored) else none

/-- A move between a cell broadcasting SystemInformationBlockType31(-NB) and one that does not
also triggers that TAU. -/
@[req "REQ-23401-5.11.2-014" "REQ-23401-5.11.2-015"]
def sib31Tau (before after : Bool) : Option String :=
  if before != after then some "UE radio capability update" else none

/-- The MME may request the voice support match indication from the eNodeB. -/
@[req "REQ-23401-5.11.2-016" "REQ-23401-5.11.2-017"]
def voiceSupportMatch (bands network : List Nat) (srvcc needSrvcc : Bool) : Bool :=
  (network.all bands.contains) && (!needSrvcc || srvcc)

/-! ## UE core network capability (clause 5.11.3) -/

/-- The UE sends its core network capability at attach and non periodic TAU; the MME keeps the
latest, and drops the MS Network Capability when it is absent. -/
structure CoreCapability where
  ue : List Nat
  ms : Option (List Nat)
  deriving DecidableEq, Repr

@[req "REQ-23401-5.11.3-001" "REQ-23401-5.11.3-002" "REQ-23401-5.11.3-003"]
def updateCoreCapability (_old new : CoreCapability) : CoreCapability := new

theorem absent_ms_removed (o n : CoreCapability) (h : n.ms = none) :
    (updateCoreCapability o n).ms = none := h

/-- A change leads to a non periodic TAU on return to E-UTRAN. -/
@[req "REQ-23401-5.11.3-004"]
def capabilityChangeTau (changed backInEutran : Bool) : Bool := changed && backInEutran

/-- UE features announced in the UE Network Capability or in a NAS indicator. -/
def capabilityFlags : List String :=
  ["multiple NB-IoT bearers", "RACS", "dual connectivity with NR", "service gap control",
    "discontinuous coverage", "coarse location", "store and forward", "disaster roaming"]

@[req "REQ-23401-5.11.3-005" "REQ-23401-5.11.3-006" "REQ-23401-5.11.3-007" "REQ-23401-5.11.3-008"]
def announced (supported : List String) : List String := capabilityFlags.filter supported.contains

@[req "REQ-23401-5.11.3-012" "REQ-23401-5.11.3-013" "REQ-23401-5.11.3-015" "REQ-23401-5.11.3-016"]
def announcedSatelliteAndDisaster := announced

theorem announced_supported (s : List String) (f : String) (h : f ∈ announced s) : f ∈ s := by
  simpa [announced] using (List.mem_filter.mp h).2

/-- A UE with two or more USIMs announces the Multi-USIM features it intends to use; any other
UE announces them as unsupported. -/
@[req "REQ-23401-5.11.3-009" "REQ-23401-5.11.3-010" "REQ-23401-5.11.3-011"]
def multiUsimFeatures (usims : Nat) (wanted : List String) : List String :=
  if 2 ≤ usims then wanted else []

theorem single_usim_none (w : List String) : multiUsimFeatures 1 w = [] := rfl

/-- The MME stores capability IEs larger than specified, up to 32 octets each. -/
@[req "REQ-23401-5.11.3-014"]
def storeOversized (ie : List UInt8) : List UInt8 := ie.take 32

theorem storeOversized_length (ie : List UInt8) : (storeOversized ie).length ≤ 32 := by
  simpa [storeOversized] using Nat.min_le_left _ _

/-! ## Radio capability signalling optimisation -/

/-- Formats of UE radio capability. -/
inductive RacsFormat where
  | eutra36331 | nr38331
  deriving DecidableEq, Repr

/-- The UCMF holds a Version ID, identifies both formats (the MME stores only the 36.331
one), and an EPS only RACS network runs Mode of Operation B. -/
@[req "REQ-23401-5.11.3-017" "REQ-23401-5.11.3-018" "REQ-23401-5.11.3-019"]
def mmeStoredFormat : RacsFormat := .eutra36331

/-- In Mode B the UCMF transcodes between the formats; in Mode A every RAN node is in Mode A
and no transcoding is needed. -/
@[req "REQ-23401-5.11.3-020" "REQ-23401-5.11.3-022"]
def needsTranscoding (modeB : Bool) (have_ want : RacsFormat) : Bool := modeB && have_ != want

theorem mode_a_no_transcoding (h w : RacsFormat) : needsTranscoding false h w = false := rfl

/-- The UCMF can generate the paging capability, and the MME provides the capability and the
paging capability it got, in identifiable formats. -/
@[req "REQ-23401-5.11.3-021" "REQ-23401-5.11.3-023" "REQ-23401-5.11.3-027" "REQ-23401-5.11.3-028"]
def provideToUcmf (capability paging : Nat) (modeA : Bool) (format : RacsFormat) :
    List (RacsFormat × Nat) :=
  (format, capability) :: (if modeA then [(format, paging)] else [])

/-- A node keeps a dictionary from capability ID to capability, at least for the IDs of its
UEs, and retrieves missing entries. -/
@[req "REQ-23401-5.11.3-024" "REQ-23401-5.11.3-025" "REQ-23401-5.11.3-026"]
def lookupDictionary (dictionary : List (Nat × Nat)) (ucmf : Nat → Option Nat) (id : Nat) :
    Option Nat × List (Nat × Nat) :=
  match dictionary.lookup id with
  | some c => (some c, dictionary)
  | none =>
    match ucmf id with
    | some c => (some c, (id, c) :: dictionary)
    | none => (none, dictionary)

theorem lookup_cached (d : List (Nat × Nat)) (u : Nat → Option Nat) (i c : Nat)
    (h : d.lookup i = some c) : (lookupDictionary d u i).1 = some c := by
  simp [lookupDictionary, h]

/-- Old PLMN assigned IDs may still be used until purged; a purged ID is replaced for all UEs
holding it (GUTI reallocation or TAU); the UCMF refuses an outdated Version ID. -/
@[req "REQ-23401-5.11.3-029" "REQ-23401-5.11.3-030" "REQ-23401-5.11.3-031"]
def resolveVersion (current version : Nat) : Except String Unit :=
  if version = current then .ok () else .error "Version ID no longer current"

/-- Without ID or capability the MME may have the RAN provide the capability and ask the UCMF
for an ID. -/
@[req "REQ-23401-5.11.3-032"]
def needsProvisioning (id : Option Nat) (capability : Option Nat) : Bool :=
  id.isNone && capability.isNone

/-- For MOCN sharing the RAN caches IDs per PLMN, and IDs can be used without the UE. -/
@[req "REQ-23401-5.11.3-033" "REQ-23401-5.11.3-034"]
def ranCache (cache : List ((Nat × Nat) × Nat)) (plmn id : Nat) : Option Nat :=
  cache.lookup (plmn, id)

/-- The ID goes in Path Switch and Handover Request, to mix RACS and non RACS nodes. -/
@[req "REQ-23401-5.11.3-035"]
def handoverCapabilityId (id : Option Nat) : Option Nat := id

/-- A RACS UE signals its ID at attach and TAU, preferring the PLMN assigned one, and deletes
PLMN assigned IDs on indication. -/
@[req "REQ-23401-5.11.3-036" "REQ-23401-5.11.3-037"]
def ueSignalledId (plmnAssigned manufacturer : Option Nat) : Option Nat :=
  plmnAssigned.orElse fun _ => manufacturer

#guard ueSignalledId (some 1) (some 2) = some 1

@[req "REQ-23401-5.11.3-038"]
def ueDeletePlmnIds (ids : List (Nat × Nat)) (plmn : Nat) : List (Nat × Nat) :=
  ids.filter fun i => i.1 != plmn

/-- The UCMF does not reassign PLMN IDs listed in "UE Manufacturer Assigned operation
requested list". -/
@[req "REQ-23401-5.11.3-039"]
def assignId (excluded : List Nat) (candidates : List Nat) : Option Nat :=
  candidates.find? fun c => !excluded.contains c

theorem assigned_not_excluded (e c : List Nat) (i : Nat) (h : assignId e c = some i) :
    i ∉ e := by
  have := List.find?_some h
  simpa using this

/-- At inter PLMN mobility the new MME drops the old ID unless policy says the old PLMN's IDs
are valid. -/
@[req "REQ-23401-5.11.3-040"]
def keepIdAcrossPlmn (interPlmn policyValid : Bool) (id : Nat) : Option Nat :=
  if interPlmn && !policyValid then none else some id

/-- The UE stores at least the latest 16 PLMN assigned IDs, besides manufacturer ones. -/
@[req "REQ-23401-5.11.3-041" "REQ-23401-5.11.3-042"]
def ueStoreId (stored : List (Nat × Nat)) (new : Nat × Nat) : List (Nat × Nat) :=
  (new :: stored.filter (· != new)).take 16

theorem ueStore_bound (s : List (Nat × Nat)) (n : Nat × Nat) : (ueStoreId s n).length ≤ 16 := by
  simp [ueStoreId, List.length_take]; omega

/-- A UE can change its radio capability set and signal the matching ID. -/
@[req "REQ-23401-5.11.3-043"]
def signalForSet (ids : List (Nat × Nat)) (set : Nat) : Option Nat := ids.lookup set

/-- A change without an ID for the new capability leads to a TAU "UE radio capability update";
so does a satellite cell change, with the ID of the new area or that indication. -/
@[req "REQ-23401-5.11.3-044" "REQ-23401-5.11.3-045" "REQ-23401-5.11.3-046"]
def changeTau (idForNew : Option Nat) : String ⊕ Nat :=
  match idForNew with
  | some i => .inr i
  | none => .inl "UE radio capability update"

/-- E-UTRAN may filter the capabilities it retrieves. -/
@[req "REQ-23401-5.11.3-047"]
def rrcFilter (capability : List Nat) (wanted : Nat → Bool) : List Nat := capability.filter wanted

/-! ## Radio capability for paging (clause 5.11.4) -/

/-- The paging capability helps, or is needed for, mobile terminated services; the eNodeB
uploads it in a separate IE, with UE provided and derived information. -/
@[req "REQ-23401-5.11.4-001" "REQ-23401-5.11.4-002" "REQ-23401-5.11.4-003"]
def pagingCapability (fromUe derived : List Nat) : List Nat × String :=
  (fromUe ++ derived, "UE Radio Capability for Paging")

/-- The eNodeB may use it to tune paging and the Wake Up Signal. -/
@[req "REQ-23401-5.11.4-004"]
def wakeUpSignalAllowed (capability : Option Nat) : Bool := capability.isSome

/-- The MME deletes it on attach, first TAU after GERAN/UTRAN attach and capability update. -/
@[req "REQ-23401-5.11.4-005"]
def pagingCapabilityAfter (e : CapabilityEvent) (stored : Option Nat) : Option Nat :=
  capabilityToSend e stored

/-- A change of the paging capability is handled like a change of radio capability. -/
@[req "REQ-23401-5.11.4-006"]
def pagingChangeTau (changedInIdle backInEutran : Bool) : Option (String × Bool) :=
  capabilityUpdateTau changedInIdle backInEutran false

end FiveGLean.TS23401
