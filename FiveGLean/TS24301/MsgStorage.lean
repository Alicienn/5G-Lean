/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.301 annexes C and F: storage of EMM parameters and ACDC
-/

namespace FiveGLean.TS24301.Storage

open FiveGLean.Spec

/-! ## Storage of EMM parameters (annex C) -/

/-- The EMM parameters of the annex. -/
inductive Param where
  | guti
  | lastVisitedTai
  | updateStatus
  | allowedCsgList
  | operatorCsgList
  | securityContext
  | tin
  | dcnIdList
  | radioCapabilityIds
  | interworkingWithoutN26
  | disasterPlmnLists
  | disasterRoamingWait
  | disasterReturnWait
  deriving DecidableEq, Repr

/-- GUTI, last visited registered TAI and EPS update status are kept on the USIM when the
corresponding file is present. -/
@[req "REQ-24301-C-001",
  req "REQ-24301-C-002",
  req "REQ-24301-C-003",
  req "REQ-24301-C-004"]
def usimIdentityParams (hasFile : Param → Bool) : List Param :=
  [.guti, .lastVisitedTai, .updateStatus].filter hasFile

/-- The CSG lists and the EPS security context, when the corresponding file is present. -/
@[req "REQ-24301-C-005",
  req "REQ-24301-C-006",
  req "REQ-24301-C-007"]
def usimAccessParams (hasFile : Param → Bool) : List Param :=
  [.allowedCsgList, .operatorCsgList, .securityContext].filter hasFile

/-- The parameters kept in non-volatile memory of the ME with the IMSI. -/
@[req "REQ-24301-C-009",
  req "REQ-24301-C-010",
  req "REQ-24301-C-011",
  req "REQ-24301-C-012"]
def meParams : List Param := [.tin, .dcnIdList, .radioCapabilityIds]

@[req "REQ-24301-C-013",
  req "REQ-24301-C-014",
  req "REQ-24301-C-015",
  req "REQ-24301-C-016"]
def meInterworkingParams (mint : Bool) : List Param :=
  [.interworkingWithoutN26] ++
  if mint then [.disasterPlmnLists, .disasterRoamingWait, .disasterReturnWait] else []

/-- A stored value is kept only for the IMSI it was stored with. -/
def keepFor {α : Type} (usimImsi storedImsi : Nat) (value : α) : Option α :=
  if usimImsi = storedImsi then some value else none

@[req "REQ-24301-C-008",
  req "REQ-24301-C-017",
  req "REQ-24301-C-021",
  req "REQ-24301-C-023"]
def usableEmm (usimImsi storedImsi : Nat) (params : List Param) : List Param :=
  (keepFor usimImsi storedImsi params).getD []

@[req "REQ-24301-C-027",
  req "REQ-24301-C-038",
  req "REQ-24301-C-041",
  req "REQ-24301-C-042"]
def usableValue (usimImsi storedImsi : Nat) (value : Nat) : Option Nat :=
  keepFor usimImsi storedImsi value

/-- The DCN-ID list: at least 32 entries, one per PLMN, the oldest dropped when full. -/
structure Dcn where
  plmn : Nat
  id : Nat
  deriving DecidableEq, Repr

/-- The maximum length of the DCN-ID list in this model. -/
@[req "REQ-24301-C-018"]
def dcnCapacity : Nat := 32

/-- Adding an entry replaces the entry of the same PLMN and drops the oldest when full. -/
@[req "REQ-24301-C-019",
  req "REQ-24301-C-020"]
def addDcn (list : List Dcn) (e : Dcn) : List Dcn :=
  let rest := list.filter (·.plmn != e.plmn)
  (if rest.length < dcnCapacity then rest else rest.drop 1) ++ [e]

/-- The list is deleted when the default standardized DCN-ID changes. -/
@[req "REQ-24301-C-022"]
def afterDefaultChange (list : List Dcn) (oldDefault newDefault : Nat) : List Dcn :=
  if oldDefault = newDefault then list else []

/-- A network-assigned UE radio capability ID. -/
structure CapabilityId where
  plmn : Nat
  configuration : Nat
  version : Nat
  deriving DecidableEq, Repr

/-- The UE can store at least the last 16 received identifiers. -/
def capabilityCapacity : Nat := 16

/-- One identifier per PLMN and configuration, keeping the latest 16. -/
@[req "REQ-24301-C-024",
  req "REQ-24301-C-025"]
def addCapabilityId (list : List CapabilityId) (e : CapabilityId) : List CapabilityId :=
  let rest := list.filter fun x => !(x.plmn == e.plmn && x.configuration == e.configuration)
  (rest ++ [e]).drop ((rest ++ [e]).length - capabilityCapacity)

/-- A stored identity of the serving PLMN with another version than the received one may be
deleted. -/
@[req "REQ-24301-C-026"]
def mayDeleteOnVersion (stored : CapabilityId) (plmn version : Nat) : Bool :=
  stored.plmn == plmn && stored.version != version

/-- A UE that uses the permission to delete. -/
def versionChange (list : List CapabilityId) (plmn version : Nat) : List CapabilityId :=
  list.filter fun x => !mayDeleteOnVersion x plmn version

/-- Situations in which the parameters are not stored on the USIM or in non-volatile memory. -/
inductive Session where
  | normal
  | emergency
  | eCallOnly
  | rlos
  deriving DecidableEq, Repr

/-- Where the parameters are written. -/
@[req "REQ-24301-C-028",
  req "REQ-24301-C-030",
  req "REQ-24301-C-032"]
def persistent : Session → Bool
  | .normal => true
  | .emergency | .eCallOnly | .rlos => false

/-- Events that end a temporary storage. -/
inductive End where
  | detached
  | eCallInactive
  | switchOff
  | usimRemoved
  deriving DecidableEq, Repr

/-- When the temporarily stored parameters are deleted. -/
@[req "REQ-24301-C-029",
  req "REQ-24301-C-031",
  req "REQ-24301-C-033"]
def deletesTemporary : Session → End → Bool
  | .emergency, .detached => true
  | .rlos, .detached => true
  | .eCallOnly, .eCallInactive | .eCallOnly, .switchOff | .eCallOnly, .usimRemoved => true
  | _, _ => false

/-- The remaining S&F wait time is deleted when the USIM is removed. -/
@[req "REQ-24301-C-037"]
def waitAfterRemoval (stored : Option Nat) (usimRemoved : Bool) : Option Nat :=
  if usimRemoved then none else stored

/-- A timer running at switch off is restarted with the remaining time. -/
@[req "REQ-24301-C-036"]
def restartedTimer (remainingAtSwitchOff elapsed : Nat) : Option Nat :=
  if elapsed < remainingAtSwitchOff then some (remainingAtSwitchOff - elapsed) else none

/-- Disaster PLMN lists of the home PLMN are always stored, those of a visited PLMN when
applicable. -/
@[req "REQ-24301-C-039",
  req "REQ-24301-C-040"]
def storesDisasterList (fromHome visitedApplicable : Bool) : Bool :=
  fromHome || visitedApplicable

/-! ## Application specific congestion control for data communication (annex F) -/

/-- The indication to the lower layers for a request. -/
inductive Access where
  | category (rank : Nat)
  | uncategorized
  deriving DecidableEq, Repr

/-- The category of an application from the configuration; a lower number ranks higher. -/
@[req "REQ-24301-F-002",
  req "REQ-24301-F-003",
  req "REQ-24301-F-004",
  req "REQ-24301-F-005"]
def indicate (config : List (Nat × Nat)) (apps : List Nat) : Access :=
  match (apps.filterMap fun a => (config.find? (·.1 == a)).map (·.2)).min? with
  | some rank => .category rank
  | none => .uncategorized

/-- An application that is mapped to no category is uncategorized. -/
@[req "REQ-24301-F-006"]
def uncategorizedApp (config : List (Nat × Nat)) (app : Nat) : Bool :=
  (config.find? (·.1 == app)).isNone

/-- Requests allowed while access is barred for category `barred`. -/
@[req "REQ-24301-F-007",
  req "REQ-24301-F-008"]
def allowedWhileBarred (barred : Nat) : Access → Bool
  | .category rank => rank < barred
  | .uncategorized => false

end FiveGLean.TS24301.Storage
