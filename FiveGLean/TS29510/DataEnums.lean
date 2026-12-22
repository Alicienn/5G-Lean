/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29510.DataInfosMore

/-!
# TS 29.510 clauses 6.1.6.1 and 6.1.6.3: selection conditions, simple types and enumerations
-/

namespace FiveGLean.TS29510.Data.Enums

open FiveGLean.Spec FiveGLean.TS29502.Data FiveGLean.TS29510.Data

/-! ## Selection conditions for Canary Release (clauses 6.1.6.1, 6.1.6.2.123 and 6.1.6.2.124) -/

/-- The attributes of the UE or of the request that a condition may name. -/
inductive Key where
  | supi | gpsi | impu | impi | pei | tai | dnn
  deriving DecidableEq, Repr

/-- A condition item (the value set for one key), or a group joined by "and" or "or". -/
inductive Selection where
  | item (key : Key) (values : List String)
  | and (parts : List Selection)
  | or (parts : List Selection)
  deriving Repr

/-- Whether the request `req` satisfies the selection conditions: the consumer then selects the
instance that is under Canary Release. -/
@[req "REQ-29510-6.1.6.1-001" "REQ-29510-6.1.6.1-002" "REQ-29510-6.1.6.1-003"
  "REQ-29510-6.1.6.2.123-001"]
def Selection.eval (req : Key → Option String) : Selection → Bool
  | .item k vs => (req k).any vs.contains
  | .and ps => ps.attach.all fun p => p.1.eval req
  | .or ps => ps.attach.any fun p => p.1.eval req
termination_by s => s
decreasing_by all_goals exact Nat.lt_trans (List.sizeOf_lt_of_mem p.2) (by simp)

@[req "REQ-29510-6.1.6.2.123-002"]
theorem eval_singleton_and (req : Key → Option String) (s : Selection) :
    (Selection.and [s]).eval req = (Selection.or [s]).eval req := by
  simp [Selection.eval]

theorem eval_and_nil (req : Key → Option String) : (Selection.and []).eval req = true := by
  simp [Selection.eval]

/-- One condition item per kind of identity. -/
@[req "REQ-29510-6.1.6.2.124-001" "REQ-29510-6.1.6.2.124-002" "REQ-29510-6.1.6.2.124-003"
  "REQ-29510-6.1.6.2.124-004"]
def identityCondition (key : Key) (set : List String) : Selection := .item key set

@[req "REQ-29510-6.1.6.2.124-005" "REQ-29510-6.1.6.2.124-006" "REQ-29510-6.1.6.2.124-007"]
def equipmentOrLocationCondition := identityCondition

#guard (identityCondition .dnn ["ims"]).eval (fun _ => some "ims")
#guard !(identityCondition .dnn ["ims"]).eval (fun _ => none)

/-- Hexadecimal letters of a UUID: lower case when sent, compared without case. -/
@[req "REQ-29510-6.1.6.1-004"]
def uuidMatch (received stored : String) : Bool := uuidEq (senderUuid received) stored

/-! ## `SharedDataId` (clauses 6.1.3.6.2 and 6.1.6.2.16) -/

@[req "REQ-29510-6.1.3.6.2-002" "REQ-29510-6.1.3.6.2-003"]
def sharedDataIdOk (s : String) : Bool := isUuidV4 (senderUuid s)

/-! ## `SnssaiSmfInfoItem`, `DnnSmfInfoItem` -/

@[req "REQ-29510-6.1.6.2.29-001"]
def resolveSmfDnnList {D : Type} := @Info.resolveDnnList D

@[req "REQ-29510-6.1.6.2.30-001"]
def smfDnnOk := Info.dnnOk

/-- PLMNs from which inbound roaming UEs may establish LBO PDU sessions. -/
@[req "REQ-29510-6.1.6.2.30-002" "REQ-29510-6.1.6.2.30-003"]
def lboAllowed (uePlmnRanges : Option (List (Nat × Nat))) (plmn : Nat) : Bool :=
  (uePlmnRanges.map fun l => l.any fun r => r.1 ≤ plmn && plmn ≤ r.2).getD false

/-! ## Simple types (clause 6.1.6.3.2) -/

/-- The simple types of table 6.1.6.3.2-1. -/
@[req "REQ-29510-6.1.6.3.2-001"]
structure SimpleTypes where
  /-- `NefId`. -/
  nefId : String
  /-- `VendorId`. -/
  vendorId : String

/-- For a combined SCEF+NEF the NEF ID contains the SCEF ID (TS 29.336 clause 8.4.5). -/
@[req "REQ-29510-6.1.6.3.2-002"]
def combinedNefId (scefId : Option String) (nefId : String) : String := scefId.getD nefId

@[req "REQ-29510-6.1.6.3.2-003"]
def vendorId (code : Nat) : String := Profile.smiKey code

/-- A wildcard DNAI contains `"*"`. -/
@[req "REQ-29510-6.1.6.3.2-004"]
def wildcardDnai : String := "*"

def dnaiMatches (registered asked : String) : Bool := registered == wildcardDnai || registered == asked

/-! ## `NotificationType` (clause 6.1.6.3.4) -/

/-- The notification types with registration rules. -/
inductive NotificationType where
  | n1Messages | n2Information | location | dataRemoval | dataChange | locationUpdate
  | nssaaReauth | nssaaRevoc | matchInfo | dataRestoration | tscts | lcsKeyDelivery | uuaaMmAuth
  | dcSessionEvent
  deriving DecidableEq, Repr

/-- Where a default subscription may be registered. -/
inductive Placement where
  /-- At NF profile level. -/
  | profile
  /-- In a service instance of the given name (or a custom service). -/
  | service (name : String)
  /-- In a custom service instance. -/
  | custom
  deriving DecidableEq, Repr

/-- The types that shall be registered at profile level. -/
def profileOnly : List NotificationType := [.dataRemoval, .dataChange]

/-- The types that should be registered at profile level, else in a custom service. -/
def profilePreferred : List NotificationType :=
  [.nssaaReauth, .nssaaRevoc, .matchInfo, .dataRestoration, .tscts, .lcsKeyDelivery, .uuaaMmAuth,
    .dcSessionEvent]

/-- The standard services of an NF type that may carry a type. -/
def standardServices (t : NotificationType) (nf : String) : List String :=
  match t, nf with
  | .n1Messages, "AMF" | .n2Information, "AMF" => ["namf-comm"]
  | .n1Messages, "LMF" | .n2Information, "LMF" => ["nlmf-loc"]
  | .location, "GMLC" | .locationUpdate, "GMLC" => ["ngmlc-loc"]
  | .locationUpdate, "NEF" => ["nnef-eventexposure"]
  | _, _ => []

/-- Whether a default subscription of type `t` may be registered at `p` by an NF of type `nf`. -/
def allowedPlacement (t : NotificationType) (nf : String) : Placement → Bool
  | .profile => true
  | .custom => !profileOnly.contains t
  | .service s => !profileOnly.contains t && !profilePreferred.contains t &&
      (standardServices t nf).contains s

@[req "REQ-29510-6.1.6.3.4-001" "REQ-29510-6.1.6.3.4-004" "REQ-29510-6.1.6.3.4-007"
  "REQ-29510-6.1.6.3.4-011"]
theorem profileLevel_always (t : NotificationType) (nf : String) :
    allowedPlacement t nf .profile = true := rfl

@[req "REQ-29510-6.1.6.3.4-002" "REQ-29510-6.1.6.3.4-005"]
theorem amf_comm : allowedPlacement .n1Messages "AMF" (.service "namf-comm") = true ∧
    allowedPlacement .n2Information "AMF" (.service "namf-comm") = true := by decide

@[req "REQ-29510-6.1.6.3.4-003" "REQ-29510-6.1.6.3.4-006"]
theorem lmf_loc : allowedPlacement .n1Messages "LMF" (.service "nlmf-loc") = true ∧
    allowedPlacement .n2Information "LMF" (.service "nlmf-loc") = true := by decide

@[req "REQ-29510-6.1.6.3.4-008" "REQ-29510-6.1.6.3.4-012" "REQ-29510-6.1.6.3.4-013"]
theorem gmlc_nef : allowedPlacement .location "GMLC" (.service "ngmlc-loc") = true ∧
    allowedPlacement .locationUpdate "GMLC" (.service "ngmlc-loc") = true ∧
    allowedPlacement .locationUpdate "NEF" (.service "nnef-eventexposure") = true := by decide

/-- `DATA_REMOVAL` and `DATA_CHANGE` are registered at profile level only. -/
@[req "REQ-29510-6.1.6.3.4-009" "REQ-29510-6.1.6.3.4-010"]
theorem profileOnly_placement (nf : String) (p : Placement)
    (t : NotificationType) (ht : t ∈ profileOnly) (h : allowedPlacement t nf p = true) :
    p = .profile := by
  cases p with
  | profile => rfl
  | custom => simp [allowedPlacement, ht] at h
  | service s => simp [allowedPlacement, ht] at h

/-- The preferred types go to the profile, or else to a custom service. -/
@[req "REQ-29510-6.1.6.3.4-014" "REQ-29510-6.1.6.3.4-015" "REQ-29510-6.1.6.3.4-016"
  "REQ-29510-6.1.6.3.4-018"]
theorem preferred_placement (nf s : String) (t : NotificationType) (ht : t ∈ profilePreferred) :
    allowedPlacement t nf (.service s) = false := by
  simp [allowedPlacement, ht]

/-- The content of a data restoration notification is that of TS 29.503 clauses 5.3.2.12.2 and
6.2.5.4. -/
@[req "REQ-29510-6.1.6.3.4-017"]
def dataRestorationContent : String := "TS 29.503 clauses 5.3.2.12.2 and 6.2.5.4"

@[req "REQ-29510-6.1.6.3.4-019" "REQ-29510-6.1.6.3.4-020" "REQ-29510-6.1.6.3.4-021"
  "REQ-29510-6.1.6.3.4-022"]
def shouldRegisterInProfile (t : NotificationType) : Bool :=
  profileOnly.contains t || profilePreferred.contains t

#guard shouldRegisterInProfile .tscts && shouldRegisterInProfile .dataChange
#guard !shouldRegisterInProfile .n1Messages

/-! ## `NFStatus`, `NFServiceStatus` and `DataSetId` -/

/-- Status of an NF or NF service instance. -/
inductive Status where
  | registered | suspended | undiscoverable | canaryRelease
  deriving DecidableEq, Repr

/-- What brings an NF to a status. -/
inductive Cause where
  | registration | certificateReissued | heartBeatFailure | failure | certificateRevoked
  | scheduledShutdown | upgradeOrCanaryTest
  deriving DecidableEq, Repr

/-- The status that results from a cause. -/
def statusAfter : Cause → Status
  | .registration | .certificateReissued => .registered
  | .heartBeatFailure | .failure | .certificateRevoked => .suspended
  | .scheduledShutdown => .undiscoverable
  | .upgradeOrCanaryTest => .canaryRelease

@[req "REQ-29510-6.1.6.3.7-001"]
theorem registered_after_reissue :
    statusAfter .certificateReissued = statusAfter .registration := rfl

/-- A suspended NF may trigger restoration procedures (TS 23.527 clause 6.2). -/
@[req "REQ-29510-6.1.6.3.7-002"]
def mayTriggerRestoration (s : Status) : Bool := s == .suspended

/-- An undiscoverable instance still serves existing resources but accepts no new ones; a canary
one accepts new ones only under conditions. -/
@[req "REQ-29510-6.1.6.3.7-003" "REQ-29510-6.1.6.3.7-004"]
def acceptsNew (s : Status) (conditionsMet : Bool) : Bool :=
  match s with
  | .registered => true
  | .canaryRelease => conditionsMet
  | .undiscoverable | .suspended => false

theorem undiscoverable_no_new (c : Bool) : acceptsNew .undiscoverable c = false := rfl

@[req "REQ-29510-6.1.6.3.12-001"]
def serviceMayTriggerRestoration := mayTriggerRestoration

@[req "REQ-29510-6.1.6.3.12-002" "REQ-29510-6.1.6.3.12-003"]
def serviceAcceptsNew := acceptsNew

/-- A UDR that registers a subset of ApplicationData or PolicyData also registers the whole data
set. -/
@[req "REQ-29510-6.1.6.3.8-001"]
def dataSetsOk (parent : String → Option String) (sets : List String) : Bool :=
  sets.all fun s => (parent s).all sets.contains

#guard dataSetsOk (fun s => if s == "sub" then some "APPLICATION" else none)
  ["sub", "APPLICATION"]
#guard !dataSetsOk (fun s => if s == "sub" then some "APPLICATION" else none) ["sub"]

end FiveGLean.TS29510.Data.Enums
