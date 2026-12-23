/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.229 clauses 4.1 to 4.3: SIP roles, addresses, transport and routeing
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- The functional entities of clause 4.1. -/
inductive Entity where
  | ue | pcscf | icscf | scscf | mgcf | bgcf | asTerminating | asOriginating | asProxy
  | asB2bua | mrfc | mrb | ibcf | ecscf | lrf | iscGateway | mscIcs | mscSrvcc | mscDrvcc
  | eatf | atcf | routeing
  deriving DecidableEq, Repr

/-- The SIP roles. -/
inductive SipRole where
  | ua
  | proxy
  | registrar
  deriving DecidableEq, Repr

/-- The roles an entity provides; `gateway` stands for the IMS-ALG and other circumstances
listed in clause 4.1 that add the UA role. -/
@[req "REQ-24229-4.1-004" "REQ-24229-4.1-007" "REQ-24229-4.1-010" "REQ-24229-4.1-011"]
def rolesOf (gateway : Bool) : Entity → List SipRole
  | .ue | .mgcf | .asTerminating | .asOriginating | .asB2bua | .mrfc | .lrf | .mscIcs
  | .mscSrvcc | .mscDrvcc | .eatf => [.ua]
  | .icscf | .bgcf | .asProxy => [.proxy]
  | .routeing => [.proxy]
  | .scscf => [.proxy, .registrar] ++ (if gateway then [.ua] else [])
  | .pcscf | .ibcf | .ecscf | .iscGateway => .proxy :: (if gateway then [.ua] else [])
  | .mrb => if gateway then [.ua] else [.proxy]
  | .atcf => [.proxy, .ua]

@[req "REQ-24229-4.1-018" "REQ-24229-4.1-019" "REQ-24229-4.1-020" "REQ-24229-4.1-021"]
theorem proxy_roles (g : Bool) :
    rolesOf g .mgcf = [.ua] ∧ rolesOf g .bgcf = [.proxy] ∧
    rolesOf g .asTerminating = [.ua] ∧ rolesOf g .asOriginating = [.ua] :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-24229-4.1-022" "REQ-24229-4.1-023" "REQ-24229-4.1-025" "REQ-24229-4.1-026"]
theorem as_roles (g : Bool) :
    rolesOf g .asProxy = [.proxy] ∧ rolesOf g .asB2bua = [.ua] ∧ rolesOf g .mrfc = [.ua] :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-4.1-028" "REQ-24229-4.1-029" "REQ-24229-4.1-031" "REQ-24229-4.1-032"]
theorem mrb_ibcf_roles :
    rolesOf true .mrb = [.ua] ∧ rolesOf false .mrb = [.proxy] ∧
    rolesOf false .ibcf = [.proxy] ∧ rolesOf true .ibcf = [.proxy, .ua] :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-24229-4.1-033" "REQ-24229-4.1-034" "REQ-24229-4.1-035" "REQ-24229-4.1-036"]
theorem ecscf_roles :
    rolesOf false .ecscf = [.proxy] ∧ .ua ∈ rolesOf true .ecscf := by
  refine ⟨rfl, ?_⟩
  simp [rolesOf]

@[req "REQ-24229-4.1-037" "REQ-24229-4.1-038" "REQ-24229-4.1-039" "REQ-24229-4.1-040"]
theorem lrf_roles (g : Bool) : rolesOf g .lrf = [.ua] ∧ .proxy ∈ rolesOf g .ecscf := by
  cases g <;> simp [rolesOf]

@[req "REQ-24229-4.1-041" "REQ-24229-4.1-042" "REQ-24229-4.1-043" "REQ-24229-4.1-044"]
theorem isc_msc_roles (g : Bool) :
    .proxy ∈ rolesOf g .iscGateway ∧ rolesOf g .mscIcs = [.ua] ∧ rolesOf g .mscSrvcc = [.ua]
    := by
  cases g <;> simp [rolesOf]

@[req "REQ-24229-4.1-045" "REQ-24229-4.1-046" "REQ-24229-4.1-047" "REQ-24229-4.1-048"]
theorem atcf_roles (g : Bool) :
    rolesOf g .mscDrvcc = [.ua] ∧ rolesOf g .eatf = [.ua] ∧ rolesOf g .atcf = [.proxy, .ua] :=
  ⟨rfl, rfl, rfl⟩

@[req "REQ-24229-4.1-012" "REQ-24229-4.1-013" "REQ-24229-4.1-014" "REQ-24229-4.1-015"]
theorem scscf_registrar (g : Bool) :
    .registrar ∈ rolesOf g .scscf ∧ .ua ∈ rolesOf true .scscf := by
  cases g <;> simp [rolesOf]

/-- When sending MESSAGE or releasing a dialog the S-CSCF is a user agent. -/
@[req "REQ-24229-4.1-016" "REQ-24229-4.1-017"]
theorem scscf_ua_role : .ua ∈ rolesOf true .scscf := by simp [rolesOf]

@[req "REQ-24229-4.1-049"]
theorem atcf_is_ua (g : Bool) : .ua ∈ rolesOf g .atcf := by simp [rolesOf]

@[req "REQ-24229-4.1-008"]
theorem pcscf_gateway_ua : .ua ∈ rolesOf true .pcscf := by simp [rolesOf]

/-- The media control clause an entity follows. -/
def mediaControlClause : Entity → Option String
  | .asProxy | .asB2bua | .asOriginating | .asTerminating => some "10.2"
  | .mrfc => some "10.3"
  | _ => none

@[req "REQ-24229-4.1-024" "REQ-24229-4.1-027"]
theorem mediaControlClause_as_mrfc :
    mediaControlClause .asB2bua = some "10.2" ∧ mediaControlClause .mrfc = some "10.3" :=
  ⟨rfl, rfl⟩

@[req "REQ-24229-4.1-052"]
theorem routeing_proxy (g : Bool) : rolesOf g .routeing = [.proxy] := rfl

/-- The reference points: SIP at these, HTTP at Rc and Ms, optional SIP at W2. -/
inductive ReferencePoint where
  | sip (name : String)
  | http (name : String)
  | w2
  deriving DecidableEq, Repr

@[req "REQ-24229-4.1-001" "REQ-24229-4.1-002" "REQ-24229-4.1-003"]
def referenceProtocol (name : String) : ReferencePoint :=
  if name == "Rc" || name == "Ms" then .http name else if name == "W2" then .w2 else .sip name

/-- The UE and the P-CSCF apply their access technology specific annex, the UE may be a set of
SIP elements forming one logical entity, and the eP-CSCF acts as a P-CSCF for Mw. -/
@[req "REQ-24229-4.1-005" "REQ-24229-4.1-006" "REQ-24229-4.1-009" "REQ-24229-4.1-050"]
def actsAs (entity : Entity) (webrtcProxy : Bool) : Entity :=
  if webrtcProxy then .pcscf else entity

/-- Entities with several roles give priority to the critical transactions. -/
@[req "REQ-24229-4.1-051"]
def transactionRank (emergency : Bool) : Nat := if emergency then 1 else 0

@[req "REQ-24229-4.1-030"]
def mrbMediaControlClause : String := "10.4"

/-! ## Addresses (clause 4.2) -/

/-- A SIP address: an optional user part and a host. -/
structure SipAddress where
  user : Option String := none
  host : String
  deriving DecidableEq, Repr

/-- Moving an address to another host keeps the user part. -/
def SipAddress.moveTo (a : SipAddress) (host : String) : SipAddress := { a with host }

@[req "REQ-24229-4.2-002"]
theorem SipAddress.moveTo_user (a : SipAddress) (h : String) : (a.moveTo h).user = a.user := rfl

/-- A public user identity is a SIP or tel URI. -/
@[req "REQ-24229-4.2-004"]
def isPublicUserIdentity (uri : String) : Bool :=
  uri.startsWith "sip:" || uri.startsWith "tel:"

/-- GRUU or multiple registrations need an instance ID. -/
@[req "REQ-24229-4.2-005"]
def needsInstanceId (gruu multipleRegistration : Bool) : Bool := gruu || multipleRegistration

/-- A public user identity may be shared and registered from several UEs; a set of tel URI
identities needs an alias SIP URI, and external networks use global numbers. -/
@[req "REQ-24229-4.2-006" "REQ-24229-4.2-007" "REQ-24229-4.2-008"]
def isGlobalNumber (tel : String) : Bool := tel.startsWith "tel:+"

/-! ## Transport and routeing (clauses 4.2A and 4.3) -/

/-- Messages over 1300 bytes follow RFC 3261 clause 18.1.1 (a connection oriented
transport). -/
@[req "REQ-24229-4.2A-001"]
def needsReliableTransport (size : Nat) : Bool := decide (1300 < size)

/-- Initial REGISTER requests follow their own port handling; other messages use the
protected ports, except an emergency session without credentials. -/
@[req "REQ-24229-4.2A-002" "REQ-24229-4.2A-003" "REQ-24229-4.2A-004"]
def usesProtectedPorts (initialRegister emergencyNoCredentials : Bool) : Bool :=
  !initialRegister && !emergencyNoCredentials

/-- Loose routeing, with strict router handling where an entity may meet one. -/
@[req "REQ-24229-4.3-001" "REQ-24229-4.3-002"]
def handlesStrictRouting : Entity → Bool
  | .icscf | .ibcf | .scscf | .ecscf => true
  | _ => false

#guard needsReliableTransport 1301 = true

end FiveGLean.TS24229
