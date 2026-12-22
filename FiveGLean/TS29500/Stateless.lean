/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.Routing

/-!
# TS 29.500: stateless network functions (clause 6.5)

NF (service) sets, detection of a peer change, reselection within the set, rewriting of
resource and notification URIs, and what set members must accept.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec

/-- A URI as apiRoot parts and path. -/
structure SbiUri where
  authority : String
  port : Option Nat := none
  pathPrefix : String := ""
  path : String
  deriving DecidableEq, Repr

/-- An NF (service) instance within a set, with its endpoint information. -/
structure SetMember where
  instanceId : String
  authority : String
  port : Option Nat := none
  pathPrefix : Option String := none
  services : List String := []
  available : Bool := true
  deriving DecidableEq, Repr

/-! ## Clauses 6.5.1, 6.5.2.1, 6.5.3.1: state storage -/

/-- Where an NF keeps its contexts. -/
@[req "REQ-29500-6.5.1-001" "REQ-29500-6.5.2.1-001"]
inductive ContextStore where
  | local
  | udsf
  | udr
  deriving DecidableEq, Repr

/-- Clause 6.5.3.1: unstructured data may go to the UDSF; UDM, PCF and NEF may also keep
structured data in the UDR. -/
@[req "REQ-29500-6.5.3.1-001" "REQ-29500-6.5.3.1-002"]
def storeAllowed (nfType : String) (structured : Bool) : ContextStore → Bool
  | .local => true
  | .udsf => !structured
  | .udr => structured && (nfType == "UDM" || nfType == "PCF" || nfType == "NEF")

/-- Clause 6.5.3.1: stateless instances grouped in NF sets and NF service sets (instances of
a service set share their context); UDM, AUSF, UDR and PCF groups hold one or more sets. -/
@[req "REQ-29500-6.5.3.1-003" "REQ-29500-6.5.3.1-004" "REQ-29500-6.5.3.1-005"]
structure NfSetModel where
  setId : String
  members : List SetMember
  groupId : Option String := none
  deriving DecidableEq, Repr

/-! ## Clause 6.5.2.2 and 6.5.3.2: the (stateless) consumer side -/

/-- What a consumer adds to a subscription so that another member of its set can be reached. -/
@[req "REQ-29500-6.5.2.2-001" "REQ-29500-6.5.2.2-002" "REQ-29500-6.5.3.2-001" "REQ-29500-6.5.3.2-002"]
structure ConsumerResilienceInfo where
  callbackUri : SbiUri
  guami : Option String := none
  backupAmf : Option String := none
  serviceName : Option String := none
  bindingIndication : Option String := none
  nrfDiscoveryUri : Option String := none
  deriving DecidableEq, Repr

/-- Clauses 6.5.2.2 and 6.5.3.2: members of the set (or backup AMFs) are found through the
NRF, the one given in `3gpp-Sbi-Nrf-Uri-Callback` if present. -/
@[req "REQ-29500-6.5.2.2-003" "REQ-29500-6.5.3.2-003" "REQ-29500-6.5.3.2-004"]
def discoveryUri (info : ConsumerResilienceInfo) (default : String) : String :=
  info.nrfDiscoveryUri.getD default

/-- Clause 6.5.2.2: the endpoint comes from the same named service of another AMF of the
set, else from an address of the AMF's NF profile. -/
@[req "REQ-29500-6.5.2.2-004" "REQ-29500-6.5.2.2-005"]
def notificationMember (members : List SetMember) (service : Option String) :
    Option SetMember :=
  match service with
  | some s => members.find? (fun m => m.available && m.services.contains s)
  | none => members.find? (·.available)

/-- Ways of noticing that a peer changed. -/
@[req "REQ-29500-6.5.2.2-006" "REQ-29500-6.5.2.2-007" "REQ-29500-6.5.2.2-008"]
inductive ChangeSignal where
  | statusChangeNotification
  | updatedBinding
  | errorResponse (status : Nat) (redirect : Option String)
  | linkFailure
  | nrfDeregistration
  deriving DecidableEq, Repr

/-- The signal carries the new peer (redirect or updated binding). -/
@[req "REQ-29500-6.5.3.2-005" "REQ-29500-6.5.3.2-006"]
def ChangeSignal.namesNewPeer : ChangeSignal → Option String
  | .errorResponse s (some target) => if 300 ≤ s ∧ s < 400 then some target else none
  | _ => none

/-- Clauses 6.5.2.2, 6.5.3.2 (bullets 7, 8): keep the announced peer, else select one in the
set (binding preferred when supported), else the backup. -/
@[req "REQ-29500-6.5.2.2-009" "REQ-29500-6.5.3.2-007" "REQ-29500-6.5.3.2-008"]
def reselect (announced : Option SetMember) (bound set : List SetMember)
    (bindingSupported : Bool) (backup : Option SetMember) : Option SetMember :=
  announced.orElse fun _ =>
    ((if bindingSupported then bound.find? (·.available) else none).orElse fun _ =>
      set.find? (·.available)).orElse fun _ => backup

/-- Clauses 6.5.2.2, 6.5.3.2: replace authority and callback URI prefix; a missing port or
prefix keeps the old value. -/
@[req "REQ-29500-6.5.2.2-010" "REQ-29500-6.5.2.2-011" "REQ-29500-6.5.2.2-012"]
def moveNotificationUri (old : SbiUri) (new : SetMember) : SbiUri :=
  { old with authority := new.authority, port := new.port.orElse (fun _ => old.port),
             pathPrefix := new.pathPrefix.getD old.pathPrefix }

@[req "REQ-29500-6.5.3.2-009" "REQ-29500-6.5.3.2-010" "REQ-29500-6.5.3.2-011"]
theorem moveNotificationUri_path (o : SbiUri) (n : SetMember) :
    (moveNotificationUri o n).path = o.path ∧
    (moveNotificationUri o n).authority = n.authority := ⟨rfl, rfl⟩

theorem moveNotificationUri_keeps_port (o : SbiUri) (n : SetMember) (h : n.port = none) :
    (moveNotificationUri o n).port = o.port := by
  simp [moveNotificationUri, h]

/-- How a set member answers a message addressed with the information of another member. -/
@[req "REQ-29500-6.5.2.2-013" "REQ-29500-6.5.3.2-014"]
inductive MemberAnswer where
  | handle
  | redirect (target : String)
  | error (status : Nat)
  deriving DecidableEq, Repr

def memberAnswer (canHandle : Bool) (other : Option String) : MemberAnswer :=
  if canHandle then .handle else match other with
    | some t => .redirect t
    | none => .error 500

/-- Clauses 6.5.2.2, 6.5.3.2: the producer accepts resource updates from any member of the
consumer's set. -/
@[req "REQ-29500-6.5.2.2-014" "REQ-29500-6.5.3.2-015"]
def acceptFromSet (set : List SetMember) (sender : String) : Bool :=
  set.any (·.instanceId == sender)

/-- Clauses 6.5.2.2, 6.5.3.2 (last bullets): a new consumer that cannot serve the old URI
should update its peers with a new one, and may send an updated binding indication. -/
@[req "REQ-29500-6.5.2.2-015" "REQ-29500-6.5.3.2-012" "REQ-29500-6.5.3.2-013"]
def newConsumerUpdates (supportsOldUri : Bool) (peers : List String) : List String :=
  if supportsOldUri then [] else peers

/-- Clause 6.5.3.2: an SCP reselects an unavailable notification target using the routing
binding and discovery headers, when provided. -/
@[req "REQ-29500-6.5.3.2-016"]
def scpReselect (targetAvailable : Bool) (target : String)
    (routingBinding discovery : Option (List String)) : Option String :=
  if targetAvailable then some target
  else (routingBinding.bind List.head?).orElse fun _ => discovery.bind List.head?

/-! ## Clause 6.5.2.3 and 6.5.3.3: the (stateless) producer side -/

/-- What a producer returns at creation so the consumer can follow it. -/
@[req "REQ-29500-6.5.2.3-001" "REQ-29500-6.5.3.3-001"]
structure ProducerResilienceInfo where
  backupAmf : Option String := none
  bindingIndication : Option String := none
  deriving DecidableEq, Repr

/-- Clauses 6.5.2.3, 6.5.3.3: set members are found through NRF discovery. -/
@[req "REQ-29500-6.5.2.3-002" "REQ-29500-6.5.2.3-003" "REQ-29500-6.5.3.3-002"]
def discoverSet (nrf : List NfSetModel) (setId : String) : List SetMember :=
  ((nrf.find? (·.setId == setId)).map (·.members)).getD []

/-- Clauses 6.5.2.3, 6.5.3.3: same detection signals as on the consumer side. -/
@[req "REQ-29500-6.5.2.3-004" "REQ-29500-6.5.2.3-005" "REQ-29500-6.5.3.3-003" "REQ-29500-6.5.3.3-004"]
def producerChanged : ChangeSignal → Bool
  | .errorResponse s _ => decide (300 ≤ s)
  | _ => true

/-- Clauses 6.5.2.3, 6.5.3.3: a consumer that does not know the new producer selects one. -/
@[req "REQ-29500-6.5.2.3-006" "REQ-29500-6.5.3.3-005" "REQ-29500-6.5.3.3-006"]
def reselectProducer := reselect

/-- Clauses 6.5.2.3, 6.5.3.3: the apiRoot of the resource URI is exchanged. -/
@[req "REQ-29500-6.5.2.3-007" "REQ-29500-6.5.3.3-007"]
def moveResourceUri (old : SbiUri) (new : SetMember) : SbiUri :=
  { old with authority := new.authority, port := new.port,
             pathPrefix := new.pathPrefix.getD "" }

/-- Clause 6.5.3.3: a new producer may send its updated binding in notifications unless the
consumer restricted it (`3gpp-Sbi-Binding-Indication-Notify-Restricted`). -/
@[req "REQ-29500-6.5.3.3-008"]
def mayNotifyBinding (restrictedUris : Option (List String)) (callback : String) : Bool :=
  match restrictedUris with
  | none => true
  | some l => !l.isEmpty && !l.contains callback

/-- Clauses 6.5.2.3, 6.5.3.3: a set member serves a resource with its own apiRoot, serves a
URI it notified, redirects (also to a new resource URI) or fails. -/
@[req "REQ-29500-6.5.2.3-008" "REQ-29500-6.5.3.3-009" "REQ-29500-6.5.3.3-010"]
def producerAnswer (canHandle : Bool) (newUri : Option String) : MemberAnswer :=
  memberAnswer canHandle newUri

/-- Clauses 6.5.2.3, 6.5.3.3: the consumer accepts notifications from any member. -/
@[req "REQ-29500-6.5.2.3-009" "REQ-29500-6.5.3.3-011"]
def acceptNotificationFromSet := acceptFromSet

/-- Clause 6.5.3.3: an SCP reselects an unavailable producer. -/
@[req "REQ-29500-6.5.3.3-012"]
def scpReselectProducer := scpReselect

end FiveGLean.TS29500
