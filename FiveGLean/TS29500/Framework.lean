/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.ReqHeaders

/-!
# TS 29.500: SBI framework, protocol stack and serialization (clauses 4, 5)

Shared vocabulary for the SBI modules of TS 29.500 and for the service specifications
(TS 29.501, 29.502, 29.510, 29.518, ...): NF service descriptions, communication modes,
transport defaults and the serialization rules.
-/

namespace FiveGLean.TS29500

open FiveGLean.Spec
open ReqHeaders (SbiScheme)

/-! ## Clause 4: services -/

/-- A network function service with its operations. -/
structure NfService where
  name : String
  operations : List String
  /-- Other services that must be managed together with this one (none when self-contained). -/
  managedWith : List String := []
  deriving DecidableEq, Repr

/-- A control plane network function and the services it offers. -/
structure NetworkFunction where
  nfType : String
  controlPlane : Bool
  usesSbi : Bool
  services : List NfService
  deriving DecidableEq, Repr

/-- Clause 4.1: a service is self-contained, acted upon and managed independently. -/
@[req "REQ-29500-4.1-004"]
def NfService.selfContained (s : NfService) : Bool := s.managedWith.isEmpty

/-- Clause 4.1: CP functions are service based; a service supports one or more operations;
a function may offer several services. -/
@[req "REQ-29500-4.1-001" "REQ-29500-4.1-002"]
def NetworkFunction.wellFormed (nf : NetworkFunction) : Bool :=
  (!nf.controlPlane || nf.usesSbi) &&
  nf.services.all (fun s => !s.operations.isEmpty && s.selfContained)

/-- Deactivating one self-contained service leaves the others unchanged. -/
def NetworkFunction.remove (nf : NetworkFunction) (name : String) : NetworkFunction :=
  { nf with services := nf.services.filter (·.name != name) }

theorem NetworkFunction.wellFormed_remove (nf : NetworkFunction) (n : String)
    (h : nf.wellFormed = true) : (nf.remove n).wellFormed = true := by
  simp only [wellFormed, remove, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨h.1, fun s hs => h.2 s ((List.mem_filter.mp hs).1)⟩

/-- Communication mode between a service consumer and a producer. -/
inductive CommMode where
  | direct
  | viaScp
  deriving DecidableEq, Repr

/-- A service advertisement URI offered by a consumer, carried in the message body. -/
structure AdvertisementUri where
  uri : String
  deriving DecidableEq, Repr

/-- Methods that carry a message body. -/
def HttpMethod.hasBody : HttpMethod → Bool
  | .put | .post | .patch => true
  | _ => false

/-- Clause 4.3.2: URIs may be advertised with PUT, POST or PATCH when operator policy allows
and the consumer expects to be consumed in return; they travel in the body. -/
@[req "REQ-29500-4.3.2-001"]
def advertisementBody (m : HttpMethod) (policy expectsConsumption : Bool)
    (uris : List AdvertisementUri) : List AdvertisementUri :=
  if m.hasBody && policy && expectsConsumption then uris else []

/-- A service operation request, split into the parts that could carry a value. -/
structure OperationRequest where
  method : HttpMethod
  query : List (String × String) := []
  headers : List (String × String) := []
  /-- NF Service Advertisement URIs carried in the HTTP message body. -/
  bodyAdvertisements : List AdvertisementUri := []
  deriving DecidableEq, Repr

/-- Clause 4.3.2: the advertisement URIs that apply to a request are put in its message body,
never in its query or header fields. -/
@[req "REQ-29500-4.3.2-003"]
def OperationRequest.advertise (r : OperationRequest) (policy expectsConsumption : Bool)
    (uris : List AdvertisementUri) : OperationRequest :=
  { r with bodyAdvertisements :=
      r.bodyAdvertisements ++ advertisementBody r.method policy expectsConsumption uris }

theorem OperationRequest.advertise_body_only (r : OperationRequest) (p e : Bool)
    (u : List AdvertisementUri) :
    (r.advertise p e u).query = r.query ∧ (r.advertise p e u).headers = r.headers := ⟨rfl, rfl⟩

/-- The URIs a producer keeps after a request, per operator policy. -/
def storeAdvertisements (policy : Bool) (stored received : List AdvertisementUri) :
    List AdvertisementUri :=
  if policy then stored ++ received else stored

/-- A request towards the NRF for the NF services of a consumer. -/
structure AdvertisedDiscovery where
  method : HttpMethod
  uri : String
  deriving DecidableEq, Repr

/-- Clause 4.3.2: in a subsequent procedure, a producer may discover the services of the consumer
by querying the advertisement URIs that it stored, per operator policy. -/
@[req "REQ-29500-4.3.2-002"]
def discoveriesFromAdvertisements (policy : Bool) (stored received : List AdvertisementUri) :
    List AdvertisedDiscovery :=
  if policy then
    (storeAdvertisements policy stored received).map fun a => { method := .get, uri := a.uri }
  else []

theorem advertisementBody_no_body (p e : Bool) (u : List AdvertisementUri) :
    advertisementBody .get p e u = [] := rfl

/-! ## Clause 5: protocol stack -/

/-- Transport protection of an SBI hop. -/
structure HopSecurity where
  tlsSupported : Bool
  tlsUsed : Bool
  /-- The hop stays inside one PLMN. -/
  withinPlmn : Bool
  /-- Network security is provided by other means (TS 33.501). -/
  protectedOtherwise : Bool
  deriving DecidableEq, Repr

/-- Clause 5.1: TLS is always supported, and used within a PLMN absent other protection. -/
@[req "REQ-29500-5.1-001"]
def HopSecurity.ok (h : HopSecurity) : Bool :=
  h.tlsSupported && (!(h.withinPlmn && !h.protectedOtherwise) || h.tlsUsed)

/-- Transport layer protocol; only TCP (RFC 793) carries SBI HTTP/2. -/
inductive Transport where
  | tcp
  deriving DecidableEq, Repr

/-- Clause 5.3: the port on which a function receives when none is registered in the NRF. -/
@[req "REQ-29500-5.3-002"]
def listeningPort (registered : Option Nat) : SbiScheme → Nat
  | .http => registered.getD 80
  | .https => registered.getD 443

theorem listeningPort_default :
    listeningPort none .http = 80 ∧ listeningPort none .https = 443 := ⟨rfl, rfl⟩

/-- Encoding of a JSON string attribute on the wire. -/
@[req "REQ-29500-5.4-002"]
def encodeJsonString (s : String) : List UInt8 := s.toUTF8.toList

/-- One binary part of a multipart/related SBI body. -/
structure BinaryPart where
  contentId : String
  /-- A `vnd.3gpp.*` content subtype. -/
  subtype : String
  data : List UInt8
  deriving DecidableEq, Repr

/-- A multipart/related SBI message: JSON root referencing binary parts by Content-ID. -/
structure MultipartRelated where
  jsonRefs : List String
  parts : List BinaryPart
  deriving DecidableEq, Repr

/-- Clause 5.4: 3GPP vendor specific subtypes and cross-references by Content-ID. -/
@[req "REQ-29500-5.4-005" "REQ-29500-5.4-006"]
def MultipartRelated.wellFormed (m : MultipartRelated) : Bool :=
  m.parts.all (fun p => "vnd.3gpp.".toList.isPrefixOf p.subtype.toList) &&
  m.jsonRefs.all (fun r => m.parts.any (·.contentId == r))

/-- Resolve a JSON Content-ID reference. -/
def MultipartRelated.resolve (m : MultipartRelated) (r : String) : Option BinaryPart :=
  m.parts.find? (·.contentId == r)

theorem MultipartRelated.resolve_isSome (m : MultipartRelated) (h : m.wellFormed = true)
    (r : String) (hr : r ∈ m.jsonRefs) : (m.resolve r).isSome = true := by
  simp only [wellFormed, Bool.and_eq_true, List.all_eq_true] at h
  have := h.2 r hr
  simp only [List.any_eq_true] at this
  simpa [resolve, List.find?_isSome] using this

/-- Interface definition language of the SBI. -/
inductive Idl where
  | openApi
  deriving DecidableEq, Repr

end FiveGLean.TS29500
