/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip
import FiveGLean.TS24229.Identity

/-!
# TS 24.229 clauses 5.1.1.1 and 5.1.1.2.1: the unprotected REGISTER request of the UE

`buildRegister` populates the header fields of the initial registration from a configuration
record that states which capabilities the UE has. Clause 5.1.1.2.2 onwards (security specific
additions) is in `UeRegisterAuth`, the handling of the responses in `UeRegisterResponse`.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- The signalling security used for the registration (clause 5.1.1.2). -/
inductive SecurityScheme where
  | imsAka | sipDigestNoTls | sipDigestTls | nassBundled | gprsBundled
  deriving DecidableEq, Repr

/-- The UE capabilities and configuration that drive the content of a REGISTER request. -/
structure UeConfig where
  scheme : SecurityScheme := .imsAka
  gruu : Bool := false
  multipleRegistrations : Bool := false
  imei : Option String := none
  meid : Option String := none
  /-- UE performing the functions of an external attached network (RFC 6140). -/
  externalNetwork : Bool := false
  bulkRegistration : Bool := false
  /-- Main URI of an external attached network. -/
  mainUri : String := ""
  /-- IP address or FQDN of the UE. -/
  address : String
  /-- User part of the contact URI, if the UE has no reason to omit it. -/
  userPart : Option String := none
  port : Option Nat := none
  udp : Bool := true
  keepAlives : Bool := true
  /-- The UE is directly connected to an IP-CAN without NAT. -/
  noNatAccess : Bool := false
  icsi : List String := []
  iari : List String := []
  /-- Media feature tags of the supported streaming media types. -/
  mediaTags : List String := []
  /-- Access network information, when available to the UE. -/
  accessInfo : Option String := none
  /-- Media plane security mechanisms supported. -/
  mediaSec : List String := []
  reuseReg : Nat := 1
  deriving DecidableEq, Repr

/-- The expiration interval the UE asks for, in seconds. -/
def defaultExpires : Nat := 600000

/-- The default SIP port. -/
def sipPort : Nat := 5060

/-- Where the unprotected REGISTER is sent: the port learned in P-CSCF discovery, or the SIP
default. -/
@[req "REQ-24229-5.1.1.2.1-008" "REQ-24229-5.1.1.2.1-009"]
def registerDestPort (discovered : Option Nat) : Nat := discovered.getD sipPort

/-- The equipment identifier used in the instance ID. A dual mode 3GPP/3GPP2 UE only ever uses
the IMEI. -/
@[req "REQ-24229-5.1.1.2.1-021"]
def instanceId (imei meid : Option String) (dualMode : Bool) : Option String :=
  match imei with
  | some i => some ("urn:gsma:imei:" ++ i)
  | none => if dualMode then none else meid.map ("urn:device-id:meid:" ++ ·)

/-- Whether the Contact header field carries a "+sip.instance" parameter. -/
@[req "REQ-24229-5.1.1.2.1-016" "REQ-24229-5.1.1.2.1-017" "REQ-24229-5.1.1.2.1-018"
  "REQ-24229-5.1.1.2.1-019"]
def needsInstance (c : UeConfig) : Bool :=
  c.gruu || c.multipleRegistrations || c.imei.isSome || c.meid.isSome

/-- The identity placed in From and To: the main URI for bulk number contacts of an external
attached network, otherwise the public user identity to be registered. -/
@[req "REQ-24229-5.1.1.2.1-013" "REQ-24229-5.1.1.2.1-014"]
def aorUri (c : UeConfig) (impu : String) : String :=
  if c.externalNetwork then c.mainUri else impu

/-- The contact URI. A bulk number contact has no user part and carries the "bnc" parameter. -/
@[req "REQ-24229-5.1.1.2.1-015" "REQ-24229-5.1.1.2.1-025" "REQ-24229-5.1.1.2.1-026"]
def contactUri (c : UeConfig) : String :=
  if c.externalNetwork && c.bulkRegistration then "sip:" ++ c.address ++ ";bnc"
  else match c.userPart with
    | some u => "sip:" ++ u ++ "@" ++ c.address
    | none => "sip:" ++ c.address

/-- The feature tag parameters of the Contact header field. -/
@[req "REQ-24229-5.1.1.2.1-023" "REQ-24229-5.1.1.2.1-024"]
def featureParams (c : UeConfig) : List Param :=
  (if c.icsi.isEmpty then [] else [pv "+g.3gpp.icsi-ref" (",".intercalate c.icsi)]) ++
  (if c.iari.isEmpty then [] else [pv "+g.3gpp.iari-ref" (",".intercalate c.iari)]) ++
  c.mediaTags.map flag

@[req "REQ-24229-5.1.1.2.1-020" "REQ-24229-5.1.1.2.1-022"]
def contactHeader (c : UeConfig) : Header :=
  { name := "Contact", value := contactUri c,
    params :=
      (if needsInstance c then
        [pv "+sip.instance" ((instanceId c.imei c.meid false).getD "")] else []) ++
      (if c.multipleRegistrations then [pv "reg-id" (toString c.reuseReg)] else []) ++
      featureParams c }

/-- Whether the UE announces keep-alive support in the Via header field. -/
@[req "REQ-24229-5.1.1.2.1-028"]
def announcesKeep (c : UeConfig) : Bool := c.keepAlives && !c.noNatAccess

@[req "REQ-24229-5.1.1.2.1-027"]
def viaHeader (c : UeConfig) : Header :=
  { name := "Via",
    value := c.address ++ (if c.udp then (c.port.map fun p => ":" ++ toString p).getD "" else ""),
    params := (if c.udp then [flag "rport"] else []) ++
      (if announcesKeep c then [flag "keep"] else []) }

/-- The option-tags of the Supported header field. -/
def supportedTags (c : UeConfig) : List String :=
  "path" :: (if c.gruu then ["gruu"] else []) ++
    (if c.multipleRegistrations then ["outbound"] else [])

/-- The Require and Proxy-Require option-tags of a bulk registration. -/
@[req "REQ-24229-5.1.1.2.1-029" "REQ-24229-5.1.1.2.1-030"]
def ginHeaders (c : UeConfig) : List Header :=
  if c.externalNetwork && c.bulkRegistration then
    [hdr "Require" "gin", hdr "Proxy-Require" "gin"]
  else []

/-- A media plane security announcement, labelled "mediasec". -/
def securityClientMedia (c : UeConfig) : List Header :=
  c.mediaSec.map fun m => { name := "Security-Client", value := m, params := [flag "mediasec"] }

/-- The unprotected REGISTER request of clause 5.1.1.2.1. `protectedSession` says whether a
security association or TLS session already exists. -/
@[req "REQ-24229-5.1.1.2.1-012" "REQ-24229-5.1.1.2.1-010"]
def buildRegister (c : UeConfig) (ids : Identities) (impu : String)
    (protectedSession : Bool) : Msg :=
  { start := .request "REGISTER" ("sip:" ++ ids.homeDomain)
    headers :=
      [hdr "From" (aorUri c impu), hdr "To" (aorUri c impu), contactHeader c, viaHeader c,
        hdr "Expires" (toString defaultExpires)] ++
      (supportedTags c).map (hdr "Supported") ++
      (match c.accessInfo with
        | some a => if protectedSession then [hdr "P-Access-Network-Info" a] else []
        | none => []) ++
      securityClientMedia c ++ ginHeaders c }

/-- The signalling plane security mechanisms never appear when SIP digest is used without TLS;
media plane announcements stay (they are labelled "mediasec"). -/
@[req "REQ-24229-5.1.1.1-003"]
def omitsSignallingSecurity (m : Msg) : Bool :=
  m.headers.all fun h =>
    !(["Security-Client", "Security-Verify", "Security-Server"].contains h.name) ||
      h.hasParam "mediasec"

/-- A request that has not yet completed blocks a new registration. -/
inductive RegAttempt where
  | idle | awaiting | finalResponse | timedOut
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.1.2.1-001"]
def mayStartRegistration : RegAttempt → Bool
  | .awaiting => false
  | _ => true

/-- How a public user identity is registered: protected by an existing association, or by a new
initial registration. -/
inductive RegisterRoute where
  | protectedBy (session : Nat) | newInitial
  deriving DecidableEq, Repr

@[req "REQ-24229-5.1.1.2.1-002"]
def registerRoute (active : Option Nat) : RegisterRoute :=
  match active with
  | some s => .protectedBy s
  | none => .newInitial

/-- How a further contact address is bound to a public user identity. -/
inductive BindingProcedure where
  | rfc5626 | replacing
  deriving DecidableEq, Repr

/-- A UE supporting multiple registrations binds an additional contact with RFC 5626. -/
@[req "REQ-24229-5.1.1.1-002" "REQ-24229-5.1.1.2.1-003"]
def bindingProcedure (multipleRegistrations : Bool) : BindingProcedure :=
  if multipleRegistrations then .rfc5626 else .replacing

/-- The public user identities the UE registers are the ones it has, at any of its addresses
and at different times: each gets its own request. -/
@[req "REQ-24229-5.1.1.1-001"]
def registerAll (c : UeConfig) (ids : Identities) : List Msg :=
  ids.publicIds.map fun u => buildRegister c ids u false

/-- One registration binding held by the UE. -/
structure Binding where
  impu : String
  contact : String
  /-- The security association set or TLS session protecting it. -/
  session : Nat
  deriving DecidableEq, Repr

/-- Sessions left after a new initial registration that binds `contact` produced `fresh`.
With RFC 5626 the earlier sets are kept; without it they are replaced. -/
@[req "REQ-24229-5.1.1.2.1-004"]
def sessionsAfterNew (multiple : Bool) (old : List Nat) (fresh : Nat) : List Nat :=
  if multiple then old ++ [fresh] else [fresh]

/-- The identities the UE considers deregistered once the security associations `s` of a
contact are found inactive: those bound only through `s`. -/
@[req "REQ-24229-5.1.1.2.1-005" "REQ-24229-5.1.1.2.1-006"]
def deregisteredOnLoss (bs : List Binding) (s : Nat) : List String :=
  ((bs.filter (·.session == s)).map (·.impu)).filter fun u =>
    bs.all fun b => b.impu != u || b.session == s

/-- The dialogs and transactions the UE stops: those using the lost session. -/
@[req "REQ-24229-5.1.1.2.1-007"]
def stoppedOnLoss (dialogs : List (Nat × Nat)) (s : Nat) : List Nat :=
  (dialogs.filter (·.2 == s)).map (·.1)

/-- A UE that registers a public user identity bound through another session keeps it. -/
theorem not_deregistered_of_other (bs : List Binding) (s : Nat) (b : Binding)
    (h : b ∈ bs) (hs : b.session ≠ s) : b.impu ∉ deregisteredOnLoss bs s := by
  simp only [deregisteredOnLoss, List.mem_filter, List.all_eq_true, not_and]
  intro _ hall
  have := hall b h
  simp [hs] at this

/-- The multiple registration mechanism never drops an existing session. -/
theorem sessions_kept (old : List Nat) (fresh s : Nat) (h : s ∈ old) :
    s ∈ sessionsAfterNew true old fresh := by
  simp [sessionsAfterNew, h]

/-- The initial registration always asks for 600 000 seconds. -/
theorem buildRegister_expires (c : UeConfig) (ids : Identities) (impu : String) (p : Bool) :
    (buildRegister c ids impu p).hasValue "Expires" "600000" = true := by
  simp only [Msg.hasValue, Msg.values, Msg.all, List.contains_iff_mem, List.mem_map,
    List.mem_filter]
  exact ⟨hdr "Expires" "600000", ⟨by simp [buildRegister, hdr, defaultExpires,
    show toString (600000 : Nat) = "600000" from rfl], rfl⟩, rfl⟩

/-- One request per public user identity. -/
theorem registerAll_length (c : UeConfig) (ids : Identities) :
    (registerAll c ids).length = ids.publicIds.length := by
  simp [registerAll]

/-- An example UE with GRUU, multiple registrations and an IMEI. -/
def exampleUe : UeConfig :=
  { gruu := true, multipleRegistrations := true, imei := some "1", address := "192.0.2.1" }

def exampleIds : Identities := ⟨"user@home.example", ["sip:user@home.example"], "home.example"⟩

#guard (buildRegister exampleUe exampleIds "sip:user@home.example" false).values "Supported"
  = ["path", "gruu", "outbound"]
#guard (contactHeader exampleUe).hasParam "+sip.instance"
#guard registerDestPort none = 5060
#guard deregisteredOnLoss [⟨"a", "c", 1⟩, ⟨"b", "c", 1⟩, ⟨"b", "d", 2⟩] 1 = ["a"]

end FiveGLean.TS24229
