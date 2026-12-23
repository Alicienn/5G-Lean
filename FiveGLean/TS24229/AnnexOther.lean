/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 annexes Q, S, T and V

Access over cdma2000 1x femto access points (Q), DVB-RCS2 satellite terminals (S), the
network policy for transcoding (T) and the signing and verification API (V). A short entry
also models the remaining normative sentences of clause 5.1.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Femto access points (annex Q) -/

/-- The femto access point attaches first unless it has a static address, supports IPv4 and
IPv6 and may use DNS or DHCP to find a P-CSCF. -/
@[req "REQ-24229-Q.2.2.1-001" "REQ-24229-Q.2.2.1-002"
  "REQ-24229-Q.2.2.1-003"]
def femtoAttach (staticAddress : Bool) : List String :=
  if staticAddress then [] else ["network-attachment"]

@[req "REQ-24229-Q.2.2.1-004" "REQ-24229-Q.2.2.1-005"
  "REQ-24229-Q.2.2.1-006" "REQ-24229-Q.2.2.1-007"]
def femtoPcscf (provided : List String) : Option String := provided.head?

@[req "REQ-24229-Q.2.2.6.2-001"]
def femtoMayInvite (uri : String) : Bool :=
  uri != "urn:service:sos.ecall.manual" && uri != "urn:service:sos.ecall.automatic"

@[req "REQ-24229-Q.3.1.1-001"]
def femtoIncludesAccessInfo (requiredByClause51 : Bool) : Bool := requiredByClause51

/-- An emergency request from a 3GPP2-1X-Femto access is taken as originated in the same
country. -/
@[req "REQ-24229-Q.3.2.1-001"]
def femtoSameCountry (accessType : String) : Bool := accessType == "3GPP2-1X-Femto"

/-! ## DVB-RCS2 access (annex S) -/

/-- The terminal connects, gets an address it keeps while registered and takes a P-CSCF by
a method of the network. -/
@[req "REQ-24229-S.2.2.1-001" "REQ-24229-S.2.2.1-002"
  "REQ-24229-S.2.2.1-003" "REQ-24229-S.2.2.1-004"]
def dvbSetup (registered : Bool) : List String :=
  "connect-rcst" :: "obtain-address" :: (if registered then ["keep-address"] else [])

@[req "REQ-24229-S.2.2.1-005" "REQ-24229-S.2.2.1C-001"]
def dvbRestoration (current : String) (list : List String) (keepaliveFailed : Bool) :
    Option String := if keepaliveFailed then list.find? (· != current) else some current

@[req "REQ-24229-S.2.2.6.2-001"]
def dvbMayInvite (uri : String) : Bool := femtoMayInvite uri

/-- The access information is optional for this access. -/
@[req "REQ-24229-S.3.1.1-001"]
def dvbAccessInfoRequired : Bool := false

/-- The network of origin follows the "dvb-rcs2-node-id" parameter; the P-CSCF may add the
header field with the value of the IP-CAN. -/
@[req "REQ-24229-S.3.2.1-001"]
def dvbSameNetwork (nodeId pcscfNetworkNode : Option String) : Bool := nodeId == pcscfNetworkNode

@[req "REQ-24229-S.3.2.2-001" "REQ-24229-S.3.2.2-002"]
def dvbAddsNodeId (policy : Bool) (fromIpCan : Option String) : Option String :=
  if policy then fromIpCan else none

/-! ## Transcoding policy (annex T) -/

/-- A codec list change as a network policy would make it. -/
structure CodecPolicyChange where
  offered : List String
  forwarded : List String
  accessForbids : List String := []
  mediaSecurityRequired : Bool := false
  deriving DecidableEq, Repr

/-- Codecs are removed only for the local access policy, codecs are added only when
transcodable and never with end-to-end media security. -/
@[req "REQ-24229-T.2-001" "REQ-24229-T.2-002"
  "REQ-24229-T.2-003" "REQ-24229-T.2-004"]
def removalsJustified (c : CodecPolicyChange) : Bool :=
  c.offered.all fun x => c.forwarded.contains x || c.accessForbids.contains x

@[req "REQ-24229-T.2-005" "REQ-24229-T.2-006"
  "REQ-24229-T.2-007"]
def additionsAllowed (c : CodecPolicyChange) (transcodable : String → Bool) : Bool :=
  c.forwarded.all fun x =>
    c.offered.contains x || (!c.mediaSecurityRequired && transcodable x)

theorem no_addition_with_security (c : CodecPolicyChange) (t : String → Bool)
    (h : c.mediaSecurityRequired = true) (x : String) (hx : x ∈ c.forwarded)
    (hn : x ∉ c.offered) : additionsAllowed c t = false := by
  unfold additionsAllowed
  rw [Bool.eq_false_iff]
  intro hall
  have := List.all_eq_true.mp hall x hx
  simp [h, hn] at this

/-- Mid session, the codec in use on the outgoing leg is kept in the forwarded offer; without
transcoding nothing is added. -/
@[req "REQ-24229-T.2-008" "REQ-24229-T.2-009"]
def forwardedMidSession (current : String) (offer : List String) : List String :=
  if offer.contains current then offer else offer ++ [current]

theorem current_codec_kept (c : String) (o : List String) : c ∈ forwardedMidSession c o := by
  unfold forwardedMidSession
  split <;> simp_all

@[req "REQ-24229-T.2-010"]
def forwardedWithoutTranscoding (offer : List String) : List String := offer

/-! ## Signing and verification API (annex V) -/

/-- The resources used for RCD information depend on whether calling number verification is
supported. -/
@[req "REQ-24229-V.2.2-001" "REQ-24229-V.2.2-002"]
def rcdResources (callingNumberVerification : Bool) : String × String :=
  if callingNumberVerification then ("/signing", "/verification")
  else ("/rcdSigning", "/rcdVerification")

#guard rcdResources false = ("/rcdSigning", "/rcdVerification")

/-- The call initiator data of an "rcd" claim. -/
structure RcdClaim where
  nam : String
  apn : Option String := none
  deriving DecidableEq, Repr

/-- A diverting user carries a "hi" element, and "nam" is always present once, empty when
there is no display name; "apn" is optional. -/
@[req "REQ-24229-V.2.5.2-001" "REQ-24229-V.2.5.2-002"
  "REQ-24229-V.2.5.2-003" "REQ-24229-V.2.5.2-004"]
def rcdClaim (displayName apn : Option String) : RcdClaim :=
  { nam := displayName.getD "", apn }

@[req "REQ-24229-V.2.5.2-005"]
theorem nameless_is_empty (a : Option String) : (rcdClaim none a).nam = "" := rfl

/-- Header field integrity is verified only when the protected header fields are conveyed. -/
@[req "REQ-24229-V.2.6.2-001"]
def verificationProtectedHeaders (required : Bool) (headers : List String) : List String :=
  if required then headers else []

/-! ## Remaining sentences of clause 5.1 -/

/-- Emergency UE procedures of 5.1.6 take precedence over the general ones. -/
@[req "REQ-24229-5.1.0-001"]
def emergencyExceptionsApply (emergency : Bool) : String :=
  if emergency then "5.1.6" else "5.1"

/-- Behind a NA(P)T the UE may modify the SIP contents as in annex F or K. -/
@[req "REQ-24229-5.1.1.1-004"]
def natContentProcedures (behindNat : Bool) : List String :=
  if behindNat then ["annex F", "annex K"] else []

/-! ## Header fields of the signing and verification requests -/

/-- "Content-Type" is always JSON and an "Accept" header field, when present, says so too. -/
def signingHeaders (withAccept : Bool) : List Header :=
  hdr "Content-Type" "application/json" ::
    (if withAccept then [hdr "Accept" "application/json"] else [])

@[req "REQ-24229-V.2.3.2-001" "REQ-24229-V.2.3.2-002" "REQ-24229-V.2.4.2-001"]
theorem signingHeaders_json (a : Bool) :
    hdr "Content-Type" "application/json" ∈ signingHeaders a ∧
      ∀ h ∈ signingHeaders a, h.value = "application/json" := by
  cases a <;> simp [signingHeaders, hdr]

end FiveGLean.TS24229
