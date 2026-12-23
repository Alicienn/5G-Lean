/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.229 clauses 7.5 to 7.14: SDP extensions, XML bodies, timers and event packages

OMR realm attributes, the IM CN subsystem XML body, the SIP and IM CN subsystem timers, the
registration event extensions, country specific emergency URNs and info packages.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## SDP extensions (clause 7.5) -/

/-- Unknown values of an SDP extension attribute are ignored. -/
@[req "REQ-24229-7.5.2.2-001"]
def knownValue (known : List String) (v : String) : Option String :=
  if known.contains v then some v else none

/-- An extension name differs from the existing tokens. -/
@[req "REQ-24229-7.5.3.3-001"]
def extensionNameValid (name : String) : Bool :=
  !["previous-fmt", "rtcp-port", "rtcp-address"].contains name

/-- A public address belongs to the realm "IN"; other realms are named by a domain. -/
@[req "REQ-24229-7.5.3.3-002" "REQ-24229-7.5.3.3-003"]
def realmFor (publicAddress : Bool) (domain : String) : String :=
  if publicAddress then "IN" else domain

/-- "previous-fmt-list" appears in an offer only. -/
@[req "REQ-24229-7.5.3.3-004"]
def visitedRealmAttribute (isOffer : Bool) (previousFmt : Option String) : Option String :=
  if isOffer then previousFmt else none

theorem answer_has_no_previous (p : Option String) : visitedRealmAttribute false p = none := rfl

/-- The announcement value lets the UE play a video announcement without confirmation,
according to its local policy. -/
@[req "REQ-24229-7.5.6.2.1-001" "REQ-24229-7.5.6.2.1-002"
  "REQ-24229-7.5.6.2.1-003"]
def playsWithoutConfirmation (announcementValue uePolicy : Bool) : Bool :=
  announcementValue && uePolicy

/-! ## IM CN subsystem XML body (clause 7.6) -/

/-- The elements of an alternative service, in the order the schema wants them. -/
structure AlternativeService where
  emergency : Bool := false
  restoration : Bool := false
  emergencyRegistration : Bool := false
  initialRegistration : Bool := false
  anonymousEmergencyCall : Bool := false
  reason : Option String := none
  deriving DecidableEq, Repr

/-- The type of the alternative service and the optional reason for the user. -/
@[req "REQ-24229-7.6.3-001" "REQ-24229-7.6.3-002"
  "REQ-24229-7.6.3-003"]
def userIndication (s : AlternativeService) : Option String :=
  if s.emergency || s.restoration then s.reason else none

/-- The XML body is never forwarded outside a 3GPP network; any node may add or remove it. -/
@[req "REQ-24229-7.6.1-001" "REQ-24229-7.6.1-002"
  "REQ-24229-7.6.1-003"]
def forwardXml (within3gpp valid : Bool) (body : Option String) : Option String :=
  if within3gpp && valid then body else none

theorem forwardXml_outside (v : Bool) (b : Option String) : forwardXml false v b = none := rfl

/-- Version 1 is assumed when "sv" and "schemaversion" are absent; "sv" wins over
"schemaversion". -/
@[req "REQ-24229-7.6.4.3-001" "REQ-24229-7.6.5-001"]
def xmlSchemaVersion (sv schemaversion : Option Nat) : Nat := (sv.or schemaversion).getD 1

theorem schemaVersion_absent : xmlSchemaVersion none none = 1 := rfl

/-! ## Timers (clauses 7.7 and 7.8) -/

/-- Where a SIP timer value is applied. -/
inductive TimerSite where
  | core
  | ue
  | pcscfToUe
  deriving DecidableEq, Repr

/-- T1, T2 and T4 in milliseconds: the radio leg of the UE needs longer values. -/
@[req "REQ-24229-7.7-001" "REQ-24229-7.7-002"]
def timerValues (radio : Bool) : TimerSite → Nat × Nat × Nat
  | .core => (500, 4000, 5000)
  | .ue | .pcscfToUe => if radio then (2000, 16000, 17000) else (500, 4000, 5000)

/-- Timers B, F, H, J, L, M and N are 64 T1. -/
def transactionTimeout (radio : Bool) (s : TimerSite) : Nat := 64 * (timerValues radio s).1

#guard transactionTimeout false .core == 32000
#guard transactionTimeout true .ue == 128000

/-- "reg-await-auth" and "request-await-auth" last 4 minutes. -/
def awaitAuthMs : Nat := 240000

/-- The clause states that the authentication may take twice Timer F (128 s), which is 256 s:
longer than the 4 minutes it recommends (see docs/ambiguities.md). -/
@[req "REQ-24229-7.8-002"]
theorem awaitAuth_shorter_than_worst_case :
    awaitAuthMs < 2 * transactionTimeout true .ue := by decide

/-- The retry timer is the configured one, or longer when there are few P-CSCFs. -/
@[req "REQ-24229-7.8-001"]
def emergRegRetry (configuredRetry configuredReg pcscfCount : Nat) : Nat :=
  max configuredRetry (configuredReg / pcscfCount)

theorem emergRegRetry_ge (a b c : Nat) : a ≤ emergRegRetry a b c := Nat.le_max_left _ _

/-! ## Feature capability and event package extensions (clauses 7.9A and 7.10) -/

/-- "g.3gpp.trf" may carry the URI of the transit and roaming functionality. -/
@[req "REQ-24229-7.9A.3-001"]
def trfCapability (uri : Option String) : String × Option String := ("g.3gpp.trf", uri)

/-- A wildcarded identity in the registration event: a represented identity as "aor" and the
wildcard itself in a sub-element. -/
structure RegInfoEntry where
  aor : String
  wildcard : Option String := none
  deriving DecidableEq, Repr

@[req "REQ-24229-7.10.2.1-001"]
def regInfoEntry (representedIdentity wildcardFromCx : String) : RegInfoEntry :=
  { aor := representedIdentity, wildcard := some wildcardFromCx }

/-- Actions on the P-Private-Network-Indication header field in the policy. -/
inductive PrivateIndication where
  | forward
  | insert (domain : String)
  deriving DecidableEq, Repr

/-- The elements of the policy of a public user identity. -/
structure IdentityPolicy where
  resourcePriority : List (String × String) := []
  privilegedSender : Bool := false
  privateIndication : Option PrivateIndication := none
  privilegedForPrivateCalls : Bool := false
  mpsForMessaging : Bool := false
  deriving DecidableEq, Repr

/-- The policy is encoded as child elements of an action of an RFC 4745 rule. -/
@[req "REQ-24229-7.10.3.2-001" "REQ-24229-7.10.3.2-002"
  "REQ-24229-7.10.3.2-003" "REQ-24229-7.10.3.2-004"]
def policyElements (p : IdentityPolicy) : List String :=
  p.resourcePriority.map (fun r => "rph ns=" ++ r.1 ++ " val=" ++ r.2) ++
  (if p.privilegedSender then ["privileged-sender"] else []) ++
  (match p.privateIndication with
    | some .forward => ["private-network-indication insert=fwd"]
    | some (.insert d) => ["private-network-indication insert=ins domain=" ++ d]
    | none => []) ++
  (if p.privilegedForPrivateCalls then ["privileged-sender-pni"] else []) ++
  (if p.mpsForMessaging then ["mps-for-messaging"] else [])

@[req "REQ-24229-7.10.3.2-005"]
theorem policy_insert_has_domain (d : String) :
    policyElements { privateIndication := some (.insert d) } =
      ["private-network-indication insert=ins domain=" ++ d] := rfl

#guard policyElements {} == []

/-! ## Country specific emergency URN and info packages (clauses 7.11 and 7.12) -/

/-- The characters of the third sub-service are those of a domain name. -/
def isDomainChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '.'

/-- "urn:service:sos.country-specific.<alpha-2>.<type>" with a type shorter than 64. -/
@[req "REQ-24229-7.11.1.2-001"]
def countryUrn (alpha2 type : List Char) : Option (List Char) :=
  if alpha2.length = 2 && type.length < 64 && !type.isEmpty && type.all isDomainChar then
    some ("urn:service:sos.country-specific.".toList ++ alpha2 ++ ['.'] ++ type)
  else none

#guard (countryUrn "xy".toList "567".toList).isSome
#guard countryUrn "xy".toList [] == none

/-- The DTMF info package is not for data needing more security than SIP signalling. -/
@[req "REQ-24229-7.12.1.1.10-001"]
def infoPackageAllowed (needsExtraSecurity : Bool) : Bool := !needsExtraSecurity

/-- The session-info body in an INFO request has its content type and disposition. -/
@[req "REQ-24229-7.12.1.2.2-001"]
def sessionInfoHeaders : List (String × String) :=
  [("Content-Type", "application/session-info"),
    ("Content-Disposition", "signal;handling=optional")]

/-- The location discovery body can disclose private information: it requires privacy and
integrity protection. -/
@[req "REQ-24229-7.12.2.2.5-001"]
def locationBodyAllowed (protectedChannel : Bool) : Bool := protectedChannel

/-! ## Dialog event package extension (clause 7.14) -/

/-- An element with the identity of a UE of the subscription and its friendly name. -/
structure UeIdentityElement where
  identity : String
  aliasName : String
  deriving DecidableEq, Repr

@[req "REQ-24229-7.14.2.1-001"]
def dialogUeIdentities (ues : List (String × String)) : List UeIdentityElement :=
  ues.map fun u => { identity := u.1, aliasName := u.2 }

theorem dialogUeIdentities_length (ues : List (String × String)) :
    (dialogUeIdentities ues).length = ues.length := by simp [dialogUeIdentities]

/-- Each allowed resource priority usage is an "rph" element with "ns" and "val". -/
@[req "REQ-24229-7.10.3.2-006" "REQ-24229-7.10.3.2-007" "REQ-24229-7.10.3.2-008"]
theorem policy_rph (ns v : String) :
    policyElements { resourcePriority := [(ns, v)] } = ["rph ns=" ++ ns ++ " val=" ++ v] := by
  simp [policyElements]

end FiveGLean.TS24229
