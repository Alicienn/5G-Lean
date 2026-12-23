/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29561.Types

/-!
# TS 29.561 clauses 19 to 21 and annex A.3: credentials holders, MBS and onboarding

Primary authentication with credentials held by an AAA server (in a Credentials Holder or a
Default Credentials Server), the MBS user plane roles, and secondary authentication of
onboarding sessions.
-/

namespace FiveGLean.TS29561

open FiveGLean.Spec

/-! ## Primary authentication with an external AAA (clauses 19 and 21.1) -/

/-- Which AAA server authenticates: the one of a Credentials Holder, or of the Default
Credentials Server of onboarding. -/
inductive CredentialSource where
  | credentialsHolder
  | defaultServer
  deriving DecidableEq, Repr

/-- The nodes of the exchange in an SNPN, in order. -/
inductive Hop where
  | udmDecides
  | ausfDiscoversNssaaf
  | ausfForwardsEap
  | nssaafToAaa
  deriving DecidableEq, Repr

/-- With a Credentials Holder the UDM decides that a AAA server authenticates and tells the
AUSF, which selects the NSSAAF and forwards the EAP messages. With a Default Credentials
Server the UDM is not involved. -/
@[req "REQ-29561-19.1-001" "REQ-29561-19.1-002" "REQ-29561-21.1-001"
  "REQ-29561-21.1-002"]
def primaryPath : CredentialSource → List Hop
  | .credentialsHolder => [.udmDecides, .ausfDiscoversNssaaf, .ausfForwardsEap, .nssaafToAaa]
  | .defaultServer => [.ausfDiscoversNssaaf, .ausfForwardsEap, .nssaafToAaa]

@[req "REQ-29561-21.1-003"]
theorem dcs_skips_udm : Hop.udmDecides ∉ primaryPath .defaultServer ∧
    Hop.udmDecides ∈ primaryPath .credentialsHolder := by decide

/-! ## Onboarding (clauses 21.0 and 21.2) -/

/-- Default UE credentials: those for primary authentication, and optionally for secondary
authentication, to register with an onboarding SNPN and obtain the subscription
credentials. -/
structure DefaultCredentials where
  primary : String
  secondary : Option String
  deriving DecidableEq, Repr

@[req "REQ-29561-21.0-001"]
def DefaultCredentials.canRegister (c : DefaultCredentials) : Bool := !c.primary.isEmpty

/-- The SMF of the SNPN may authenticate an onboarding PDU Session with the DCS; the UE must
then have registered without using the DCS. -/
@[req "REQ-29561-21.2-001" "REQ-29561-21.2-002"]
def secondaryWithDcs (registeredWithoutDcs : Bool) (procedureClause : Protocol) :
    Option String :=
  if registeredWithoutDcs then
    some (match procedureClause with | .radius => "clause 11" | .diameter => "clause 12")
  else none

theorem secondary_uses_dn_aaa_clauses (p : Protocol) :
    secondaryWithDcs true p = some (match p with | .radius => "clause 11"
                                                 | .diameter => "clause 12") := by
  cases p <;> rfl

/-! ## MBS user plane (clause 20) -/

/-- Who plays the MBS AF/AS role towards the MBSTF. -/
inductive MbsAfAs where
  | nef
  | sealNrmServer
  | afAs
  deriving DecidableEq, Repr

/-- For group message delivery the NEF, playing the AF/AS, delivers the content to the MBSTF
over Nmb14; for VAL service provisioning the SEAL NRM Server plays that role over Nmb8, Nmb9 or
N6mb. -/
@[req "REQ-29561-20.2-001" "REQ-29561-20.2-002"]
def mbsInterfaces : MbsAfAs → List String
  | .nef => ["Nmb14"]
  | .sealNrmServer => ["Nmb8", "Nmb9", "N6mb"]
  | .afAs => ["Nmb8", "Nmb9", "N6mb"]

/-- The protocol stack over Nmb14 is that of Nmb8, with the NEF as AF/AS. -/
@[req "REQ-29561-20.4-001"]
def userPlaneStack (interface : String) : String :=
  if interface = "Nmb14" then "Nmb8" else interface

theorem nmb14_uses_nmb8 : userPlaneStack "Nmb14" = userPlaneStack "Nmb8" := by
  simp [userPlaneStack]

/-! ## Custom headers (annex A.3.1) -/

/-- The grammar of the 3GPP custom headers, a list of parameters `name=value` separated by
`;`, which tools may parse. -/
@[req "REQ-29561-A.3.1-001"]
def parseHeader (s : List Char) : List (List Char × List Char) :=
  (s.splitOn ';').filterMap (fun part =>
    match part.splitOn '=' with
    | [name, value] => some (name.dropWhile (· == ' '), value)
    | _ => none)

theorem parse_inband_purpose :
    parseHeader "inband-purpose=MRI".toList =
      [("inband-purpose".toList, "MRI".toList)] := by decide

end FiveGLean.TS29561
