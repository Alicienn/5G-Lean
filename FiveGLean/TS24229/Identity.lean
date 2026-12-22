/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.229 clause 5.1.1: identities used by the UE for registration

The UE takes the private user identity, the public user identities and the home network domain
name from the ISIM if there is one, otherwise derives them from the USIM (clause C.2), and
otherwise reads them from the IMS Management Object credentials (IMC). The derivation from the
IMSI itself is TS 23.003 and is a parameter here.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- The parameters needed to address and authenticate a REGISTER request. -/
structure Identities where
  privateId : String
  /-- Public user identities, in the order stored. -/
  publicIds : List String
  homeDomain : String
  deriving DecidableEq, Repr

/-- What the UE can draw identities from. -/
structure CredentialSources where
  /-- Parameters preconfigured in the ISIM. -/
  isim : Option Identities := none
  /-- A USIM is present; the field is what clause C.2 derives from it, if it can. -/
  usim : Option (Option Identities) := none
  /-- Parameters preconfigured in the IMC. -/
  imc : Option Identities := none
  /-- What TS 23.003 lets a UE without any of these generate. -/
  generated : Option Identities := none
  deriving DecidableEq, Repr

/-- Where the identities come from. -/
inductive IdentitySource where
  | isim | usim | imc | generated
  deriving DecidableEq, Repr

/-- The source the UE uses. An ISIM is always used when present; with a USIM but no ISIM the
UE derives the identities; without either it uses the IMC. -/
@[req "REQ-24229-5.1.1.1A-001" "REQ-24229-5.1.1.1B.1-001" "REQ-24229-5.1.1.1B.2-001"]
def identitySource (c : CredentialSources) : Option IdentitySource :=
  if c.isim.isSome then some .isim
  else if c.usim.isSome then some .usim
  else if c.imc.isSome then some .imc
  else if c.generated.isSome then some .generated
  else none

/-- The identities used; `none` when they cannot be derived. A UE without an ISIM generates a
private user identity, a temporary public user identity and a home domain from the USIM. -/
@[req "REQ-24229-5.1.1.1A-002" "REQ-24229-5.1.1.1A-003" "REQ-24229-5.1.1.1A-004"
  "REQ-24229-5.1.1.1A-005"]
def identities (c : CredentialSources) : Option Identities :=
  match identitySource c with
  | some .isim => c.isim
  | some .usim => c.usim.join
  | some .imc => c.imc
  | some .generated => c.generated
  | none => none

/-- The public user identity used in emergency registrations: the first one stored. -/
def emergencyPublicId (i : Identities) : Option String := i.publicIds.head?

/-- Without the parameters the UE does not proceed with the request and cannot register. -/
@[req "REQ-24229-5.1.1.1A-007"]
def canRegister (c : CredentialSources) : Bool :=
  (identities c).any fun i => !i.publicIds.isEmpty

/-- Whether an identity may be shown to the user: a barred temporary public user identity is
not. It is not barred if the network returned it in P-Associated-URI. -/
@[req "REQ-24229-5.1.1.1A-006"]
def mayReveal (temporary : Bool) (associated : List String) (id : String) : Bool :=
  !(temporary && !associated.contains id)

/-- The ISIM, when present, is always the source. -/
theorem identitySource_isim (c : CredentialSources) (i : Identities) (h : c.isim = some i) :
    identitySource c = some .isim ∧ identities c = some i := by
  simp [identitySource, identities, h]

/-- A temporary identity listed in P-Associated-URI may be shown. -/
theorem mayReveal_of_associated (a : List String) (id : String) (h : id ∈ a) :
    mayReveal true a id = true := by
  simp [mayReveal, h]

#guard identities { usim := some none, imc := some ⟨"a", ["b"], "c"⟩ } = none
#guard identitySource { imc := some ⟨"a", ["b"], "c"⟩ } = some .imc

end FiveGLean.TS24229
