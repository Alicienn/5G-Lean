/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24229.Sip

/-!
# TS 24.229 clauses 5.10.4 to 5.10.10: IBCF functions

Topology hiding with encryption and decryption, IMS-ALG, screening, media transcoding,
privacy at the trust domain boundary, local breakout and identity verification and signing
over Ms. The cipher and the verification and signing services are external functions.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## Network topology hiding (clause 5.10.4) -/

/-- Header fields that reveal topology. -/
def topologyHeaders : List String := ["Via", "Route", "Record-Route", "Service-Route", "Path"]

@[req "REQ-24229-5.10.4.1-001" "REQ-24229-5.10.4.1-002"]
def mustHide (required : Bool) (name : String) : Bool :=
  required && topologyHeaders.contains name

/-- The IBCF URI goes on top of Path for REGISTER, with a direction indicator and the "iotl"
of the bottommost hidden entry. -/
@[req "REQ-24229-5.10.4.1-004" "REQ-24229-5.10.4.1-005" "REQ-24229-5.10.4.1-006"]
def hidingUri (own : String) (indicator : Bool) (iotl : Option String) : String :=
  own ++ (if indicator then ";ue-terminating" else "") ++
    (iotl.map fun v => ";iotl=" ++ v).getD ""

/-- On the 200 (OK) a visited IBCF that hid the Path decrypts it and adds "+g.3gpp.thig-path";
a home IBCF replaces the P-Asserted-Identity of a 504 for a roaming UE. -/
@[req "REQ-24229-5.10.4.1-010"]
def thigPathCaps (visited pathHidden : Bool) (uri : String) : Option Header :=
  let caps : Header :=
    { name := "Feature-Caps", value := "*", params := [pv "+g.3gpp.thig-path" uri] }
  if visited && pathHidden then some caps else none

@[req "REQ-24229-5.10.4.1-011"]
def hidingRecordRoute (own : String) (m : Msg) : Msg :=
  { m with headers := hdr "Record-Route" own :: m.headers }

def ownAsserted (hidingNetwork roaming : Bool) (own : String) (m : Msg) : Msg :=
  if hidingNetwork && roaming && m.code? == some 504 && m.has "P-Asserted-Identity" then
    (m.remove "P-Asserted-Identity").add [hdr "P-Asserted-Identity" own]
  else m

/-- Encryption of the header entries of the hiding network. An entry is its value and whether
it is subject to encryption (added by the hiding network and not the UE entry). `acc` is the
current run of consecutive entries, encrypted as one string. -/
@[req "REQ-24229-5.10.4.2-002"]
def hideRuns (encrypt : List String → String) (network : String) (acc : List String) :
    List (String × Bool) → List (String × Option String)
  | [] => if acc.isEmpty then [] else [(encrypt acc, some network)]
  | (v, true) :: r => hideRuns encrypt network (acc ++ [v]) r
  | (v, false) :: r =>
    (if acc.isEmpty then [] else [(encrypt acc, some network)]) ++
      (v, none) :: hideRuns encrypt network [] r

/-- All consecutive entries subject to encryption give a single encrypted string. -/
@[req "REQ-24229-5.10.4.2-004"]
theorem hideRuns_one_token (enc : List String → String) (n : String) (acc l : List String)
    (h : acc ++ l ≠ []) :
    hideRuns enc n acc (l.map fun v => (v, true)) = [(enc (acc ++ l), some n)] := by
  induction l generalizing acc with
  | nil =>
    simp only [List.append_nil, ne_eq] at h
    simp [hideRuns, h]
  | cons v r ih =>
    have := ih (acc ++ [v]) (by simp)
    simpa [hideRuns] using this

/-- The entry written into the header field: the encrypted string made into a hostname that
names the encrypting network, followed by "tokenized-by". -/
def tokenEntry (header network encrypted : String) : String :=
  (if header == "Via" then "SIP/2.0/UDP " else "sip:") ++ encrypted ++ "@" ++ network ++
    ";tokenized-by=" ++ network

@[req "REQ-24229-5.10.4.2-005" "REQ-24229-5.10.4.2-006" "REQ-24229-5.10.4.2-007"]
theorem tokenEntry_form (n e : String) :
    tokenEntry "Via" n e = "SIP/2.0/UDP " ++ e ++ "@" ++ n ++ ";tokenized-by=" ++ n ∧
      tokenEntry "Route" n e = "sip:" ++ e ++ "@" ++ n ++ ";tokenized-by=" ++ n :=
  ⟨rfl, rfl⟩

/-- Decrypt the entries tokenized by the hiding network, keep the others. -/
def decryptEntry (decrypt : String → List String) (network : String)
    (e : String × Option String) : List String :=
  if e.2 == some network then decrypt e.1 else [e.1]

@[req "REQ-24229-5.10.4.3-001" "REQ-24229-5.10.4.3-002" "REQ-24229-5.10.4.3-003"]
def decryptEntries (decrypt : String → List String) (network : String)
    (es : List (String × Option String)) : List String :=
  es.flatMap (decryptEntry decrypt network)

/-- Decrypting an encrypted header restores the entries in their original order, when the
cipher inverts. -/
@[req "REQ-24229-5.10.4.2-003" "REQ-24229-5.10.4.3-005"]
theorem decrypt_hideRuns (enc : List String → String) (dec : String → List String)
    (n : String) (h : ∀ l, dec (enc l) = l) (acc : List String)
    (es : List (String × Bool)) :
    decryptEntries dec n (hideRuns enc n acc es) = acc ++ es.map Prod.fst := by
  have flush : ∀ a : List String,
      decryptEntries dec n (if a.isEmpty then [] else [(enc a, some n)]) = a := by
    intro a
    cases a with
    | nil => rfl
    | cons x t => simp [decryptEntries, decryptEntry, h]
  induction es generalizing acc with
  | nil => simpa [hideRuns] using flush acc
  | cons e r ih =>
    obtain ⟨v, b⟩ := e
    cases b with
    | true => simp [hideRuns, ih]
    | false =>
      have app : ∀ x y, decryptEntries dec n (x ++ y) =
          decryptEntries dec n x ++ decryptEntries dec n y := by
        intro x y
        simp [decryptEntries]
      have keep : ∀ y, decryptEntries dec n ((v, none) :: y) =
          v :: decryptEntries dec n y := by
        intro y
        simp [decryptEntries, decryptEntry]
      rw [hideRuns, app, flush, keep, ih]
      simp

/-! ## IMS-ALG and screening (clauses 5.10.5 and 5.10.6) -/

/-- A contact may be replaced by an own URI if it is not a GRUU; a GRUU or a capability tag
is forwarded unchanged. -/
@[req "REQ-24229-5.10.5-001" "REQ-24229-5.10.5-002" "REQ-24229-5.10.5-004"]
def algContact (required isGruu capabilityTag : Bool) (own contact : String) : String :=
  if !required || isGruu || capabilityTag then contact else own

@[req "REQ-24229-5.10.5-005"]
def algRecordRoute (own : String) (m : Msg) : Msg := m.add [hdr "Record-Route" own]

/-- A mandatory IM CN subsystem XML body, or a body header field that is not understood, is
forwarded unchanged. -/
@[req "REQ-24229-5.10.5-006" "REQ-24229-5.10.6.3-001"]
def forwardBodyUnchanged (xmlMandatory notUnderstood : Bool) : Bool :=
  xmlMandatory || notUnderstood

def screeningIsB2bua (screening : Bool) : Bool := screening

/-- Header fields screening must not modify. -/
def protectedHeaders : List String :=
  ["Authorization", "WWW-Authenticate", "Path", "Service-Route"]

/-- Local policy may omit or modify received header fields except the protected ones. -/
@[req "REQ-24229-5.10.6.2-001" "REQ-24229-5.10.6.2-002" "REQ-24229-5.10.6.2-003"
  "REQ-24229-5.10.6.2-004"]
def ibcfScreen (dropped : String → Bool) (m : Msg) : Msg :=
  { m with headers := m.headers.filter fun h =>
      protectedHeaders.contains h.name || !dropped h.name }

@[req "REQ-24229-5.10.6.2-005" "REQ-24229-5.10.6.2-006" "REQ-24229-5.10.6.2-007"]
theorem ibcfScreen_keeps_protected (o : String → Bool) (m : Msg) (h : Header)
    (hm : h ∈ m.headers) (hp : protectedHeaders.contains h.name = true) :
    h ∈ (ibcfScreen o m).headers :=
  List.mem_filter.mpr ⟨hm, by simp [List.contains_iff_mem.mp hp]⟩

/-- P-Early-Media and P-Asserted-Identity may change; the ICSI of a trusted request may be
policed. -/
@[req "REQ-24229-5.10.6.2-010"]
def policeIcsi (home trusted : Bool) (allowed : String → Bool) (icsi : String) : Bool :=
  !(home && trusted) || allowed icsi

/-- Actions on a body: forward, remove, reject; removing a body marked "handling=required"
is a 415. -/
inductive BodyAction where
  | forward
  | remove
  | reject (code : Nat)
  deriving DecidableEq, Repr

@[req "REQ-24229-5.10.6.3-003" "REQ-24229-5.10.6.3-004" "REQ-24229-5.10.6.3-007"
  "REQ-24229-5.10.6.3-006"]
def bodyPolicy (length limit : Nat) (mandatory : Bool) (wish : BodyAction) : BodyAction :=
  if limit < length then
    if mandatory then .reject 415 else .remove
  else if wish == .remove && mandatory then .reject 415
  else wish

theorem required_not_removed (l k : Nat) (w : BodyAction) :
    bodyPolicy l k true w ≠ .remove := by
  unfold bodyPolicy
  split
  · simp
  · split
    · simp
    · rename_i h
      intro hw
      simp [hw] at h

/-! ## Transcoding, privacy and local breakout (clauses 5.10.7 to 5.10.9) -/

/-- The IBCF may control transcoding of the media of an SDP offer. -/
def transcodingNeeded (offered supported : List String) : List String :=
  offered.filter fun c => !supported.contains c

/-- What the privacy protection does to a message. -/
structure PrivacyActions where
  removeVia : Bool := false
  anonymizeContact : Bool := false
  removeRecordRoute : Bool := false
  anonymizeFrom : Bool := false
  b2bua : Bool := false
  deriving DecidableEq, Repr

/-- The values: "header" and "user" requested; "none" disables; absent may be treated as
"id", "user", "header" and "history" by policy. -/
@[req "REQ-24229-5.10.8-002" "REQ-24229-5.10.8-007"]
def privacyActions (privacy : Option (List String)) (absentAsFull contactHideable : Bool) :
    PrivacyActions :=
  let values := match privacy with
    | some v => if v.contains "none" then [] else v
    | none => if absentAsFull then ["id", "user", "header", "history"] else []
  let header := values.contains "header"
  let user := values.contains "user"
  { removeVia := header
    anonymizeContact := header && contactHideable
    removeRecordRoute := header
    anonymizeFrom := user
    b2bua := header || user }

@[req "REQ-24229-5.10.8-008"]
theorem privacy_none_and_absent (a c : Bool) :
    privacyActions (some ["none"]) a c = {} ∧ privacyActions none false c = {} ∧
    (privacyActions none true c).anonymizeFrom = true := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- A local breakout session is recognised by the loopback indications or the "iotl" values,
and OMR applies. -/
def isLocalBreakout (featureCaps : Header) (bottomIotl : Option String) : Bool :=
  featureCaps.hasParam "+g.3gpp.trf" || featureCaps.hasParam "+g.3gpp.loopback" ||
    bottomIotl == some "visitedA-homeA" || bottomIotl == some "homeA-visitedA"

/-! ## Identity verification and signing over Ms (clause 5.10.10) -/

/-- The result of a verification request. -/
structure VerificationResult where
  verstat : Option String := none
  diversionVerstat : List (String × String) := []
  rcdPassed : Bool := false
  priorityVerstat : Option String := none
  failureReason : Option Nat := none
  failingPassport : Option String := none
  deriving DecidableEq, Repr

/-- A MESSAGE request, or an INVITE request outside a dialog. -/
def initialInviteOrMessage (m : Msg) : Bool :=
  match m.start with
  | .request "MESSAGE" _ => true
  | .request "INVITE" _ => !(m.header? "To").any (·.hasParam "tag")
  | _ => false

/-- A Call-Info header field with rich call data. -/
def carriesRcd (h : Header) : Bool :=
  h.name == "Call-Info" && h.paramValue? "purpose" == some "jcard"

/-- The forwarded request carries "verstat" on the originating identity, Priority-Verstat,
and, for an initial INVITE or MESSAGE request whose RCD verification passed, "verified" in the
Call-Info header field with the RCD. -/
@[req "REQ-24229-5.10.10.2-003" "REQ-24229-5.10.10.2-005" "REQ-24229-5.10.10.2-006"]
def applyVerification (r : VerificationResult) (m : Msg) : Msg :=
  let identity := m.headers.map fun h =>
    if h.name == "P-Asserted-Identity" || h.name == "From" then
      { h with params := h.params ++ (r.verstat.map fun v => [pv "verstat" v]).getD [] }
    else if initialInviteOrMessage m && carriesRcd h && r.rcdPassed then
      { h with params := h.params ++ [pv "verified" "true"] }
    else h
  let extra : List Header :=
    (r.priorityVerstat.map fun v => [hdr "Priority-Verstat" v]).getD []
  { m with headers := identity ++ extra }

/-- A failed RCD verification may reject the request; verification errors may be reported in a
STIR Reason header field with the failing PASSporT in "ppi". -/
@[req "REQ-24229-5.10.10.2-008" "REQ-24229-5.10.10.2-009" "REQ-24229-5.10.10.2-010"]
def onVerificationFailure (reject : Bool) (code : Nat) (r : VerificationResult) :
    Option Nat × Option Header :=
  let reason := r.failureReason.map fun c =>
    ({ name := "Reason", value := "STIR",
       params := pv "cause" (toString c) ::
         (r.failingPassport.map fun p => [pv "ppi" p]).getD [] } : Header)
  (if reject then some code else none, reason)

@[req "REQ-24229-5.10.10.2-011"]
def authorisedByClaims (checkClaims : Bool) (claims : List String) (value : String) : Bool :=
  !checkClaims || claims.contains value

/-- Signing at the exit point: "rcd-np" removed first, the returned "identity" claim goes in an
Identity header field. -/
@[req "REQ-24229-5.10.10.3-001" "REQ-24229-5.10.10.3-006"]
def dropRcdNp (h : Header) : Header := { h with params := h.params.filter (·.name != "rcd-np") }

@[req "REQ-24229-5.10.10.3-002" "REQ-24229-5.10.10.3-003" "REQ-24229-5.10.10.3-004"
  "REQ-24229-5.10.10.3-005"]
def addIdentities (claims : List String) (m : Msg) : Msg := m.add (claims.map (hdr "Identity"))

theorem addIdentities_has (c : String) (m : Msg) : (addIdentities [c] m).has "Identity" = true := by
  simp [addIdentities, Msg.add, Msg.has, hdr]

#guard algContact true false false "own" "c" = "own"
#guard bodyPolicy 10 100 true .remove = .reject 415

/-- The value of the "identity" claim is carried in an Identity header field. -/
@[req "REQ-24229-5.10.10.3-007"]
theorem addIdentities_value (c : String) (m : Msg) :
    hdr "Identity" c ∈ (addIdentities [c] m).headers := by
  simp [addIdentities, Msg.add]

end FiveGLean.TS24229
