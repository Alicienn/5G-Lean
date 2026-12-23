/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 24.229 clause 7.2: 3GPP header fields

Who inserts, uses, modifies and removes the header fields defined by TS 24.229, and the
coding of the cell identity parameters.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-- The header fields defined in clause 7.2. -/
inductive ImsHeader where
  | restorationInfo
  | relayedCharge
  | resourceShare
  | serviceInteractInfo
  | cellularNetworkInfo
  | priorityShare
  | responseSource
  | attestationInfo
  | originationId
  | additionalIdentity
  | priorityVerstat
  | handoverInfo
  | dcInfo
  deriving DecidableEq, Repr

/-- The sensitive header fields, removed towards an untrusted domain. -/
def ImsHeader.sensitive : ImsHeader → Bool
  | .restorationInfo | .relayedCharge | .serviceInteractInfo | .cellularNetworkInfo
  | .originationId | .additionalIdentity => true
  | _ => false

/-- The header fields of a message that leaves towards a next hop. -/
@[req "REQ-24229-7.2.11.6-001" "REQ-24229-7.2.14.6-001"
  "REQ-24229-7.2.15.6-001" "REQ-24229-7.2.19.6-001"]
def outgoingHeaders (trusted : Bool) (hs : List ImsHeader) : List ImsHeader :=
  if trusted then hs else hs.filter (!·.sensitive)

@[req "REQ-24229-7.2.15.5-002" "REQ-24229-7.2.12.5-003"
  "REQ-24229-7.2.20.6-001" "REQ-24229-7.2.12.6-001"]
theorem outgoingHeaders_untrusted (hs : List ImsHeader) :
    ∀ h ∈ outgoingHeaders false hs, h.sensitive = false := by
  intro h hh
  simpa [outgoingHeaders] using (List.mem_filter.mp hh).2

@[req "REQ-24229-7.2.12.5-002"]
theorem outgoingHeaders_trusted (hs : List ImsHeader) : outgoingHeaders true hs = hs := rfl

/-- A proxy never modifies these header fields. -/
def ImsHeader.proxyMayModify : ImsHeader → Bool
  | .cellularNetworkInfo | .dcInfo => false
  | _ => true

@[req "REQ-24229-7.2.15.5-001" "REQ-24229-7.2.23.5-001"]
theorem unmodifiable :
    ImsHeader.cellularNetworkInfo.proxyMayModify = false ∧
    ImsHeader.dcInfo.proxyMayModify = false := ⟨rfl, rfl⟩

/-- A header field is removed once its information has been used. -/
@[req "REQ-24229-7.2.16.4-003" "REQ-24229-7.2.16.5-003"]
def removeAfterUse (used : Bool) (h : ImsHeader) (hs : List ImsHeader) : List ImsHeader :=
  if used then hs.filter (· != h) else hs

/-- An entity which may insert a header field does so when it has the information and the
policy wants it. -/
def insertHeader (h : ImsHeader) (value : Option String) (policy : Bool)
    (hs : List (ImsHeader × String)) : List (ImsHeader × String) :=
  match value with
  | some v => if policy then hs ++ [(h, v)] else hs
  | none => hs

/-! ## Restoration-Info (clause 7.2.11) -/

/-- The Restoration-Info value: the IMSI, quoted, added by the node that saw the downstream
failure and used by upstream nodes to report it or to restore. -/
@[req "REQ-24229-7.2.11.3-001" "REQ-24229-7.2.11.3-002"
  "REQ-24229-7.2.11.3-003"]
def restorationInfoFor (downstreamSilent : Bool) (imsi : String) : Option String :=
  if downstreamSilent then some ("\"" ++ imsi ++ "\"") else none

@[req "REQ-24229-7.2.11.4-001" "REQ-24229-7.2.11.4-002"
  "REQ-24229-7.2.11.5-001" "REQ-24229-7.2.11.5-002"]
def restorationAllowed (isB2buaOrProxy receives408 : Bool) : Bool :=
  isB2buaOrProxy || receives408

/-! ## Relayed-Charge (clause 7.2.12) -/

/-- Charging fields copied from P-Charging-Vector with the relaying entity as source. -/
structure RelayedCharge where
  chargingId : String
  relaySource : String
  deriving DecidableEq, Repr

@[req "REQ-24229-7.2.12.3-001" "REQ-24229-7.2.12.3-002"
  "REQ-24229-7.2.12.5-001" "REQ-24229-7.2.12.5-004"]
def hdrRelayedCharge (chargingId : Option String) (self : String) (collector : Bool) :
    Option RelayedCharge :=
  if collector then chargingId.map fun c => { chargingId := c, relaySource := self } else none

/-- A UA inside the administrative domain of a private network may insert it towards a next
hop of the same domain and use it towards charging entities. -/
@[req "REQ-24229-7.2.12.4-001" "REQ-24229-7.2.12.4-002"
  "REQ-24229-7.2.12.4-003"]
def uaInsertsRelayedCharge (inDomain nextHopInDomain : Bool) : Bool :=
  inDomain && nextHopInDomain

/-- Trusted proxies sharing this information need a trust relationship and hop by hop
integrity protection. -/
@[req "REQ-24229-7.2.12.6-002" "REQ-24229-7.2.12.6-003"]
def sharesRelayedCharge (trustRelationship integrityProtected : Bool) : Bool :=
  trustRelationship && integrityProtected

/-! ## Resource-Share (clause 7.2.13) -/

inductive ResourceShare where
  | supported
  | mediaSharing (rules : String) (timestamp : Nat)
  | noMediaSharing
  deriving DecidableEq, Repr

/-- The P-CSCF announces support in REGISTER. -/
@[req "REQ-24229-7.2.13.5-001"]
def pcscfRegisterShare (supports : Bool) : Option ResourceShare :=
  if supports then some .supported else none

/-- A conflicting offer or answer of the served UE is reported with "no-media-sharing". -/
@[req "REQ-24229-7.2.13.5-002" "REQ-24229-7.2.13.3-001"]
def pcscfOnUeSdp (conflicts : Bool) : Option ResourceShare :=
  if conflicts then some .noMediaSharing else none

/-- The AS (UA or proxy) sends sharing rules with their timestamp towards the served user. -/
@[req "REQ-24229-7.2.13.4-001" "REQ-24229-7.2.13.4-002"
  "REQ-24229-7.2.13.5-003" "REQ-24229-7.2.13.5-004"]
def asResourceShare (rules : Option (String × Nat)) : ResourceShare :=
  match rules with
  | some (r, t) => .mediaSharing r t
  | none => .noMediaSharing

/-- The P-CSCF extracts the rules of a "media-sharing" value. -/
@[req "REQ-24229-7.2.13.5-005"]
def sharingRules : ResourceShare → Option String
  | .mediaSharing r _ => some r
  | _ => none

theorem sharingRules_roundTrip (r : String) (t : Nat) :
    sharingRules (asResourceShare (some (r, t))) = some r := rfl

/-! ## Service-Interact-Info (clause 7.2.14) -/

/-- The AS skips a service in conflict with an executed one, according to local policy, and
records what it executed with the services possibly in conflict. -/
@[req "REQ-24229-7.2.14.1-001" "REQ-24229-7.2.14.3-001"
  "REQ-24229-7.2.14.3-002"]
def executesService (conflicts : List (String × String)) (policyRunsAnyway : Bool)
    (executed : List String) (service : String) : Bool :=
  policyRunsAnyway || !executed.any fun e => conflicts.contains (e, service)

@[req "REQ-24229-7.2.14.3-003" "REQ-24229-7.2.14.3-004"]
def recordService (executed : List String) (service : String) (conflicting : List String) :
    List String := executed ++ (service :: conflicting)

theorem recordService_mem (e c : List String) (s : String) : s ∈ recordService e s c := by
  simp [recordService]

/-! ## Cellular-Network-Info (clause 7.2.15) -/

/-- Upper case hexadecimal digits. -/
def isUpperHex (c : Char) : Bool := c.isDigit || ('A' ≤ c && c ≤ 'F')

/-- A "ci-3gpp2" value of the given length in upper case hexadecimal. -/
@[req "REQ-24229-7.2.15.3-001" "REQ-24229-7.2.15.3-002"
  "REQ-24229-7.2.15.3-005" "REQ-24229-7.2.15.3-007"]
def validCi3gpp2 (allowedLengths : List Nat) (v : List Char) : Bool :=
  allowedLengths.contains v.length && v.all isUpperHex

/-- Lengths per access type: 1X 14, HRPD 34 or 40 (with Carrier-ID), UMB 32. -/
def ci3gpp2Lengths (accessType : String) : List Nat :=
  if accessType = "3GPP2-1X" then [14]
  else if accessType = "3GPP2-1X-HRPD" then [34, 40]
  else if accessType = "3GPP2-UMB" then [32]
  else []

/-- An unknown field of the identity is coded as zeros of its width. -/
@[req "REQ-24229-7.2.15.3-003" "REQ-24229-7.2.15.3-004"
  "REQ-24229-7.2.15.3-006" "REQ-24229-7.2.15.3-008"]
def hexField (width : Nat) (v : Option Nat) : List Char :=
  let ds := (Nat.toDigits 16 (v.getD 0)).map Char.toUpper
  List.replicate (width - ds.length) '0' ++ ds

theorem hexField_unknown (w : Nat) (h : 0 < w) : hexField w none = List.replicate w '0' := by
  have : (Nat.toDigits 16 0).map Char.toUpper = ['0'] := by decide
  simp only [hexField, Option.getD_none, this, List.length_singleton]
  rw [← List.replicate_succ']
  congr 1
  omega

/-- The 1X identity: SID, NID, PZID and BASE_ID. -/
def ci3gpp2OneX (sid nid pzid baseId : Option Nat) : List Char :=
  hexField 4 sid ++ hexField 4 nid ++ hexField 2 pzid ++ hexField 4 baseId

#guard ci3gpp2OneX (some 0x1234) (some 0x5678) (some 0x12) (some 0xFFFF)
  == "1234567812FFFF".toList
#guard validCi3gpp2 (ci3gpp2Lengths "3GPP2-1X") (ci3gpp2OneX none none none none)

/-- A UA may insert it wherever P-Access-Network-Info is allowed, if willing to disclose. -/
@[req "REQ-24229-7.2.15.4-001"]
def uaInsertsCellular (willing paniAllowed : Bool) : Bool := willing && paniAllowed

/-! ## Priority-Share, Response-Source (clauses 7.2.16 and 7.2.17) -/

/-- A proxy may remove Priority-Share by local policy and either side may insert it. -/
@[req "REQ-24229-7.2.16.3-001" "REQ-24229-7.2.16.4-001"
  "REQ-24229-7.2.16.5-001"]
def hdrPriorityShare (policyRemove : Bool) (value : Option String) : Option String :=
  if policyRemove then none else value

@[req "REQ-24229-7.2.16.4-002" "REQ-24229-7.2.16.5-002"]
def usesPriorityShare (value : Option String) : Bool := value.isSome

/-- The sender of an error response is identified by a URN, sensitive information that may
be removed when received from outside the trust domain. -/
@[req "REQ-24229-7.2.17.1-001" "REQ-24229-7.2.17.3-001"
  "REQ-24229-7.2.17.4-001" "REQ-24229-7.2.17.5-001"]
def responseSource (errorResponse : Bool) (urn : String) : Option String :=
  if errorResponse then some urn else none

@[req "REQ-24229-7.2.17.4-002" "REQ-24229-7.2.17.5-002"
  "REQ-24229-7.2.17.6-001" "REQ-24229-7.2.17.6-002"]
def receivedResponseSource (fromTrusted policyRemove : Bool) (v : Option String) :
    Option String := if !fromTrusted && policyRemove then none else v

/-! ## Proxy inserted header fields (clauses 7.2.18 to 7.2.22) -/

/-- Attestation-Info, Origination-ID, Priority-Verstat and Handover-Info are inserted by a
proxy as part of its procedures; the values come from the tables of the clause. -/
@[req "REQ-24229-7.2.18.5-001" "REQ-24229-7.2.19.5-001"
  "REQ-24229-7.2.21.5-001" "REQ-24229-7.2.22.5-001"]
def proxyInsertable (h : ImsHeader) : Bool :=
  h == .attestationInfo || h == .originationId || h == .priorityVerstat || h == .handoverInfo

@[req "REQ-24229-7.2.19.6-001"]
theorem originationId_removed (hs : List ImsHeader) :
    ImsHeader.originationId ∉ outgoingHeaders false hs := by
  intro h
  exact absurd (outgoingHeaders_untrusted hs _ h) (by decide)

/-- Additional-Identity names the identity used (originating side) or contacted
(terminating side) with the multi-identity service; it is only exchanged between networks
that trust each other. -/
@[req "REQ-24229-7.2.20.3-001" "REQ-24229-7.2.20.3-002"
  "REQ-24229-7.2.20.3-003" "REQ-24229-7.2.20.4-001"]
def additionalIdentity (subscribed originating : Bool) (used contacted : String) :
    Option String :=
  if subscribed then some (if originating then used else contacted) else none

@[req "REQ-24229-7.2.20.5-001" "REQ-24229-7.2.20.6-001"]
def forwardsAdditionalIdentity (trustForHeader : Bool) : Bool := trustForHeader

/-- A downstream node decides from Priority-Verstat whether the priority and the
"psap-callback" value can be trusted. -/
@[req "REQ-24229-7.2.21.1-001"]
def trustedPriority (verified : Bool) (priority : Nat) : Option Nat :=
  if verified then some priority else none

/-- A proxy supporting the extension may insert "Relayed-Charge" into a message that lacks
it, and does not replace one that is there. -/
def relayInsert (supports : Bool) (existing : Option RelayedCharge) (own : RelayedCharge) :
    Option RelayedCharge := existing.or (if supports then some own else none)

@[req "REQ-24229-7.2.12.5-005"]
theorem relayInsert_spec (own x : RelayedCharge) (s : Bool) :
    relayInsert true none own = some own ∧ relayInsert s (some x) own = some x := ⟨rfl, rfl⟩

end FiveGLean.TS24229
