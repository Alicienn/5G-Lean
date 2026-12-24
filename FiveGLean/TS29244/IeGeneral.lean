/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS29244.Header

/-!
# TS 29.244 lawful interception, vendor-specific IEs and general IE rules

Formalization of:
- Clause 5.7.2: support of lawful interception in EPC (GTP-U encapsulation,
  duplication parameters, LI Function destination, F-TEID identification).
- Clause 5.9: usage of vendor-specific information elements (inclusion in any
  PFCP message, direct or embedded in a grouped IE, unrecognized vendor IE
  handling).
- Clause 8.1.1: information element format (3GPP vs vendor-specific type ranges,
  2-octet enterprise ID, prohibition of 10415, bit 8 of octet 1, length field).
- Clause 8.1.2: general IE rules (multi-IE TLV messages, extendable IEs and
  unknown octets, fixed octet counts, null length acceptance, recommended vs
  arbitrary ordering, spare bits transmitted as 0 and ignored on receipt).

All declarations live in `FiveGLean.TS29244.IeGeneral` and reuse `Header`,
`RawMessage`, `Presence`, `IE`, `NestedIE`, `decodeRawMessage`, `decodeIE`,
`encodeIEs`, `decodeIEs`, and `collectByType` from `FiveGLean.TS29244.Header`.
-/

namespace FiveGLean.TS29244.IeGeneral

open FiveGLean.Core FiveGLean.Spec FiveGLean.TS29244

/-! ## Clause 5.7.2: Support of Lawful Interception in EPC -/

/-- Destination interface values relevant to lawful interception forwarding
(clause 5.7.2). -/
inductive LiDestinationInterface where
  | access
  | core
  | sgiLanN6Lan
  | cpFunction
  | liFunction
  | other
  deriving DecidableEq, Repr

/-- GTP-U F-TEID identifying an intercepted traffic stream at the SX3LIF
(or LMISF for S8HR). -/
structure FTeid where
  /-- 32-bit Tunnel Endpoint Identifier. -/
  teid : Nat
  /-- Encoded IPv4 (4 octets) or IPv6 (16 octets) transport address. -/
  ipBytes : List UInt8
  deriving DecidableEq, Repr

/-- Wire well-formedness of an F-TEID: 32-bit TEID and IPv4 or IPv6 address. -/
def FTeid.wf (f : FTeid) : Bool :=
  f.teid < 2 ^ 32 && (f.ipBytes.length == 4 || f.ipBytes.length == 16)

/-- Apply Action flags carried in a FAR (clause 5.7.2). -/
structure ApplyActionFlags where
  drop : Bool := false
  forw : Bool := false
  buff : Bool := false
  nocp : Bool := false
  /-- Duplicate flag instructing the UP function to duplicate matching packets. -/
  dupl : Bool := false
  deriving DecidableEq, Repr

/-- Duplicating Parameters of a FAR used for forwarding intercepted user plane
packets to the SX3LIF (or LMISF for S8HR). -/
structure DuplicatingParameters where
  /-- Target destination interface (must be `liFunction` for LI). -/
  destInterface : LiDestinationInterface
  /-- Whether outer header creation performs GTP-U encapsulation. -/
  outerHeaderCreationGtpu : Bool
  /-- Uniquely assigned GTP-U F-TEID in the SX3LIF (or LMISF for S8HR). -/
  targetFteid : FTeid
  deriving DecidableEq, Repr

/-- Forwarding Action Rule fields relevant to lawful interception. -/
structure LiFar where
  /-- FAR identifier. -/
  farId : Nat
  /-- Apply Action flags. -/
  applyAction : ApplyActionFlags
  /-- Optional Duplicating Parameters. -/
  duplicatingParams : Option DuplicatingParameters := none
  deriving DecidableEq, Repr

/-- Packet Detection Rule fields relevant to lawful interception. -/
structure LiPdr where
  /-- PDR identifier. -/
  pdrId : Nat
  /-- Associated FAR identifier. -/
  farId : Nat
  /-- Whether traffic matching this PDR is subject to lawful interception. -/
  intercept : Bool
  deriving DecidableEq, Repr

/-- GTP-U encapsulated packet forwarded from the UP function to the SX3LIF
(or LMISF for S8HR). -/
structure GtpuEncapPacket where
  /-- Outer GTP-U header F-TEID used to identify the intercepted traffic. -/
  outerFteid : FTeid
  /-- Encapsulated original user plane packet bytes. -/
  payload : List UInt8
  deriving DecidableEq, Repr

/-- Encapsulate a user plane packet using GTP-U for forwarding to the SX3LIF
(or LMISF for S8HR). Succeeds only when the destination interface is
`liFunction`, GTP-U outer header creation is enabled, and the target F-TEID is
well formed. -/
@[req "REQ-29244-5.7.2-001"]
def encapsulateForLi (upPacket : List UInt8) (dupl : DuplicatingParameters) :
    Option GtpuEncapPacket :=
  if dupl.destInterface == .liFunction && dupl.outerHeaderCreationGtpu && dupl.targetFteid.wf then
    some { outerFteid := dupl.targetFteid, payload := upPacket }
  else
    none

/-- Outcome of applying a PDR/FAR to a user plane packet for lawful
interception duplication. -/
structure LiForwardingResult where
  /-- Whether the original packet is forwarded normally (when `forw` is set). -/
  originalForwarded : Bool
  /-- Duplicated GTP-U encapsulated packet sent to the SX3LIF/LMISF, if any. -/
  interceptedCopy : Option GtpuEncapPacket
  deriving DecidableEq, Repr

/-- UP function duplication and forwarding step for a packet matching `pdr`
with associated `far` (clauses 5.7.2 and 5.2.3). -/
def forwardWithLiDuplication (pdr : LiPdr) (far : LiFar) (upPacket : List UInt8) :
    LiForwardingResult :=
  let copy :=
    if pdr.farId == far.farId && far.applyAction.dupl then
      match far.duplicatingParams with
      | some dupl => encapsulateForLi upPacket dupl
      | none => none
    else
      none
  { originalForwarded := far.applyAction.forw, interceptedCopy := copy }

/-- Check that a FAR is properly configured to duplicate and forward
intercepted packets over GTP-U to the LI Function. -/
def validLiFar (far : LiFar) : Bool :=
  far.applyAction.dupl &&
    match far.duplicatingParams with
    | some dupl =>
      dupl.destInterface == .liFunction && dupl.outerHeaderCreationGtpu && dupl.targetFteid.wf
    | none => false

/-- Extract the target F-TEID of a valid LI duplicating FAR, if configured. -/
def LiFar.liTargetFteid (far : LiFar) : Option FTeid :=
  if validLiFar far then far.duplicatingParams.map (·.targetFteid) else none

/-- Find the first FAR with the given identifier. -/
def findFar (fars : List LiFar) (farId : Nat) : Option LiFar :=
  fars.find? (·.farId == farId)

/-- Check pairwise uniqueness of a list using decidable equality. -/
def allDistinct {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.any (· == x) && allDistinct xs

/-- Check CP-side LI provisioning: every intercepted PDR is linked to a FAR
with `DUPL` set, `Duplicating Parameters` targeting `"LI Function"`, GTP-U
encapsulation enabled, and a well-formed F-TEID uniquely assigned among the
intercepted PDRs. -/
def validLiProvisioning (pdrs : List LiPdr) (fars : List LiFar) : Bool :=
  let intercepted := pdrs.filter (·.intercept)
  let targets := intercepted.filterMap fun pdr =>
    (findFar fars pdr.farId).bind LiFar.liTargetFteid
  targets.length == intercepted.length && allDistinct targets

/-- Make a FAR duplicate its packets and forward the copies over GTP-U to the LI Function, at the
F-TEID assigned in the SX3LIF (or LMISF for S8HR). -/
def duplicateToLi (far : LiFar) (fteid : FTeid) : LiFar :=
  { far with
    applyAction := { far.applyAction with dupl := true }
    duplicatingParams := some
      { destInterface := .liFunction, outerHeaderCreationGtpu := true, targetFteid := fteid } }

/-- CP function provisioning of lawful interception: the FAR of every PDR of traffic to be
intercepted gets the DUPL flag and Duplicating Parameters. Fails unless each intercepted PDR then
has a target F-TEID of its own. -/
@[req "REQ-29244-5.7.2-003" "REQ-29244-5.7.2-002"]
def provisionLi (pdrs : List LiPdr) (fars : List LiFar) (assigned : Nat → FTeid) :
    Option (List LiFar) :=
  let fars' := fars.map fun f =>
    if pdrs.any (fun p => p.intercept && p.farId == f.farId) then
      duplicateToLi f (assigned f.farId)
    else f
  if validLiProvisioning pdrs fars' then some fars' else none

/-- Association entry mapping a uniquely assigned SX3LIF/LMISF F-TEID to an
intercepted traffic identifier. -/
structure LiBinding where
  /-- Assigned GTP-U F-TEID. -/
  fteid : FTeid
  /-- Identifier of the intercepted traffic stream. -/
  interceptId : Nat
  deriving DecidableEq, Repr

/-- SX3LIF (or LMISF for S8HR) identification of intercepted traffic solely by
the F-TEID in the header of the encapsulating GTP-U packet. -/
@[req "REQ-29244-5.7.2-004"]
def identifyInterceptedTraffic (bindings : List LiBinding) (pkt : GtpuEncapPacket) :
    Option Nat :=
  (bindings.find? (·.fteid == pkt.outerFteid)).map (·.interceptId)

theorem encapsulateForLi_preserves_payload {up : List UInt8} {dupl : DuplicatingParameters}
    {pkt : GtpuEncapPacket} (h : encapsulateForLi up dupl = some pkt) :
    pkt.payload = up ∧ pkt.outerFteid = dupl.targetFteid := by
  unfold encapsulateForLi at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

theorem forwardWithLiDuplication_duplicates_when_valid (pdr : LiPdr) (far : LiFar)
    (up : List UInt8) (dupl : DuplicatingParameters)
    (hlink : pdr.farId = far.farId)
    (hdupl : far.applyAction.dupl = true)
    (hdp : far.duplicatingParams = some dupl)
    (hdest : dupl.destInterface = .liFunction)
    (hgtpu : dupl.outerHeaderCreationGtpu = true)
    (hwf : dupl.targetFteid.wf = true) :
    (forwardWithLiDuplication pdr far up).interceptedCopy =
      some { outerFteid := dupl.targetFteid, payload := up } := by
  simp [forwardWithLiDuplication, encapsulateForLi, hlink, hdupl, hdp, hdest, hgtpu, hwf]

theorem allDistinct_eq_true_iff {α : Type} [BEq α] [LawfulBEq α] :
    ∀ xs : List α, allDistinct xs = true ↔ xs.Nodup
  | [] => by simp [allDistinct]
  | x :: xs => by
    have ih := allDistinct_eq_true_iff xs
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      beq_iff_eq, List.nodup_cons, ih]
    constructor
    · rintro ⟨hnot, hnd⟩
      exact ⟨fun hmem => hnot x hmem rfl, hnd⟩
    · rintro ⟨hnot, hnd⟩
      exact ⟨fun y hy heq => hnot (heq ▸ hy), hnd⟩

/-- Soundness of `validLiProvisioning`: when provisioning succeeds, every
intercepted PDR resolves to a valid LI duplicating FAR and the assigned target
F-TEIDs are pairwise distinct (`Nodup`). -/
theorem validLiProvisioning_sound {pdrs : List LiPdr} {fars : List LiFar}
    (hv : validLiProvisioning pdrs fars = true) :
    let intercepted := pdrs.filter (·.intercept)
    let targets := intercepted.filterMap fun pdr =>
      (findFar fars pdr.farId).bind LiFar.liTargetFteid
    targets.length = intercepted.length ∧ targets.Nodup := by
  unfold validLiProvisioning at hv
  simp only [Bool.and_eq_true, beq_iff_eq] at hv
  exact ⟨hv.1, (allDistinct_eq_true_iff _).mp hv.2⟩

theorem find_unique_binding (bindings : List LiBinding) (b : LiBinding)
    (hmem : b ∈ bindings)
    (hnd : (bindings.map (·.fteid)).Nodup) :
    identifyInterceptedTraffic bindings
      { outerFteid := b.fteid, payload := [] } = some b.interceptId := by
  induction bindings with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnot, hnd_tl⟩ := hnd
    unfold identifyInterceptedTraffic at ih ⊢
    cases hmem with
    | head =>
      simp [List.find?]
    | tail _ htl =>
      have hne : hd.fteid ≠ b.fteid := by
        intro heq
        exact hnot (heq ▸ List.mem_map_of_mem htl)
      have hf : (hd.fteid == b.fteid) = false := beq_eq_false_iff_ne.mpr hne
      simp only [List.find?, hf]
      exact ih htl hnd_tl

/-- End-to-end LI identification theorem: encapsulating a packet using a
bound F-TEID lets the SX3LIF/LMISF recover the exact intercepted traffic
identifier regardless of the encapsulated payload bytes. -/
theorem identifyInterceptedTraffic_encapsulate (bindings : List LiBinding)
    (b : LiBinding) (dupl : DuplicatingParameters) (up : List UInt8)
    (hmem : b ∈ bindings)
    (hnd : (bindings.map (·.fteid)).Nodup)
    (hft : dupl.targetFteid = b.fteid)
    (hdest : dupl.destInterface = .liFunction)
    (hgtpu : dupl.outerHeaderCreationGtpu = true)
    (hwf : dupl.targetFteid.wf = true) :
    ∃ pkt, encapsulateForLi up dupl = some pkt ∧
      identifyInterceptedTraffic bindings pkt = some b.interceptId := by
  refine ⟨{ outerFteid := dupl.targetFteid, payload := up }, ?_, ?_⟩
  · simp [encapsulateForLi, hdest, hgtpu, hwf]
  · have h := find_unique_binding bindings b hmem hnd
    simpa [identifyInterceptedTraffic, hft] using h

/-! ## Clause 8.1.1: Information Element Format and Vendor-Specific Range -/

/-- Maximum IE type value reserved for 3GPP-defined IEs (inclusive). -/
def threeGppTypeMax : Nat := 32767

/-- Minimum IE type value used for vendor-specific IEs (inclusive). -/
def vendorTypeMin : Nat := 32768

/-- Maximum IE type value representable in the 2-octet Type field. -/
def vendorTypeMax : Nat := 65535

/-- IANA SMI Network Management Private Enterprise Code assigned to 3GPP,
forbidden for vendor-specific IEs (clause 8.1.1). -/
def threeGppEnterpriseId : Nat := 10415

/-- Predicate identifying IE type values defined by 3GPP (0 to 32767). -/
@[req "REQ-29244-8.1.1-003"]
def isThreeGppType (t : Nat) : Bool := t ≤ threeGppTypeMax

/-- Predicate identifying vendor-specific IE type values (32768 to 65535). -/
@[req "REQ-29244-8.1.1-004"]
def isVendorType (t : Nat) : Bool := vendorTypeMin ≤ t && t ≤ vendorTypeMax

/-- Predicate checking that an enterprise ID fits in 2 octets and is not the
forbidden 3GPP enterprise ID `10415`. -/
@[req "REQ-29244-8.1.1-002"]
def isValidEnterpriseId (eid : Nat) : Bool :=
  eid < 2 ^ 16 && eid != threeGppEnterpriseId

/-- Check the Enterprise ID presence and value rule of clause 8.1.1:
types 32768–65535 carry a valid 2-octet vendor Enterprise ID (not 10415), and
types 0–32767 carry no Enterprise ID. -/
@[req "REQ-29244-8.1.1-001"]
def validVendorEnterprise (ie : IE) : Bool :=
  if isVendorType ie.kind then
    match ie.enterprise with
    | some eid => isValidEnterpriseId eid
    | none => false
  else if isThreeGppType ie.kind then
    ie.enterprise.isNone
  else
    false

/-- Full format check for a flat TLV PFCP information element (clause 8.1.1). -/
def validIeFormat (ie : IE) : Bool :=
  ie.kind < 2 ^ 16 && ie.bodyBytes.length < 2 ^ 16 && validVendorEnterprise ie

theorem validIeFormat_implies_wf {ie : IE} (h : validIeFormat ie = true) : ie.wf := by
  unfold validIeFormat validVendorEnterprise isVendorType isThreeGppType
    isValidEnterpriseId threeGppTypeMax vendorTypeMin vendorTypeMax at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hkind, hlen⟩, hent⟩ := h
  refine ⟨hkind, ?_⟩
  by_cases hv : 32768 ≤ ie.kind
  · simp only [hv, true_and, show ie.kind ≤ 65535 by omega, ↓reduceIte] at hent
    cases he : ie.enterprise with
    | none => simp [he] at hent
    | some eid =>
      simp only [he, Bool.and_eq_true, decide_eq_true_eq] at hent
      refine ⟨hv, hent.1, ?_⟩
      simpa [IE.bodyBytes, he] using hlen
  · have hnot : ¬(32768 ≤ ie.kind ∧ ie.kind ≤ 65535) := fun ⟨a, _⟩ => hv a
    have hle : ie.kind ≤ 32767 := by omega
    simp only [hnot, ↓reduceIte, hle] at hent
    cases he : ie.enterprise with
    | some _ => simp [he] at hent
    | none =>
      refine ⟨by omega, ?_⟩
      simpa [IE.bodyBytes, he] using hlen

/-- Every format-valid vendor-specific IE carries a 2-octet Enterprise ID
distinct from `10415`. -/
theorem vendor_ie_has_enterprise_id {ie : IE}
    (hf : validIeFormat ie = true) (hv : isVendorType ie.kind = true) :
    ∃ eid, ie.enterprise = some eid ∧ eid < 2 ^ 16 ∧ eid ≠ threeGppEnterpriseId := by
  unfold validIeFormat validVendorEnterprise isValidEnterpriseId at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, hv, ↓reduceIte] at hf
  cases he : ie.enterprise with
  | none => simp [he] at hf
  | some eid =>
    have h := hf.2
    simp only [he, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    exact ⟨eid, rfl, h.1, h.2⟩

/-- A vendor-specific IE with Enterprise ID `10415` is rejected. -/
theorem vendor_ie_rejects_3gpp_enterprise_id (k : Nat) (content : List UInt8)
    (hv : isVendorType k = true) :
    validVendorEnterprise { kind := k, content := content, enterprise := some 10415 } = false := by
  simp [validVendorEnterprise, hv, isValidEnterpriseId, threeGppEnterpriseId]

/-- Every format-valid 3GPP IE has a type in `0..32767` and no Enterprise ID. -/
theorem threeGpp_ie_has_no_enterprise {ie : IE}
    (hf : validIeFormat ie = true) (h3 : isThreeGppType ie.kind = true) :
    ie.kind ≤ 32767 ∧ ie.enterprise = none := by
  have hnotv : isVendorType ie.kind = false := by
    unfold isThreeGppType threeGppTypeMax at h3
    unfold isVendorType vendorTypeMin vendorTypeMax
    simp only [decide_eq_true_eq] at h3
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact Or.inl (by omega)
  unfold validIeFormat validVendorEnterprise at hf
  simp only [Bool.and_eq_true, hnotv, Bool.false_eq_true, ↓reduceIte, h3,
    Option.isNone_iff_eq_none] at hf
  unfold isThreeGppType threeGppTypeMax at h3
  simp only [decide_eq_true_eq] at h3
  exact ⟨h3, hf.2⟩

/-- For any encoded IE with `ie.kind < 65536`, bit 8 of octet 1 is set iff the
IE type is in the vendor-specific range `32768..65535` (clause 8.1.1 Notes 1–3). -/
theorem ie_first_octet_bit8_iff_vendor (ie : IE) (hk : ie.kind < 2 ^ 16) :
    match ie.encode with
    | b :: _ => Bytes.bit b 8 = isVendorType ie.kind
    | [] => False := by
  unfold IE.encode
  simp only [Bytes.beEncode, List.cons_append]
  have hdiv_lt : ie.kind / 256 < 256 := by omega
  have hmod : ie.kind / 256 % 256 = ie.kind / 256 := Nat.mod_eq_of_lt hdiv_lt
  have htoNat : (Bytes.octet (ie.kind / 256 % 256)).toNat = ie.kind / 256 := by
    rw [hmod]; exact Bytes.toNat_octet hdiv_lt
  unfold Bytes.bit Bytes.field isVendorType vendorTypeMin vendorTypeMax
  rw [htoNat]
  have hq : ie.kind / 256 / 128 = ie.kind / 32768 := by omega
  simp only [show 2 ^ (8 - 1) = 128 by decide, show 2 ^ 1 = 2 by decide, hq]
  by_cases hge : 32768 ≤ ie.kind
  · have hle : ie.kind ≤ 65535 := by omega
    have h1 : ie.kind / 32768 = 1 := by omega
    simp [h1, hge, hle]
  · have h0 : ie.kind / 32768 = 0 := by omega
    simp [h0, hge]

/-- The 2-octet Length field written in octets 3–4 of `ie.encode` equals the
exact length of the encoded IE body (`ie.bodyBytes.length`). -/
theorem ie_length_field_matches_body (ie : IE) (hlen : ie.bodyBytes.length < 2 ^ 16) :
    readNat 2 (ie.encode.drop 2) = some (ie.bodyBytes.length, ie.bodyBytes) := by
  unfold IE.encode
  have h2 : (Bytes.beEncode 2 ie.kind).length = 2 := Bytes.length_beEncode 2 ie.kind
  rw [List.append_assoc, List.drop_left' h2]
  exact readNat_beEncode_append ie.bodyBytes (by simpa using hlen)

/-- The total wire length of an encoded IE is 4 octets (Type + Length) plus the
encoded body length. -/
theorem ie_encode_length_matches_body (ie : IE) :
    ie.encode.length = 4 + ie.bodyBytes.length :=
  ie.encode_length

/-- For a 3GPP IE (`enterprise = none`), the Length field value equals
`ie.content.length`. -/
theorem threeGpp_ie_body_length_eq {ie : IE} (h : ie.enterprise = none) :
    ie.bodyBytes.length = ie.content.length := by
  simp [IE.bodyBytes, h]

/-- For a vendor-specific IE (`enterprise = some eid`), the Length field value
equals `2 + ie.content.length` (2-octet Enterprise ID plus content). -/
theorem vendor_ie_body_length_eq {ie : IE} {eid : Nat} (h : ie.enterprise = some eid) :
    ie.bodyBytes.length = 2 + ie.content.length := by
  simp [IE.bodyBytes, h]

/-! ## Clause 5.9: Usage of Vendor-Specific IEs -/

/-- A PFCP message carrying a header and recursively nested IEs. -/
structure StructuredMessage where
  header : Header
  ies : List NestedIE
  deriving Repr

/-- Format validity of a vendor-specific `NestedIE` (type in `32768..65535` and
valid Enterprise ID not equal to `10415`). -/
def validVendorNestedIe (ie : NestedIE) : Bool :=
  isVendorType ie.kind &&
    match ie.enterprise with
    | some eid => isValidEnterpriseId eid
    | none => false

/-- Vendor-specific IEs may be sent with any PFCP message, regardless of
`msg.header.messageType`. -/
@[req "REQ-29244-5.9-001"]
def canIncludeVendorIe (_msg : StructuredMessage) (vendorIe : NestedIE) : Bool :=
  validVendorNestedIe vendorIe

/-- Append a vendor-specific IE directly to a PFCP message's top-level IE list. -/
def addVendorIeDirect (msg : StructuredMessage) (vendorIe : NestedIE) : StructuredMessage :=
  { msg with ies := msg.ies ++ [vendorIe] }

/-- Embed a vendor-specific IE inside a grouped IE's children list. Leaf IEs are
returned unchanged. -/
def embedVendorIeInGroup (target : NestedIE) (vendorIe : NestedIE) : NestedIE :=
  match target with
  | .group k e children => .group k e (children ++ [vendorIe])
  | .leaf k e content => .leaf k e content

theorem canIncludeVendorIe_any_message_type (msg : StructuredMessage) (mt' : Nat)
    (vendorIe : NestedIE) :
    canIncludeVendorIe { msg with header := { msg.header with messageType := mt' } } vendorIe =
      canIncludeVendorIe msg vendorIe := rfl

theorem addVendorIeDirect_contains (msg : StructuredMessage) (vendorIe : NestedIE) :
    vendorIe ∈ (addVendorIeDirect msg vendorIe).ies := by
  simp [addVendorIeDirect]

theorem embedVendorIeInGroup_contains (k : Nat) (e : Option Nat) (cs : List NestedIE)
    (vendorIe : NestedIE) :
    match embedVendorIeInGroup (.group k e cs) vendorIe with
    | .group _ _ children => vendorIe ∈ children
    | .leaf _ _ _ => False := by
  simp [embedVendorIeInGroup]

/-! ## Clause 8.1.2: General Rules for Information Element Types -/

/-- Classification of an IE length specification in Table 8.1.2-1. -/
inductive IeLengthKind where
  /-- Fixed set of fields and fixed number of octets. -/
  | fixed (octets : Nat)
  /-- Fixed set of fields with a variable number of octets. -/
  | variable
  /-- Extendable set of fields with a minimum number of fixed octets. -/
  | extendable (minFixedOctets : Nat)
  deriving DecidableEq, Repr

/-- Metadata entry describing one IE slot in a message or grouped IE definition. -/
structure IeSpec where
  /-- IE type value. -/
  ieType : Nat
  /-- Length classification from Table 8.1.2-1. -/
  lengthKind : IeLengthKind
  /-- Presence class (reusing `FiveGLean.TS29244.Presence`). -/
  presence : Presence
  deriving DecidableEq, Repr

/-- Minimum number of fixed octets specified in column 4 of Table 8.1.2-1
(`none` when "Not Applicable", i.e. variable-length or grouped IEs). -/
def minimumFixedOctets : IeLengthKind → Option Nat
  | .fixed n => some n
  | .variable => none
  | .extendable n => some n

/-- Check that a non-null IE content length satisfies its `IeLengthKind`. -/
def checkContentLength (k : IeLengthKind) (contentLen : Nat) : Bool :=
  match k with
  | .fixed n => contentLen == n
  | .variable => true
  | .extendable n => n ≤ contentLen

/-- Predicate testing whether an IE has a null length (zero content octets). -/
def isNullLength (ie : IE) : Bool := ie.content.isEmpty

/-- Validate an IE's content length against its Table 8.1.2-1 length kind.
Any IE (fixed, variable or extendable) may carry a null length (clause 5.6.3),
which is never considered an error by the receiver. -/
@[req "REQ-29244-8.1.2-006" "REQ-29244-8.1.2-007"]
def checkIeLength (k : IeLengthKind) (ie : IE) : Bool :=
  isNullLength ie || checkContentLength k ie.content.length

theorem checkIeLength_null_always_ok (k : IeLengthKind) (ie : IE)
    (hnull : ie.content = []) : checkIeLength k ie = true := by
  simp [checkIeLength, isNullLength, hnull]

theorem checkContentLength_fixed_iff (n len : Nat) :
    checkContentLength (.fixed n) len = true ↔ len = n := by
  simp [checkContentLength]

theorem checkContentLength_extendable_iff (n len : Nat) :
    checkContentLength (.extendable n) len = true ↔ n ≤ len := by
  simp [checkContentLength]

/-- Retain only the octets known to a legacy receiver, ignoring trailing
unknown extension octets on an extendable IE (clause 8.1.2). -/
@[req "REQ-29244-8.1.2-004"]
def stripUnknownOctets (knownLen : Nat) (content : List UInt8) : List UInt8 :=
  content.take knownLen

theorem stripUnknownOctets_ignores_extension (known ext : List UInt8) :
    stripUnknownOctets known.length (known ++ ext) = known := by
  simp [stripUnknownOctets]

/-- A PFCP message represented as a header plus a list of TLV-encoded IEs. -/
structure PfcpTlvMessage where
  header : Header
  ies : List IE
  deriving DecidableEq, Repr

/-- Convert a multi-IE PFCP message into a wire `RawMessage` by encoding all
IEs in TLV format back to back (clause 8.1.2). -/
@[req "REQ-29244-8.1.2-001" "REQ-29244-8.1.2-002"]
def PfcpTlvMessage.toRawMessage (m : PfcpTlvMessage) : RawMessage :=
  { header := m.header, body := encodeIEs m.ies }

/-- Well-formedness of a `PfcpTlvMessage` for round-trip TLV coding. -/
def PfcpTlvMessage.wf (m : PfcpTlvMessage) : Prop :=
  m.toRawMessage.wf ∧ ∀ ie ∈ m.ies, ie.wf

/-- Encode a multi-IE PFCP message into wire bytes (header + concatenated TLVs). -/
def PfcpTlvMessage.encode (m : PfcpTlvMessage) : List UInt8 :=
  m.toRawMessage.encode

/-- Decode a multi-IE PFCP message from wire bytes by parsing the header and
decoding its body as a sequence of TLV IEs. -/
def decodePfcpTlvMessage (bs : List UInt8) : Option (PfcpTlvMessage × List UInt8) := do
  let (raw, rest) ← decodeRawMessage bs
  let ies ← decodeIEs raw.body
  pure ({ header := raw.header, ies := ies }, rest)

/-- Round-trip theorem for multi-IE TLV PFCP messages. -/
theorem decodePfcpTlvMessage_encode (m : PfcpTlvMessage) (rest : List UInt8) (hw : m.wf) :
    decodePfcpTlvMessage (m.encode ++ rest) = some (m, rest) := by
  obtain ⟨hraw, hies⟩ := hw
  unfold decodePfcpTlvMessage PfcpTlvMessage.encode
  rw [decodeRawMessage_encode m.toRawMessage rest hraw]
  simp only [Option.bind_eq_bind, Option.bind_some, PfcpTlvMessage.toRawMessage]
  rw [decodeIEs_encodeIEs m.ies hies]
  simp

/-! ### Receiver handling of unknown and unrecognized vendor-specific IEs -/

/-- Outcome of classifying a single received IE against the receiver's known
3GPP and vendor-specific IE sets. -/
inductive IeDisposition where
  | accepted (ie : IE)
  | ignoredUnknownOptional (ieType : Nat)
  deriving DecidableEq, Repr

/-- Receiver configuration defining recognized 3GPP IE types and vendor-specific
`(ieType, enterpriseId)` pairs. -/
structure UnknownIePolicy where
  /-- Whether vendor-specific enhancements are enabled in this network. -/
  vendorEnhancements : Bool := true
  /-- Recognized 3GPP IE type values. -/
  known3gppTypes : List Nat
  /-- Recognized vendor-specific `(ieType, enterpriseId)` pairs. -/
  knownVendorTypes : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Classify a received IE: recognized 3GPP and (when vendor enhancements are
enabled) recognized vendor-specific IEs are accepted; unrecognized
vendor-specific IEs and unknown 3GPP IEs are handled as unknown optional IEs
and ignored (clause 5.9). -/
@[req "REQ-29244-5.9-003"]
def classifyReceivedIe (pol : UnknownIePolicy) (ie : IE) : IeDisposition :=
  if isVendorType ie.kind then
    if pol.vendorEnhancements then
      match ie.enterprise with
      | some eid =>
        if pol.knownVendorTypes.contains (ie.kind, eid) then .accepted ie
        else .ignoredUnknownOptional ie.kind
      | none => .ignoredUnknownOptional ie.kind
    else
      .ignoredUnknownOptional ie.kind
  else
    if pol.known3gppTypes.contains ie.kind then .accepted ie
    else .ignoredUnknownOptional ie.kind

/-- Filter a received IE list, keeping only accepted IEs and silently ignoring
unknown optional and unrecognized vendor-specific IEs. -/
def processReceivedIEs (pol : UnknownIePolicy) (ies : List IE) : List IE :=
  ies.filterMap fun ie =>
    match classifyReceivedIe pol ie with
    | .accepted a => some a
    | .ignoredUnknownOptional _ => none

theorem unrecognized_vendor_ie_ignored (pol : UnknownIePolicy) (ie : IE)
    (hv : isVendorType ie.kind = true)
    (hunk : ∀ eid, ie.enterprise = some eid → pol.knownVendorTypes.contains (ie.kind, eid) = false) :
    classifyReceivedIe pol ie = .ignoredUnknownOptional ie.kind := by
  unfold classifyReceivedIe
  simp only [hv, ↓reduceIte]
  cases pol.vendorEnhancements with
  | false => rfl
  | true =>
    cases he : ie.enterprise with
    | none => rfl
    | some eid =>
      simp only [hunk eid he, Bool.false_eq_true, ↓reduceIte]

theorem unknown_3gpp_ie_ignored (pol : UnknownIePolicy) (ie : IE)
    (h3 : isVendorType ie.kind = false)
    (hunk : pol.known3gppTypes.contains ie.kind = false) :
    classifyReceivedIe pol ie = .ignoredUnknownOptional ie.kind := by
  have hnotmem : ie.kind ∉ pol.known3gppTypes := by
    simpa [List.contains_eq_mem] using hunk
  simp [classifyReceivedIe, h3, hnotmem]

theorem processReceivedIEs_ignores_unknown (pol : UnknownIePolicy)
    (before after : List IE) (u : IE)
    (hign : classifyReceivedIe pol u = .ignoredUnknownOptional u.kind) :
    processReceivedIEs pol (before ++ u :: after) = processReceivedIEs pol (before ++ after) := by
  simp [processReceivedIEs, List.filterMap_append, hign]

/-! ### IE ordering (recommended vs arbitrary receipt order) -/

/-- Position of `t` in a table order list, if present. -/
def indexOfType : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, t => if x == t then some 0 else (indexOfType xs t).map (· + 1)

/-- Check that all known IEs appear in non-decreasing order according to the
definition table order (clause 8.1.2 recommendation for troubleshooting). -/
@[req "REQ-29244-8.1.2-008"]
def isInOrder (schemaOrder : List Nat) (ies : List IE) : Bool :=
  let positions := ies.filterMap fun ie => indexOfType schemaOrder ie.kind
  let rec go : List Nat → Bool
    | [] => true
    | [_] => true
    | a :: b :: rest => (a ≤ b) && go (b :: rest)
  go positions

/-- Test whether at least one IE with type `t` is present in `ies`. -/
def hasIeType (ies : List IE) (t : Nat) : Bool :=
  ies.any (·.kind == t)

/-- Receiver-side presence verification that accepts IEs in any order, checking
every `IeSpec` against the full IE list rather than expecting table order. -/
def checkMissingSpecs (specs : List IeSpec) (ies : List IE)
    (hasSufficientInfo : Bool := true) (conditionMet : Nat → Bool := fun _ => false) :
    List PresenceOutcome :=
  specs.map fun spec =>
    checkPresence spec.ieType spec.presence hasSufficientInfo
      (conditionMet spec.ieType) (hasIeType ies spec.ieType)

/-- The presence verification gives the same result whatever the order of the received IEs. -/
theorem checkMissingSpecs_any_order (specs : List IeSpec) (ies ies' : List IE) (b : Bool)
    (c : Nat → Bool) (h : ∀ x, x ∈ ies ↔ x ∈ ies') :
    checkMissingSpecs specs ies b c = checkMissingSpecs specs ies' b c := by
  unfold checkMissingSpecs
  refine List.map_congr_left fun spec _ => ?_
  have : hasIeType ies spec.ieType = hasIeType ies' spec.ieType := by
    rw [Bool.eq_iff_iff]
    simp only [hasIeType, List.any_eq_true, h]
  rw [this]

/-- A receiver handles the IEs of a message in any order: a reordered message decodes and
gives the same presence verification result. -/
@[req "REQ-29244-8.1.2-009"]
theorem reordered_ies_handled (specs : List IeSpec) (ies ies' : List IE) (hp : ies'.Perm ies)
    (hw : ∀ ie ∈ ies, ie.wf) (b : Bool) (c : Nat → Bool) :
    decodeIEs (encodeIEs ies') = some ies' ∧
      checkMissingSpecs specs ies' b c = checkMissingSpecs specs ies b c :=
  ⟨decodeIEs_encodeIEs ies' fun ie h => hw ie (hp.mem_iff.1 h),
    checkMissingSpecs_any_order specs ies' ies b c fun _ => hp.mem_iff⟩

theorem hasIeType_perm {ies₁ ies₂ : List IE} (hp : ies₁.Perm ies₂) (t : Nat) :
    hasIeType ies₁ t = hasIeType ies₂ t := by
  unfold hasIeType
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [List.any_cons, ih]
  | swap x y l => simp [List.any_cons, Bool.or_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Presence verification is invariant under arbitrary reordering of IEs. -/
theorem checkMissingSpecs_perm (specs : List IeSpec) {ies₁ ies₂ : List IE}
    (hp : ies₁.Perm ies₂) (hasSufficientInfo : Bool) (conditionMet : Nat → Bool) :
    checkMissingSpecs specs ies₁ hasSufficientInfo conditionMet =
      checkMissingSpecs specs ies₂ hasSufficientInfo conditionMet := by
  unfold checkMissingSpecs
  refine List.map_congr_left ?_
  intro spec _
  rw [hasIeType_perm hp spec.ieType]

theorem collectByType_length_perm {ies₁ ies₂ : List IE} (hp : ies₁.Perm ies₂) (t : Nat) :
    (collectByType ies₁ t).length = (collectByType ies₂ t).length := by
  unfold collectByType
  exact (hp.filter _).length_eq

/-! ### Spare bits (transmitted as 0, ignored on receipt) -/

/-- Specification of a spare bit field inside an IE octet using 3GPP bit
numbering (`1 ≤ loBit`, bit 1 = LSB, bit 8 = MSB). -/
structure SpareMask where
  /-- Zero-based octet index inside the IE content. -/
  octetIndex : Nat
  /-- Lowest bit of the spare field (3GPP numbering, 1..8). -/
  loBit : Nat
  /-- Width of the spare field in bits. -/
  bitLen : Nat
  deriving DecidableEq, Repr

/-- Bit mask selecting the bits `[loBit, loBit + bitLen - 1]` inside one octet. -/
def spareBitMask (loBit bitLen : Nat) : Nat :=
  ((2 ^ bitLen - 1) * 2 ^ (loBit - 1)) % 256

/-- Clear the specified spare bit field of an octet to `0`. -/
def clearSpareByte (loBit bitLen : Nat) (b : UInt8) : UInt8 :=
  Bytes.octet (b.toNat &&& (255 - spareBitMask loBit bitLen))

/-- Apply a single `SpareMask` to a byte string, leaving other octets untouched. -/
def applySpareMask (m : SpareMask) (bs : List UInt8) : List UInt8 :=
  bs.mapIdx fun i b => if i == m.octetIndex then clearSpareByte m.loBit m.bitLen b else b

/-- Zero out all designated spare bit fields before transmitting an IE. -/
def clearSpareBits (masks : List SpareMask) (bs : List UInt8) : List UInt8 :=
  masks.foldl (fun acc m => applySpareMask m acc) bs

/-- Check whether every designated spare bit field in `bs` is set to `0`. -/
def spareBitsAreZero (masks : List SpareMask) (bs : List UInt8) : Bool :=
  masks.all fun m =>
    match bs[m.octetIndex]? with
    | some b => Bytes.field b m.loBit m.bitLen == 0
    | none => true

/-- Normalize a received IE content buffer by clearing all spare bits so the
receiver never evaluates them (allowing future protocol extensions). -/
def evalIgnoringSpare (masks : List SpareMask) (bs : List UInt8) : List UInt8 :=
  clearSpareBits masks bs

private theorem testBit_allOnes_sub :
    ∀ (n x k : Nat), x < 2 ^ n → k < n → (2 ^ n - 1 - x).testBit k = !x.testBit k
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, x, 0, hx, _ => by
    simp only [Nat.testBit_zero]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    by_cases hodd : x % 2 = 1
    · have h0 : (2 ^ (n + 1) - 1 - x) % 2 = 0 := by omega
      simp [hodd, h0]
    · have h1 : (2 ^ (n + 1) - 1 - x) % 2 = 1 := by omega
      simp [hodd, h1]
  | n + 1, x, k + 1, hx, hk => by
    simp only [Nat.testBit_succ]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    have hdiv : (2 ^ (n + 1) - 1 - x) / 2 = 2 ^ n - 1 - x / 2 := by omega
    rw [hdiv]
    exact testBit_allOnes_sub n (x / 2) k (by omega) (by omega)

theorem clearSpareByte_clears_field (lo len : Nat) (b : UInt8)
    (hlo : 1 ≤ lo) (hhi : lo + len - 1 ≤ 8) :
    Bytes.field (clearSpareByte lo len b) lo len = 0 := by
  have hbound : spareBitMask lo len < 2 ^ 8 := Nat.mod_lt _ (by decide)
  have hand_lt : b.toNat &&& (255 - spareBitMask lo len) < 256 := by
    have := b.toNat_lt
    exact Nat.lt_of_le_of_lt Nat.and_le_left this
  unfold Bytes.field clearSpareByte
  rw [Bytes.toNat_octet hand_lt]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.zero_testBit]
  by_cases hk : k < len
  · have hmod : ((b.toNat &&& (255 - spareBitMask lo len)) / 2 ^ (lo - 1) % 2 ^ len).testBit k =
        ((b.toNat &&& (255 - spareBitMask lo len)) / 2 ^ (lo - 1)).testBit k := by
      simp [Nat.testBit_mod_two_pow, hk]
    rw [hmod, Nat.testBit_div_two_pow, Nat.testBit_and]
    have hbit_lt : lo - 1 + k < 8 := by omega
    have hmask_bit : (spareBitMask lo len).testBit (lo - 1 + k) = true := by
      unfold spareBitMask
      rw [show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow]
      have hsub : lo - 1 + k - (lo - 1) = k := by omega
      have hle : lo - 1 ≤ lo - 1 + k := by omega
      have hpow_bit : ((2 ^ len - 1) * 2 ^ (lo - 1)).testBit (lo - 1 + k) =
          (2 ^ len - 1).testBit k := by
        rw [Nat.testBit_mul_two_pow, decide_eq_true hle, hsub]
        simp
      rw [hpow_bit, Nat.testBit_two_pow_sub_one]
      simp [hbit_lt, hk]
    have hinv_bit : (255 - spareBitMask lo len).testBit (lo - 1 + k) = false := by
      rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl,
          testBit_allOnes_sub 8 (spareBitMask lo len) (lo - 1 + k) hbound hbit_lt, hmask_bit]
      rfl
    rw [Nat.add_comm k (lo - 1), hinv_bit]
    simp
  · simp [Nat.testBit_mod_two_pow, hk]

theorem clearSpareByte_idempotent (lo len : Nat) (b : UInt8) :
    clearSpareByte lo len (clearSpareByte lo len b) = clearSpareByte lo len b := by
  have hand_lt : b.toNat &&& (255 - spareBitMask lo len) < 256 :=
    Nat.lt_of_le_of_lt Nat.and_le_left b.toNat_lt
  unfold clearSpareByte
  rw [Bytes.toNat_octet hand_lt, Nat.and_assoc, Nat.and_self]

theorem clearSpareByte_preserves_non_spare (lo len : Nat) (b₁ b₂ : UInt8)
    (hagree : ∀ k, k < 8 → (spareBitMask lo len).testBit k = false →
      b₁.toNat.testBit k = b₂.toNat.testBit k) :
    clearSpareByte lo len b₁ = clearSpareByte lo len b₂ := by
  apply UInt8.toNat_inj.mp
  have h1 : b₁.toNat &&& (255 - spareBitMask lo len) < 256 :=
    Nat.lt_of_le_of_lt Nat.and_le_left b₁.toNat_lt
  have h2 : b₂.toNat &&& (255 - spareBitMask lo len) < 256 :=
    Nat.lt_of_le_of_lt Nat.and_le_left b₂.toNat_lt
  unfold clearSpareByte
  rw [Bytes.toNat_octet h1, Bytes.toNat_octet h2]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hk : k < 8
  · by_cases hm : (spareBitMask lo len).testBit k = true
    · have hbound : spareBitMask lo len < 2 ^ 8 := Nat.mod_lt _ (by decide)
      have hinv : (255 - spareBitMask lo len).testBit k = false := by
        rw [show (255 : Nat) = 2 ^ 8 - 1 by rfl,
            testBit_allOnes_sub 8 (spareBitMask lo len) k hbound hk, hm]
        rfl
      simp [hinv]
    · have hf : (spareBitMask lo len).testBit k = false := by
        cases h : (spareBitMask lo len).testBit k <;> simp_all
      rw [hagree k hk hf]
  · have hlt255 : 255 - spareBitMask lo len < 2 ^ 8 := by omega
    have hzero : (255 - spareBitMask lo len).testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt255 (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hzero]

theorem applySpareMask_preserves_length (m : SpareMask) (bs : List UInt8) :
    (applySpareMask m bs).length = bs.length := by
  simp [applySpareMask]

theorem clearSpareBits_preserves_length (masks : List SpareMask) (bs : List UInt8) :
    (clearSpareBits masks bs).length = bs.length := by
  induction masks generalizing bs with
  | nil => rfl
  | cons m rest ih =>
    simp only [clearSpareBits, List.foldl_cons] at ih ⊢
    rw [ih, applySpareMask_preserves_length]

private theorem field_clearSpareByte_zero_of_zero (lo len lo' len' : Nat) (b : UInt8)
    (hzero : Bytes.field b lo' len' = 0) :
    Bytes.field (clearSpareByte lo len b) lo' len' = 0 := by
  have hand_lt : b.toNat &&& (255 - spareBitMask lo len) < 256 :=
    Nat.lt_of_le_of_lt Nat.and_le_left b.toNat_lt
  unfold Bytes.field at hzero ⊢
  unfold clearSpareByte
  rw [Bytes.toNat_octet hand_lt]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.zero_testBit]
  by_cases hk : k < len'
  · have hb0 : b.toNat.testBit (k + (lo' - 1)) = false := by
      have ht := congrArg (fun x => x.testBit k) hzero
      simp only [Nat.zero_testBit, Nat.testBit_mod_two_pow, hk, decide_true,
        Bool.true_and, Nat.testBit_div_two_pow] at ht
      exact ht
    simp [Nat.testBit_mod_two_pow, hk, Nat.testBit_div_two_pow, Nat.testBit_and, hb0]
  · simp [Nat.testBit_mod_two_pow, hk]

private theorem spareBitsAreZero_apply_preserves (m m' : SpareMask) (bs : List UInt8)
    (h : spareBitsAreZero [m'] bs = true) :
    spareBitsAreZero [m'] (applySpareMask m bs) = true := by
  simp only [spareBitsAreZero, List.all_cons, List.all_nil, Bool.and_true] at h ⊢
  simp only [applySpareMask, List.getElem?_mapIdx]
  cases hget : bs[m'.octetIndex]? with
  | none => rfl
  | some b =>
    simp only [hget, Option.map_some, beq_iff_eq] at h ⊢
    by_cases heq : m'.octetIndex = m.octetIndex
    · simp only [heq, ↓reduceIte]
      exact field_clearSpareByte_zero_of_zero m.loBit m.bitLen m'.loBit m'.bitLen b h
    · simp only [heq, ↓reduceIte]
      exact h

private theorem spareBitsAreZero_apply_self (m : SpareMask) (bs : List UInt8)
    (hlo : 1 ≤ m.loBit) (hhi : m.loBit + m.bitLen - 1 ≤ 8) :
    spareBitsAreZero [m] (applySpareMask m bs) = true := by
  simp only [spareBitsAreZero, List.all_cons, List.all_nil, Bool.and_true,
    applySpareMask, List.getElem?_mapIdx]
  cases bs[m.octetIndex]? with
  | none => rfl
  | some b =>
    simp only [Option.map_some, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    exact clearSpareByte_clears_field m.loBit m.bitLen b hlo hhi

/-- Clearing all designated spare bit masks guarantees every valid spare bit
field is zero on transmission (clause 8.1.2). -/
theorem spareBitsAreZero_clearSpareBits (masks : List SpareMask) (bs : List UInt8)
    (hvalid : ∀ m ∈ masks, 1 ≤ m.loBit ∧ m.loBit + m.bitLen - 1 ≤ 8) :
    spareBitsAreZero masks (clearSpareBits masks bs) = true := by
  have aux : ∀ (ms : List SpareMask) (acc : List UInt8),
      (∀ m ∈ ms, 1 ≤ m.loBit ∧ m.loBit + m.bitLen - 1 ≤ 8) →
      ∀ m ∈ ms, spareBitsAreZero [m] (ms.foldl (fun a x => applySpareMask x a) acc) = true := by
    intro ms
    induction ms with
    | nil => intro _ _ _ hm; cases hm
    | cons hd tl ih =>
      intro acc hval m hm
      simp only [List.foldl_cons]
      have htl_val : ∀ x ∈ tl, 1 ≤ x.loBit ∧ x.loBit + x.bitLen - 1 ≤ 8 :=
        fun x hx => hval x (List.mem_cons_of_mem _ hx)
      cases hm with
      | head =>
        have hhd := hval hd (List.mem_cons_self ..)
        have hstep := spareBitsAreZero_apply_self hd acc hhd.1 hhd.2
        have hpres : ∀ (ls : List SpareMask) (a : List UInt8),
            spareBitsAreZero [hd] a = true →
            spareBitsAreZero [hd] (ls.foldl (fun x y => applySpareMask y x) a) = true := by
          intro ls
          induction ls with
          | nil => intro a ha; exact ha
          | cons l ls ihl =>
            intro a ha
            exact ihl _ (spareBitsAreZero_apply_preserves l hd a ha)
        exact hpres tl _ hstep
      | tail _ hmem =>
        exact ih (applySpareMask hd acc) htl_val m hmem
  unfold clearSpareBits spareBitsAreZero
  rw [List.all_eq_true]
  intro m hm
  have h := aux masks bs hvalid m hm
  simpa [spareBitsAreZero] using h

end FiveGLean.TS29244.IeGeneral
