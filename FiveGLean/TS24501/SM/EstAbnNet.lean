/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.SM.Core
import FiveGLean.TS24501.IE.SmE

/-!
# TS 24.501 clauses 6.4.1.4.1 (SMF side) and 6.4.1.7: PDU session establishment not accepted
by the network, SMF side

The SMF builds a PDU SESSION ESTABLISHMENT REJECT when the connectivity to the requested
DN is rejected. This module models

* the request context the SMF looks at (`ReqCtx`) and the 5GSM causes the specification
  mandates for it (`mandated`, rules in the order of the clause);
* the choice among simultaneously mandated causes, which the specification leaves open
  (`Policy`), and the optional causes (#39 or another cause on a mode change);
* the rules for the optional IEs of the reject message: Back-off timer value
  (`backoffForbidden`, `backoffRecommended`) and Re-attempt indicator
  (`reattemptMayInclude`, `reattemptWithoutBackoffMayInclude`);
* the abnormal cases of the SMF (clause 6.4.1.7): `abnormal`.

UE side: `EstAbnUe.lean`. Theorems: `EstAbnProofs.lean`. Tests: `EstAbnTests.lean`.
-/

namespace FiveGLean.TS24501.SM.EstAbn

open FiveGLean.Core FiveGLean.TS24501.IE.Sm FiveGLean.Spec

/-! ## 5GSM causes used by the clause -/

/-- The 5GSM cause with the given number. -/
def cause (n : Nat) : Cause5GSM := ⟨n.toUInt8⟩

/-- Number of a cause. -/
def _root_.FiveGLean.TS24501.IE.Sm.Cause5GSM.num (c : Cause5GSM) : Nat := c.value.toNat

/-- The causes for which the network does not provide a back-off timer or a re-attempt
indicator in the sense of the list of the Re-attempt indicator paragraph. -/
def noReattemptCauses : List Nat := [26, 28, 46, 50, 51, 54, 57, 58, 61, 67, 68, 69]

/-- The causes #50, #51, #57, #58 and #61: "PDU session type X only allowed". -/
def typeOnlyCauses : List Nat := [50, 51, 57, 58, 61]

/-- The causes excluded from the high priority access rule of the clause. -/
def highPrioExempt : List Nat := [26, 28, 39, 46, 50, 51, 54, 57, 58, 61, 67, 68, 69, 86, 33]

/-- The causes the clause lists as typical (informative list; "typically indicates"). -/
def typicalCauses : List Nat :=
  [8, 26, 27, 28, 29, 31, 32, 33, 35, 38, 39, 46, 50, 51, 54, 57, 58, 61, 67, 68, 69, 70, 82, 86]
    ++ List.range' 95 17

/-! ## The request, as the SMF sees it -/

/-- The request type of the PDU SESSION ESTABLISHMENT REQUEST (clause 9.11.3.47). -/
inductive ReqType where
  | initialRequest | existingPduSession | initialEmergency | existingEmergency
  | modificationRequest
  deriving DecidableEq, Repr

/-- Is the request an emergency one? -/
def ReqType.isEmergency : ReqType → Bool
  | .initialEmergency | .existingEmergency => true
  | _ => false

/-- The result of a DN authentication that completed unsuccessfully. -/
inductive DnAuthFailure where
  /-- No DN authentication failure. -/
  | none
  /-- PDU session authentication and authorization failed, with the EAP-failure message the DN
  provided. -/
  | pduAa (eapFailure : Bytes)
  /-- Service-level authentication and authorization failed, with the service-level-AA response
  the DN provided. -/
  | serviceAa (response : Bytes)
  deriving DecidableEq, Repr

/-- What the SMF knows about the request and about the subscription, its configuration and the
other network functions. Everything is a decision input; none is computed by the model. -/
structure ReqCtx where
  /-- The PDU session type of the request, if the IE is present. -/
  reqType : Option PduSessionType := none
  /-- The PDU session types supported for the requested DNN by the subscription and by the SMF
  configuration, both taken together. -/
  supported : List PduSessionType := [.ipv4, .ipv6, .ipv4v6]
  /-- The SSC mode of the request, if present. -/
  ssc : Option SscMode := none
  /-- The SSC modes supported by the subscription and the SMF configuration. -/
  sscAllowed : List SscMode := [.mode1, .mode2, .mode3]
  /-- The request is to establish an MA PDU session. -/
  isMa : Bool := false
  /-- An MA PDU session is allowed by the operator policy and the subscription. -/
  maAllowed : Bool := true
  /-- The SMF configuration supports the type "Unstructured" for an MA PDU session. -/
  smfSupportsUnstructuredMa : Bool := false
  /-- The request is identified to be for C2 communication. -/
  c2 : Bool := false
  /-- The Service-level-AA container carries the service-level device ID set to the CAA-level
  UAV ID. -/
  hasCaaId : Bool := false
  /-- The Service-level-AA container carries a service-level-AA payload and its type. -/
  hasAaPayload : Bool := false
  /-- The UAS-NF informs the SMF that the UAS service is not allowed. -/
  uasNfDenies : Bool := false
  /-- The SMF determines that the UUAA-SM procedure needs to be performed (subscription and
  operator policy). -/
  uuaaNeeded : Bool := false
  /-- Access is 3GPP access. -/
  access3gpp : Bool := true
  /-- The operator configuration requires user-plane integrity protection for the PDU session. -/
  upIntegrityRequired : Bool := false
  /-- The maximum data rate per UE for user-plane integrity protection that the UE supports for
  uplink meets the operator requirement. -/
  upRateUplinkSufficient : Bool := true
  /-- The same for downlink. -/
  upRateDownlinkSufficient : Bool := true
  /-- The request is for an LADN. -/
  ladn : Bool := false
  /-- The UE is inside the LADN service area. -/
  insideLadnArea : Bool := true
  /-- A DN authentication of the UE completed unsuccessfully. -/
  dnAuthFailure : DnAuthFailure := .none
  /-- Request type "existing PDU session" and the SMF determines, from local policy and
  subscription, that the UE moved between NB-N1, NB-S1, WB-S1 and WB-N1 tracking areas in one of
  the three listed ways. -/
  modeMoved : Bool := false
  /-- Resources are unavailable in the UPF. -/
  upfResourcesUnavailable : Bool := false
  /-- The request type. -/
  requestType : ReqType := .initialRequest
  /-- The UE is configured for high priority access in the selected PLMN or SNPN. -/
  highPriority : Bool := false
  deriving Repr

/-- Is a PDU session type supported? -/
def ReqCtx.supports (c : ReqCtx) (t : PduSessionType) : Bool := decide (t ∈ c.supported)

/-! ## The causes mandated by the clause -/

/-- Does the context mandate the cause #28 "unknown PDU session type"? -/
def mandates28 (c : ReqCtx) : Bool :=
  match c.reqType with
  | some .ipv6 => !c.supports .ipv4 && !c.supports .ipv6
  | some .ipv4 => !c.supports .ipv4 && !c.supports .ipv6
  | some .ipv4v6 => !c.supports .ipv4v6 && !c.supports .ipv4 && !c.supports .ipv6
  | some .unstructured =>
    !c.supports .unstructured || (c.isMa && !c.smfSupportsUnstructuredMa)
  | some .ethernet => !c.supports .ethernet
  | _ => false

/-- Does the context mandate #50 "PDU session type IPv4 only allowed"? The request is IPv6 and the
DNN is limited to IPv4 only. -/
def mandates50 (c : ReqCtx) : Bool :=
  c.reqType == some .ipv6 && c.supports .ipv4 && !c.supports .ipv6

/-- Does the context mandate #51 "PDU session type IPv6 only allowed"? -/
def mandates51 (c : ReqCtx) : Bool :=
  c.reqType == some .ipv4 && c.supports .ipv6 && !c.supports .ipv4

/-- Does the context mandate #68 "not supported SSC mode"? Mandated only when the SMF decides to
reject, which `rejectDecided` models. -/
def mandates68 (c : ReqCtx) : Bool :=
  match c.ssc with
  | some m => !decide (m ∈ c.sscAllowed)
  | none => false

/-- Does the context mandate #33 "requested service option not subscribed" (MA PDU session not
allowed)? -/
def mandates33 (c : ReqCtx) : Bool := c.isMa && !c.maAllowed

/-- Does the context mandate #86 "UAS services not allowed"? -/
def mandates86 (c : ReqCtx) : Bool :=
  (c.c2 && (!c.hasCaaId || !c.hasAaPayload || c.uasNfDenies)) || (c.uuaaNeeded && !c.hasCaaId)

/-- Does the context mandate #82 "maximum data rate per UE for user-plane integrity protection is
too low"? -/
def mandates82 (c : ReqCtx) : Bool :=
  c.access3gpp && c.upIntegrityRequired &&
    (!c.upRateUplinkSufficient || !c.upRateDownlinkSufficient)

/-- Does the context mandate #46 "out of LADN service area"? -/
def mandates46 (c : ReqCtx) : Bool := c.ladn && !c.insideLadnArea

/-- Does the context mandate #29 "user authentication or authorization failed"? -/
def mandates29 (c : ReqCtx) : Bool := c.dnAuthFailure != .none

/-- Does the context mandate #26 "insufficient resources"? -/
def mandates26 (c : ReqCtx) : Bool := c.upfResourcesUnavailable

/-- The causes the clause mandates (shall) for a request context, in the order of the clause.
The clause does not say which one applies when several hold (AMB 24501-SM-EstAbn-1); `Policy`
selects one. -/
def mandated (c : ReqCtx) : List Cause5GSM :=
  (if mandates50 c then [cause 50] else []) ++
  (if mandates28 c then [cause 28] else []) ++
  (if mandates51 c then [cause 51] else []) ++
  (if mandates68 c then [cause 68] else []) ++
  (if mandates33 c then [cause 33] else []) ++
  (if mandates86 c then [cause 86] else []) ++
  (if mandates82 c then [cause 82] else []) ++
  (if mandates46 c then [cause 46] else []) ++
  (if mandates29 c then [cause 29] else []) ++
  (if mandates26 c then [cause 26] else [])

/-- A selection policy: how the SMF picks the cause among several mandated ones. The result is
always one of the candidates (`pick_mem`). The specification leaves the choice open. -/
structure Policy where
  pick : List Cause5GSM → Option Cause5GSM
  pick_mem : ∀ l c, pick l = some c → c ∈ l
  pick_some : ∀ l, l ≠ [] → (pick l).isSome

/-- Pick the first candidate. -/
def Policy.first : Policy where
  pick := List.head?
  pick_mem := by
    intro l c h
    cases l with
    | nil => simp at h
    | cons a t => simp at h; simp [h]
  pick_some := by
    intro l h
    cases l with
    | nil => exact absurd rfl h
    | cons a t => rfl

/-- Pick the last candidate. -/
def Policy.last : Policy where
  pick := List.getLast?
  pick_mem := by
    intro l c h
    exact List.mem_of_getLast? h
  pick_some := by
    intro l h
    cases hl : l.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hl) h
    | some _ => rfl

/-! ## The Back-off timer value and Re-attempt indicator rules -/

/-- The value of a Back-off timer value IE: zero, deactivated, or a duration in seconds. -/
inductive BackoffValue where
  | zero | deactivated | seconds (n : Nat)
  deriving DecidableEq, Repr

/-- The network shall not include a Back-off timer value IE for #26, #67 and #69 when the UE is
configured for high priority access or the request type is an emergency one; and for any cause
outside the exempt list when the UE is configured for high priority access. -/
def backoffForbidden (cs : Cause5GSM) (highPriority : Bool) (rt : ReqType) : Bool :=
  (decide (cs.num ∈ [26, 67, 69]) && (highPriority || rt.isEmergency)) ||
  (!decide (cs.num ∈ highPrioExempt) && highPriority)

/-- For #29 the network should include a Back-off timer value IE. -/
def backoffRecommended (cs : Cause5GSM) : Bool := cs.num == 29

/-- The network may include a Back-off timer value IE, unless forbidden. -/
def backoffMayInclude (cs : Cause5GSM) (highPriority : Bool) (rt : ReqType) : Bool :=
  !backoffForbidden cs highPriority rt

/-- With a Back-off timer value IE, the network may include a Re-attempt indicator IE for the
causes outside the list of the clause. -/
def reattemptMayInclude (cs : Cause5GSM) (hasBackoff : Bool) : Bool :=
  hasBackoff && !decide (cs.num ∈ noReattemptCauses)

/-- For #50, #51, #57, #58 and #61, the network may include a Re-attempt indicator IE without a
Back-off timer value IE. -/
def reattemptWithoutBackoffMayInclude (cs : Cause5GSM) : Bool :=
  decide (cs.num ∈ typeOnlyCauses)

/-! ## The reject message -/

/-- The content of the PDU SESSION ESTABLISHMENT REJECT message modelled here. -/
structure Reject where
  cause : Cause5GSM
  backoff : Option BackoffValue := none
  reattempt : Option ReattemptIndicator := none
  /-- The Allowed SSC mode IE (set with #68). -/
  allowedSsc : Option (List SscMode) := none
  /-- The EAP message IE: the EAP-failure provided by the DN (set with #29, PDU session
  authentication and authorization). -/
  eapFailure : Option Bytes := none
  /-- The Service-level-AA container IE: the service-level-AA response provided by the DN (set
  with #29, service-level authentication and authorization). -/
  serviceAaResponse : Option Bytes := none
  deriving Repr, DecidableEq

/-- The optional content the SMF may add (all implementation choices): a back-off timer and a
re-attempt indicator. -/
structure Extras where
  backoff : Option BackoffValue := none
  reattempt : Option ReattemptIndicator := none
  deriving Repr

/-- Keep the extras the rules allow for the cause. -/
def Extras.filter (e : Extras) (cs : Cause5GSM) (hp : Bool) (rt : ReqType) : Extras :=
  let b := if backoffForbidden cs hp rt then none else e.backoff
  { backoff := b
    reattempt :=
      if reattemptMayInclude cs b.isSome || (b.isNone && reattemptWithoutBackoffMayInclude cs)
      then e.reattempt else none }

/-- Build the reject message for a chosen cause: the mandated companion IEs (Allowed SSC mode
with #68, EAP failure or service-level-AA response with #29) and the permitted extras. -/
@[req "REQ-24501-6.4.1.4.1-001" "REQ-24501-6.4.1.4.1-002"]
def build (c : ReqCtx) (cs : Cause5GSM) (e : Extras) : Reject :=
  let e' := e.filter cs c.highPriority c.requestType
  { cause := cs
    backoff := e'.backoff
    reattempt := e'.reattempt
    allowedSsc := if cs.num == 68 then some c.sscAllowed else none
    eapFailure := match c.dnAuthFailure with
      | .pduAa x => if cs.num == 29 then some x else none
      | _ => none
    serviceAaResponse := match c.dnAuthFailure with
      | .serviceAa x => if cs.num == 29 then some x else none
      | _ => none }

/-- The SMF's reaction to a request that the connectivity cannot serve: the reject message for
the cause the policy picks among the mandated ones (`none` when no rule applies, that is, when the
connectivity is not rejected for one of the listed reasons). -/
def reject (pol : Policy) (c : ReqCtx) (e : Extras) : Option Reject :=
  (pol.pick (mandated c)).map (fun cs => build c cs e)

/-! ## What the REJECT sent carries

The clause does not say which cause applies when several hold, so each statement below is for a
request where no other cause than the one of the sentence is mandated (`only`). -/

/-- When one cause only is mandated, the SMF rejects with it. -/
theorem reject_only (pol : Policy) (c : ReqCtx) (e : Extras) {x : Cause5GSM}
    (hm : x ∈ mandated c) (only : ∀ y ∈ mandated c, y = x) :
    reject pol c e = some (build c x e) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (pol.pick_some _ (List.ne_nil_of_mem hm))
  rw [only y (pol.pick_mem _ _ hy)] at hy
  simp [reject, hy]

/-- "IPv6" requested of a DNN limited to IPv4 only is rejected with #50, "IPv4" requested of a
DNN limited to IPv6 only with #51. -/
@[req "REQ-24501-6.4.1.4.1-003" "REQ-24501-6.4.1.4.1-005"]
theorem reject_typeLimited (pol : Policy) (c : ReqCtx) (e : Extras) :
    (c.reqType = some .ipv6 → c.supports .ipv4 = true → c.supports .ipv6 = false →
      (∀ y ∈ mandated c, y = cause 50) → ∃ r, reject pol c e = some r ∧ r.cause = cause 50) ∧
    (c.reqType = some .ipv4 → c.supports .ipv6 = true → c.supports .ipv4 = false →
      (∀ y ∈ mandated c, y = cause 51) → ∃ r, reject pol c e = some r ∧ r.cause = cause 51) := by
  refine ⟨fun h1 h2 h3 only => ?_, fun h1 h2 h3 only => ?_⟩
  · have hm : cause 50 ∈ mandated c := by simp [mandated, mandates50, h1, h2, h3]
    exact ⟨_, reject_only pol c e hm only, rfl⟩
  · have hm : cause 51 ∈ mandated c := by simp [mandated, mandates51, h1, h2, h3]
    exact ⟨_, reject_only pol c e hm only, rfl⟩

/-- A request for a PDU session type of which the DNN supports no usable variant is rejected with
#28 "unknown PDU session type": neither "IPv4" nor "IPv6" for an IP type ("IPv4v6" included, for
"IPv4v6"), or not the requested "Unstructured" or "Ethernet". -/
@[req "REQ-24501-6.4.1.4.1-004" "REQ-24501-6.4.1.4.1-006" "REQ-24501-6.4.1.4.1-007"
  "REQ-24501-6.4.1.4.1-008"]
theorem reject_typeUnknown (pol : Policy) (c : ReqCtx) (e : Extras)
    (h : (c.reqType = some .ipv6 ∧ c.supports .ipv4 = false ∧ c.supports .ipv6 = false) ∨
      (c.reqType = some .ipv4 ∧ c.supports .ipv4 = false ∧ c.supports .ipv6 = false) ∨
      (c.reqType = some .ipv4v6 ∧ c.supports .ipv4v6 = false ∧ c.supports .ipv4 = false ∧
        c.supports .ipv6 = false) ∨
      (c.reqType = some .unstructured ∧ c.supports .unstructured = false) ∨
      (c.reqType = some .ethernet ∧ c.supports .ethernet = false))
    (only : ∀ y ∈ mandated c, y = cause 28) :
    ∃ r, reject pol c e = some r ∧ r.cause = cause 28 := by
  have h28 : mandates28 c = true := by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [mandates28, h1, h2, h3]
    · simp [mandates28, h1, h2, h3]
    · simp [mandates28, h1, h2, h3, h4]
    · simp [mandates28, h1, h2]
    · simp [mandates28, h1, h2]
  have hm : cause 28 ∈ mandated c := by simp [mandated, h28]
  exact ⟨_, reject_only pol c e hm only, rfl⟩

/-- "Unstructured" requested for an MA PDU session that the SMF configuration does not support is
rejected with #28. -/
@[req "REQ-24501-6.4.1.4.1-009"]
theorem reject_maUnstructured (pol : Policy) (c : ReqCtx) (e : Extras) (h1 : c.isMa = true)
    (h2 : c.reqType = some .unstructured) (h3 : c.smfSupportsUnstructuredMa = false)
    (only : ∀ y ∈ mandated c, y = cause 28) :
    ∃ r, reject pol c e = some r ∧ r.cause = cause 28 := by
  have hm : cause 28 ∈ mandated c := by simp [mandated, mandates28, h1, h2, h3]
  exact ⟨_, reject_only pol c e hm only, rfl⟩

/-- An SSC mode the subscription and the SMF configuration do not support: the REJECT has #68 and
the allowed SSC modes. -/
@[req "REQ-24501-6.4.1.4.1-010"]
theorem reject_sscMode (pol : Policy) (c : ReqCtx) (e : Extras) {m : SscMode}
    (h1 : c.ssc = some m) (h2 : m ∉ c.sscAllowed) (only : ∀ y ∈ mandated c, y = cause 68) :
    ∃ r, reject pol c e = some r ∧ r.cause = cause 68 ∧ r.allowedSsc = some c.sscAllowed := by
  have hm : cause 68 ∈ mandated c := by simp [mandated, mandates68, h1, h2]
  have hn : (cause 68).num = 68 := by decide
  exact ⟨_, reject_only pol c e hm only, rfl, by simp [build, hn]⟩

/-- An MA PDU session that the operator policy and the subscription do not allow is rejected with
#33, and a request from outside the LADN service area with #46. -/
@[req "REQ-24501-6.4.1.4.1-011" "REQ-24501-6.4.1.4.1-014"]
theorem reject_notAllowedHere (pol : Policy) (c : ReqCtx) (e : Extras) :
    (c.isMa = true → c.maAllowed = false → (∀ y ∈ mandated c, y = cause 33) →
      ∃ r, reject pol c e = some r ∧ r.cause = cause 33) ∧
    (c.ladn = true → c.insideLadnArea = false → (∀ y ∈ mandated c, y = cause 46) →
      ∃ r, reject pol c e = some r ∧ r.cause = cause 46) := by
  refine ⟨fun h1 h2 only => ?_, fun h1 h2 only => ?_⟩
  · have hm : cause 33 ∈ mandated c := by simp [mandated, mandates33, h1, h2]
    exact ⟨_, reject_only pol c e hm only, rfl⟩
  · have hm : cause 46 ∈ mandated c := by simp [mandated, mandates46, h1, h2]
    exact ⟨_, reject_only pol c e hm only, rfl⟩

/-- A request for C2 communication without the CAA-level UAV ID, without the service-level-AA
payload and its type, or for a UAS service the UAS-NF does not allow, is rejected with #86; so is
a request without the CAA-level UAV ID when the SMF determines that UUAA-SM is to be
performed. -/
@[req "REQ-24501-6.4.1.4.1-012" "REQ-24501-6.4.1.4.1-021"]
theorem reject_uas (pol : Policy) (c : ReqCtx) (e : Extras)
    (h : (c.c2 = true ∧ (c.hasCaaId = false ∨ c.hasAaPayload = false ∨ c.uasNfDenies = true)) ∨
      (c.uuaaNeeded = true ∧ c.hasCaaId = false))
    (only : ∀ y ∈ mandated c, y = cause 86) :
    ∃ r, reject pol c e = some r ∧ r.cause = cause 86 := by
  have h86 : mandates86 c = true := by
    rcases h with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩ <;> simp [mandates86, h1, h2]
  have hm : cause 86 ∈ mandated c := by simp [mandated, h86]
  exact ⟨_, reject_only pol c e hm only, rfl⟩

/-- In 3GPP access, a UE whose uplink or downlink rate for user-plane integrity protection is
below what the operator requires for the session is rejected with #82; unavailable UPF resources
give #26. -/
@[req "REQ-24501-6.4.1.4.1-013" "REQ-24501-6.4.1.4.1-020"]
theorem reject_resources (pol : Policy) (c : ReqCtx) (e : Extras) :
    (c.access3gpp = true → c.upIntegrityRequired = true →
      c.upRateUplinkSufficient = false ∨ c.upRateDownlinkSufficient = false →
      (∀ y ∈ mandated c, y = cause 82) → ∃ r, reject pol c e = some r ∧ r.cause = cause 82) ∧
    (c.upfResourcesUnavailable = true → (∀ y ∈ mandated c, y = cause 26) →
      ∃ r, reject pol c e = some r ∧ r.cause = cause 26) := by
  refine ⟨fun h1 h2 h3 only => ?_, fun h1 only => ?_⟩
  · have h82 : mandates82 c = true := by
      rcases h3 with h3 | h3 <;> simp [mandates82, h1, h2, h3]
    have hm : cause 82 ∈ mandated c := by simp [mandated, h82]
    exact ⟨_, reject_only pol c e hm only, rfl⟩
  · have hm : cause 26 ∈ mandated c := by simp [mandated, mandates26, h1]
    exact ⟨_, reject_only pol c e hm only, rfl⟩

/-- A failed DN authentication is rejected with #29: after the PDU session authentication and
authorization procedure the EAP message IE has the EAP-failure of the DN, after the service-level
one the Service-level-AA container IE has the response of the DN. -/
@[req "REQ-24501-6.4.1.4.1-015" "REQ-24501-6.4.1.4.1-016"]
theorem reject_dnAuth (pol : Policy) (c : ReqCtx) (e : Extras) {x : Bytes}
    (only : ∀ y ∈ mandated c, y = cause 29) :
    (c.dnAuthFailure = .pduAa x →
      ∃ r, reject pol c e = some r ∧ r.cause = cause 29 ∧ r.eapFailure = some x) ∧
    (c.dnAuthFailure = .serviceAa x →
      ∃ r, reject pol c e = some r ∧ r.cause = cause 29 ∧ r.serviceAaResponse = some x) := by
  have hn : (cause 29).num = 29 := by decide
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals
    have hm : cause 29 ∈ mandated c := by simp [mandated, mandates29, h]
    exact ⟨_, reject_only pol c e hm only, rfl, by simp [build, h, hn]⟩

/-- The SMF's choice for a request of type "existing PDU session" after the UE moved between
NB-N1, NB-S1, WB-S1 and WB-N1 tracking areas: it may reject it (`decision`) or not (`none`). -/
@[req "REQ-24501-6.4.1.4.1-017"]
def rejectModeChange (c : ReqCtx) (decision : Option Cause5GSM) (e : Extras) : Option Reject :=
  if c.modeMoved && c.requestType == .existingPduSession then
    decision.map fun cs => build c cs e
  else none

/-- When it rejects such a request, the SMF includes #39 "reactivation requested" or another
5GSM cause value. -/
@[req "REQ-24501-6.4.1.4.1-018" "REQ-24501-6.4.1.4.1-019"]
theorem rejectModeChange_cause (c : ReqCtx) (e : Extras) (h1 : c.modeMoved = true)
    (h2 : c.requestType = .existingPduSession) :
    (∃ r, rejectModeChange c (some (cause 39)) e = some r ∧ r.cause = cause 39) ∧
    (∀ cs, cs ≠ cause 39 → ∃ r, rejectModeChange c (some cs) e = some r ∧ r.cause = cs) := by
  refine ⟨⟨build c (cause 39) e, ?_, rfl⟩, fun cs _ => ⟨build c cs e, ?_, rfl⟩⟩ <;>
    simp [rejectModeChange, h1, h2]

/-! ## The Back-off timer value and Re-attempt indicator IEs of the REJECT sent -/

/-- The SMF's choice of the extras when it follows the recommendation for #29: a Back-off timer
value `v` if it had chosen none. -/
def Extras.recommended (e : Extras) (cs : Cause5GSM) (v : BackoffValue) : Extras :=
  { e with backoff := if cs.num == 29 then some (e.backoff.getD v) else e.backoff }

/-- The REJECT may include a Back-off timer value IE: unless a rule forbids it, it has the value
the network chose, and none if the network chose none. -/
@[req "REQ-24501-6.4.1.4.1-022"]
theorem build_backoff_may (c : ReqCtx) (cs : Cause5GSM) (e : Extras)
    (h : backoffForbidden cs c.highPriority c.requestType = false) :
    (build c cs e).backoff = e.backoff := by
  simp [build, Extras.filter, h]

/-- The REJECT has no Back-off timer value IE for #26, #67 and #69 to a UE configured for high
priority access or for an emergency request type, nor to a high priority UE for any cause outside
the list of the clause, whatever the network would have chosen. -/
@[req "REQ-24501-6.4.1.4.1-023" "REQ-24501-6.4.1.4.1-038"]
theorem build_backoff_forbidden (c : ReqCtx) (cs : Cause5GSM) (e : Extras) :
    ((cs.num = 26 ∨ cs.num = 67 ∨ cs.num = 69) →
      (c.highPriority = true ∨ c.requestType = .initialEmergency ∨
        c.requestType = .existingEmergency) → (build c cs e).backoff = none) ∧
    (cs.num ∉ [26, 28, 39, 46, 50, 51, 54, 57, 58, 61, 67, 68, 69, 86, 33] →
      c.highPriority = true → (build c cs e).backoff = none) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have hf : backoffForbidden cs c.highPriority c.requestType = true := by
      have h3 : (c.highPriority || c.requestType.isEmergency) = true := by
        rcases h2 with h2 | h2 | h2 <;> simp [h2, ReqType.isEmergency]
      have h4 : cs.num ∈ [26, 67, 69] := by
        rcases h1 with h | h | h <;> simp [h]
      unfold backoffForbidden
      rw [h3, decide_eq_true h4]
      rfl
    simp [build, Extras.filter, hf]
  · have hf : backoffForbidden cs c.highPriority c.requestType = true := by
      have : cs.num ∉ highPrioExempt := h1
      simp [backoffForbidden, h2, this]
    simp [build, Extras.filter, hf]

/-- The SMF that follows the recommendation: it rejects like `reject`, adding the Back-off timer
value `v` for #29. -/
def rejectRecommended (pol : Policy) (c : ReqCtx) (e : Extras) (v : BackoffValue) :
    Option Reject :=
  (pol.pick (mandated c)).map (fun cs => build c cs (e.recommended cs v))

/-- The #29 REJECT sent by a network that follows the recommendation has a Back-off timer value
IE (the UE not being configured for high priority access, to which it is forbidden). -/
@[req "REQ-24501-6.4.1.4.1-024"]
theorem rejectRecommended_29 (pol : Policy) (c : ReqCtx) (e : Extras) (v : BackoffValue)
    (rj : Reject) (h : rejectRecommended pol c e v = some rj) (h29 : rj.cause.num = 29)
    (hp : c.highPriority = false) : rj.backoff = some (e.backoff.getD v) := by
  simp only [rejectRecommended, Option.map_eq_some_iff] at h
  obtain ⟨cs, _, rfl⟩ := h
  have hn : cs.num = 29 := h29
  have hf : backoffForbidden cs c.highPriority c.requestType = false := by
    simp [backoffForbidden, hn, hp]
  rw [build_backoff_may _ _ _ hf]
  simp [Extras.recommended, hn]

/-- The REJECT may include a Re-attempt indicator IE: with a Back-off timer value IE for the
causes outside the list of the clause, and without one for #50, #51, #57, #58 and #61. -/
@[req "REQ-24501-6.4.1.4.1-025" "REQ-24501-6.4.1.4.1-026"]
theorem build_reattempt_may (c : ReqCtx) (cs : Cause5GSM) (e : Extras) :
    ((build c cs e).backoff.isSome = true →
      cs.num ∉ [26, 28, 46, 50, 51, 54, 57, 58, 61, 67, 68, 69] →
      (build c cs e).reattempt = e.reattempt) ∧
    (cs.num ∈ [50, 51, 57, 58, 61] → (build c cs e).backoff = none →
      (build c cs e).reattempt = e.reattempt) := by
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have h3 : cs.num ∉ noReattemptCauses := h2
    simp only [build, Extras.filter] at h1 ⊢
    simp [reattemptMayInclude, h1, h3]
  · have h3 : cs.num ∈ typeOnlyCauses := h1
    simp only [build, Extras.filter] at h2 ⊢
    simp [reattemptWithoutBackoffMayInclude, h2, h3]

/-! ## Clause 6.4.1.7: abnormal cases on the SMF side -/

/-- What the SMF knows when it receives a PDU SESSION ESTABLISHMENT REQUEST in an abnormal
situation. -/
structure AbnCtx where
  requestType : ReqType := .initialRequest
  /-- An emergency PDU session exists for the UE (whatever its PDU session ID). -/
  existingEmergency : Bool := false
  /-- A PDU session with the PDU session ID of the request exists. -/
  sameIdExists : Bool := false
  /-- The SMF has information about the PDU session of an "existing" request type. -/
  knowsSession : Bool := true
  /-- The PDU session authentication and authorization by the external DN is required due to local
  policy and subscription data. -/
  aaRequired : Bool := false
  /-- The information in the SM PDU DN request container IE is not compliant with local policy and
  subscription data. -/
  aaNonCompliant : Bool := false
  /-- The DL NAS TRANSPORT carrying the accept was not forwarded to the UE (n2SmInfo). -/
  acceptNotForwarded : Bool := false
  /-- The request is for an MA PDU session. -/
  isMa : Bool := false
  /-- The 5GSM capability IE indicates support of at least one steering functionality or mode. -/
  steeringSupported : Bool := true
  deriving Repr

/-- The outcome of the SMF's check of an abnormal case. -/
inductive AbnOutcome where
  /-- No abnormal case applies: proceed with the normal procedure. -/
  | proceed
  /-- Locally release the existing session and proceed with the new request. -/
  | releaseAndProceed
  /-- Locally release the existing session and reject the new request with the given cause. -/
  | releaseAndReject (c : Cause5GSM)
  /-- Reject with the given cause. -/
  | reject (c : Cause5GSM)
  deriving DecidableEq, Repr

/-- The abnormal cases of clause 6.4.1.7. The clause does not order them (AMB 24501-SM-EstAbn-2).
An "initial request" for an existing PDU session releases that session first, and the procedure
it then proceeds with still applies the checks on the request. A request that releases an existing
session and whose ACCEPT is not forwarded is rejected with #26 after the release. -/
@[req "REQ-24501-6.4.1.7-001" "REQ-24501-6.4.1.7-002" "REQ-24501-6.4.1.7-003"
  "REQ-24501-6.4.1.7-004" "REQ-24501-6.4.1.7-005" "REQ-24501-6.4.1.7-006"]
def abnormal (a : AbnCtx) : AbnOutcome :=
  if a.requestType == .initialEmergency && a.existingEmergency then
    if a.acceptNotForwarded then .releaseAndReject (cause 26) else .releaseAndProceed
  else if (a.requestType == .existingPduSession || a.requestType == .existingEmergency) &&
      !a.knowsSession then .reject (cause 54)
  else if a.requestType == .initialRequest && a.sameIdExists then
    if a.aaRequired && a.aaNonCompliant then .releaseAndReject (cause 29)
    else if a.isMa && !a.steeringSupported then .releaseAndReject (cause 95)
    else if a.acceptNotForwarded then .releaseAndReject (cause 26)
    else .releaseAndProceed
  else if !a.requestType.isEmergency && a.requestType != .existingPduSession &&
      a.aaRequired && a.aaNonCompliant then .reject (cause 29)
  else if a.isMa && !a.steeringSupported then .reject (cause 95)
  else if a.acceptNotForwarded then .reject (cause 26)
  else .proceed

end FiveGLean.TS24501.SM.EstAbn
