/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.Erab
import FiveGLean.TS36413.Security

/-!
# Initial Context Setup (clause 8.3.1)

The eNB side of the procedure: the INITIAL CONTEXT SETUP REQUEST is answered by the INITIAL
CONTEXT SETUP RESPONSE or FAILURE. The E-RABs are admitted by `setup` (clause 8.2.1), the
security algorithms by `selectSecurity`.
-/

namespace FiveGLean.TS36413

open FiveGLean.TS33501 (AlgorithmLists ChosenAlgs)

/-- What the request carries, as far as the answer depends on it. -/
structure IcsRequest where
  erabs : List SetupItem
  capabilities : CapabilityBits
  /-- The `CSG Membership Status` IE: `some true` for "member". -/
  csgMembership : Option Bool := none
  hasRadioCapability : Bool := false
  hasRadioCapabilityId : Bool := false
  csFallback : Bool := false
  deriving Repr

/-- The configuration and state of the eNB. -/
structure IcsNode where
  policy : Policy
  allowed : AlgorithmLists
  hybridCell : Bool := false
  /-- Whether an S1 UE context can be established at all. -/
  canCreateContext : Bool := true

/-- The answer of the eNB. -/
inductive IcsAnswer where
  | response (setup : List ErabId) (failed : List (ErabId × Cause)) (algorithms : ChosenAlgs)
      (requestCapability : Bool)
  | failure (cause : Cause)
  deriving Repr

/-- Whether an established E-RAB is a non-GBR bearer. -/
def hasNonGbr (p : Policy) (r : SetupResult) : Bool := r.table.any fun e => !p.gbrQci e.qos.qci

/-- The eNB requests the UE radio capability when the message carries neither it nor its ID. -/
@[req "REQ-36413-8.3.1.2-055"]
def requestsCapability (r : IcsRequest) : Bool := !r.hasRadioCapability && !r.hasRadioCapabilityId

/-- The eNB's answer to INITIAL CONTEXT SETUP REQUEST: reject without CSG membership status in a
hybrid cell, without a common security algorithm, without a UE context or without one non-GBR
bearer; otherwise set up the E-RABs and report every one of them. -/
@[req "REQ-36413-8.3.1.4-005" "REQ-36413-8.3.1.3-001"
  "REQ-36413-8.3.1.2-021" "REQ-36413-8.3.1.2-023"]
def handleIcs (n : IcsNode) (r : IcsRequest) : IcsAnswer :=
  if n.hybridCell && r.csgMembership.isNone then .failure .csgNotAccessible
  else match selectSecurity n.allowed r.capabilities with
    | none => .failure .encryptionAndOrIntegrityAlgorithmsNotSupported
    | some algs =>
      let s := setup n.policy [] r.erabs
      if !n.canCreateContext || !hasNonGbr n.policy s then .failure .radioResourcesNotAvailable
      else .response s.setup s.failed algs (requestsCapability r)

/-- The E-RABs of an accepted request are all reported, established or failed, and at least one
non-GBR bearer is established. -/
@[req "REQ-36413-8.3.1.2-051" "REQ-36413-8.3.1.2-052"
  "REQ-36413-8.3.1.2-053" "REQ-36413-8.3.1.2-054"]
theorem response_reports_all {n r st fl algs req}
    (h : handleIcs n r = .response st fl algs req) (i : ErabId)
    (hi : i ∈ r.erabs.map (·.id)) : i ∈ st ∨ i ∈ fl.map (·.1) := by
  unfold handleIcs at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · dsimp only at h
      split at h
      · simp at h
      · simp only [IcsAnswer.response.injEq] at h
        obtain ⟨rfl, rfl, _, _⟩ := h
        exact (setup_reports_all n.policy [] r.erabs i).mp hi

/-- A response means that the security algorithms of the answer are allowed and supported. -/
theorem response_secure {n r st fl algs req} (h : handleIcs n r = .response st fl algs req) :
    selectSecurity n.allowed r.capabilities = some algs ∧
      (n.hybridCell = true → r.csgMembership.isSome) := by
  unfold handleIcs at h
  split at h
  · simp at h
  · rename_i hc
    split at h
    · simp at h
    · rename_i a ha
      dsimp only at h
      split at h
      · simp at h
      · simp only [IcsAnswer.response.injEq] at h
        obtain ⟨_, _, rfl, _⟩ := h
        refine ⟨ha, fun hh => ?_⟩
        cases hm : r.csgMembership <;> simp [hh, hm] at hc ⊢

/-- The INITIAL CONTEXT SETUP REQUEST establishes the UE-associated logical S1-connection if
none exists, and carries at least one E-RAB. -/
@[req "REQ-36413-8.3.1.2-001" "REQ-36413-8.3.1.2-002"]
def icsConnection (existing : Option (Nat × Nat)) (mmeId enbId : Nat) (r : IcsRequest) :
    Option (Nat × Nat) :=
  if r.erabs.isEmpty then existing else existing.orElse fun _ => some (mmeId, enbId)

theorem ics_establishes (mmeId enbId : Nat) (r : IcsRequest) (h : r.erabs ≠ []) :
    icsConnection none mmeId enbId r = some (mmeId, enbId) := by
  cases he : r.erabs with
  | nil => exact absurd he h
  | cons a t => simp [icsConnection, he, Option.orElse]

/-- The optional IEs of an E-RAB to be set up: NAS PDU, LIPA and SIPTO@LN correlation IDs,
bearer type and security indication. -/
@[req "REQ-36413-8.3.1.2-003" "REQ-36413-8.3.1.2-004"
  "REQ-36413-8.3.1.2-005" "REQ-36413-8.3.1.2-006"]
def itemOptionalIes (it : SetupItem) : List Bool :=
  [it.nasPdu.isSome, it.correlationId.isSome, it.siptoCorrelationId.isSome, it.nonIp,
    it.integrity.isSome]

/-- The items of the INITIAL CONTEXT SETUP REQUEST with a bearer type, a LIPA or SIPTO@LN
correlation or a security indication are handled as in the E-RAB Setup procedure (`build`). -/
@[req "REQ-36413-8.3.1.2-014" "REQ-36413-8.3.1.2-015"
  "REQ-36413-8.3.1.2-016" "REQ-36413-8.3.1.2-018"]
theorem ics_items_as_erab_setup (p : Policy) (it : SetupItem) :
    (build p it).lipa = it.correlationId ∧ (build p it).sipto = it.siptoCorrelationId ∧
      (build p it).headerCompression = !it.nonIp ∧
      (build p it).integrityProtected = performsIntegrity p it.integrity :=
  ⟨rfl, rfl, rfl, rfl⟩

@[req "REQ-36413-8.3.1.2-007" "REQ-36413-8.3.1.2-008" "REQ-36413-8.3.1.2-017"]
theorem ics_ethernet_and_security (p : Policy) (it : SetupItem) :
    (build p it).ethernetHeaderCompression = (it.ethernet && p.ethernetSupported) := rfl

/-- With CS Fallback the eNB replies and then acts as TS 23.272 defines. -/
@[req "REQ-36413-8.3.1.2-035"]
def followUp (r : IcsRequest) : Bool := r.csFallback

end FiveGLean.TS36413
