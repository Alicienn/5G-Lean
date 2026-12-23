/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36413.EnbRules
import FiveGLean.TS36413.Erab

/-!
# UE context management (clauses 8.3.2 to 8.3.13)

Release Request, Release, Modification, Radio Capability Match, Modification Indication,
Suspend, Resume, Connection Establishment and the CP relocation indications.
-/

namespace FiveGLean.TS36413

/-! ## UE Context Release Request (clause 8.3.2) -/

/-- The causes the text names for a release requested by the eNB. -/
@[req "REQ-36413-8.3.2.2-001"]
def releaseRequestCauses : List Cause :=
  [.userInactivity, .radioConnectionWithUeLost, .csgSubscriptionExpiry, .csFallbackTriggered,
    .redirectionTowards1xRtt, .interRatRedirection, .ueNotAvailableForPsService,
    .releaseDueToPreemption]

/-- On a UE CONTEXT RELEASE REQUEST the MME should initiate the UE Context Release. -/
@[req "REQ-36413-8.3.2.2-003"]
def mmeReactsToReleaseRequest (contextExists : Bool) : Bool := contextExists

/-- With EN-DC configured and the PSCell known, the eNB stores the PSCell information when the
release is requested. -/
@[req "REQ-36413-8.3.2.2-004"]
def pscellToStore (enDc : Bool) (pscell : Option Nat) : Option Nat :=
  if enDc then pscell else none

theorem pscell_stored_iff (enDc : Bool) (p : Option Nat) (c : Nat) :
    pscellToStore enDc p = some c ↔ enDc = true ∧ p = some c := by
  cases enDc <;> simp [pscellToStore]

/-! ## UE Context Release (clause 8.3.3) -/

/-- The identifiers in the UE CONTEXT RELEASE COMMAND. -/
inductive ReleaseIds where
  | pair (mmeId enbId : Nat)
  | mmeOnly (mmeId : Nat)
  deriving DecidableEq, Repr

/-- The pair of UE S1AP IDs when available, otherwise the MME UE S1AP ID. -/
@[req "REQ-36413-8.3.3.2-001"]
def releaseCommandIds (mmeId : Nat) (enbId : Option Nat) : ReleaseIds :=
  match enbId with
  | some e => .pair mmeId e
  | none => .mmeOnly mmeId

/-- The resources of one UE at the eNB. -/
structure UeResources where
  signalling : Bool := true
  userPlane : List ErabId := []
  lgwTunnels : List Nat := []
  /-- The SIPTO@LN PDN connection of the collocated L-GW is established. -/
  siptoPdn : Bool := false
  deriving DecidableEq, Repr

/-- What the eNB does on a UE CONTEXT RELEASE COMMAND: releases all signalling and user data
transport resources and the L-GW tunnels, after a successful handover asks the collocated L-GW to
release the SIPTO@LN PDN connection, and replies with UE CONTEXT RELEASE COMPLETE. -/
structure ReleaseOutcome where
  resources : UeResources
  requestSiptoRelease : Bool
  sendComplete : Bool
  deriving DecidableEq, Repr

@[req "REQ-36413-8.3.3.2-002" "REQ-36413-8.3.3.2-003" "REQ-36413-8.3.3.2-004"]
def releaseContext (lgw : Bool) (afterHandover : Bool) (r : UeResources) : ReleaseOutcome :=
  { resources := { signalling := false, userPlane := [], lgwTunnels := [], siptoPdn := false },
    requestSiptoRelease := lgw && afterHandover && r.siptoPdn, sendComplete := true }

theorem release_frees_all (lgw ho : Bool) (r : UeResources) :
    (releaseContext lgw ho r).resources.signalling = false ∧
      (releaseContext lgw ho r).resources.userPlane = [] ∧
      (releaseContext lgw ho r).sendComplete = true := ⟨rfl, rfl, rfl⟩

/-! ## UE Context Modification (clause 8.3.4) -/

/-- The IEs of the request that drive the outcome. -/
structure ModificationRequest where
  csFallbackIndicator : Bool := false
  securityKey : Bool := false
  ueSecurityCapabilities : Bool := false
  /-- `CSG Membership Status` = "not-member". -/
  csgNotMember : Bool := false
  /-- A `ProSe Authorized`, `V2X Services Authorized` or `NR V2X Services Authorized` IE with
  an entry set to "not authorized". -/
  notAuthorized : Bool := false
  info : Received := []
  deriving Repr

/-- What the eNB sends back and the actions it initiates. -/
inductive ModificationAnswer where
  | response (removeFromCsg revokeServices informSecondary : Bool)
  | failure (cause : Cause)
  deriving Repr, DecidableEq

/-- The cell serving the UE and dual connectivity. -/
structure ServingCells where
  hybrid : Bool := false
  csg : Bool := false
  /-- A hybrid cell is configured as SCG. -/
  scgHybrid : Bool := false

/-- The eNB's answer. CS Fallback together with a security IE: both are ignored and a failure is
sent. A UE in a CSG cell that is "not-member" should be removed from it; "not authorized" services
are revoked; a hybrid SCG is told the new membership status. -/
@[req "REQ-36413-8.3.4.4-001" "REQ-36413-8.3.4.3-001"]
def handleModification (cells : ServingCells) (canUpdate : Bool) (r : ModificationRequest) :
    ModificationAnswer :=
  if r.csFallbackIndicator && (r.securityKey || r.ueSecurityCapabilities) then
    .failure .semanticError
  else if !canUpdate then .failure .unspecified
  else .response (cells.csg && r.csgNotMember) r.notAuthorized cells.scgHybrid

/-- A CS Fallback request with a security IE is always refused. -/
theorem csfb_with_security_refused (cells : ServingCells) (ok : Bool) (r : ModificationRequest)
    (h : r.csFallbackIndicator = true) (hs : r.securityKey = true ∨
      r.ueSecurityCapabilities = true) :
    handleModification cells ok r = .failure .semanticError := by
  rcases hs with hs | hs <;> simp [handleModification, h, hs]

/-- The successful update is reported, with the actions on CSG membership and on services that
are not authorized any more. -/
@[req "REQ-36413-8.3.4.2-026" "REQ-36413-8.3.4.2-009" "REQ-36413-8.3.4.2-010"]
theorem successful_update (cells : ServingCells) (r : ModificationRequest)
    (h : r.csFallbackIndicator = false) :
    handleModification cells true r =
      .response (cells.csg && r.csgNotMember) r.notAuthorized cells.scgHybrid := by
  simp [handleModification, h]

@[req "REQ-36413-8.3.4.2-016" "REQ-36413-8.3.4.2-020" "REQ-36413-8.3.4.2-028"]
theorem not_authorized_revokes (cells : ServingCells) (r : ModificationRequest)
    (h : r.csFallbackIndicator = false) (hn : r.notAuthorized = true) :
    handleModification cells true r = .response (cells.csg && r.csgNotMember) true
      cells.scgHybrid := by
  simp [handleModification, h, hn]

/-- The request carries both the CS Fallback Indicator and a security IE, which the eNB shall
ignore, answering with a failure. -/
def ModificationRequest.conflicting (r : ModificationRequest) : Bool :=
  r.csFallbackIndicator && (r.securityKey || r.ueSecurityCapabilities)

/-- The request may carry any of these IEs and the eNB applies them to the UE context
(`CtxMod.rules`), then replies, and acts as TS 23.272 defines for CS Fallback. A request with
conflicting IEs changes nothing and starts no CS Fallback. -/
@[req "REQ-36413-8.3.4.2-001" "REQ-36413-8.3.4.2-002" "REQ-36413-8.3.4.2-012"]
def applyModification (env : Env) (ctx : Store) (r : ModificationRequest) : Store × Bool :=
  if r.conflicting then (ctx, false)
  else (applyRules env CtxMod.rules r.info ctx, r.csFallbackIndicator)

/-- Without the IE in the request, the stored information is kept. -/
theorem modification_keeps (env : Env) (ctx : Store) (r : ModificationRequest) (k : Info)
    (h : ∀ x ∈ CtxMod.rules, x.target = k → r.info.get x.ie = none) :
    (applyModification env ctx r).1 k = ctx k := by
  unfold applyModification
  split
  · rfl
  · exact applyRules_absent env _ _ _ _ h

/-- A refused request leaves the UE context as it was. -/
theorem conflicting_changes_nothing (env : Env) (ctx : Store) (r : ModificationRequest)
    (h : r.conflicting = true) : applyModification env ctx r = (ctx, false) := by
  simp [applyModification, h]

/-! ## UE Radio Capability Match (clause 8.3.5) -/

/-- What the eNB knows about the UE radio capability. -/
structure CapabilityKnowledge where
  inRequest : Option Nat
  idInRequest : Option Nat := none
  stored : Option Nat := none

/-- The eNB's response: the voice support match indicator, computed from the capability in the
message when present, else from the stored one; without any capability information it requests it
from the UE and sends it with UE CAPABILITY INFO INDICATION. -/
structure MatchResponse where
  voiceSupportMatch : Option Bool
  requestFromUe : Bool
  deriving DecidableEq, Repr

@[req "REQ-36413-8.3.5.2-002" "REQ-36413-8.3.5.2-003"
  "REQ-36413-8.3.5.2-004" "REQ-36413-8.3.5.2-005"]
def matchCapability (voiceOk : Nat → Bool) (k : CapabilityKnowledge) : MatchResponse :=
  let cap := k.inRequest.orElse fun _ => k.stored
  { voiceSupportMatch := cap.map voiceOk,
    requestFromUe := k.inRequest.isNone && k.idInRequest.isNone && k.stored.isNone }

theorem match_uses_message (voiceOk : Nat → Bool) (k : CapabilityKnowledge) (c : Nat)
    (h : k.inRequest = some c) : (matchCapability voiceOk k).voiceSupportMatch = some (voiceOk c)
      ∧ (matchCapability voiceOk k).requestFromUe = false := by
  simp [matchCapability, h, Option.orElse]

/-! ## UE Context Modification Indication (clause 8.3.6) -/

/-- The `CSG Membership Info` IE. -/
structure CsgInfo where
  hybridCellAccess : Bool
  plmn : Option Nat := none
  deriving DecidableEq, Repr

/-- The MME's reaction to the indication. -/
inductive CsgDecision where
  | confirm (member : Bool)
  /-- The UE has moved into an open access cell. -/
  | openCell
  | releaseContext
  | nothing
  deriving DecidableEq, Repr

/-- The MME verifies the CSG membership with the received PLMN identity (or the serving one) and
reports the result; a CSG information that does not say "hybrid" releases the UE context; with no
information and a UE formerly in a hybrid cell, the UE has moved into an open access cell. -/
@[req "REQ-36413-8.3.6.2-001" "REQ-36413-8.3.6.2-002"
  "REQ-36413-8.3.6.2-003" "REQ-36413-8.3.6.4-001"]
def mmeCsgIndication (servingPlmn : Nat) (member : Nat → Bool) (wasHybrid : Bool)
    (info : Option CsgInfo) : CsgDecision :=
  match info with
  | some i =>
    if i.hybridCellAccess then .confirm (member (i.plmn.getD servingPlmn)) else .releaseContext
  | none => if wasHybrid then .openCell else .nothing

theorem csg_release_iff (p : Nat) (m : Nat → Bool) (w : Bool) (info : Option CsgInfo) :
    mmeCsgIndication p m w info = .releaseContext ↔ ∃ i, info = some i ∧
      i.hybridCellAccess = false := by
  cases info with
  | none => cases w <;> simp [mmeCsgIndication]
  | some i => cases h : i.hybridCellAccess <;> simp [mmeCsgIndication, h]

/-! ## Suspend and Resume (clauses 8.3.7 and 8.3.8) -/

/-- The state of the UE context at the eNB. -/
inductive EnbUeState where
  | connected (erabs : List ErabId)
  | suspended (erabs : List ErabId)
  | released
  deriving DecidableEq, Repr

/-- On UE CONTEXT SUSPEND RESPONSE the eNB suspends the UE context, the logical S1-connection
and the bearers and sends the UE to RRC_IDLE. -/
@[req "REQ-36413-8.3.7.2-001" "REQ-36413-8.3.7.2-002"]
def suspend : EnbUeState → EnbUeState
  | .connected e => .suspended e
  | s => s

/-- The eNB asks to resume all suspended E-RABs it can admit and lists the others in E-RABs
Failed To Resume; the MME does the same in its response. -/
@[req "REQ-36413-8.3.8.2-001" "REQ-36413-8.3.8.2-002" "REQ-36413-8.3.8.2-003"]
def resumeSplit (admits : ErabId → Bool) (erabs : List ErabId) : List ErabId × List ErabId :=
  (erabs.filter admits, erabs.filter fun i => !admits i)

/-- The eNB releases the resources of each E-RAB that failed to resume, on either side, and
assumes the EPC released its own. -/
@[req "REQ-36413-8.3.8.2-004"]
def resume (enbAdmits mmeAdmits : ErabId → Bool) : EnbUeState → EnbUeState
  | .suspended e => .connected ((resumeSplit enbAdmits e).1.filter mmeAdmits)
  | s => s

theorem resume_keeps_only_admitted (a b : ErabId → Bool) (e l : List ErabId)
    (h : resume a b (.suspended e) = .connected l) (i : ErabId) (hi : i ∈ l) :
    i ∈ e ∧ a i = true ∧ b i = true := by
  simp only [resume, EnbUeState.connected.injEq] at h
  subst h
  simp only [resumeSplit, List.mem_filter] at hi
  exact ⟨hi.1.1, hi.1.2, hi.2⟩

/-- On UE CONTEXT RESUME FAILURE the eNB releases the RRC connection and all related
resources. -/
@[req "REQ-36413-8.3.8.3-001"]
def resumeFailure : EnbUeState → EnbUeState := fun _ => .released

/-- With EDT, the eNB decides from the Pending Data Indication whether to set up an RRC
connection. -/
@[req "REQ-36413-8.3.8.2-006" "REQ-36413-8.3.8.2-007"]
def setUpRrcAfterResume (edt : Bool) (pendingData : Option Nat) : Bool :=
  !edt || pendingData.isSome

/-! ## Connection Establishment and CP relocation (clauses 8.3.9 to 8.3.13) -/

/-- Without the UE radio capability or its ID the eNB requests it from the UE. -/
@[req "REQ-36413-8.3.9.2-012"]
def connEstRequestsCapability (m : Received) : Bool :=
  (m.get .ueRadioCapability).isNone && (m.get .ueRadioCapabilityId).isNone

/-- On MME CP RELOCATION INDICATION the eNB stops delivering the NAS messages received from the
MME. -/
@[req "REQ-36413-8.3.13.2-001"]
def deliverAfterRelocation (_queued : List Nat) : List Nat := []

end FiveGLean.TS36413
