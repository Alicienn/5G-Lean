/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.AnnexDRelocation

/-!
# TS 23.401 annex D (D.3.5 and D.3.6): routing and tracking area update with Gn/Gp SGSNs

Routing Area Update between Gn/Gp SGSNs, and Tracking Area Update from a Gn/Gp SGSN to an MME.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Routing Area Update between SGSNs (clause D.3.5) -/

/-- Update types of the Routing Area Update Request. -/
inductive GnGpRauType where
  | ra | periodic | combined | combinedImsiAttach
  deriving DecidableEq, Repr

/-- A GERAN MS may move by Network Assisted Cell Change; the request gives the type, the RAN
adds the cell or routing area identity. -/
structure GnGpRauRequest where
  type : GnGpRauType
  cellIdentity : Option Nat
  rai : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-D.3.5-001" "REQ-23401-D.3.5-002" "REQ-23401-D.3.5-003" "REQ-23401-D.3.5-004"]
def gnGpRauRequest (type : GnGpRauType) (geran : Bool) (identity : Nat) : GnGpRauRequest :=
  if geran then ⟨type, some identity, none⟩ else ⟨type, none, some identity⟩

/-- The SGSN keeps or releases Iu by the follow-on indication, ignores the additional P-TMSI/RAI,
may derive the old SGSN from old RAI and P-TMSI or TLLI, and the RAN may avoid node changes. -/
@[req "REQ-23401-D.3.5-005" "REQ-23401-D.3.5-006" "REQ-23401-D.3.5-007" "REQ-23401-D.3.5-008"]
def releaseIuAfterRau (followOn : Bool) : Bool := !followOn

/-- Security runs first; an authenticated MS leads to an SGSN Context Request with "MS
Validated". -/
structure GnGpContextRequest where
  oldRai : Nat
  identity : Nat
  msValidated : Bool
  newSgsn : Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-D.3.5-009" "REQ-23401-D.3.5-010"]
def gnGpContextRequest (authenticated : Bool) (rai tlli sgsn : Nat) :
    Option GnGpContextRequest :=
  if authenticated then some ⟨rai, tlli, true, sgsn⟩ else none

/-- The old SGSN includes the GTP sequence numbers per PDP context; the new one ignores the MM
context MS Network Capability only if the request already gave one. -/
@[req "REQ-23401-D.3.5-011"]
def sequenceNumbers (contexts : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := contexts

@[req "REQ-23401-D.3.5-012"]
def msNetworkCapability (fromRequest fromContext : Option Nat) : Option Nat :=
  fromRequest.orElse fun _ => fromContext

/-- PDN connections not transferred are released; security and ciphering follow. -/
@[req "REQ-23401-D.3.5-013"]
def failedConnections (all transferred : List Nat) : List Nat :=
  all.filter fun c => !transferred.contains c

@[req "REQ-23401-D.3.5-014" "REQ-23401-D.3.5-015"]
def cipheringSet (supported : Bool) : Bool := supported

/-- A failed authentication rejects the update and tells the old SGSN, which continues as if
never asked. -/
@[req "REQ-23401-D.3.5-016" "REQ-23401-D.3.5-017" "REQ-23401-D.3.5-018"]
def onAuthFailure (authenticated : Bool) : List String :=
  if authenticated then [] else ["reject MS", "reject indication to old SGSN"]

/-- Serving network identity to the GGSN; support for the procedure only when MS and SGSN both
have it; without NRSN the GGSN moves the bearer control mode to MS-Only. -/
@[req "REQ-23401-D.3.5-019" "REQ-23401-D.3.5-020"]
def procedureSupported (sgsn ms : Bool) : Bool := sgsn && ms

@[req "REQ-23401-D.3.5-021"]
def bcmAfterUpdate (nrsnIncluded : Bool) (current : String) : String :=
  if !nrsnIncluded && current = "MS/NW" then "MS-Only" else current

@[req "REQ-23401-D.3.5-022"]
def compressionAllowed (prohibited : Bool) : Bool := !prohibited

/-- Restrictions reject the update, with an SGSN Area Restricted acknowledgement to the HLR, or,
in a MOCN, a Reroute Command for a non supporting MS. -/
@[req "REQ-23401-D.3.5-023" "REQ-23401-D.3.5-024" "REQ-23401-D.3.5-025" "REQ-23401-D.3.5-034"]
def onRestrictedArea (allowed mocn supportsSharing : Bool) : String :=
  if allowed then "accept" else if mocn && !supportsSharing then "Reroute Command" else "reject"

/-- The MS sets its TIN to "P-TMSI" without ISR, releases inactive PDP contexts, and the new
SGSN drops N-PDUs already confirmed. -/
@[req "REQ-23401-D.3.5-026"]
def gnGpTinAfterRau (isrActivated : Bool) (t : Tin) : Tin := if isrActivated then t else .ptmsi

@[req "REQ-23401-D.3.5-027"]
def gnGpMsRelease := ueLocalRelease

@[req "REQ-23401-D.3.5-028"]
def discardConfirmed (forwarded : List Nat) (confirmed : Nat) : List Nat :=
  forwarded.filter fun n => confirmed ≤ n

/-- Operation indication unset and ISR cleanup at the old Serving GW. -/
@[req "REQ-23401-D.3.5-029" "REQ-23401-D.3.5-030"]
def gnGpRauCleanup (isrElsewhere : Bool) : Option String := otherNodeCleanup isrElsewhere

/-- A rejected update builds no MM context, returns a cause, releases the signalling connection,
and the MS returns to idle per TS 23.122. -/
@[req "REQ-23401-D.3.5-031" "REQ-23401-D.3.5-032" "REQ-23401-D.3.5-033"]
def gnGpRejected (cause : Nat) : Option Nat × String := (some cause, "release PS signalling")

/-- A PDP context that a GGSN cannot update is deactivated, not rejecting the update. -/
@[req "REQ-23401-D.3.5-035" "REQ-23401-D.3.5-036" "REQ-23401-D.3.5-042"]
def updatedContexts (contexts : List Nat) (updatable : Nat → Bool) : List Nat × List Nat :=
  (contexts.filter updatable, contexts.filter fun c => !updatable c)

theorem update_keeps_all (c : List Nat) (f : Nat → Bool) :
    ∀ x ∈ c, x ∈ (updatedContexts c f).1 ∨ x ∈ (updatedContexts c f).2 := by
  intro x hx
  cases h : f x
  · exact Or.inr (List.mem_filter.mpr ⟨hx, by simp [h]⟩)
  · exact Or.inl (List.mem_filter.mpr ⟨hx, h⟩)

/-- Contexts travel in priority order, the method being implementation dependent; the new SGSN
keeps the most important ones when it cannot support all, updating all before deactivating. -/
@[req "REQ-23401-D.3.5-037" "REQ-23401-D.3.5-038" "REQ-23401-D.3.5-040" "REQ-23401-D.3.5-041"]
def keepByPriority (limit : Nat) (orderedByPriority : List Nat) : List Nat × List Nat :=
  (orderedByPriority.take limit, orderedByPriority.drop limit)

@[req "REQ-23401-D.3.5-039"]
def rauMaxApnRestriction := maxApnRestriction

/-- Too many failures or a reject put the MS in idle; CAMEL procedures are performed. -/
@[req "REQ-23401-D.3.5-043" "REQ-23401-D.3.5-044"]
def msIdleAfterFailure (failures maxFailures : Nat) (rejected : Bool) : Bool :=
  rejected || decide (maxFailures ≤ failures)

/-! ## Tracking Area Update from a Gn/Gp SGSN (clause D.3.6) -/

/-- A TAU Request with a mapped GUTI includes the P-TMSI signature, is integrity protected when
the UE has EPS security parameters, and the RAT type separates NB-IoT from WB-E-UTRAN. -/
structure MappedTau where
  ptmsiSignature : Option Nat
  integrityProtected : Bool
  eksi : Option Nat
  deriving DecidableEq, Repr

@[req "REQ-23401-D.3.6-001" "REQ-23401-D.3.6-003"]
def mappedTau (mapped : Bool) (signature : Option Nat) (eksi : Option Nat) : MappedTau :=
  ⟨if mapped then signature else none, eksi.isSome, eksi⟩

@[req "REQ-23401-D.3.6-002" "REQ-23401-D.3.6-004" "REQ-23401-D.3.6-005"]
def gnGpRatType (nbIot : Bool) : String := if nbIot then "NB-IoT" else "WB-E-UTRAN"

/-- Security first, then an SGSN Context Request with "MS Validated" (with old P-TMSI or IMSI);
the old SGSN's sequence numbers and capabilities follow the D.3.5 rules. -/
@[req "REQ-23401-D.3.6-006" "REQ-23401-D.3.6-007" "REQ-23401-D.3.6-009" "REQ-23401-D.3.6-010"]
def mmeContextRequest (authenticated : Bool) (rai identity mme : Nat) :
    Option GnGpContextRequest :=
  gnGpContextRequest authenticated rai identity mme

@[req "REQ-23401-D.3.6-008"]
def mmeMsNetworkCapability := msNetworkCapability

@[req "REQ-23401-D.3.6-011"]
def mmeSequenceNumbers := sequenceNumbers

@[req "REQ-23401-D.3.6-012" "REQ-23401-D.3.6-013"]
def mmeCiphering (supported : Bool) : Bool := cipheringSet supported

/-- Without an IMEISV in the context the MME asks the UE; with no PDN connection left and no
support for attach without it, the MME asks the UE to detach and reattach. -/
@[req "REQ-23401-D.3.6-014" "REQ-23401-D.3.6-015"]
def afterContext (imeiKnown : Bool) (connections : Nat) (noPdnSupported : Bool) : List String :=
  (if imeiKnown then [] else ["Identity Request (IMEISV)"]) ++
    (if connections = 0 && !noPdnSupported then ["detach and reattach"] else [])

@[req "REQ-23401-D.3.6-016" "REQ-23401-D.3.6-017"]
def onMmeAuthFailure (authenticated : Bool) : List String :=
  if authenticated then [] else ["reject TAU", "reject indication to old SGSN"]

/-- Serving network identity to the Serving GW; with dynamic PCC the RAT type goes to the PCRF;
APN restrictions reach the MME through the Serving GW. -/
@[req "REQ-23401-D.3.6-018" "REQ-23401-D.3.6-019" "REQ-23401-D.3.6-020" "REQ-23401-D.3.6-021"]
def mmeModifyContent (dynamicPcc : Bool) (restrictions : List (Nat × Nat)) :
    List (Nat × Nat) × Option String :=
  (apnRestrictionToMme restrictions, if dynamicPcc then some "IP-CAN Session Modification" else none)

/-- Operation indication unset and ISR cleanup. -/
@[req "REQ-23401-D.3.6-022" "REQ-23401-D.3.6-023"]
def mmeCleanup (isrActive : Bool) : Bool × Option String :=
  (oldSgwDeletesPdn false, otherNodeCleanup isrActive)

/-- Restriction lists go to the eNodeB; with active flag the bearers are set up like a Service
Request, possibly with a Handover Restriction List, and the bearer status is returned. -/
@[req "REQ-23401-D.3.6-024" "REQ-23401-D.3.6-025" "REQ-23401-D.3.6-026" "REQ-23401-D.3.6-027"]
def acceptSteps (active statusSent : Bool) : List String :=
  "restriction list" :: (if active then ["Initial Context Setup"] else []) ++
    (if statusSent then ["EPS bearer status"] else [])

/-- Without ISR the UE sets TIN to "GUTI"; a UE-AMBR or default bearer QoS differing from the
derived or subscribed ones starts Subscribed QoS Modification. -/
@[req "REQ-23401-D.3.6-028"]
def tinAfterGnGpTau (isrActivated : Bool) (t : Tin) : Tin := if isrActivated then t else .guti

@[req "REQ-23401-D.3.6-029"]
def mmeQosModificationNeeded := needsSubscribedQosModification

/-- A rejected TAU builds no bearer context, may keep subscriber data, returns a cause and
releases S1; the UE returns to idle per TS 23.122. -/
@[req "REQ-23401-D.3.6-030" "REQ-23401-D.3.6-031" "REQ-23401-D.3.6-032" "REQ-23401-D.3.6-033"]
def mmeRejectedTau (subscriberDataReceived : Bool) : Option String × Bool :=
  (some "S1 release", subscriberDataReceived)

/-- Bearer contexts a P-GW cannot update are deactivated, not rejecting the update. -/
@[req "REQ-23401-D.3.6-034" "REQ-23401-D.3.6-035" "REQ-23401-D.3.6-042"]
def mmeUpdatedContexts := updatedContexts

/-- Priority order, maximum APN restriction, zero rate GBR bearers deactivated, and keeping by
priority when the MME supports fewer contexts. -/
@[req "REQ-23401-D.3.6-036" "REQ-23401-D.3.6-037" "REQ-23401-D.3.6-040" "REQ-23401-D.3.6-041"]
def mmeKeepByPriority := keepByPriority

@[req "REQ-23401-D.3.6-038"]
def mmeMaxApnRestriction := maxApnRestriction

@[req "REQ-23401-D.3.6-039"]
def mmeDeactivateZeroGbr (bs : List GnGpBearer) : List GnGpBearer := (splitZeroGbr bs).2

/-- Repeated failures or a reject leave the UE EMM-DEREGISTERED; a rejecting Update Location is
indicated and non PS services wait for a successful one. -/
@[req "REQ-23401-D.3.6-043"]
def ueStateAfterTauFailure (failures maxFailures : Nat) (rejected : Bool) : EmmState :=
  if msIdleAfterFailure failures maxFailures rejected then .deregistered else .registered

@[req "REQ-23401-D.3.6-044" "REQ-23401-D.3.6-045"]
def nonPsAllowed (updateLocationRejected : Bool) : Bool := !updateLocationRejected

end FiveGLean.TS23401
