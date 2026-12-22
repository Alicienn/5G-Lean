/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.RoutingArea

/-!
# TS 23.401 clause 5.5.1: intra E-UTRAN handover

X2 based handover (with and without Serving GW relocation) and S1 based handover.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## General rules of X2 based handover (clause 5.5.1.1.1) -/

/-- At inter PLMN X2 handover the source eNodeB names the new serving PLMN. -/
@[req "REQ-23401-5.5.1.1.1-001"]
def restrictionListPlmn (old new : Nat) : Option Nat := if old = new then none else some new

/-- Where the MME retries a NAS procedure rejected because a handover is in progress. -/
inductive Retry where
  | target | source | none_
  deriving DecidableEq, Repr

/-- State of the handover as seen by the MME. -/
inductive HoState where
  | ongoing | complete | failed
  deriving DecidableEq, Repr

/-- The MME reattempts NAS procedures when the handover ends, towards the target if complete
and the source if failed; except on Serving GW relocation, where only downlink NAS transport
and CS notifications are resent. -/
def retryAfter (s : HoState) (stillServing : Bool) : Retry :=
  match s with
  | .ongoing => .none_
  | .complete => if stillServing then .target else .none_
  | .failed => if stillServing then .source else .none_

@[req "REQ-23401-5.5.1.1.1-002"]
def x2RetryProcedure (sgwRelocation : Bool) (s : HoState) : Retry :=
  if sgwRelocation then .none_ else retryAfter s true

@[req "REQ-23401-5.5.1.1.1-003" "REQ-23401-5.5.1.1.1-004"]
def x2RetryNas (s : HoState) (stillServing : Bool) : Retry := retryAfter s stillServing

theorem retry_target_iff (s : HoState) : x2RetryNas s true = .target ↔ s = .complete := by
  cases s <;> simp [x2RetryNas, retryAfter]

/-- With Serving GW relocation the MME rejects PDN GW bearer requests as temporary; the PDN GW
retries a limited number of times. -/
@[req "REQ-23401-5.5.1.1.1-005"]
def rejectDuringHandover (relocation started : Bool) : Option String :=
  if relocation && started then some "temporarily rejected: handover" else none

@[req "REQ-23401-5.5.1.1.1-006"]
def pgwRetryAfterHandover := pgwRetryAfterTau

/-! ## UE radio capability at handover -/

/-- What the source eNodeB sends about UE radio capability. -/
structure RadioTransfer where
  capabilityId : Option Nat
  capability : Option Nat
  deriving DecidableEq, Repr

/-- The source sends capabilities (possibly partly) when the target may lack them; at inter
PLMN handover to a PLMN not supporting the ID it sends capabilities but no ID. -/
@[req "REQ-23401-5.5.1.1.1-007" "REQ-23401-5.5.1.1.1-008" "REQ-23401-5.5.1.2.1-016"
  "REQ-23401-5.5.1.2.1-017"]
def radioTransfer (interPlmn idSupported targetMayLack : Bool) (id cap limit : Nat) :
    RadioTransfer :=
  if interPlmn && !idSupported then ⟨none, some cap⟩
  else ⟨some id, if targetMayLack then some (min cap limit) else none⟩

@[req "REQ-23401-5.5.1.2.1-018"]
theorem no_id_to_unsupporting_plmn (b : Bool) (i c l : Nat) :
    (radioTransfer true false b i c l).capabilityId = none := rfl

/-- The capability the target eNodeB uses: locally stored for the ID, else the core's if
promptly received, else what the source sent; without mapping and capability, fetched from the
core network. Source capabilities are not reused for other UEs. -/
@[req "REQ-23401-5.5.1.1.1-009" "REQ-23401-5.5.1.1.1-010" "REQ-23401-5.5.1.1.1-011"
  "REQ-23401-5.5.1.2.1-020"]
def targetCapability (stored : Nat → Option Nat) (t : RadioTransfer) (core : Option Nat) :
    Option Nat :=
  match t.capabilityId with
  | some i => (stored i).orElse fun _ => core.orElse fun _ => t.capability
  | none => t.capability

@[req "REQ-23401-5.5.1.1.1-012" "REQ-23401-5.5.1.1.1-013" "REQ-23401-5.5.1.2.1-021"
  "REQ-23401-5.5.1.2.1-022"]
def requestFromCore (stored : Nat → Option Nat) (t : RadioTransfer) : Bool :=
  (t.capabilityId.map fun i => (stored i).isNone).getD false

theorem stored_wins (s : Nat → Option Nat) (i v : Nat) (cap core) (h : s i = some v) :
    targetCapability s ⟨some i, cap⟩ core = some v := by simp [targetCapability, h]

/-- The cache of the target stays keyed by capability ID and gets no source capability. -/
@[req "REQ-23401-5.5.1.1.1-014" "REQ-23401-5.5.1.2.1-023"]
def cacheAfterHandover (cache : List (Nat × Nat)) (_fromSource : Option Nat) :
    List (Nat × Nat) := cache

/-- When the UE capabilities may differ at the target, they are retrieved again. -/
@[req "REQ-23401-5.5.1.1.1-015" "REQ-23401-5.5.1.2.1-024" "REQ-23401-5.5.1.2.1-019"]
def retrieveAgain (mayDiffer mappingMissing : Bool) : Bool := mayDiffer || mappingMissing

/-! ## X2 handover without Serving GW relocation (clause 5.5.1.1.2) -/

/-- The source eNodeB reports Secondary RAT usage only after the target confirmed and the HO
command was sent; the handover flag makes the MME buffer it. -/
@[req "REQ-23401-5.5.1.1.2-001" "REQ-23401-5.5.1.1.2-002" "REQ-23401-5.5.1.1.2-003"
  "REQ-23401-5.5.1.1.3-002"]
def sourceUsageReport (configured targetConfirmed commandSent : Bool) (usage : List UsageData) :
    Option (List UsageData × Bool) :=
  if configured && targetConfirmed && commandSent then some (usage, true) else none

@[req "REQ-23401-5.5.1.1.3-003" "REQ-23401-5.5.1.2.2-021"]
def mmeBuffersUsage (handoverFlag : Bool) : Bool := handoverFlag

/-- Path Switch Request: PSCell ID under dual connectivity, Local Home Network ID of the target
for stand-alone SIPTO. -/
structure PathSwitchRequest where
  psCell : Option Nat
  localHomeNetwork : Option Nat
  csgStatus : Option Bool := none
  deriving DecidableEq, Repr

@[req "REQ-23401-5.5.1.1.2-004" "REQ-23401-5.5.1.1.2-005" "REQ-23401-5.5.1.1.3-004"
  "REQ-23401-5.5.1.1.3-005"]
def mkPathSwitch (dcPsCell : Option Nat) (standAlone : Bool) (network : Nat) :
    PathSwitchRequest :=
  ⟨dcPsCell, if standAlone then some network else none, none⟩

/-- ISR is maintained. -/
@[req "REQ-23401-5.5.1.1.2-006" "REQ-23401-5.5.1.1.2-018"]
def isrMaintained (wasActive : Bool) : Bool := wasActive

/-- Modify Access Bearers when no signalling towards the PDN GW is needed. -/
@[req "REQ-23401-5.5.1.1.2-007"]
def x2UseAccessBearers := useModifyAccessBearers

/-- Outcome of a PDN connection at the target. -/
structure HoPdn where
  pdn : Nat
  defaultAccepted : Bool
  lipa : Bool := false
  dedicated : List (Nat × Bool) := []
  deriving DecidableEq, Repr

/-- A connection whose default bearer is not accepted is released when there are others. -/
@[req "REQ-23401-5.5.1.1.2-008" "REQ-23401-5.5.1.1.3-007" "REQ-23401-5.5.1.2.2-031"]
def releasedPdns (l : List HoPdn) : List Nat :=
  if 1 < l.length then (l.filter (!·.defaultAccepted)).map (·.pdn) else []

/-- When no default bearer is accepted (or LIPA remains) the handover fails: the MME answers
with Path Switch Request Failure. -/
@[req "REQ-23401-5.5.1.1.2-009" "REQ-23401-5.5.1.1.2-017" "REQ-23401-5.5.1.1.3-008"
  "REQ-23401-5.5.1.2.2-015"]
def pathSwitchFails (l : List HoPdn) : Bool :=
  l.all (!·.defaultAccepted) || l.any (·.lipa)

theorem accepted_default_succeeds (p : HoPdn) (h : p.defaultAccepted = true)
    (hl : p.lipa = false) : pathSwitchFails [p] = false := by
  simp [pathSwitchFails, h, hl]

/-- The S-GW answers with its uplink endpoint, or says the change is not limited to S1-U. -/
@[req "REQ-23401-5.5.1.1.2-010" "REQ-23401-5.5.1.1.2-011" "REQ-23401-5.5.1.2.2-036"
  "REQ-23401-5.5.1.2.2-037"]
def x2SgwAnswer := sgwAnswerAccess

/-- End markers on the old path right after switching. -/
@[req "REQ-23401-5.5.1.1.2-012" "REQ-23401-5.5.1.2.2-038"]
def x2EndMarkers := sgwSwitch

/-- The Path Switch Request Ack. -/
structure PathSwitchAck where
  ueAmbr : Option Nat
  csgStatus : Option Bool
  failedBearers : List Nat
  deriving DecidableEq, Repr

/-- Updated UE-AMBR, the verified CSG membership status and the failed bearers. -/
@[req "REQ-23401-5.5.1.1.2-013" "REQ-23401-5.5.1.1.2-014" "REQ-23401-5.5.1.1.2-015"
  "REQ-23401-5.5.1.1.3-014"]
def mkPathSwitchAck (ambrOld ambrNew : Nat) (statusSent : Bool) (verified : Bool)
    (failed : List Nat) : PathSwitchAck :=
  ⟨if ambrOld = ambrNew then none else some ambrNew,
   if statusSent then some verified else none, failed⟩

/-- Same answers on relocation; failed dedicated bearers are released in the core and the
target deletes their contexts. -/
@[req "REQ-23401-5.5.1.1.3-015" "REQ-23401-5.5.1.1.3-016" "REQ-23401-5.5.1.1.3-017"
  "REQ-23401-5.5.1.1.3-018"]
def releaseFailedDedicated (l : List HoPdn) : List Nat :=
  l.flatMap fun p => (p.dedicated.filter (!·.2)).map (·.1)

@[req "REQ-23401-5.5.1.1.2-016"]
def targetDeleteBearers (contexts failed : List Nat) : List Nat :=
  contexts.filter (! failed.contains ·)

/-! ## X2 handover with Serving GW relocation (clause 5.5.1.1.3) -/

/-- Without connectivity from the target eNodeB to the source S-GW, S1 handover is used. -/
@[req "REQ-23401-5.5.1.1.3-001"]
def handoverKind (ipToSourceSgw : Bool) : String := if ipToSourceSgw then "X2" else "S1"

/-- Create Session Request at relocation: protocol type, PSCell ID and Secondary RAT data that
the target S-GW only forwards. -/
structure HoCreateSession where
  protocolS5S8 : Nat
  psCell : Option Nat
  usage : Option (List UsageData × Bool)
  deriving DecidableEq, Repr

@[req "REQ-23401-5.5.1.1.3-006" "REQ-23401-5.5.1.1.3-009" "REQ-23401-5.5.1.1.3-010"]
def hoCreateSession (gtp reportingActive : Bool) (psCell : Option Nat)
    (usage : Option (List UsageData)) : HoCreateSession :=
  ⟨s5s8Protocol gtp, psCell, if reportingActive then usage.map (·, true) else none⟩

/-- The S-GW allocates TEIDs also for failed bearers. -/
@[req "REQ-23401-5.5.1.1.3-011"]
def teidsForFailed (failed : List Nat) (next : Nat) : List (Nat × Nat) :=
  failed.zipIdx.map fun (b, i) => (b, next + i)

/-- End markers on relocation: PDN GW on the old path, source S-GW forwards to the source
eNodeB. -/
@[req "REQ-23401-5.5.1.1.3-012" "REQ-23401-5.5.1.1.3-013" "REQ-23401-5.5.1.2.2-033"
  "REQ-23401-5.5.1.2.2-034"]
def relocationEndMarkers (relocated : Bool) : List String :=
  if relocated then ["PGW end marker on old path", "source SGW forwards to source eNodeB"]
  else []

/-- Source S-GW Delete Session: no Operation Indication, so the PDN GW is not told; under ISR
the other node's bearers are deleted. -/
@[req "REQ-23401-5.5.1.1.3-019" "REQ-23401-5.5.1.1.3-020" "REQ-23401-5.5.1.2.2-043"
  "REQ-23401-5.5.1.2.2-044"]
def hoOldSgwDelete (isr : Bool) : List String := oldSgwDelete false isr

/-! ## S1 based handover (clause 5.5.1.2) -/

/-- The handover may move the MME and/or the S-GW; the MME is kept unless the UE leaves the
pool area. -/
@[req "REQ-23401-5.5.1.2.1-001" "REQ-23401-5.5.1.2.1-002"]
def relocateMme (leavesPool : Bool) : Bool := leavesPool

/-- Data forwarding path. -/
inductive Forwarding where
  | direct | indirect | none_
  deriving DecidableEq, Repr

/-- Indirect forwarding when no direct path exists; the source MME says whether it applies. -/
@[req "REQ-23401-5.5.1.2.1-003" "REQ-23401-5.5.1.2.1-004"]
def forwardingChoice (direct indirectAllowed : Bool) : Forwarding :=
  if direct then .direct else if indirectAllowed then .indirect else .none_

/-- DAPS for some E-RABs when source eNodeB and MME support it. -/
@[req "REQ-23401-5.5.1.2.1-005" "REQ-23401-5.5.1.2.2-045"]
def dapsBearers (enbSupport mmeSupport : Bool) (selected all : List Nat) : List Nat × List Nat :=
  if enbSupport && mmeSupport then
    (all.filter selected.contains, all.filter (! selected.contains ·))
  else ([], all)

/-- Procedures rejected during S1 handover are retried if still the serving MME, except on S-GW
relocation; an MME change terminates other S1 procedures. -/
@[req "REQ-23401-5.5.1.2.1-006" "REQ-23401-5.5.1.2.1-007"]
def s1RetryProcedure (sgwRelocation mmeChange : Bool) (s : HoState) : Retry × Bool :=
  (if sgwRelocation then .none_ else retryAfter s (!mmeChange), mmeChange)

@[req "REQ-23401-5.5.1.2.1-008" "REQ-23401-5.5.1.2.1-009"]
def s1RetryNas := x2RetryNas

/-- Other S1 procedures are paused between Handover Required and the outcome. -/
@[req "REQ-23401-5.5.1.2.1-010"]
def pauseS1 (s : Option HoState) (relocation stillServing : Bool) : Bool :=
  s == some .ongoing && !relocation && stillServing

@[req "REQ-23401-5.5.1.2.1-011"]
def s1RejectDuring (sgwOrMmeRelocation started : Bool) :=
  rejectDuringHandover sgwOrMmeRelocation started

@[req "REQ-23401-5.5.1.2.1-012"]
def s1PgwRetry := pgwRetryAfterTau

/-- CSG membership of the target PLMN: its list if known, else the registered PLMN's by
configuration, else rejection. -/
@[req "REQ-23401-5.5.1.2.1-013" "REQ-23401-5.5.1.2.1-014" "REQ-23401-5.5.1.2.1-015"]
def interPlmnCsg (targetList : Option (List Nat)) (registered : List Nat) (configAllows : Bool)
    (csg : Nat) : Bool :=
  match targetList with
  | some l => l.contains csg
  | none => configAllows && registered.contains csg

/-- Intra eNodeB handover may use this procedure too. -/
@[req "REQ-23401-5.5.1.2.1-025"]
def s1ForIntraEnb (useS1 : Bool) : Bool := useS1

/-! ## S1 handover, preparation -/

/-- The source eNodeB gives the CSG ID of a CSG or hybrid target, with access mode for hybrid. -/
@[req "REQ-23401-5.5.1.2.2-001" "REQ-23401-5.5.1.2.2-002"]
def targetCsgInfo (csg : Option Nat) (hybrid : Bool) : Option (Nat × Option Bool) :=
  csg.map (·, if hybrid then some true else none)

/-- The source MME rejects a CSG cell without valid subscription, unless emergency. -/
@[req "REQ-23401-5.5.1.2.2-003" "REQ-23401-5.5.1.2.2-004"]
def sourceAccessControl (s : Subscription) (now : Nat) (csg : Option Nat) (csgCell emergency :
    Bool) : Admission :=
  match csg with
  | some c => if csgCell && !csgValid s now c && !emergency then .reject .csgNotAllowed false
      else .accept
  | none => .accept

/-- Content of the Forward Relocation Request. -/
structure ForwardRelocation where
  localHomeNetwork : Option Nat
  csg : Option (Nat × Bool)
  unauthenticated : Bool
  disaster : Option Nat
  deriving DecidableEq, Repr

/-- Local Home Network ID for stand-alone SIPTO, CSG membership for hybrid or emergency at
CSG cells, unauthenticated marking, and disaster roaming information. -/
@[req "REQ-23401-5.5.1.2.2-005" "REQ-23401-5.5.1.2.2-006" "REQ-23401-5.5.1.2.2-008"
  "REQ-23401-5.5.1.2.2-009"]
def mkForwardRelocation (standAlone : Bool) (network : Nat) (hybrid emergencyAtCsg : Bool)
    (csg : Nat) (member emergencyOrRlos authenticated : Bool) : ForwardRelocation :=
  { localHomeNetwork := if standAlone then some network else none
    csg := if hybrid || emergencyAtCsg then some (csg, member) else none
    unauthenticated := markImsi emergencyOrRlos authenticated, disaster := none }

@[req "REQ-23401-5.5.1.2.2-010" "REQ-23401-5.5.1.2.2-011"]
def disasterAtTarget (attachedForDisaster : Bool) (plmn : Nat) : Option Nat :=
  if attachedForDisaster then some plmn else none

/-- The target MME takes the maximum APN restriction, and marks bearers as not forwardable
without any forwarding path. -/
@[req "REQ-23401-5.5.1.2.2-007" "REQ-23401-5.5.1.2.2-012" "REQ-23401-5.5.1.2.2-013"]
def bearersToSetup (l : List PdnContext) (directUnavailable indirectUnavailable : Bool) :
    Option Restriction × Bool :=
  (maxRestrictionOfContexts l, directUnavailable && indirectUnavailable)

/-- The MME recomputes and signals the UE-AMBR, and the target checks the CSG ID and may
differentiate members. -/
@[req "REQ-23401-5.5.1.2.2-014"]
def recomputeAmbr (subscribed : Nat) (apns : List Nat) : Nat := ueAmbr subscribed apns

@[req "REQ-23401-5.5.1.2.2-016" "REQ-23401-5.5.1.2.2-017"]
def targetCsgVerify (cellCsg signalled : Nat) (hybrid member : Bool) : Bool × Option Bool :=
  (cellCsg = signalled, if hybrid then some member else none)

/-- Indirect forwarding later if the S-GW stays, possibly through another S-GW. -/
@[req "REQ-23401-5.5.1.2.2-018" "REQ-23401-5.5.1.2.2-019" "REQ-23401-5.5.1.2.2-020"]
def indirectForwardingSgw (relocated : Bool) (anchor forwarding : Nat) : Nat × Bool :=
  (forwarding, !relocated && anchor = forwarding)

/-! ## S1 handover, execution and completion -/

/-- PDCP status transfer may be omitted; the source starts forwarding, directly or indirectly,
and relays the end markers. -/
@[req "REQ-23401-5.5.1.2.2-022" "REQ-23401-5.5.1.2.2-023" "REQ-23401-5.5.1.2.2-024"]
def sourceForwarding (statusPreserving : List Nat) (path : Forwarding) : Bool × Forwarding :=
  (!statusPreserving.isEmpty, path)

@[req "REQ-23401-5.5.1.2.2-035" "REQ-23401-5.5.1.2.2-039"]
def relayEndMarker (forwarding : Forwarding) : Bool := forwarding != .none_

/-- Handover Notify content. -/
@[req "REQ-23401-5.5.1.2.2-025" "REQ-23401-5.5.1.2.2-026"]
def mkHandoverNotify := mkPathSwitch

/-- The source MME supervises source resources with a timer; with no MME or S-GW change ISR is
kept. -/
@[req "REQ-23401-5.5.1.2.2-027" "REQ-23401-5.5.1.2.2-028"]
def afterHandover (mmeChange sgwChange isr : Bool) : List String × Bool :=
  (["start supervision timer"] ++ (if sgwChange then ["release source SGW resources"] else []),
    !mmeChange && !sgwChange && isr)

@[req "REQ-23401-5.5.1.2.2-029"]
def s1UseAccessBearers := useModifyAccessBearers

@[req "REQ-23401-5.5.1.2.2-030"]
def relocationUsageForward (relocated reportingActive : Bool) (usage : List UsageData) :
    Option (List UsageData × Bool) :=
  if relocated && reportingActive then some (usage, true) else none

/-- Without relocation the S-GW passes location, time zone, CSG and serving network on. -/
@[req "REQ-23401-5.5.1.2.2-032"]
def informPgw (relocated : Bool) (info : ModifyInfo) : Option ModifyInfo :=
  if relocated || info = {} then none else some info

/-! ## TAU after S1 handover and cancellation -/

/-- A CIoT UE includes the bearer status; the MME answers it (with header compression context
status) and the UE releases bearers that did not transfer. -/
@[req "REQ-23401-5.5.1.2.2-040" "REQ-23401-5.5.1.2.2-041" "REQ-23401-5.5.1.2.2-042"]
def tauAfterHandover (ciot : Bool) (ueBearers transferred : List Nat) :
    Option (List Nat × List Nat) :=
  if ciot then some (ueBearers.filter transferred.contains, transferred) else none

/-- The source eNodeB may cancel until it sends the handover command; the MME then cancels the
resources. -/
@[req "REQ-23401-5.5.1.2.4-001" "REQ-23401-5.5.1.2.4-002"]
def mayCancel (commandSent : Bool) : Bool × List String :=
  (!commandSent, if commandSent then [] else ["cancel handover resources"])

#guard pathSwitchFails [⟨1, false, false, []⟩]
#guard forwardingChoice false true = .indirect

end FiveGLean.TS23401
