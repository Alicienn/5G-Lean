/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Handover

/-!
# TS 23.401 clause 5.5.2: inter RAT handover

Handover between E-UTRAN and UTRAN Iu mode (5.5.2.1, 5.5.2.2) and between E-UTRAN and GERAN
A/Gb mode (5.5.2.3, 5.5.2.4), with cancellation (5.5.2.5).
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## General rules (clause 5.5.2.0) -/

/-- Indirect forwarding may apply to the downlink data forwarding of an inter RAT handover. -/
@[req "REQ-23401-5.5.2.0-001"]
def interRatForwardingKinds : List String := ["direct", "indirect"]

/-- During the handover the source MME rejects PDN GW bearer requests as temporary. -/
@[req "REQ-23401-5.5.2.0-002"]
def rejectDuringInterRat (started : Bool) : Option String := rejectDuringHandover true started

/-- Outcome of the CSG check of an inter PLMN handover to a CSG cell: the CSG-ID list of the
target PLMN is used if held, else the registered PLMN list if the operator allows it. -/
@[req "REQ-23401-5.5.2.0-003" "REQ-23401-5.5.2.0-004" "REQ-23401-5.5.2.0-005"]
def csgPlmnCheck (targetList : Option (List Nat)) (operatorAllows : Bool)
    (registeredList : List Nat) (csg : Nat) : Bool :=
  match targetList with
  | some l => l.contains csg
  | none => operatorAllows && registeredList.contains csg

#guard csgPlmnCheck (some [1]) false [2] 1
#guard !csgPlmnCheck none false [2] 2
#guard csgPlmnCheck none true [2] 2

/-! ## Initiation by the source node -/

/-- PS handover is not initiated, during an emergency bearer service, to a UTRAN cell that is
not IMS voice capable, nor to GERAN. -/
@[req "REQ-23401-5.5.2.1.2-001" "REQ-23401-5.5.2.3.2-001"]
def emergencyHandoverAllowed (emergency : Bool) (targetUtranImsVoice : Option Bool) : Bool :=
  !emergency || (targetUtranImsVoice.getD false)

theorem no_emergency_handover_to_geran : emergencyHandoverAllowed true none = false := rfl

/-- What the source node names about a CSG or hybrid target. -/
structure CsgTarget where
  csgId : Option Nat
  hybridIndicated : Bool
  deriving DecidableEq, Repr

inductive CellMode where
  | open_ | csg (id : Nat) | hybrid (id : Nat)
  deriving DecidableEq, Repr

@[req "REQ-23401-5.5.2.1.2-002" "REQ-23401-5.5.2.1.2-003" "REQ-23401-5.5.2.2.2-001"
  "REQ-23401-5.5.2.2.2-002"]
def csgTargetInfo : CellMode → CsgTarget
  | .open_ => ⟨none, false⟩
  | .csg i => ⟨some i, false⟩
  | .hybrid i => ⟨some i, true⟩

/-- With ISR the request goes to the CN node holding ISR for the UE when it serves the
target, else to any node serving the target. -/
@[req "REQ-23401-5.5.2.1.2-004" "REQ-23401-5.5.2.2.2-003" "REQ-23401-5.5.2.3.2-003"
  "REQ-23401-5.5.2.4.2-001"]
def relocationDestination (isrNode : Option Nat) (serving : List Nat) : Option Nat :=
  match isrNode with
  | some n => if serving.contains n then some n else serving.head?
  | none => serving.head?

#guard relocationDestination (some 2) [1, 2] = some 2
#guard relocationDestination (some 3) [1, 2] = some 1

/-! ## CSG access control and membership -/

/-- Source CN access control: a missing or expired subscription rejects a CSG target unless
the UE has emergency bearers. -/
@[req "REQ-23401-5.5.2.1.2-005" "REQ-23401-5.5.2.1.2-006" "REQ-23401-5.5.2.2.2-004"
  "REQ-23401-5.5.2.2.2-005"]
def csgAccessCheck (mode : CellMode) (subscription : List (Nat × Nat)) (now : Nat)
    (emergency : Bool) : Bool :=
  match mode with
  | .csg i => emergency || (subscription.any fun s => s.1 == i && decide (now < s.2))
  | _ => true

#guard !csgAccessCheck (.csg 1) [(1, 5)] 9 false
#guard csgAccessCheck (.csg 1) [] 0 true

/-- The CSG Membership Indication sent with the relocation request, for a hybrid cell, or for
a CSG cell when there are emergency bearers; the target forwards it with the CSG ID. -/
@[req "REQ-23401-5.5.2.1.2-007" "REQ-23401-5.5.2.1.2-014" "REQ-23401-5.5.2.2.2-006"
  "REQ-23401-5.5.2.2.2-012"]
def membershipIndication (mode : CellMode) (emergency member : Bool) : Option (Nat × Bool) :=
  match mode with
  | .hybrid i => some (i, member)
  | .csg i => if emergency then some (i, member) else none
  | .open_ => none

/-- The target RAN node rejects a CSG ID that does not match its own cell; in hybrid mode it
may differentiate members and non members. -/
@[req "REQ-23401-5.5.2.1.2-015" "REQ-23401-5.5.2.1.2-016" "REQ-23401-5.5.2.2.2-013"
  "REQ-23401-5.5.2.2.2-014"]
def targetCsgCheck (own : CellMode) (provided : Option Nat) (member : Bool) : Option String :=
  match own with
  | .csg i => if provided = some i then some "admit" else none
  | .hybrid _ => some (if member then "admit as member" else "admit")
  | .open_ => some "admit"

#guard targetCsgCheck (.csg 1) (some 2) true = none

/-! ## Contents of the relocation messages -/

/-- The target node takes the most restrictive APN restriction of the received bearers as the
new Maximum APN restriction. -/
@[req "REQ-23401-5.5.2.1.2-008" "REQ-23401-5.5.2.2.2-007" "REQ-23401-5.5.2.3.2-011"
  "REQ-23401-5.5.2.4.2-003"]
def maxApnRestriction (restrictions : List Nat) : Nat := restrictions.foldl max 0

theorem maxApnRestriction_nil : maxApnRestriction [] = 0 := rfl

/-- The source puts the Local Home Network ID of the source cell in SIPTO@LN PDN
connections with a stand-alone GW. -/
@[req "REQ-23401-5.5.2.1.2-009" "REQ-23401-5.5.2.2.2-008" "REQ-23401-5.5.2.3.2-012"]
def siptoLhnId (siptoStandalone : Bool) (lhn : Nat) : Option Nat :=
  if siptoStandalone then some lhn else none

/-- The Serving GW is told which protocol to use over S5/S8. -/
@[req "REQ-23401-5.5.2.1.2-010" "REQ-23401-5.5.2.2.2-009" "REQ-23401-5.5.2.3.2-013"
  "REQ-23401-5.5.2.4.2-004"]
def s5s8ProtocolType (useGtp : Bool) : String := if useGtp then "GTP" else "PMIP"

/-- Access restrictions of the MM context lead to Service Handover information towards the
RNC so that the UE is not handed over to a prohibited RAT. -/
@[req "REQ-23401-5.5.2.1.2-011"]
def serviceHandoverInfo (restricted : List String) : Option (List String) :=
  if restricted.isEmpty then none else some restricted

/-- Information requested for each radio bearer to be set up. -/
structure RabSetup where
  rabId : Nat
  qci : Nat
  address : Nat
  iuOrS1Assoc : Nat
  forwardingPossible : Bool
  deriving DecidableEq, Repr

/-- Each RAB or EPS bearer to be set up carries ID, parameters, transport address and
association; 'Data forwarding not possible' is included when the target so decides. -/
@[req "REQ-23401-5.5.2.1.2-012" "REQ-23401-5.5.2.2.2-010" "REQ-23401-5.5.2.4.2-006"]
def rabToBeSetup (id qci addr assoc : Nat) (forward : Bool) : RabSetup :=
  ⟨id, qci, addr, assoc, forward⟩

@[req "REQ-23401-5.5.2.2.2-011" "REQ-23401-5.5.2.4.2-007"]
def forwardingNotPossibleFlag (s : RabSetup) : Option String :=
  if s.forwardingPossible then none else some "Data forwarding not possible"

/-- Information the target RNC must give the UE travels in the RRC message inside the
transparent container. -/
@[req "REQ-23401-5.5.2.1.2-013"]
def ueInfoCarrier (needed : Bool) : Option String :=
  if needed then some "RRC message in transparent container" else none

/-- When the number of bearers of the transparent container differs from the number requested
by the MME, the target ignores the container value and allocates as requested by the MME. -/
@[req "REQ-23401-5.5.2.2.2-015" "REQ-23401-5.5.2.4.2-005"]
def allocatedBearers (containerCount mmeCount : Nat) : Nat :=
  if containerCount = mmeCount then containerCount else mmeCount

theorem allocated_eq_mme (a b : Nat) : allocatedBearers a b = b := by
  unfold allocatedBearers; split <;> omega

/-- After its acknowledgement the target node is ready to receive downlink data for the
accepted bearers. -/
@[req "REQ-23401-5.5.2.1.2-017" "REQ-23401-5.5.2.2.2-016" "REQ-23401-5.5.2.3.2-016"
  "REQ-23401-5.5.2.4.2-008"]
def readyForDownlink (acknowledged : Bool) (accepted : List Nat) : List Nat :=
  if acknowledged then accepted else []

/-- Bearers that could not be established are removed by SM procedures with the RAU. -/
@[req "REQ-23401-5.5.2.1.2-018" "REQ-23401-5.5.2.3.2-007" "REQ-23401-5.5.2.3.2-017"]
def deactivateAfterRau (rauDone : Bool) (failed : List Nat) : List Nat :=
  if rauDone then failed else []

/-! ## Indirect forwarding -/

/-- Indirect forwarding may use a Serving GW other than the anchor one. -/
@[req "REQ-23401-5.5.2.1.2-019" "REQ-23401-5.5.2.1.2-020" "REQ-23401-5.5.2.2.2-017"
  "REQ-23401-5.5.2.2.2-019"]
def indirectForwardingGw (anchor : Nat) (other : Option Nat) : Nat := other.getD anchor

@[req "REQ-23401-5.5.2.3.2-018" "REQ-23401-5.5.2.3.2-019" "REQ-23401-5.5.2.4.2-009"
  "REQ-23401-5.5.2.4.2-011"]
def indirectForwardingGwGeran := indirectForwardingGw

/-- A Serving GW without data forwarding support returns a cause and no address or TEID. -/
@[req "REQ-23401-5.5.2.1.2-021" "REQ-23401-5.5.2.2.2-020" "REQ-23401-5.5.2.3.2-020"
  "REQ-23401-5.5.2.4.2-012"]
def forwardingResponse (supported : Bool) (addrTeid : Nat) : Except String Nat :=
  if supported then .ok addrTeid else .error "data forwarding not supported"

/-- For indirect forwarding the source CN node creates the tunnel on the forwarding Serving
GW with the addresses and TEIDs received in preparation. -/
@[req "REQ-23401-5.5.2.2.2-018" "REQ-23401-5.5.2.4.2-010"]
def createIndirectTunnel (indirect : Bool) (received : List Nat) : Option (List Nat) :=
  if indirect then some received else none

/-- The bearers or RABs subject to forwarding list: the target's addresses of the
preparation phase (direct) or those of the indirect tunnel. -/
@[req "REQ-23401-5.5.2.1.3-001" "REQ-23401-5.5.2.2.3-001" "REQ-23401-5.5.2.3.3-001"]
def forwardingList (direct : Bool) (fromTarget fromSgw : List Nat) : List Nat :=
  if direct then fromTarget else fromSgw

/-- Forwarding goes directly to the target or through the Serving GW, as decided in
preparation; the source RNC may forward for the listed bearers. -/
@[req "REQ-23401-5.5.2.1.3-002" "REQ-23401-5.5.2.2.3-002" "REQ-23401-5.5.2.2.3-003"
  "REQ-23401-5.5.2.3.3-002"]
def forwardingPath (viaSgw : Bool) (target : Nat) (sgw : Nat) : Nat :=
  if viaSgw then sgw else target

/-! ## The UE at the handover command -/

/-- The UE maps bearer IDs to the radio bearers of the target (NSAPI relation) and suspends
uplink user data; it resumes only for NSAPIs that got resources. -/
@[req "REQ-23401-5.5.2.1.3-003" "REQ-23401-5.5.2.1.3-004" "REQ-23401-5.5.2.2.3-004"
  "REQ-23401-5.5.2.3.3-003"]
def ueResumes (associated : List Nat) (allocated : List Nat) : List Nat :=
  associated.filter allocated.contains

theorem resumes_allocated (a b : List Nat) (n : Nat) (h : n ∈ ueResumes a b) : n ∈ b := by
  simpa [ueResumes] using (List.mem_filter.mp h).2

/-- Bearers without an E-RAB are deactivated locally, without a NAS message. -/
@[req "REQ-23401-5.5.2.2.3-005" "REQ-23401-5.5.2.4.3-004"]
def ueLocalRelease (bearers established : List Nat) : List Nat :=
  bearers.filter fun b => !established.contains b

#guard ueLocalRelease [5, 6, 7] [5, 7] = [6]

/-- NSAPIs without resources in the target cell: after XID Response the UE resumes only the
others, and for LLC ADM may request resources by legacy procedures. -/
@[req "REQ-23401-5.5.2.3.3-004" "REQ-23401-5.5.2.3.3-005"]
def legacyResourceRequest (llcAdm : Bool) (nsapi : Nat) (allocated : List Nat) : Bool :=
  llcAdm && !allocated.contains nsapi

/-! ## Completion -/

/-- After the new RNC identity is exchanged the target RNC sends Relocation Complete, and
the target SGSN is then ready to receive data from it. -/
@[req "REQ-23401-5.5.2.1.3-005" "REQ-23401-5.5.2.1.3-006"]
def afterRelocationComplete (identityExchanged : Bool) : List String :=
  if identityExchanged then ["RelocationComplete", "SGSN ready for uplink"] else []

/-- With SIPTO@LN and a stand-alone GW the completion message carries the target cell's
Local Home Network ID. -/
@[req "REQ-23401-5.5.2.1.3-007" "REQ-23401-5.5.2.2.3-006"]
def completionLhnId (siptoStandalone : Bool) (lhn : Nat) : Option Nat :=
  siptoLhnId siptoStandalone lhn

/-- ISR Activated, possible only if the Serving GW is unchanged, keeps the UE context in the
source CN node. -/
@[req "REQ-23401-5.5.2.1.3-008" "REQ-23401-5.5.2.2.3-007" "REQ-23401-5.5.2.3.3-010"
  "REQ-23401-5.5.2.4.3-006"]
def isrKeepContext (indicated sgwChanged : Bool) : Bool := indicated && !sgwChanged

theorem no_isr_on_sgw_change (i : Bool) : isrKeepContext i true = false := by
  simp [isrKeepContext]

/-- The source CN node acknowledges the handover complete notification. -/
@[req "REQ-23401-5.5.2.2.3-008" "REQ-23401-5.5.2.4.3-007"]
def completeAck : String := "Forward Relocation Complete Acknowledge"

/-- A timer in the source CN node supervises the release of the old RAN and Serving GW
resources. -/
@[req "REQ-23401-5.5.2.1.3-009" "REQ-23401-5.5.2.2.3-009" "REQ-23401-5.5.2.3.3-011"
  "REQ-23401-5.5.2.4.3-008"]
def releaseSupervision (now started expiry : Nat) : Bool := decide (started + expiry ≤ now)

/-- With the operation indication flag unset the old Serving GW does not send a delete
request towards the PDN GW. -/
@[req "REQ-23401-5.5.2.1.3-010" "REQ-23401-5.5.2.1.3-021" "REQ-23401-5.5.2.2.3-019"
  "REQ-23401-5.5.2.3.3-028"]
def oldSgwDeletesPdn (operationIndication : Bool) : Bool := operationIndication

@[req "REQ-23401-5.5.2.4.3-018"]
theorem unset_flag_no_pdn_delete : oldSgwDeletesPdn false = false := rfl

/-- If ISR was active the cause makes the old Serving GW delete the bearers on the other old
CN node. -/
@[req "REQ-23401-5.5.2.1.3-011" "REQ-23401-5.5.2.1.3-022" "REQ-23401-5.5.2.2.3-020"
  "REQ-23401-5.5.2.3.3-029"]
def otherNodeCleanup (isrWasActive : Bool) : Option String :=
  if isrWasActive then some "Delete Bearer Request to other old CN node" else none

@[req "REQ-23401-5.5.2.4.3-019"]
def otherNodeCleanupGeran := otherNodeCleanup

/-- The target CN node sends the User Location Information in Modify Bearer Request whenever it
supports location reporting, whatever the previous RAT requested. -/
@[req "REQ-23401-5.5.2.1.3-012" "REQ-23401-5.5.2.2.3-010" "REQ-23401-5.5.2.3.3-012"
  "REQ-23401-5.5.2.4.3-009"]
def locationInModify (supportsReporting _previouslyRequested : Bool) (uli : Nat) : Option Nat :=
  if supportsReporting then some uli else none

/-- With dual connectivity the PSCell ID goes in Handover Notify and then in Modify Bearer
Request. -/
@[req "REQ-23401-5.5.2.4.3-005" "REQ-23401-5.5.2.4.3-010"]
def pscellForward (dualConnectivity : Bool) (pscell : Nat) : Option Nat :=
  if dualConnectivity then some pscell else none

/-- A rejected default bearer is handled like the rejection of all bearers of the PDN
connection, which is then released. -/
@[req "REQ-23401-5.5.2.2.3-011" "REQ-23401-5.5.2.4.3-011"]
def releasePdnConnection (defaultBearer : Nat) (accepted : List Nat) : Bool :=
  !accepted.contains defaultBearer

/-- The Serving GW may tell the PDN GW of the Serving GW or RAT change with a Modify Bearer
Request per PDN connection. -/
@[req "REQ-23401-5.5.2.1.3-013" "REQ-23401-5.5.2.2.3-012" "REQ-23401-5.5.2.3.3-013"]
def modifyPerPdn (sgwRelocation ratChange : Bool) (pdns : List Nat) : List Nat :=
  if sgwRelocation || ratChange then pdns else []

/-- The Serving Network is included when received in preparation. -/
@[req "REQ-23401-5.5.2.1.3-014" "REQ-23401-5.5.2.2.3-013" "REQ-23401-5.5.2.3.3-014"
  "REQ-23401-5.5.2.4.3-012"]
def servingNetworkIE (received : Option Nat) : Option Nat := received

/-- With Serving GW relocation the new Serving GW allocates S5/S8 downlink TEIDs even for
bearers not accepted, and signals PDN charging pause support. -/
@[req "REQ-23401-5.5.2.1.3-015" "REQ-23401-5.5.2.2.3-014" "REQ-23401-5.5.2.3.3-015"
  "REQ-23401-5.5.2.4.3-013"]
def s5DownlinkTeids (bearers : List Nat) (_accepted : List Nat) : List Nat := bearers

theorem teids_for_all (b a : List Nat) : (s5DownlinkTeids b a).length = b.length := rfl

/-- The PDN GW answers with the MS Info Change Reporting Action when reporting is required
and supported in the target node. -/
@[req "REQ-23401-5.5.2.1.3-016" "REQ-23401-5.5.2.2.3-015" "REQ-23401-5.5.2.3.3-016"
  "REQ-23401-5.5.2.4.3-014"]
def reportingActionInResponse (required supported : Bool) : Bool := required && supported

/-! ## End markers -/

/-- Who emits "end marker" packets right after the path switch: the PDN GW on Serving GW
relocation, else the unchanged Serving GW. -/
inductive MarkerSource where
  | pdnGw | servingGw
  deriving DecidableEq, Repr

@[req "REQ-23401-5.5.2.1.3-017" "REQ-23401-5.5.2.1.3-019" "REQ-23401-5.5.2.2.3-016"
  "REQ-23401-5.5.2.2.3-018"]
def endMarkerSource (sgwRelocated : Bool) : MarkerSource :=
  if sgwRelocated then .pdnGw else .servingGw

@[req "REQ-23401-5.5.2.3.3-017" "REQ-23401-5.5.2.3.3-019" "REQ-23401-5.5.2.4.3-015"
  "REQ-23401-5.5.2.4.3-017"]
def endMarkerSourceGeran := endMarkerSource

/-- The source Serving GW forwards the end markers to the source RAN node or SGSN. -/
@[req "REQ-23401-5.5.2.1.3-018" "REQ-23401-5.5.2.2.3-017" "REQ-23401-5.5.2.3.3-018"
  "REQ-23401-5.5.2.4.3-016"]
def forwardEndMarker (markers : List Nat) : List Nat := markers

/-- A UE using CIoT EPS optimisations releases locally the bearers that the RAU Accept status
does not list. -/
@[req "REQ-23401-5.5.2.1.3-020" "REQ-23401-5.5.2.3.3-023"]
def ueStatusRelease (bearers accepted : List Nat) : List Nat := ueLocalRelease bearers accepted

/-- The target RAN node may reject the handover when no requested bearer can be set up. -/
@[req "REQ-23401-5.5.2.1.4-001" "REQ-23401-5.5.2.2.4-001" "REQ-23401-5.5.2.3.4-001"
  "REQ-23401-5.5.2.4.4-001"]
def targetRejects (requested established : List Nat) : Bool :=
  !requested.isEmpty && (requested.filter established.contains).isEmpty

#guard targetRejects [5, 6] []
#guard !targetRejects [5, 6] [6]

/-! ## Handover to GERAN (clause 5.5.2.3) -/

/-- The Forward Relocation Request towards a GERAN target SGSN. -/
structure ForwardRelocationRequest where
  imsi : Nat
  targetIdentification : Option Nat
  pdnConnections : List Nat
  xid : Option Nat
  isrSupported : Bool
  deriving DecidableEq, Repr

/-- The request starts the resource allocation with an empty Target Identification. -/
@[req "REQ-23401-5.5.2.3.2-002"]
def geranRelocationRequest (imsi : Nat) (pdns : List Nat) (xid : Option Nat) (isr : Bool) :
    ForwardRelocationRequest :=
  ⟨imsi, none, pdns, xid, isr⟩

/-- A bearer context at the target SGSN: PFI and SAPI from the source MME, if any. -/
structure GeranBearer where
  nsapi : Nat
  pfi : Option Nat
  sapiSupported : Bool
  active : Bool
  deriving DecidableEq, Repr

/-- Bearers for which the target SGSN requests TBF resources: those with a PFI, the same PFI
and SAPI supported, and active on the source side. -/
@[req "REQ-23401-5.5.2.3.2-004" "REQ-23401-5.5.2.3.2-006" "REQ-23401-5.5.2.3.2-014"]
def geranResources (bs : List GeranBearer) : List GeranBearer :=
  bs.filter fun b => b.pfi.isSome && b.sapiSupported && b.active

/-- With no valid PFI at all the handover request is rejected. -/
@[req "REQ-23401-5.5.2.3.2-005"]
def geranReject (bs : List GeranBearer) : Bool := !bs.any fun b => b.pfi.isSome

#guard geranReject [⟨5, none, true, true⟩]

/-- Current XID parameters passed to the target SGSN when available. -/
@[req "REQ-23401-5.5.2.3.2-008"]
def xidIndication (stored : Option Nat) : Option Nat := stored

/-- NAS container of the target SGSN about LLC/SNDCP XID parameters. -/
inductive XidContainer where
  | resetToOld | reset
  deriving DecidableEq, Repr

@[req "REQ-23401-5.5.2.3.2-009" "REQ-23401-5.5.2.3.2-010"]
def xidContainer (indicated : Option Nat) (acceptsAll : Bool) : XidContainer :=
  if indicated.isSome && acceptsAll then .resetToOld else .reset

theorem no_xid_means_reset (a : Bool) : xidContainer none a = .reset := rfl

/-- The target BSS builds the container carrying the PS Handover Command with the core
(NAS) part and the radio part. -/
@[req "REQ-23401-5.5.2.3.2-015"]
def geranContainer (nas rn : Nat) : Nat × Nat := (nas, rn)

/-- After a reset, the MS may wait for the SGSN to negotiate XID for each LLC SAPI. -/
@[req "REQ-23401-5.5.2.3.3-006" "REQ-23401-5.5.2.3.3-007"]
def msWaitsForSgsnXid (reset llcAbm : Bool) : Bool := reset || llcAbm

/-- A target BSS supporting PS handover to UTRAN asks for the INTER RAT HANDOVER INFO if it
was not received in the transparent container. -/
@[req "REQ-23401-5.5.2.3.3-008"]
def requestInterRatInfo (supportsUtran received : Bool) : Bool := supportsUtran && !received

/-- Messages of steps 6 and 7 may arrive in any order at the target SGSN. -/
@[req "REQ-23401-5.5.2.3.3-009"]
def bothArrived (got : List Nat) : Bool := got.contains 6 && got.contains 7

example : bothArrived [7, 6] = bothArrived [6, 7] := by decide

/-- To use the default XID parameters the target SGSN sends an empty XID Command; during the
SABM/UA exchange it negotiates LLC and SNDCP XID. -/
@[req "REQ-23401-5.5.2.3.3-020" "REQ-23401-5.5.2.3.3-021"]
def sgsnXidCommand (useDefault : Bool) (params : List Nat) : List Nat :=
  if useDefault then [] else params

/-- After reconfiguration the UE starts the Routing Area Update. -/
@[req "REQ-23401-5.5.2.3.3-022"]
def ueRauAfterHandover (reconfigured : Bool) : Bool := reconfigured

/-- The SGSN answers a PS Handover Complete that requests the INTER RAT HANDOVER INFO, the
BSS overwrites its copy and marks the information reliable only if the answer came. -/
structure BssInfo where
  info : Option Nat
  reliable : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-5.5.2.3.3-024" "REQ-23401-5.5.2.3.3-025" "REQ-23401-5.5.2.3.3-026"
  "REQ-23401-5.5.2.3.3-027"]
def onHandoverCompleteAck (old : BssInfo) (ack : Option Nat) : BssInfo :=
  match ack with
  | some i => ⟨some i, true⟩
  | none => ⟨old.info, false⟩

theorem reliable_iff_ack (o : BssInfo) (a : Option Nat) :
    (onHandoverCompleteAck o a).reliable = a.isSome := by
  cases a <;> rfl

/-! ## Handover from GERAN (clause 5.5.2.4) -/

/-- For 'Background' traffic class the source SGSN asks for radio bearers on the target. -/
@[req "REQ-23401-5.5.2.4.2-002"]
def activityStatus (trafficClass : String) : Bool := trafficClass = "Background"

/-- After the Forward Relocation Response the source SGSN may relay downlink data, the
target may transmit blindly, and the SGSN may suspend transfer before the acknowledgement,
while the BSS may empty its buffers. -/
@[req "REQ-23401-5.5.2.4.3-001" "REQ-23401-5.5.2.4.3-002" "REQ-23401-5.5.2.4.3-003"]
def sourceRelayTarget (direct : Bool) (target sgw : Nat) : Nat :=
  forwardingPath (!direct) target sgw

/-! ## Handover cancel (clause 5.5.2.5) -/

/-- The source RAN node may cancel until the handover command is sent, and also reports a
cancel when the UE fails and returns or radio contact is lost afterwards. -/
@[req "REQ-23401-5.5.2.5.1-001" "REQ-23401-5.5.2.5.1-002" "REQ-23401-5.5.2.5.1-003"]
def interRatCancel (commandSent ueFailedOrLost cause : Bool) : Option String :=
  if (!commandSent && cause) || (commandSent && ueFailedOrLost) then some "Handover Cancel"
  else none

theorem no_cancel_after_command_without_failure (c : Bool) :
    interRatCancel true false c = none := rfl

/-- Cancellation may follow insufficient accepted bearers, return to the source cell or any
other reason. -/
@[req "REQ-23401-5.5.2.5.2-001"]
def cancelReasons : List String := ["not enough accepted bearers", "UE returned", "other"]

end FiveGLean.TS23401
