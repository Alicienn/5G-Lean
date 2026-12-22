/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS38340.Pdu

/-!
# TS 38.300 clause 4: IAB, network-controlled repeater, NR Femto and WAB

Stage-2 architecture rules. The BAP routing ID is the one of TS 38.340
(`FiveGLean.TS38340.RoutingId`), so the stage-2 description is tied to the
header that is actually encoded.
-/

namespace FiveGLean.TS38300

open FiveGLean.Spec

/-! ## IAB (4.7) -/

/-- The routing ID is the pair of a destination BAP address and a path ID. -/
@[req "REQ-38300-4.7.3.1-001"]
def bapRoute (destination : TS38340.BapAddr) (path : TS38340.PathId) : TS38340.RoutingId :=
  ⟨destination, path⟩

theorem bapRoute_fields (d : TS38340.BapAddr) (p : TS38340.PathId) :
    (bapRoute d p).addr = d ∧ (bapRoute d p).path = p := ⟨rfl, rfl⟩

/-- What a link of a dual-connected IAB-node is used for. -/
inductive LinkUse where
  /-- Backhaul connectivity with an IAB-donor. -/
  | backhaul
  /-- Access-only connectivity with a gNB without IAB-donor role. -/
  | accessOnly
  deriving DecidableEq, Repr

/-- One parent of an IAB-node and the donor CU that controls it. -/
structure ParentLink where
  parent : Nat
  donorCu : Option Nat
  use : LinkUse
  deriving DecidableEq, Repr

/-- A link is a backhaul link exactly when a donor CU controls it. -/
def ParentLink.wellFormed (l : ParentLink) : Bool :=
  l.use == .backhaul && l.donorCu.isSome || l.use == .accessOnly && l.donorCu.isNone

/-- Redundant routes: two distinct parents, under the same or different donors. -/
@[req "REQ-38300-4.7.4.3-001" "REQ-38300-4.7.4.3-002"]
def redundantRoutes (a b : ParentLink) : Bool :=
  a.use == .backhaul && b.use == .backhaul && a.parent != b.parent

theorem redundantRoutes_any_donor (p q : Nat) (c d : Nat) (h : p ≠ q) :
    redundantRoutes ⟨p, some c, .backhaul⟩ ⟨q, some d, .backhaul⟩ = true := by
  simp [redundantRoutes, h]

/-- NR-DC with one BH link and one access-only link to a non-donor gNB. -/
@[req "REQ-38300-4.7.4.3-003"]
def mixedDualConnectivity (a b : ParentLink) : Bool :=
  a.wellFormed && b.wellFormed && a.use == .backhaul && b.use == .accessOnly

/-- The paths on which an IAB-node may carry F1-C. -/
inductive F1cPath where
  | backhaulLink
  | accessLink
  deriving DecidableEq, Repr

/-- F1-C may use the BH link and, when an access link to a gNB exists, also that link. -/
@[req "REQ-38300-4.7.4.3-004"]
def f1cPaths (hasAccessLink : Bool) : List F1cPath :=
  .backhaulLink :: (if hasAccessLink then [.accessLink] else [])

/-- Anchors of the F1 and RRC connections of a node during inter-donor migration. -/
structure Anchors where
  f1Donor : Nat
  rrcDonor : Nat
  deriving DecidableEq, Repr

/-- Partial migration: the collocated and descendant IAB-DUs keep F1 with the initial donor,
and the IAB-MTs and UEs keep RRC with it. -/
@[req "REQ-38300-4.7.4.4-001"]
def partialMigrationKeeps (initialDonor : Nat) (a : Anchors) : Anchors :=
  { a with f1Donor := initialDonor, rrcDonor := initialDonor }

/-- IAB-DU downlink timing: the parent's signal as reference, shifted by half the TA plus
`T_delta` (all in the same time unit). -/
@[req "REQ-38300-4.7.4.5-001"]
def iabDuDlTiming (parentDlReception ta tDelta : Int) : Int :=
  parentDlReception - (ta / 2 + tDelta)

/-- Role declared by a RAN node at network integration. -/
inductive IabRole where
  | iab
  | mobileIab
  deriving DecidableEq, Repr

/-- The roles a node has active; the two are exclusive. -/
structure IabNodeState where
  role : Option IabRole := none
  descendants : List Nat := []
  deriving DecidableEq, Repr

/-- Integration indicates the single role in `RRCSetupComplete`. -/
@[req "REQ-38300-4.7.5.1-001" "REQ-38300-4.7.5.1-002"]
def integrate (s : IabNodeState) (r : IabRole) : Option (IabNodeState × IabRole) :=
  if s.role.isSome then none else some ({ s with role := some r }, r)

theorem integrate_exclusive (s s' : IabNodeState) (r r' ind : IabRole)
    (h : integrate s r = some (s', ind)) : integrate s' r' = none := by
  unfold integrate at h ⊢
  split at h
  · simp at h
  · simp at h; obtain ⟨rfl, _⟩ := h; simp

/-- A mobile IAB-node accepts no descendant node. -/
@[req "REQ-38300-4.7.5.1-003"]
def addDescendant (s : IabNodeState) (child : Nat) : IabNodeState :=
  if s.role == some .mobileIab then s else { s with descendants := child :: s.descendants }

theorem mobile_no_descendant (s : IabNodeState) (c : Nat) (h : s.role = some .mobileIab) :
    addDescendant s c = s := by
  simp [addDescendant, h]

/-- The broadcast of a (mobile) IAB cell. -/
structure IabCellBroadcast where
  suitableParentIndication : Bool
  mobileIabCell : Bool
  deriving DecidableEq, Repr

/-- A mobile IAB cell never advertises itself as a suitable parent; it may flag itself in SIB1. -/
@[req "REQ-38300-4.7.5.1-004" "REQ-38300-4.7.5.1-005"]
def mobileIabBroadcast (flagInSib1 : Bool) : IabCellBroadcast :=
  { suitableParentIndication := false, mobileIabCell := flagInSib1 }

theorem mobileIab_never_parent (b : Bool) :
    (mobileIabBroadcast b).suitableParentIndication = false := rfl

/-! ## Network-controlled repeater (4.9) -/

/-- RRC state of the NCR-MT. -/
inductive NcrMtState where
  | connected
  | inactive
  | idle
  deriving DecidableEq, Repr

/-- Conditions seen by the NCR node. -/
structure NcrInput where
  state : NcrMtState
  hasSideControl : Bool
  backhaulDegraded : Bool := false
  controlBeamFailure : Bool := false
  bfrCompleted : Bool := false
  deriving DecidableEq, Repr

/-- The backhaul link and the control link may use different numbers of beams. -/
@[req "REQ-38300-4.9.1-001"]
def ncrBeamsValid (controlBeams backhaulBeams : List Nat) : Bool :=
  !controlBeams.isEmpty && !backhaulBeams.isEmpty

example : ncrBeamsValid [0] [0, 1, 2] = true := by decide

/-- Whether the NCR-Fwd amplifies and forwards: in CONNECTED with the gNB's side control
information, kept in INACTIVE with the last one; stopped by backhaul degradation in INACTIVE and
by a beam failure of the control link until recovery. -/
@[req "REQ-38300-4.9.3-001" "REQ-38300-4.9.3-002"]
def ncrForwards (i : NcrInput) : Bool :=
  i.hasSideControl && i.state != .idle
    && !(i.state == .inactive && i.backhaulDegraded)
    && !(i.controlBeamFailure && !i.bfrCompleted)

/-- Backhaul degradation in INACTIVE also makes the NCR-MT resume with `mo-Signalling`. -/
@[req "REQ-38300-4.9.3-003"]
def ncrResumeCause (i : NcrInput) : Option String :=
  if i.state == .inactive && i.backhaulDegraded then some "mo-Signalling" else none

theorem degraded_stops_forwarding (i : NcrInput) (h : ncrResumeCause i = some "mo-Signalling") :
    ncrForwards i = false := by
  unfold ncrResumeCause at h
  split at h
  · rename_i hc; simp [ncrForwards, Bool.and_eq_true] at hc ⊢; intros; simp_all
  · simp at h

/-- Beam failure of the control link stops forwarding until BFR completes. -/
@[req "REQ-38300-4.9.3-004"]
theorem control_beam_failure_stops (i : NcrInput) (h : i.controlBeamFailure = true)
    (h' : i.bfrCompleted = false) : ncrForwards i = false := by
  simp [ncrForwards, h, h']

/-- OAM-provided configuration of an NCR node. -/
structure NcrConfig where
  allowedCells : List Nat := []
  forbiddenCells : List Nat := []
  accessBeams : List Nat := []
  oamViaPduSession : Bool := true
  deriving DecidableEq, Repr

/-- Cells the NCR-MT may connect to: the allowed list (if any) without the forbidden list. -/
@[req "REQ-38300-4.9.4-002"]
def ncrMayConnect (c : NcrConfig) (cell : Nat) : Bool :=
  (c.allowedCells.isEmpty || c.allowedCells.contains cell) && !c.forbiddenCells.contains cell

theorem ncr_forbidden_excluded (c : NcrConfig) (cell : Nat)
    (h : c.forbiddenCells.contains cell = true) : ncrMayConnect c cell = false := by
  simp only [ncrMayConnect, h]; simp

/-- The OAM transport may use the NCR-MT PDU session and OAM may give the access beams to both
the gNB and the NCR node. -/
@[req "REQ-38300-4.9.4-001" "REQ-38300-4.9.4-003"]
def ncrOamProvision (beams : List Nat) (c : NcrConfig) : NcrConfig × List Nat :=
  ({ c with accessBeams := beams, oamViaPduSession := true }, beams)

/-! ## NR Femto (4.10) -/

/-- How NG-C (and optionally NG-U) of a Femto node reaches the 5GC. -/
inductive FemtoPath where
  | direct
  | viaGateway (gw : Nat) (concentratesNgU : Bool)
  deriving DecidableEq, Repr

/-- The NG-C may go directly or through a gateway, which may also concentrate NG-U. -/
@[req "REQ-38300-4.10.1-001" "REQ-38300-4.10.1-002" "REQ-38300-4.10.1-003"]
def femtoPaths (gw : Option Nat) (concentrate : Bool) : FemtoPath :=
  match gw with
  | none => .direct
  | some g => .viaGateway g concentrate

/-- Functions of a gNB relevant to the Femto comparison. -/
inductive NodeFunction where
  | nasNodeSelection
  | radioResourceManagement
  | admissionControl
  | mobilityControl
  | userPlaneRouting
  deriving DecidableEq, Repr

/-- A Femto node has the gNB functions, except NAS node selection when it connects through a
gateway (which then does it). -/
@[req "REQ-38300-4.10.1-004"]
def femtoHasFunction (p : FemtoPath) (f : NodeFunction) : Bool :=
  match p, f with
  | .viaGateway .., .nasNodeSelection => false
  | _, _ => true

theorem femto_direct_is_gnb (f : NodeFunction) : femtoHasFunction .direct f = true := rfl

/-- The peers of a Femto node: at most one gateway, and then no AMF of its own. -/
structure FemtoPeers where
  gateway : Option Nat := none
  amfs : List Nat := []
  deriving DecidableEq, Repr

/-- A Femto node connects to one gateway at a time and not simultaneously to an AMF. -/
@[req "REQ-38300-4.10.2.1-001" "REQ-38300-4.10.2.1-002"]
def connectGateway (p : FemtoPeers) (gw : Nat) : Option FemtoPeers :=
  if p.gateway.isSome || !p.amfs.isEmpty then none else some { p with gateway := some gw }

theorem single_gateway (p p' : FemtoPeers) (g g' : Nat) (h : connectGateway p g = some p') :
    connectGateway p' g' = none := by
  unfold connectGateway at h
  split at h
  · simp at h
  · cases h; simp [connectGateway]

/-- TAI served by a node. -/
structure Tai where
  plmn : Nat
  tac : Nat
  deriving DecidableEq, Repr

/-- Every TAC and PLMN of the Femto node is also supported by its gateway. -/
@[req "REQ-38300-4.10.2.1-003"]
def gatewaySupports (femto gw : List Tai) : Bool := femto.all (gw.contains ·)

/-- UE information the Femto node forwards to the gateway in `INITIAL UE MESSAGE`. -/
structure InitialUeInfo where
  guami : Option Nat := none
  guamiType : Option Nat := none
  requestedNssai : Option (List Nat) := none
  deriving DecidableEq, Repr

/-- Whatever the UE provided of GUAMI, GUAMI type and Requested NSSAI is passed on. -/
@[req "REQ-38300-4.10.2.1-004"]
def femtoInitialUe (fromUe : InitialUeInfo) : InitialUeInfo := fromUe

/-- After a successful Xn handover started by the Femto node, a release request with the GW
Context Release Indication is sent to the gateway. -/
@[req "REQ-38300-4.10.2.1-005"]
def afterXnHandover (success initiatedByFemto : Bool) : Option (String × Bool) :=
  if success && initiatedByFemto then some ("UE CONTEXT RELEASE REQUEST", true) else none

/-! ### Overload and TAI reuse (4.10.2.3) -/

/-- The overload actions applied by a Femto node, per traffic class. -/
abbrev OverloadState := List (Nat × Nat)

/-- NGAP overload messages, as relayed by the gateway with the affected AMFs. -/
inductive OverloadMsg where
  | start (traffic action : Nat) (amfs : List Nat)
  | stop (traffic : Nat)
  deriving DecidableEq, Repr

/-- An action stays until `OVERLOAD STOP`; a new `OVERLOAD START` for the same traffic replaces it. -/
@[req "REQ-38300-4.10.2.3-002"]
def overloadStep (s : OverloadState) : OverloadMsg → OverloadState
  | .start t a _ => (t, a) :: s.filter (·.1 != t)
  | .stop t => s.filter (·.1 != t)

theorem overload_replaced (s : OverloadState) (t a a' : Nat) (m m' : List Nat) :
    overloadStep (overloadStep s (.start t a m)) (.start t a' m') =
      overloadStep s (.start t a' m') := by
  simp [overloadStep, List.filter_filter]

/-- The gateway should tell the Femto node which AMFs are affected. -/
@[req "REQ-38300-4.10.2.3-001"]
def relayOverload (affected : List Nat) (traffic action : Nat) : OverloadMsg :=
  .start traffic action affected

/-- A TAI used in one gateway is not used in another one. -/
@[req "REQ-38300-4.10.2.3-003"]
def gatewayTaisDisjoint : List (List Tai) → Bool
  | [] => true
  | g :: rest => rest.all (fun h => g.all (fun t => !h.contains t)) && gatewayTaisDisjoint rest

example : gatewayTaisDisjoint [[⟨1, 1⟩], [⟨1, 2⟩]] = true := by decide
example : gatewayTaisDisjoint [[⟨1, 1⟩], [⟨1, 1⟩]] = false := by decide

/-! ### NPN on Femto cells (4.10.4) -/

/-- How a Femto node activates a cell. -/
inductive FemtoCellKind where
  /-- A PLMN cell without CAG control. -/
  | plmnOnly
  /-- Shared by PLMN and PNI-NPN. -/
  | shared
  /-- NPN-only. -/
  | npnOnly
  deriving DecidableEq, Repr

/-- The SIB1 content relevant to access restriction. -/
structure FemtoSib1 where
  plmnIdentityList : Bool
  npnIdentityList : Bool
  cellReservedForOtherUse : Bool
  cagIds : List Nat
  deriving DecidableEq, Repr

/-- SIB1 broadcast for each activation; CAG identities only appear for NPN cells. -/
@[req "REQ-38300-4.10.4-001" "REQ-38300-4.10.4-002" "REQ-38300-4.10.4-003"
  "REQ-38300-4.10.4-004"]
def femtoSib1 (k : FemtoCellKind) (cags : List Nat) : FemtoSib1 :=
  match k with
  | .plmnOnly => ⟨true, false, false, []⟩
  | .shared => ⟨true, true, false, cags⟩
  | .npnOnly => ⟨false, true, true, cags⟩

/-- A UE may access the cell: through a PLMN identity if the cell is not reserved, or with an
allowed CAG-ID broadcast by the cell. -/
def femtoAccess (s : FemtoSib1) (ueAllowed : List Nat) : Bool :=
  (s.plmnIdentityList && !s.cellReservedForOtherUse) || s.cagIds.any (ueAllowed.contains ·)

theorem npnOnly_needs_cag (cags ue : List Nat) :
    femtoAccess (femtoSib1 .npnOnly cags) ue = cags.any (ue.contains ·) := by
  simp [femtoAccess, femtoSib1]

theorem legacy_access_plmn_cells (cags : List Nat) :
    femtoAccess (femtoSib1 .plmnOnly cags) [] = true ∧
      femtoAccess (femtoSib1 .shared cags) [] = true := by
  simp [femtoAccess, femtoSib1]

/-! ## Wireless Access Backhaul (4.11) -/

/-- Deployment of a WAB-node. -/
inductive WabMobility where
  | stationary
  | mobile
  deriving DecidableEq, Repr

/-- A WAB-node may be stationary or mobile. -/
@[req "REQ-38300-4.11-001"]
def wabMobilities : List WabMobility := [.stationary, .mobile]

end FiveGLean.TS38300
