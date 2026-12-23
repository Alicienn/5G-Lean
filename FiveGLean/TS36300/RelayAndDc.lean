/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36300.HomeNodes

/-!
# TS 36.300 clauses 4.7 to 4.12: relaying, DC roles, NB-IoT, local cache and NTN

The donor eNB acts towards the MME and the relay node as a proxy of S1 and X2; the clauses 4.9
to 4.12 are small architecture rules.
-/

namespace FiveGLean.TS36300

open FiveGLean.Spec

/-! ## The donor eNB as an S1/X2 proxy (4.7.2 to 4.7.6) -/

/-- The relay node's O&M address is allocated by the P-GW function of the DeNB; if it is not
routable from the O&M domain it is reached through NAT. -/
@[req "REQ-36300-4.7.2-001" "REQ-36300-4.7.2-002"]
def rnOamReachable (routable natConfigured : Bool) : Bool := routable || natConfigured

theorem rn_oam_nat : rnOamReachable false true = true := rfl

/-- A non-UE-dedicated S1 message received by the DeNB from one side triggers the procedures on
the other side: from the MME towards the relay nodes, or from a relay node towards the MMEs. -/
@[req "REQ-36300-4.7.4-001" "REQ-36300-4.7.4-003"]
def denbFanOut (fromMme : Bool) (rns mmes : List Nat) : List Nat := if fromMme then rns else mmes

theorem fanOut_from_mme (rns mmes : List Nat) : denbFanOut true rns mmes = rns := rfl

/-- The DeNB may wait for the responses of all involved nodes and aggregate them; it answers
only when every expected node has responded. -/
@[req "REQ-36300-4.7.4-002" "REQ-36300-4.7.4-010"]
def aggregate (expected : List Nat) (responses : List (Nat × Nat)) : Option (List Nat) :=
  if expected.all fun n => responses.any fun r => r.1 = n then
    some (responses.map Prod.snd) else none

theorem aggregate_waits (expected : List Nat) (responses : List (Nat × Nat)) (n : Nat)
    (h : n ∈ expected) (hr : ∀ r ∈ responses, r.1 ≠ n) : aggregate expected responses = none := by
  have : (expected.all fun n => responses.any fun r => r.1 = n) = false := by
    rw [List.all_eq_false]
    refine ⟨n, h, ?_⟩
    simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
    intro x hx
    exact hr x hx
  simp [aggregate, this]

/-- Where the DeNB relays X2 messages: the relay nodes, and neighbouring eNBs it has X2 with. -/
@[req "REQ-36300-4.7.4-007" "REQ-36300-4.7.4-008"]
def denbX2Peers (rns neighbours : List Nat) (fromRn : Bool) (sender : Nat) : List Nat :=
  (if fromRn then neighbours ++ rns.filter (· ≠ sender) else rns)

/-- A cell-related X2 message is passed to the nodes of the cell it names. -/
@[req "REQ-36300-4.7.4-009"]
def denbCellRelay (cellOwner : Nat → Option Nat) (cells : List Nat) : List Nat :=
  cells.filterMap cellOwner

/-- A relay node may request its RN-specific configuration when it sets up its RRC connection
and the DeNB may start the configuration signalling; it also may reconfigure it later. -/
@[req "REQ-36300-4.7.5-001" "REQ-36300-4.7.6.3-001"]
def rnConfigTrigger (rnRequested denbInitiated : Bool) : Bool := rnRequested || denbInitiated

/-- A relay node ignores the public warning system information of its DeNB. -/
@[req "REQ-36300-4.7.5-002"]
def rnAppliesSystemInformation (pwsSib : Bool) : Bool := !pwsSib

theorem rn_ignores_pws : rnAppliesSystemInformation true = false := rfl

/-- The relay node regards X2 between DeNB and a neighbour as available once an eNB
CONFIGURATION UPDATE shows served cells of that neighbour. -/
@[req "REQ-36300-4.7.6.5-001"]
def x2AvailableToNeighbour (servedCellOwners : List Nat) (neighbour : Nat) : Bool :=
  servedCellOwners.contains neighbour

/-- Handover for a UE under a relay node. The DeNB may give the GUMMEI of the serving MME; if it
is not known the node tries X2 first and may fall back to S1 after a failure. -/
inductive RnHandover where
  | x2WithGummei | x2Attempt | s1
  deriving DecidableEq, Repr

@[req "REQ-36300-4.7.6.6-001" "REQ-36300-4.7.6.6-002"]
def rnHandover (gummei : Option Nat) (x2Failed : Bool) : RnHandover :=
  match gummei with
  | some _ => .x2WithGummei
  | none => if x2Failed then .s1 else .x2Attempt

theorem rn_falls_back_to_s1 : rnHandover none true = .s1 := rfl

/-! ## OAM of relay nodes (4.7.7) -/

/-- The connection between relay node and its O&M may be direct or through trusted hops. -/
@[req "REQ-36300-4.7.7.1-001"]
def oamPathSecure (hops : List Nat) (trusted : Nat → Bool) : Bool := hops.all trusted

theorem direct_oam_secure (t : Nat → Bool) : oamPathSecure [] t = true := rfl

inductive OamTraffic where | config | alarm | command | counter | softwareDownload
  deriving DecidableEq, Repr

/-- Priority class of O&M traffic, 1 highest. -/
@[req "REQ-36300-4.7.7.2-002" "REQ-36300-4.7.7.2-004"]
def oamPriority : OamTraffic → Nat
  | .alarm | .command => 1
  | .config => 2
  | .counter => 3
  | .softwareDownload => 4

theorem alarms_before_counters : oamPriority .alarm < oamPriority .counter ∧
    oamPriority .alarm < oamPriority .softwareDownload := by decide

/-- A committed configuration change has to take effect quickly: its delay bound is tighter than
that of counters, which need not be real time although they are bursty. -/
@[req "REQ-36300-4.7.7.2-001" "REQ-36300-4.7.7.2-007"]
def oamDelaySensitive : OamTraffic → Bool
  | .alarm | .command | .config => true
  | .counter | .softwareDownload => false

/-- Bearer chosen for a kind of O&M traffic. -/
inductive OamBearer where
  | dedicated (alwaysPresent : Bool)
  | sharedWithS1X2
  | withUserPlane
  deriving DecidableEq, Repr

/-- Alarms may use a dedicated bearer or the one of S1/X2; downloads a dedicated non-GBR bearer
(present all the time or set up on a trigger) or the user plane traffic. -/
@[req "REQ-36300-4.7.7.2-003" "REQ-36300-4.7.7.2-005" "REQ-36300-4.7.7.2-006"]
def oamBearerAllowed : OamTraffic → OamBearer → Bool
  | .alarm, .dedicated _ | .alarm, .sharedWithS1X2 => true
  | .command, .dedicated _ | .command, .sharedWithS1X2 => true
  | .softwareDownload, .dedicated _ | .softwareDownload, .withUserPlane => true
  | .config, _ | .counter, _ => true
  | _, _ => false

theorem download_not_on_signalling : oamBearerAllowed .softwareDownload .sharedWithS1X2 = false :=
  rfl

/-! ## SIPTO@LN with stand-alone gateway (4.8.3) -/

/-- The MME may relocate the S-GW without UE mobility. -/
@[req "REQ-36300-4.8.3-001"]
def mayRelocateSgw (betterSgw current : Nat) : Bool := betterSgw != current

/-- After a handover a SIPTO@LN PDN connection is kept only when both eNBs are in the same local
home network. -/
@[req "REQ-36300-4.8.3-002"]
def siptoPdnKept (sourceLhn targetLhn : Option Nat) : Bool :=
  match sourceLhn, targetLhn with
  | some a, some b => a == b
  | _, _ => false

theorem sipto_released_across_lhn (a b : Nat) (h : a ≠ b) :
    siptoPdnKept (some a) (some b) = false := by
  simp [siptoPdnKept, h]

/-! ## Dual connectivity roles (4.9) -/

inductive DcRole where | menb | senb
  deriving DecidableEq, Repr

/-- The role of an eNB is per UE: the same eNB may be master for one UE and secondary for
another. -/
@[req "REQ-36300-4.9.1-001" "REQ-36300-4.9.3.1-001"]
def dcRole (enb ue : Nat) (master : Nat → Nat) : DcRole := if master ue = enb then .menb else .senb

theorem roles_independent_per_ue (master : Nat → Nat) (e u v : Nat) (hu : master u = e)
    (hv : master v ≠ e) : dcRole e u master = .menb ∧ dcRole e v master = .senb := by
  simp [dcRole, hu, hv]

/-- At a SeNB change towards a hybrid HeNB with the same CSG id, the MeNB may reuse the result
of the membership verification of the first HeNB. -/
@[req "REQ-36300-4.9.3.3-001"]
def reuseMembership (oldCsg newCsg : Nat) (oldResult : Bool) (splitBearer : Bool) : Option Bool :=
  if splitBearer && oldCsg == newCsg then some oldResult else none

theorem reuse_only_same_csg (a b : Nat) (r s : Bool) (h : a ≠ b) : reuseMembership a b r s = none := by
  cases s <;> simp [reuseMembership, h]

inductive LipaRelease where | senbModification | ueContextRelease
  deriving DecidableEq, Repr

/-- Before a handover the MeNB releases the SeNB resources of a LIPA bearer. -/
@[req "REQ-36300-4.9.3.4-001"]
def releaseLipaBeforeHandover (lipaBearerOnSenb : Bool) (onlyBearer : Bool) : Option LipaRelease :=
  if lipaBearerOnSenb then
    some (if onlyBearer then .ueContextRelease else .senbModification)
  else none

theorem lipa_bearer_always_released (o : Bool) : (releaseLipaBeforeHandover true o).isSome = true := by
  cases o <;> rfl

/-! ## NB-IoT, local cache and NTN architecture (4.10 to 4.12) -/

/-- A feature not used for NB-IoT need not be supported by nodes and UEs that only do NB-IoT. -/
@[req "REQ-36300-4.10-001"]
def featureRequired (onlyNbIot usedByNbIot : Bool) : Bool := !onlyNbIot || usedByNbIot

theorem nbiot_only_may_skip : featureRequired true false = false := rfl

/-- The UE may tell in the uplink PDCP PDU whether the data go to the local cache entity. -/
structure UplinkPdu where
  payload : List Nat
  toLocalCache : Option Bool
  deriving DecidableEq, Repr

@[req "REQ-36300-4.11-001" "REQ-36300-4.11-002"]
def markLocalCache (allowed : Bool) (toCache : Bool) (payload : List Nat) : UplinkPdu :=
  { payload, toLocalCache := if allowed then some toCache else none }

theorem no_mark_unless_allowed (b : Bool) (p : List Nat) :
    (markLocalCache false b p).toLocalCache = none := rfl

/-- NTN payloads, their gateways and serving eNBs. -/
structure NtnTopology where
  gatewayOf : List (Nat × Nat)
  enbOf : List (Nat × Nat)
  regenerative : List Nat
  isl : List (Nat × Nat)

/-- A gateway serves several payloads and a payload several eNBs; inter-satellite links end at
regenerative payloads only. -/
@[req "REQ-36300-4.12-001" "REQ-36300-4.12-002" "REQ-36300-4.12-003"]
def NtnTopology.valid (t : NtnTopology) : Bool :=
  t.isl.all fun l => t.regenerative.contains l.1 && t.regenerative.contains l.2

def NtnTopology.payloadsOf (t : NtnTopology) (gw : Nat) : List Nat :=
  (t.gatewayOf.filter (·.2 = gw)).map Prod.fst

theorem valid_isl_regenerative (t : NtnTopology) (h : t.valid = true) (l : Nat × Nat)
    (hl : l ∈ t.isl) : l.1 ∈ t.regenerative ∧ l.2 ∈ t.regenerative := by
  have := List.all_eq_true.mp h l hl
  simpa using this

end FiveGLean.TS36300
