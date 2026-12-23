/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23228.Services413

/-!
# TS 23.228 clauses 4.15, 4.16, 4.18 and 4.21: transit, multimedia telephony, number portability

IMS used as a transit network, application services in transit, the loopback decision and
Transit and Roaming Function, the multimedia telephony service and number portability.
-/

namespace FiveGLean.TS23228

open FiveGLean.Spec

/-! ## 4.15: transit -/

/-- The ways an IMS operator may use IMS for transit: for its own CS customers, or to
interconnect other networks and enterprises. -/
@[req "REQ-23228-4.15.1-001" "REQ-23228-4.15.2-001"]
inductive TransitCase where
  | csCustomers | interconnect | enterprise
  deriving DecidableEq, Repr

/-- The service point triggers of a transit invocation criterion, the same kind of information
as the initial filter criteria use. -/
structure TransitRequest where
  source : String
  destination : String
  method : String
  sessionCase : String
  headers : List (String × String) := []
  body : String := ""
  /-- Services already invoked on the request. -/
  invoked : List String := []
  deriving DecidableEq, Repr

/-- A transit criterion: a predicate over the request and the service it invokes. -/
@[req "REQ-23228-4.15.3-002" "REQ-23228-4.15.3-003" "REQ-23228-4.15.3-004"]
structure TransitCriterion where
  service : String
  applies : TransitRequest → Bool
  /-- Services that make this one unnecessary or harmful. -/
  conflictsWith : List String := []
  /-- Whether the service may be invoked again. -/
  repeatable : Bool := false

/-- Invocation of one criterion: suppressed when it conflicts with a service already invoked or
was already invoked and is not repeatable. -/
@[req "REQ-23228-4.15.3-001" "REQ-23228-4.15.3-005"]
def invoke (c : TransitCriterion) (r : TransitRequest) : TransitRequest :=
  if c.applies r && !c.conflictsWith.any r.invoked.contains &&
      (c.repeatable || !r.invoked.contains c.service) then
    { r with invoked := r.invoked ++ [c.service] }
  else r

theorem conflicting_not_invoked (c : TransitCriterion) (r : TransitRequest)
    (h : c.conflictsWith.any r.invoked.contains = true) : invoke c r = r := by
  simp [invoke, h]

theorem non_repeatable_once (c : TransitCriterion) (r : TransitRequest)
    (h : c.repeatable = false) (hm : c.service ∈ r.invoked) : invoke c r = r := by
  simp [invoke, h, hm]

/-- Transit criteria handle loops: processing a request again adds no new invocation of a
non-repeatable service. -/
theorem loop_no_duplicate (c : TransitCriterion) (r : TransitRequest)
    (h : c.repeatable = false) : invoke c (invoke c r) = invoke c r := by
  by_cases hc : (c.applies r && !c.conflictsWith.any r.invoked.contains &&
      (c.repeatable || !r.invoked.contains c.service)) = true
  · have hm : c.service ∈ (invoke c r).invoked := by
      unfold invoke
      rw [ite_eq_left hc]
      exact List.mem_append_right _ List.mem_cons_self
    exact non_repeatable_once c _ h hm
  · have he : invoke c r = r := by
      unfold invoke
      rw [ite_eq_right hc]
    rw [he, he]

/-! ### Optimal media routing and loopback -/

/-- An indication in signalling that an IBCF or TrGW should not apply Optimal Media Routing. -/
structure OmrControl where
  disallowed : Bool := false
  deriving DecidableEq, Repr

/-- Routing nodes control Optimal Media Routing by that indication; incoming IBCFs that support
it let the TrGW be bypassed when media is not routed through the originating home PLMN, and
outgoing IBCFs may anchor it. -/
@[req "REQ-23228-4.15.3-006" "REQ-23228-4.15.3-007" "REQ-23228-4.15.3-008"]
def anchorAtTrGw (indication : OmrControl) (ibcfSupportsOmr operatorAnchors : Bool) : Bool :=
  indication.disallowed || !ibcfSupportsOmr || operatorAnchors

theorem omr_bypass : anchorAtTrGw {} true false = false := rfl

theorem indication_forbids_omr (c : OmrControl) (s a : Bool) (h : c.disallowed = true) :
    anchorAtTrGw c s a = true := by
  simp [anchorAtTrGw, h]

/-- The information the HPLMN gives the VPLMN about a loopback: whether home routing was applied
and that this session set-up is a loopback leg. -/
structure LoopbackInfo where
  homeRouted : Option Bool
  loopback : Bool
  deriving DecidableEq, Repr

/-- The HPLMN decides loopback from local policy and from whether the VPLMN supports it, and
tells the VPLMN whether home routing was applied and that the leg is a loopback. -/
@[req "REQ-23228-4.15.3-009" "REQ-23228-4.15.3-010" "REQ-23228-4.15.3-011"]
def loopbackDecision (policy vplmnSupports : Bool) : Option LoopbackInfo :=
  if policy && vplmnSupports then some { homeRouted := some false, loopback := true }
  else none

theorem loopback_needs_support (p : Bool) : loopbackDecision p false = none := by
  simp [loopbackDecision]

theorem loopback_marked (p v : Bool) (i : LoopbackInfo) (h : loopbackDecision p v = some i) :
    i.loopback = true ∧ i.homeRouted.isSome = true := by
  unfold loopbackDecision at h
  split at h
  · obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl⟩
  · exact absurd h (by simp)

/-- The VPLMN applies the treatment of a loopback leg, different from any other incoming call. -/
@[req "REQ-23228-4.15.3-012"]
def legTreatment (i : Option LoopbackInfo) : String :=
  if i.any (·.loopback) then "loopback" else "incoming"

/-- Which node decides: the BGCF when the decision needs BGCF routing data, else the S-CSCF. -/
inductive LoopbackDecider where
  | bgcf | scscf
  deriving DecidableEq, Repr

@[req "REQ-23228-4.15.3-013" "REQ-23228-4.15.3-014"]
def loopbackDecider (needsBgcfData : Bool) : LoopbackDecider :=
  if needsBgcfData then .bgcf else .scscf

/-- The egress points a Transit and Roaming Function can choose. -/
inductive Egress where
  | mgcf | ibcf | icscf
  deriving DecidableEq, Repr

/-- The Transit and Roaming Function routes towards the terminating network through the egress
point that fits it. -/
@[req "REQ-23228-4.15.3-015"]
def selectEgress (toPstn ownNetwork : Bool) : Egress :=
  if toPstn then .mgcf else if ownNetwork then .icscf else .ibcf

/-- It may take the originating UE location into account to anchor media at a near egress, here
the candidate with the smallest distance. -/
@[req "REQ-23228-4.15.3-016"]
def nearest (distance : String → Nat) : List String → Option String
  | [] => none
  | x :: xs =>
    match nearest distance xs with
    | some y => some (if distance x ≤ distance y then x else y)
    | none => some x

theorem nearest_minimal (d : String → Nat) :
    ∀ (l : List String) (x : String), nearest d l = some x → ∀ y ∈ l, d x ≤ d y := by
  intro l
  induction l with
  | nil => simp [nearest]
  | cons a l ih =>
    intro x h y hy
    unfold nearest at h
    split at h
    · rename_i z hz
      have hmin := ih z hz
      obtain rfl := Option.some.inj h
      rcases List.mem_cons.1 hy with rfl | hy'
      · split
        · exact Nat.le_refl _
        · omega
      · have := hmin y hy'
        split <;> omega
    · rename_i hz
      obtain rfl := Option.some.inj h
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact Nat.le_refl _
      · cases l with
        | nil => exact absurd hy' List.not_mem_nil
        | cons b l => exact absurd hz (by unfold nearest; split <;> simp)

/-- The VPLMN may give the HPLMN a preferred Transit and Roaming Function; without one the HPLMN
uses the default address derived for that VPLMN. -/
@[req "REQ-23228-4.15.3-017" "REQ-23228-4.15.3-018"]
def trfAddress (preferred : Option String) (vplmn : String) : String :=
  preferred.getD ("trf." ++ vplmn)

theorem default_when_not_provided (v : String) : trfAddress none v = "trf." ++ v := rfl

/-- Without loopback to the VPLMN the HPLMN anchors the media itself, so signalling and media
are routed together. -/
@[req "REQ-23228-4.15.3-019" "REQ-23228-4.15.3-020"]
def mediaAnchor (loopbackUsed : Bool) : String := if loopbackUsed then "VPLMN" else "HPLMN"

/-! ## 4.16: multimedia telephony -/

/-- Deployment of the Telephony Application Server and the MRFC: they may be collocated when
media interaction is needed. -/
@[req "REQ-23228-4.16.1-001"]
structure TasDeployment where
  collocatedMrfc : Bool := false
  deriving DecidableEq, Repr

/-- The communication service identifier of multimedia telephony (the `mmtel` ICSI). -/
def mmtel : Icsi := { name := "urn:urn-7:3gpp-service.ims.icsi.mmtel" }

/-- Calls from the PSTN or CS domain are marked with the multimedia telephony identifier, and
the service is always identified by it. -/
@[req "REQ-23228-4.16.2-001" "REQ-23228-4.16.2-002"]
def markFromCs (supported : Bool) (r : ServiceRequest) : ServiceRequest :=
  if supported then { r with requested := [mmtel] } else r

theorem cs_calls_marked (r : ServiceRequest) : (markFromCs true r).actedOn = some mmtel := rfl

/-- The UE that knows the media policy of the operator may reserve bearers when it sends the
INVITE, marking resource reservation as needed for voice and video only. -/
@[req "REQ-23228-4.16.3-001" "REQ-23228-4.16.3-002"]
def needsReservation (media : String) : Bool := media == "audio" || media == "video"

theorem text_needs_no_reservation : needsReservation "text" = false := rfl

/-- On the terminating side, when no reservation is needed or resources are already there, the
P-CSCF may give session information to the PCRF/PCF already on the SDP offer. -/
@[req "REQ-23228-4.16.3-003"]
def informPolicyOnOffer (reservationNeeded available : Bool) : Bool :=
  !reservationNeeded || available

/-- The identity related trust services that a telephony AS (or any other AS) may perform when
configured by policy. -/
structure TasTrustPolicy where
  attestIdentity : Bool := false
  attestRcd : Bool := false
  assertPriority : Bool := false
  attestDiversion : Bool := false
  verifySignatures : Bool := false
  verifyRcd : Bool := false
  deriving DecidableEq, Repr

inductive TasStep where
  | attestIdentity | attestRcd | assertPriority | attestDiversion | verifySignature | verifyRcd
  deriving DecidableEq, Repr

/-- What the AS does for an originating request (which may be a priority or diverted session) and
for a terminating request with signatures. -/
@[req "REQ-23228-4.16.3-004" "REQ-23228-4.16.3-005" "REQ-23228-4.16.3-006"
  "REQ-23228-4.16.3-007"]
def tasOriginating (p : TasTrustPolicy) (priority diverted : Bool) : List TasStep :=
  (if p.attestIdentity then [.attestIdentity] else []) ++
  (if p.attestRcd then [.attestRcd] else []) ++
  (if p.assertPriority && priority then [.assertPriority] else []) ++
  (if p.attestDiversion && diverted then [.attestDiversion] else [])

@[req "REQ-23228-4.16.3-008" "REQ-23228-4.16.3-009"]
def tasTerminating (p : TasTrustPolicy) (signatures rcdSignature : Bool) : List TasStep :=
  (if p.verifySignatures && signatures then [.verifySignature] else []) ++
  (if p.verifyRcd && rcdSignature then [.verifyRcd] else [])

theorem nothing_by_default (a b : Bool) : tasOriginating {} a b = [] := rfl

theorem verify_only_signed (p : TasTrustPolicy) : tasTerminating p false false = [] := by
  simp [tasTerminating]

/-! ## 4.18 and 4.21 -/

/-- Number portability data comes from ENUM/DNS or from legacy PSTN/CS databases, and an MGCF
may query the latter over legacy interfaces; the databases themselves are not specified here. -/
@[req "REQ-23228-4.18.1-001" "REQ-23228-4.18.1-003"]
inductive PortabilitySource where
  | enum | legacyDatabase | mgcfLegacyInterface
  deriving DecidableEq, Repr

/-- The number portability parameters in SIP signalling are never removed by the IMS entities
that forward the call towards the PSTN. -/
@[req "REQ-23228-4.18.1-002"]
def forwardToPstn (headers : List (String × String)) : List (String × String) := headers

theorem portability_preserved (h : List (String × String)) (x : String × String) (hx : x ∈ h) :
    x ∈ forwardToPstn h := hx

/-- Overlap signalling support can live in different nodes, as the operator chooses. -/
@[req "REQ-23228-4.21-001"]
inductive OverlapNode where
  | applicationServer | ibcf | mgcf
  deriving DecidableEq, Repr

end FiveGLean.TS23228
