/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.GprsQos

/-!
# TS 29.212 annex B: Gx for 3GPP accesses (E-UTRAN, GERAN/UTRAN, S-GW)

TFT operations of the UE, the default bearer, APN-AMBR handling on the Gn/Gp interface and
IMS signalling bearers.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The TFT operations of a UE resource modification. -/
inductive TftOperation where
  | createNew | deleteExisting | replaceFilters | deleteFilters | addFilters | noOperation
  deriving DecidableEq, Repr

/-- The `Packet-Filter-Operation` for each TFT operation. -/
@[req "REQ-29212-B.3.1-013" "REQ-29212-B.3.1-014" "REQ-29212-B.3.1-015" "REQ-29212-B.3.1-016"]
def filterOperation : TftOperation → String
  | .createNew => "ADDITION"
  | .deleteExisting => "DELETION"
  | .replaceFilters => "MODIFICATION"
  | .deleteFilters => "DELETION"
  | .addFilters => "MODIFICATION"
  | .noOperation => "MODIFICATION"

@[req "REQ-29212-B.3.1-017" "REQ-29212-B.3.1-018"]
theorem filterOperation_rows :
    filterOperation .deleteExisting = "DELETION" ∧ filterOperation .noOperation = "MODIFICATION" :=
  ⟨rfl, rfl⟩

/-- One `Packet-Filter-Information` of a resource request: an identifier, filter attributes or
both. -/
structure UeFilterInfo where
  identifier : Option Nat
  attributes : Option String
  deriving DecidableEq, Repr

/-- A UE request for a QoS change without new filters lists the identifiers of its filters and
the requested QoS; with no network filter on the bearer the QCI may be updated. In MS/NW mode
the SDF filter identifiers matching the TFT parameters are listed too. -/
@[req "REQ-29212-B.3.1-003" "REQ-29212-B.3.1-004" "REQ-29212-B.3.1-007" "REQ-29212-B.3.1-008"]
def qosOnlyRequest (ueFilters : List Nat) : List UeFilterInfo × String :=
  (ueFilters.map (fun i => ⟨some i, none⟩), "MODIFICATION")

@[req "REQ-29212-B.3.1-005" "REQ-29212-B.3.1-006"]
def identifiersOnGx (ueOnly : Bool) (assigned sdfMatching : List Nat) : List Nat :=
  if ueOnly then assigned else assigned ++ sdfMatching

/-- Adding filters to a TFT: the new ones without identifier, the existing ones by identifier
only, and the requested QoS. -/
@[req "REQ-29212-B.3.1-009" "REQ-29212-B.3.1-010" "REQ-29212-B.3.1-011" "REQ-29212-B.3.1-012"]
def addFiltersRequest (new : List String) (existing : List Nat) : List UeFilterInfo :=
  new.map (fun a => ⟨none, some a⟩) ++ existing.map (fun i => ⟨some i, none⟩)

theorem addFiltersRequest_new (n : List String) (e : List Nat) :
    ∀ f ∈ n.map (fun a => (⟨none, some a⟩ : UeFilterInfo)), f ∈ addFiltersRequest n e ∧
      f.identifier = none := by
  intro f hf
  refine ⟨List.mem_append_left _ hf, ?_⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
  rfl

/-- The RAT type is always part of the establishment, and the support of network-initiated
procedures is reported over Gx. -/
@[req "REQ-29212-B.3.1-001" "REQ-29212-B.3.1-002"]
def epsEstablishmentAvps (support : Bool) : List String :=
  ["RAT-Type"] ++ if support then ["Network-Request-Support"] else []

theorem ratType_included (s : Bool) : "RAT-Type" ∈ epsEstablishmentAvps s := by
  simp [epsEstablishmentAvps]

/-- On GERAN and UTRAN the PCRF echoes the UE's filters in the rule; new flows added to an
existing rule keep its QCI and ARP. -/
structure EpsRule where
  filters : List String
  qci : Nat
  arp : Nat
  deriving DecidableEq, Repr

@[req "REQ-29212-B.3.1-019" "REQ-29212-B.3.1-020"]
def addFlows (r : EpsRule) (newFilters : List String) : EpsRule :=
  { r with filters := r.filters ++ newFilters }

theorem addFlows_keeps (r : EpsRule) (n : List String) :
    (addFlows r n).qci = r.qci ∧ (addFlows r n).arp = r.arp := ⟨rfl, rfl⟩

@[req "REQ-29212-B.3.1-021"]
def ruleForNewTft (filters : List String) (qci arp : Nat) : EpsRule := ⟨filters, qci, arp⟩

/-- Installing a rule removes the rules the PCRF had bound to the same bearer, then reports. -/
@[req "REQ-29212-B.3.1-022"]
def replaceOnBearer (bound : List (String × Nat)) (bearer : Nat) (new : String) :
    List (String × Nat) × String :=
  (bound.filter (fun r => r.2 != bearer) ++ [(new, bearer)], "UPDATE_REQUEST")

/-- Deleting a whole TFT should come with a replacement rule. -/
@[req "REQ-29212-B.3.1-023"]
def tftDeletionRules (removed replacement : List String) : List String × List String :=
  (removed, replacement)

/-- On E-UTRAN the PCRF authorizes exactly the requested QoS or rejects with 5140, which makes
the PCEF reject the modification. -/
@[req "REQ-29212-B.3.1-024" "REQ-29212-B.3.1-025" "REQ-29212-B.3.1-026"]
def eutranDecision (authorisable : Bool) (requested : GprsBitrates) : Nat ⊕ GprsBitrates :=
  if authorisable then .inr requested else .inl 5140

theorem eutranDecision_exact (b : Bool) (r q : GprsBitrates) (h : eutranDecision b r = .inr q) :
    q = r := by
  cases b <;> simp [eutranDecision] at h
  exact h.symm

/-! ## IMS signalling and the default bearer (B.3.2) -/

/-- A dedicated IMS bearer is requested through the PCEF on GTP accesses and the BBERF on PMIP
ones. -/
@[req "REQ-29212-B.3.2-001" "REQ-29212-B.3.2-002"]
def imsBearerNode (pmip : Bool) : String := if pmip then "BBERF" else "PCEF"

/-- The answer to a Bearer-Usage of the default bearer; IMS signalling accepted restricts the
bearer to it with its QCI, else the rules use another QCI. -/
@[req "REQ-29212-B.3.2-003" "REQ-29212-B.3.2-004" "REQ-29212-B.3.2-005" "REQ-29212-B.3.2-006"]
def defaultBearerUsage (requested accepted : Bool) : ImsBearer := imsBearer requested accepted

@[req "REQ-29212-B.3.2-007" "REQ-29212-B.3.2-008"]
def modificationUsage (requested accepted : Bool) (imsQci otherQci : Nat) : Nat :=
  imsRuleQci (imsBearer requested accepted) imsQci otherQci

theorem modificationUsage_accepted (i o : Nat) : modificationUsage true true i o = i := rfl

/-- The PCEF gives the UE no packet filter on the default bearer at establishment. -/
@[req "REQ-29212-B.3.2-009"]
def defaultBearerFilters : List String := []

/-- The APN policy at establishment: unconditional and, possibly, conditional and time
conditioned. -/
@[req "REQ-29212-B.3.3.1-001" "REQ-29212-B.3.3.1-002"]
def epsApnPolicy (authorised : Nat) (conditional : List (String × Nat)) : ApnPolicy :=
  ⟨authorised, conditional⟩

/-- A serving network limits the GBR of GBR rules; the PCRF learns the RAT from RAT_CHANGE. -/
@[req "REQ-29212-B.3.3.5-001" "REQ-29212-B.3.3.5-002"]
def epsCappedGbr (limit gbr : Nat) : Nat := cappedGbr limit gbr

/-- When the PCRF changes the default bearer's QoS it changes the rules meant to share it, and
the PCEF or BBERF binds again. -/
@[req "REQ-29212-B.3.3.6-001" "REQ-29212-B.3.3.6-002"]
def followDefaultBearer (rules : List (String × EpsRule × Bool)) (qci arp : Nat) :
    List (String × EpsRule × Bool) :=
  rules.map (fun r => if r.2.2 then (r.1, { r.2.1 with qci := qci, arp := arp }, true) else r)

theorem followDefaultBearer_length (r : List (String × EpsRule × Bool)) (q a : Nat) :
    (followDefaultBearer r q a).length = r.length := by simp [followDefaultBearer]

/-- E-UTRAN filters are derived from TS 24.008. -/
@[req "REQ-29212-B.3.4-001"]
def eutranFilterSource : String := "3GPP TS 24.008"

@[req "REQ-29212-B.3.5-001"]
def bcmClause : String := "4.5.10"

/-! ## CSG information (B.3.8, B.3.10) -/

/-- The PCRF may ask for CSG information reporting at any time. -/
@[req "REQ-29212-B.3.8-001"]
def epsCsgReportingAllowed (_stage : String) : Bool := true

/-- On the S-GW side the information travels through the PCRF to the P-GW or, with ABC, to the
TDF, which subscribe to the triggers. -/
@[req "REQ-29212-B.3.10.1-001" "REQ-29212-B.3.10.2-001" "REQ-29212-B.3.10.2-002"]
def csgRoute (abc : Bool) (info : Option String) : Option (String × String) :=
  info.map (fun i => (if abc then "TDF" else "P-GW", i))

@[req "REQ-29212-B.3.10.2-003" "REQ-29212-B.3.10.2-004" "REQ-29212-B.3.10.2-005"]
def csgTriggers : List String :=
  ["USER_CSG_INFORMATION_CHANGE", "USER_CSG_HYBRID_SUBSCRIBED_INFORMATION_CHANGE",
    "USER_CSG_HYBRID_UNSUBSCRIBED_INFORMATION_CHANGE"]

/-! ## CS to PS handover (B.3.12) -/

/-- State of the voice media during a CS to PS handover. -/
structure CsToPs where
  subscribed : Bool
  handover : Bool
  voiceOnDefault : Bool
  awaitsAllocation : Bool
  deriving DecidableEq, Repr

/-- If the operator requires a decision, the PCRF subscribes to the event; on detection it
allows voice on the default bearer, and on the first voice media authorized over Rx it asks for
the allocation notification. -/
@[req "REQ-29212-B.3.12-001" "REQ-29212-B.3.12-002" "REQ-29212-B.3.12-003"
  "REQ-29212-B.3.12-004"]
def csToPsDetected (s : CsToPs) : CsToPs := { s with handover := true, voiceOnDefault := true }

@[req "REQ-29212-B.3.12-005"]
def firstVoiceAuthorized (s : CsToPs) : CsToPs := { s with awaitsAllocation := true }

/-- Once the dedicated resources are allocated, the decision is revoked and the voice rules
leave the default bearer. -/
@[req "REQ-29212-B.3.12-006" "REQ-29212-B.3.12-007"]
def voiceAllocated (s : CsToPs) : CsToPs :=
  if s.awaitsAllocation then { s with voiceOnDefault := false, awaitsAllocation := false } else s

theorem voiceAllocated_after (s : CsToPs) (h : s.awaitsAllocation = true) :
    (voiceAllocated s).voiceOnDefault = false := by simp [voiceAllocated, h]

/-- TFT filter precedences, as in A.3.18, for PCEF and BBERF. -/
@[req "REQ-29212-B.3.13-001" "REQ-29212-B.3.13-002" "REQ-29212-B.3.13-003"]
def epsTftPrecedences (filterCounts : List Nat) : List Nat := tftPrecedences filterCounts

theorem epsTftPrecedences_nodup (c : List Nat) : (epsTftPrecedences c).Nodup :=
  tftPrecedences_nodup c

/-- A required access information report makes the PCEF or BBERF send the matching bearer
request. -/
@[req "REQ-29212-B.3.15-001"]
def accessReportRequest (trigger : Bool) (operation : String) : Option String :=
  if trigger then
    some (match operation with
      | "install" => "Bearer Setup Request"
      | "modify" => "Update Bearer Request"
      | _ => "Delete Bearer Request")
  else none

/-- The S-GW may send the maximum packet loss rates of VoLTE; the PCEF takes the lowest of
those sharing the QCI 1 bearer. -/
@[req "REQ-29212-B.3.18-001" "REQ-29212-B.3.18-002"]
def lowestPlr (values : List Nat) : Option Nat := values.min?

end FiveGLean.TS29212
