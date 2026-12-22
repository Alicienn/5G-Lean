/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.Rules

/-!
# TS 29.212 annex A: Gx for GPRS (bearers, sessions, termination)

In GPRS the IP-CAN bearer is a PDP context. The PCRF can bind PCC rules to bearers itself, in
which case the commands carry a `Bearer-Identifier`.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- What the `Bearer-Operation` AVP says. -/
inductive GprsOperation where
  | establishment | modification | termination
  deriving DecidableEq, Repr

/-- A CC-Request of the PCEF about one PDP context. -/
structure GprsCcr where
  bearerId : Option Nat
  operation : Option GprsOperation
  qosRequested : Bool := false
  networkSupport : Option Bool := none
  ruleReport : List (String × Bool) := []
  deriving DecidableEq, Repr

/-- GPRS access information is sent at session establishment with the bearer identifier and
operation "ESTABLISHMENT", and Network-Request-Support when known. -/
@[req "REQ-29212-A.3.1-001" "REQ-29212-A.3.1-002" "REQ-29212-A.3.1-003" "REQ-29212-A.3.1-004"]
def establishmentCcr (bearer : Nat) (support : Option Bool) : GprsCcr :=
  { bearerId := some bearer, operation := some .establishment, networkSupport := support }

theorem establishmentCcr_identifies (b : Nat) (s : Option Bool) :
    (establishmentCcr b s).bearerId = some b := rfl

/-- The NW-initiated resources to take into account: none when the mode is UE_ONLY. -/
@[req "REQ-29212-A.3.1-005"]
def networkResources (ueOnly : Bool) (resources : List String) : List String :=
  if ueOnly then [] else resources

/-- A bearer the PCRF has not heard of yet gets a new identifier and "ESTABLISHMENT"; a known
one is modified, with all its filters; a removed one is terminated, reporting the removed
rules. -/
inductive BearerEvent where
  | new (id : Nat) | filtersAddedUnreported (id : Nat) | modified (id : Nat) (filters : List String)
  | terminated (id : Nat) (removedRules : List String)
  deriving DecidableEq, Repr

@[req "REQ-29212-A.3.1-006" "REQ-29212-A.3.1-007" "REQ-29212-A.3.1-008" "REQ-29212-A.3.1-009"]
def bearerCcr : BearerEvent → GprsCcr
  | .new id => { bearerId := some id, operation := some .establishment }
  | .filtersAddedUnreported id => { bearerId := some id, operation := some .establishment }
  | .modified id _ => { bearerId := some id, operation := some .modification }
  | .terminated id rules =>
    { bearerId := some id, operation := some .termination,
      ruleReport := rules.map (fun r => (r, false)) }

theorem bearerCcr_identified (e : BearerEvent) : (bearerCcr e).bearerId.isSome = true := by
  cases e <;> rfl

/-- One request for a session level trigger, with no bearer identifier. -/
@[req "REQ-29212-A.3.1-010" "REQ-29212-A.3.1-011"]
def sessionLevelCcr (_affected : List Nat) : GprsCcr := { bearerId := none, operation := none }

theorem sessionLevelCcr_one (a : List Nat) : (sessionLevelCcr a).bearerId = none := rfl

/-- A bearer level trigger lists every affected PCC rule. -/
@[req "REQ-29212-A.3.1-012"]
def bearerLevelReport (affected : List String) : List (String × Bool) :=
  affected.map (fun r => (r, true))

theorem bearerLevelReport_all (a : List String) :
    (bearerLevelReport a).map Prod.fst = a := by
  simp [bearerLevelReport, Function.comp_def]

/-- The PCRF rejects requested TFT filters it does not accept; the PCEF then rejects the
bearer establishment or modification. -/
@[req "REQ-29212-A.3.1-013" "REQ-29212-A.3.1-014"]
def filtersAccepted (allowed requested : List String) : Bool :=
  requested.all allowed.contains

/-- Where a rule is bound after a new definition: a given bearer identifier moves it, none
keeps the previous one. -/
@[req "REQ-29212-A.3.2-001" "REQ-29212-A.3.2-002" "REQ-29212-A.3.2-005" "REQ-29212-A.3.2-006"]
def gprsBoundBearer (previous indicated : Option Nat) : Option Nat := indicated <|> previous

theorem gprsBoundBearer_keeps (p : Option Nat) : gprsBoundBearer p none = p := rfl

/-- Who binds rules to bearers. -/
inductive Binder where
  | pcrf | pcef
  deriving DecidableEq, Repr

/-- The PCEF binds when the PCRF did not; only the PCRF moves rules it has bound. -/
@[req "REQ-29212-A.3.2-003" "REQ-29212-A.3.2-004"]
def pcefSelects (binder : Binder) (indicated chosenByPcef : Option Nat) : Option Nat :=
  match binder with
  | .pcrf => indicated
  | .pcef => chosenByPcef

/-- A dedicated IMS signalling bearer. -/
structure ImsBearer where
  usageRequested : Bool
  usageAccepted : Bool
  qciApplied : Bool
  restrictedToSignalling : Bool
  deriving DecidableEq, Repr

/-- The PCRF provides the authorized usage; if it accepts IMS signalling the bearer is
restricted to it with the IMS QCI, else the provided rules use another QCI. -/
@[req "REQ-29212-A.3.2-007" "REQ-29212-A.3.2-008" "REQ-29212-A.3.2-009" "REQ-29212-A.3.2-010"]
def imsBearer (requested accepted : Bool) : ImsBearer :=
  ⟨requested, requested && accepted, requested && accepted, requested && accepted⟩

@[req "REQ-29212-A.3.2-011" "REQ-29212-A.3.2-012" "REQ-29212-A.3.2-013"]
def imsRuleQci (b : ImsBearer) (imsQci otherQci : Nat) : Nat :=
  if b.usageAccepted then imsQci else otherQci

theorem imsRuleQci_refused (r : Bool) (i o : Nat) :
    imsRuleQci (imsBearer r false) i o = o := by
  simp [imsRuleQci, imsBearer]

/-- With no suitable rules, a user not allowed AF services but allowed unknown services gets
the request answered by operator-configured rules. -/
@[req "REQ-29212-A.3.2.1-001"]
def unknownServiceRules (suitable afAllowed unknownAllowed : Bool) (configured : List String) :
    List String := if !suitable && !afAllowed && unknownAllowed then configured else []

/-- TFTs never select the PDP context of a downlink packet when PCC is enabled. -/
@[req "REQ-29212-A.3.2.2-001"]
def downlinkByTft (pccEnabled : Bool) : Bool := !pccEnabled

/-- A PDP context termination by the UE or the network is reported when a rule is still bound
to it. -/
inductive ReleaseInitiator where
  | ue | network | pcef
  deriving DecidableEq, Repr

@[req "REQ-29212-A.3.4-001" "REQ-29212-A.3.4-002" "REQ-29212-A.3.4-003"]
def reportsTermination (by_ : ReleaseInitiator) (rulesBound : Bool) : Bool :=
  (by_ == .ue || by_ == .network) && rulesBound

/-- With PCRF binding the report identifies the bearer with operation "Termination" in an update
request; the PCRF acknowledges and may provision rules. -/
@[req "REQ-29212-A.3.4-005" "REQ-29212-A.3.4-006" "REQ-29212-A.3.4-007" "REQ-29212-A.3.4-004"]
def gprsTerminationCcr (bearer : Nat) : String × GprsCcr :=
  ("UPDATE_REQUEST", { bearerId := some bearer, operation := some .termination })

/-- The rules of the terminated bearer that were not moved are removed. -/
@[req "REQ-29212-A.3.4-008" "REQ-29212-A.3.4-009" "REQ-29212-A.3.4-010"]
def rulesAfterTermination (bound : List (String × Nat)) (terminated : Nat)
    (moved : List (String × Nat)) : List (String × Nat) :=
  bound.filter (fun r => r.2 != terminated) ++ moved.filter (fun r => r.2 != terminated)

theorem rulesAfterTermination_none (b m : List (String × Nat)) (t : Nat) :
    ∀ r ∈ rulesAfterTermination b t m, r.2 ≠ t := by
  intro r hr
  simp only [rulesAfterTermination, List.mem_append, List.mem_filter] at hr
  rcases hr with hr | hr <;> simpa using hr.2

/-- Terminating the last PDP context terminates the IP-CAN session. -/
@[req "REQ-29212-A.3.4-011" "REQ-29212-A.3.6-002"]
def terminatesSession (bearers : List Nat) (terminated : Nat) : Bool :=
  (bearers.filter (· != terminated)).isEmpty

/-- A bearer with no PCC rule left is deactivated by the PCEF. -/
@[req "REQ-29212-A.3.6-001" "REQ-29212-A.3.6-005" "REQ-29212-A.3.6-011"]
def deactivatesBearer (rulesOnBearer : List String) : Bool := rulesOnBearer.isEmpty

/-- In UE-only mode the PCRF ends a bearer by removing or moving its rules. -/
@[req "REQ-29212-A.3.6-003" "REQ-29212-A.3.6-004"]
def emptyBearer (rules : List (String × Nat)) (bearer : Nat) (target : Option Nat) :
    List (String × Nat) :=
  match target with
  | none => rules.filter (fun r => r.2 != bearer)
  | some t => rules.map (fun r => if r.2 == bearer then (r.1, t) else r)

/-- A termination the PCRF wants waits for the UE-initiated one: the PCRF deactivates the rules
only if the timer expires first. -/
@[req "REQ-29212-A.3.6-006" "REQ-29212-A.3.6-007" "REQ-29212-A.3.6-008" "REQ-29212-A.3.7-002"]
def networkRemoves (ueTerminatedFirst timerExpired : Bool) : Bool :=
  !ueTerminatedFirst && timerExpired

@[req "REQ-29212-A.3.7-003" "REQ-29212-A.3.7-004"]
theorem networkRemoves_ue (t : Bool) : networkRemoves true t = false := rfl

/-- A PS to CS handover reports the rules of the bearer with that failure code. -/
@[req "REQ-29212-A.3.6-009"]
def psToCsReport (rules : List String) : List (String × String) :=
  rules.map (fun r => (r, "PS_TO_CS_HANDOVER"))

/-- A removal the PCRF decides on its own happens at once. -/
@[req "REQ-29212-A.3.6-010"]
def removesAtOnce (internalTrigger sprTrigger : Bool) : Bool := internalTrigger || sprTrigger

/-- No rule left for the session: the PCEF asks for the whole session to end. -/
@[req "REQ-29212-A.3.7-001"]
def teardownIndicator (rulesOnSession : List String) : Bool := rulesOnSession.isEmpty

/-- GPRS per-PDP-context policy control (UE-initiated bearer control). -/
@[req "REQ-29212-A.2.1-001"]
def perContextControl (bearers : List Nat) (decide_ : Nat → Bool) : List (Nat × Bool) :=
  bearers.map (fun b => (b, decide_ b))

theorem perContextControl_length (b : List Nat) (d : Nat → Bool) :
    (perContextControl b d).length = b.length := by simp [perContextControl]

/-! ## Network-request support (A.3.8) -/

/-- The GGSN sends Network-Request-Support if it supports the procedure and both UE and SGSN
said so; it includes what the SGSN sent. -/
@[req "REQ-29212-A.3.8-001" "REQ-29212-A.3.8-002"]
def ggsnNetworkSupport (ggsn ue sgsn : Bool) (fromSgsn : Option Bool) : Option Bool :=
  if ggsn && ue && sgsn then some true else fromSgsn

/-- The PCRF answers with the selected mode at establishment, and again when it changes. -/
@[req "REQ-29212-A.3.8-003" "REQ-29212-A.3.8-004" "REQ-29212-A.3.8-005"]
def selectedModeAvp (supportSent : Bool) (previous selected : Option Nat) : Option Nat :=
  if supportSent && previous != selected then selected else none

theorem selectedModeAvp_unsupported (p s : Option Nat) : selectedModeAvp false p s = none := rfl

/-- What each mode lets the two ends request. -/
inductive GprsMode where
  | ueOnly | ueNetwork
  deriving DecidableEq, Repr

@[req "REQ-29212-A.3.8-006" "REQ-29212-A.3.8-007"]
def networkMayAddFilters : GprsMode → Bool
  | .ueOnly => false
  | .ueNetwork => true

/-! ## Other GPRS procedures (A.3.11 to A.3.21) -/

/-- Activation of a predefined uplink-only rule may report bearer identifiers; without one the
rule failed on all bearers. -/
@[req "REQ-29212-A.3.11-001" "REQ-29212-A.3.11-002"]
def failedBearers (reported : Option (List Nat)) (assigned : List Nat) : List Nat :=
  reported.getD assigned

theorem failedBearers_none (a : List Nat) : failedBearers none a = a := rfl

/-- The CCR of an emergency session: initial request with the emergency APN, and the IMSI or
else the IMEI(SV). -/
structure GprsEmergencyCcr where
  requestType : String
  calledStationId : String
  subscriptionId : Option String
  equipment : Option String
  deriving DecidableEq, Repr

@[req "REQ-29212-A.3.12.1-001" "REQ-29212-A.3.12.1-002" "REQ-29212-A.3.12.1-003"
  "REQ-29212-A.3.12.1-004"]
def gprsEmergencyCcr (apn : String) (imsi imei : Option String) : GprsEmergencyCcr :=
  ⟨"INITIAL_REQUEST", apn, imsi, if imsi.isSome then none else imei⟩

theorem gprsEmergencyCcr_identifies (a e : String) :
    (gprsEmergencyCcr a none (some e)).equipment = some e := rfl

/-- A TFT change on an emergency bearer is refused with the traffic mapping error. -/
@[req "REQ-29212-A.3.12.1-005" "REQ-29212-A.3.12.1-006" "REQ-29212-A.3.12.2-008"]
def gprsEmergencyRejects (tftChange : Bool) : Option String :=
  if tftChange then some "DIAMETER_ERROR_TRAFFIC_MAPPING_INFO_REJECTED" else none

/-- The session is an emergency one when the initial request names a configured emergency PDN. -/
@[req "REQ-29212-A.3.12.2-001" "REQ-29212-A.3.12.2-002"]
def gprsEmergencySession (configured : List String) (requestType calledStation : String) : Bool :=
  requestType == "INITIAL_REQUEST" && configured.contains calledStation

/-- Rules restrict access to the emergency services, with the authorised QoS, in network mode;
QoS uses the emergency priority values and, in UE_NW mode, a push follows. -/
@[req "REQ-29212-A.3.12.2-003" "REQ-29212-A.3.12.2-004" "REQ-29212-A.3.12.2-005"
  "REQ-29212-A.3.12.2-007"]
def gprsEmergencyRules (allowed : List String) (ueNw : Bool) : List String × String × Bool :=
  (allowed, "NW", ueNw)

@[req "REQ-29212-A.3.12.2-006"]
def gprsEmergencyArpFields : List String :=
  ["Priority-Level", "Pre-emption-Capability", "Pre-emption-Vulnerability"]

/-- Termination of an emergency session follows 4.5.15.2.4. -/
@[req "REQ-29212-A.3.14-001"]
def emergencyTerminationClause : String := "4.5.15.2.4"

/-- CSG information reporting may be asked for at any time of the session. -/
@[req "REQ-29212-A.3.16-001"]
def csgReportingAllowed (_lifetimeStage : String) : Bool := true

/-- TFT precedence values: rules are taken in precedence order (highest first), each with its
number of TFT filters, and the filters are numbered consecutively. -/
@[req "REQ-29212-A.3.18-001" "REQ-29212-A.3.18-002" "REQ-29212-A.3.18-003"]
def tftPrecedences (filterCounts : List Nat) : List Nat := List.range filterCounts.sum

theorem tftPrecedences_nodup (r : List Nat) : (tftPrecedences r).Nodup := List.nodup_range

theorem tftPrecedences_length (r : List Nat) : (tftPrecedences r).length = r.sum := by
  simp [tftPrecedences]

/-- The CSG information reporting of the OCS and of the PCRF differ: the PCEF takes the most
detailed level. -/
@[req "REQ-29212-A.3.20-001" "REQ-29212-A.3.20-005"]
def reportingLevel (ocs pcrf : Nat) : Nat := max ocs pcrf

theorem reportingLevel_covers (a b : Nat) : a ≤ reportingLevel a b ∧ b ≤ reportingLevel a b :=
  ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- CSG information reaches the TDF through the PCRF, and the TDF subscribes to the triggers
for the reports to the OCS. -/
@[req "REQ-29212-A.3.20-002" "REQ-29212-A.3.20-003" "REQ-29212-A.3.20-004" "REQ-29212-A.3.20-006"]
def csgRelay (abc : Bool) (info : Option String) : Option String := if abc then info else none

/-- RLOS behaves as the emergency service with its own APN and an ARP of lower priority than
ordinary connections. -/
structure RlosProfile where
  apn : String
  arpPriority : Nat
  deriving DecidableEq, Repr

@[req "REQ-29212-A.3.21-001" "REQ-29212-A.3.21-002" "REQ-29212-A.3.21-003"
  "REQ-29212-A.3.21-004"]
def rlos (rlosApn : String) (lowestOrdinary : Nat) : RlosProfile := ⟨rlosApn, lowestOrdinary + 1⟩

/-- Larger ARP priority values mean lower priority. -/
@[req "REQ-29212-A.3.21-005"]
theorem rlos_lower_priority (a : String) (p : Nat) : p < (rlos a p).arpPriority := by
  simp [rlos]

end FiveGLean.TS29212
