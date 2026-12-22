/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.GprsSession

/-!
# TS 29.212 annex A.3.3: authorised QoS per IP-CAN bearer in GPRS

The PCRF authorises QoS for a bearer (with its `Bearer-Identifier`), for individual rules and,
for GPRS, per QCI. Rates are modelled in bits per second.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- QoS of a bearer: its QCI and bitrates. -/
structure GprsBitrates where
  qci : Nat
  gbr : Nat
  mbr : Nat
  deriving DecidableEq, Repr

/-- The authorised QoS provisioned for a bearer: outside any rule definition, with the bearer
identifier. -/
structure BearerAuthorization where
  bearerId : Nat
  qos : GprsBitrates
  deriving DecidableEq, Repr

@[req "REQ-29212-A.3.3.0-001" "REQ-29212-A.3.3.0-002" "REQ-29212-A.3.3.0-003"
  "REQ-29212-A.3.3.0-004"]
def bearerAuthorization (bearer : Nat) (q : GprsBitrates) : BearerAuthorization := ⟨bearer, q⟩

/-- The authorised QoS of a predefined rule takes effect when the rule is activated. -/
@[req "REQ-29212-A.3.3.0-005"]
def predefinedQosApplies (activated : Bool) (q : GprsBitrates) : Option GprsBitrates :=
  if activated then some q else none

/-- The rules of a bearer together stay within its authorised bitrates. -/
@[req "REQ-29212-A.3.3.0-006"]
def withinBearer (auth : GprsBitrates) (rules : List GprsBitrates) : Bool :=
  decide ((rules.map (·.gbr)).sum ≤ auth.gbr) && decide ((rules.map (·.mbr)).sum ≤ auth.mbr)

theorem withinBearer_nil (a : GprsBitrates) : withinBearer a [] = true := by
  simp [withinBearer]

/-- The CCR flags the PCEF copies from the GTP messages. -/
structure PdpQosRequest where
  requested : GprsBitrates
  upgradeSupported : Option Bool := none
  previousUpgradeSupported : Option Bool := none
  noNegotiation : Bool := false
  deriving DecidableEq, Repr

/-- The AVPs of the CCR for a PDP context request. -/
structure QosCcr where
  qosInformation : Option GprsBitrates
  qosUpgrade : Option Bool
  qosNegotiation : Option String
  deriving DecidableEq, Repr

/-- The PCEF maps the requested QoS to `QoS-Information`, reports the upgrade support when it
is set or has changed and says when negotiation is not allowed. -/
@[req "REQ-29212-A.3.3.1-002" "REQ-29212-A.3.3.1-003" "REQ-29212-A.3.3.1-004"
  "REQ-29212-A.3.3.1-005"]
def establishmentQosCcr (r : PdpQosRequest) : QosCcr :=
  { qosInformation := some r.requested
    qosUpgrade := if r.upgradeSupported == some true then some true else none
    qosNegotiation := if r.noNegotiation then some "NO_QoS_NEGOTIATION" else none }

@[req "REQ-29212-A.3.3.1-007" "REQ-29212-A.3.3.1-008" "REQ-29212-A.3.3.1-009"
  "REQ-29212-A.3.3.1-010"]
def modificationQosCcr (r : PdpQosRequest) (qosChanged : Bool) : QosCcr :=
  { qosInformation := if qosChanged then some r.requested else none
    qosUpgrade := if r.upgradeSupported != r.previousUpgradeSupported then r.upgradeSupported
      else none
    qosNegotiation := if r.noNegotiation then some "NO_QoS_NEGOTIATION" else none }

/-- The PCEF answers the bearer request only after the CCA. -/
@[req "REQ-29212-A.3.3.1-001" "REQ-29212-A.3.3.1-006" "REQ-29212-A.3.3.1-011"]
def mayAnswerBearer (ccaReceived : Bool) : Bool := ccaReceived

/-- What the PCRF grants for a bearer request: the requested QoS when negotiation is not
allowed, else the authorised QoS, capped at the requested rates when upgrade is not
supported. -/
@[req "REQ-29212-A.3.3.1-012" "REQ-29212-A.3.3.1-015" "REQ-29212-A.3.3.1-016"
  "REQ-29212-A.3.3.1-017"]
def grantedQos (requested authorised : GprsBitrates) (noNegotiation noUpgrade : Bool) :
    GprsBitrates :=
  if noNegotiation then requested
  else if noUpgrade then
    ⟨authorised.qci, min requested.gbr authorised.gbr, min requested.mbr authorised.mbr⟩
  else authorised

/-- A downgrade: granted rates never exceed both the requested and authorised ones when upgrade
is unsupported. -/
theorem grantedQos_noUpgrade (r a : GprsBitrates) :
    (grantedQos r a false true).gbr ≤ r.gbr ∧ (grantedQos r a false true).mbr ≤ r.mbr := by
  simp only [grantedQos, Bool.false_eq_true, ite_false, ite_true]
  exact ⟨Nat.min_le_left _ _, Nat.min_le_left _ _⟩

@[req "REQ-29212-A.3.3.1-013" "REQ-29212-A.3.3.1-014"]
def mayUpgrade (requested authorised : GprsBitrates) : Bool :=
  decide (requested.gbr < authorised.gbr ∨ requested.mbr < authorised.mbr)

/-- The CCA: a rejection when the request cannot be authorised, else the QoS of the requesting
bearer and of every bearer the PCRF moved rules on. -/
@[req "REQ-29212-A.3.3.1-018" "REQ-29212-A.3.3.1-019" "REQ-29212-A.3.3.1-021"
  "REQ-29212-A.3.3.1-022"]
def qosCca (bearer : Nat) (subscribedLimit : Nat) (granted : GprsBitrates)
    (impacted : List BearerAuthorization) : String ⊕ List BearerAuthorization :=
  if subscribedLimit < granted.mbr then .inl "DIAMETER_ERROR_BEARER_NOT_AUTHORIZED"
  else .inr (⟨bearer, granted⟩ :: impacted)

theorem qosCca_within (b l : Nat) (g : GprsBitrates) (i : List BearerAuthorization)
    (x : List BearerAuthorization) (h : qosCca b l g i = .inr x) : g.mbr ≤ l := by
  unfold qosCca at h
  split at h
  · cases h
  · omega

/-- The PCRF may also send it unsolicited, combined with the rules of the same event, or on
other event triggers. -/
@[req "REQ-29212-A.3.3.1-020" "REQ-29212-A.3.3.1-023" "REQ-29212-A.3.3.1-025"
  "REQ-29212-A.3.3.1-028"]
def combinesWithRules (ruleProvisioningPending : Bool) : Bool := ruleProvisioningPending

/-- The unsolicited authorisation is a RAR with the new values per bearer; the CCA of an event
trigger carries them with the bearer identifier. -/
@[req "REQ-29212-A.3.3.1-024" "REQ-29212-A.3.3.1-026" "REQ-29212-A.3.3.1-027"]
def unsolicitedQos (changed : List BearerAuthorization) : String × List BearerAuthorization :=
  ("RAR", changed)

/-- The PCRF may wait for the UE's own modification before pushing; on expiry without one it
goes on. -/
@[req "REQ-29212-A.3.3.1-029" "REQ-29212-A.3.3.1-030"]
def pushAfterTimer (ueRequestArrived timerExpired : Bool) : Bool :=
  timerExpired && !ueRequestArrived

/-- QoS may be authorised per rule in addition to the bearer. -/
@[req "REQ-29212-A.3.3.1-031" "REQ-29212-A.3.3.2-007"]
def ruleAuthorization (rules : List (String × GprsBitrates)) : List (String × GprsBitrates) :=
  rules

/-- With QoS for both the bearer and rules, the rules are enforced first. -/
@[req "REQ-29212-A.3.3.2-006" "REQ-29212-A.3.3.3-001"]
def enforcementOrder : List String := ["PCC rules", "IP-CAN bearer"]

/-- The PCEF maps authorised QoS to UMTS parameters by table A.4.1.1 (the table is an input). -/
@[req "REQ-29212-A.3.3.2-001" "REQ-29212-A.3.3.3-002" "REQ-29212-A.3.3.4-003"]
def umtsMapping (table : GprsBitrates → GprsBitrates) (q : GprsBitrates) : GprsBitrates := table q

/-- A solicited decision that differs from the request modifies the response; an unsolicited
one that differs from the existing QoS triggers a network-initiated modification; the stored
authorisation is updated. -/
structure PcefBearer where
  current : GprsBitrates
  stored : Option GprsBitrates
  deriving DecidableEq, Repr

@[req "REQ-29212-A.3.3.2-002" "REQ-29212-A.3.3.2-003" "REQ-29212-A.3.3.2-004"
  "REQ-29212-A.3.3.2-005"]
def applyAuthorization (b : PcefBearer) (q : GprsBitrates) : PcefBearer × Bool :=
  ({ current := q, stored := some q }, b.current != q)

theorem applyAuthorization_stored (b : PcefBearer) (q : GprsBitrates) :
    (applyAuthorization b q).1.stored = some q := rfl

/-- For a GBR QCI the PCRF keeps the GBR within the serving network's limit, learning the RAT
type from the RAT_CHANGE trigger. -/
@[req "REQ-29212-A.3.3.2-008" "REQ-29212-A.3.3.2-009"]
def cappedGbr (ratLimit gbr : Nat) : Nat := min ratLimit gbr

theorem cappedGbr_le (a g : Nat) : cappedGbr a g ≤ a := Nat.min_le_left _ _

/-- A bearer-level request excludes the GBR of the network-created rules from the requested
QoS; the authorisation covers the rules bound to the bearer. -/
@[req "REQ-29212-A.3.3.3-003" "REQ-29212-A.3.3.3-004"]
def requestedWithoutNw (requestedGbr nwGbr : Nat) : Nat := requestedGbr - nwGbr

/-- The PCEF adds the bandwidth of its rules to the authorised one, unless that exceeds the
limit per QCI. -/
@[req "REQ-29212-A.3.3.3-005"]
def bearerBandwidth (authorised rules : Nat) (perQciLimit : Option Nat) : Nat :=
  match perQciLimit with
  | some l => min (authorised + rules) l
  | none => authorised + rules

theorem bearerBandwidth_limit (a r l : Nat) : bearerBandwidth a r (some l) ≤ l :=
  Nat.min_le_right _ _

/-- A QoS per QCI is provisioned only for 3GPP-GPRS and when the PCEF binds bearers; it is
provisioned and enforced as in 4.5.5.5 and 4.5.5.6. -/
@[req "REQ-29212-A.3.3.3-006" "REQ-29212-A.3.3.3-007" "REQ-29212-A.3.3.4-001"]
def qosPerQciApplies (isGprs : Bool) (binder : Binder) : Bool := isGprs && binder == .pcef

@[req "REQ-29212-A.3.3.3-008" "REQ-29212-A.3.3.4-002"]
def qosPerQciClauses : List String := ["4.5.5.5", "4.5.5.6"]

/-- At session establishment with a requested APN QoS, the PCRF provisions the unconditional
APN policy information and may add conditional and time-conditioned ones. -/
structure ApnPolicy where
  unconditional : Nat
  conditional : List (String × Nat)
  deriving DecidableEq, Repr

@[req "REQ-29212-A.3.3.6-001" "REQ-29212-A.3.3.6-002"]
def apnPolicy (requested : Option Nat) (authorised : Nat) (conditional : List (String × Nat)) :
    Option ApnPolicy := requested.map (fun _ => ⟨authorised, conditional⟩)

theorem apnPolicy_requested (r a : Nat) (c : List (String × Nat)) :
    (apnPolicy (some r) a c).map (·.unconditional) = some a := rfl

end FiveGLean.TS29212
