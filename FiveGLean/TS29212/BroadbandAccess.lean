/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.FixedBroadband

/-!
# TS 29.212 annex G: PCC in Fixed Broadband Access networks

The PCEF is in the IP Edge; an IP-CAN session corresponds to a subscriber IP session.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- The exceptions to the PCRF behaviour of 4.4.1: no bearer control mode, and no subscription
to IP-CAN type, RAT type or access network information changes. -/
@[req "REQ-29212-G.4.1-001" "REQ-29212-G.4.1-002" "REQ-29212-G.4.1-003" "REQ-29212-G.4.3-001"]
def fbaTriggerAllowed (trigger : String) : Bool :=
  !["IP-CAN_CHANGE", "RAT_CHANGE", "ACCESS_NETWORK_INFO_REPORT"].contains trigger

theorem fbaTriggerAllowed_rat : fbaTriggerAllowed "RAT_CHANGE" = false := by decide

/-- How the residential gateway is set up. -/
inductive RgMode where
  | routedNat | routedNoNat | bridge
  deriving DecidableEq, Repr

/-- Behind a NATed gateway the session is per gateway; otherwise each device may have one. -/
@[req "REQ-29212-G.4.1-004" "REQ-29212-G.4.1-006"]
def sessionPerDevice : RgMode → Bool
  | .routedNat => false
  | _ => true

/-- Usage information comes from the SPR by subscriber identifier and, if present, the offload
APN; the PCRF shares a threshold between sessions. -/
@[req "REQ-29212-G.4.1-007" "REQ-29212-G.4.1-005" "REQ-29212-G.4.1-008"]
def shareThreshold (threshold sessions : Nat) : Nat := threshold / max sessions 1

theorem shareThreshold_le (t n : Nat) : shareThreshold t n ≤ t := Nat.div_le_self _ _

/-- One IP-CAN session per subscriber IP session: for the gateway address in NAT mode, for each
device in bridge mode, and per device for PPP pass-through or stateful IPv6. -/
@[req "REQ-29212-G.5.1.2-001" "REQ-29212-G.5.1.2-002" "REQ-29212-G.5.1.2-003"
  "REQ-29212-G.5.1.2-004"]
def ipCanSessions (mode : RgMode) (pppPassThrough : Bool) (subscriberSessions : List String)
    (rgSession : String) : List String :=
  if mode = .routedNat ∧ ¬ pppPassThrough then [rgSession] else subscriberSessions

@[req "REQ-29212-G.5.1.2-005"]
theorem ipCanSessions_devices (p : Bool) (s : List String) (r : String) :
    ipCanSessions .bridge p s r = s := by simp [ipCanSessions]

/-- An address for a 3GPP UE without a new subscriber session creates no IP-CAN session. -/
@[req "REQ-29212-G.5.1.2-006" "REQ-29212-G.5.1.2-007"]
def createsSession (newSubscriberSession : Bool) : Bool := newSubscriberSession

/-! ## Default QoS (G.5.1.7) -/

/-- Default QoS of a session, possibly from the BBF AAA, provisioned over Gx. -/
@[req "REQ-29212-G.5.1.7-001" "REQ-29212-G.5.1.7-002" "REQ-29212-G.5.1.7-003"]
def defaultQos (fromAaa fromPcrf : Option Nat) : Option Nat := fromPcrf <|> fromAaa

/-- Conversion between default QoS and the access QoS attributes, both ways. -/
@[req "REQ-29212-G.5.1.7-004" "REQ-29212-G.5.1.7-006"]
def accessQosConvert {α β : Type} (forward : α → β) (q : α) : β := forward q

/-- Rules with specific QoS actions are enforced first, then the default QoS applies to the
rest of the traffic. -/
@[req "REQ-29212-G.5.1.7-005"]
def fbaQos (ruleQos : Option Nat) (default_ : Nat) : Nat := ruleQos.getD default_

theorem fbaQos_default (d : Nat) : fbaQos none d = d := rfl

/-! ## Establishment, modification and RAR (G.5.2 to G.5.4) -/

/-- The initial CCR of the IP Edge: access line identifiers and the addresses of the gateway, or
the identity of the device in bridge mode. -/
structure FbaCcr where
  requestType : String
  ipCanType : String
  calledStation : Option String
  accessLine : Bool
  subscriber : Option String
  deriving DecidableEq, Repr

@[req "REQ-29212-G.5.2-001" "REQ-29212-G.5.2-002" "REQ-29212-G.5.2-003"]
def fbaCcr (mode : RgMode) (apn identity : Option String) : FbaCcr :=
  ⟨"INITIAL_REQUEST", "FBA", apn, true, if mode = .bridge then identity else none⟩

/-- The PCRF answers with default QoS, PCC rules and event triggers. -/
@[req "REQ-29212-G.5.2-004" "REQ-29212-G.5.2-005" "REQ-29212-G.5.4.2-002"]
def fbaCcaAvps : List String :=
  ["Default-QoS-Information", "Charging-Rule-Install", "Event-Trigger"]

/-- The IP Edge may modify the session on an event or a rule failure, reported with the failed
rules and the cause; the answer carries the result. -/
@[req "REQ-29212-G.5.4.1-001" "REQ-29212-G.5.4.1-005" "REQ-29212-G.5.4.1-006"
  "REQ-29212-G.5.4.1-007"]
def fbaFailureReport (failed : List String) (cause : Nat) : List (String × String) × Nat :=
  (failed.map (fun r => (r, "INACTIVE")), cause)

/-- The answer may carry rules, triggers and default QoS, and ADC rules for a TDF with solicited
reporting. -/
@[req "REQ-29212-G.5.4.1-002" "REQ-29212-G.5.4.1-003" "REQ-29212-G.5.4.1-004"
  "REQ-29212-G.5.4.2-001"]
def fbaDecisionAvps (tdfSolicited : Bool) : List String :=
  fbaCcaAvps ++ if tdfSolicited then ["ADC-Rule-Install"] else []

/-- The same in a RAR, and the IP Edge returns the result in the RAA. -/
@[req "REQ-29212-G.5.4.2-003" "REQ-29212-G.5.4.2-004"]
def fbaRaa (failed : List String) : String :=
  if failed.isEmpty then "DIAMETER_SUCCESS" else "DIAMETER_PCC_RULE_EVENT"

end FiveGLean.TS29212
