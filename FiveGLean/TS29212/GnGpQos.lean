/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29212.EpsSession

/-!
# TS 29.212 annex B.3.3.3: QoS with a Gn/Gp SGSN

The PCEF derives Gx QoS from a PDP context and back. Changes of bitrate that stay within the
authorised APN-AMBR are accepted without contacting the PCRF.
-/

namespace FiveGLean.TS29212

open FiveGLean.Spec

/-- QoS parameters of a PDP context. -/
structure PdpContext where
  gbr : Nat
  mbr : Nat
  apnAmbr : Option Nat
  qci : Nat
  arp : Nat
  deriving DecidableEq, Repr

/-- The QoS AVPs of the CC-Request. -/
structure GnGpAvps where
  guaranteed : Nat
  apnAggregate : Nat
  defaultQci : Nat
  defaultArp : Nat
  deriving DecidableEq, Repr

/-- GBR comes from the context GBR; APN-AMBR from the received one, else from the MBR; the
default bearer QoS from the initial context, with the ARP mapped one to one. -/
@[req "REQ-29212-B.3.3.3-001" "REQ-29212-B.3.3.3-002" "REQ-29212-B.3.3.3-003"
  "REQ-29212-B.3.3.3-004"]
def gnGpRequest (p : PdpContext) : GnGpAvps :=
  ⟨p.gbr, p.apnAmbr.getD p.mbr, p.qci, p.arp⟩

theorem gnGpRequest_ambr (p : PdpContext) (a : Nat) (h : p.apnAmbr = some a) :
    (gnGpRequest p).apnAggregate = a := by simp [gnGpRequest, h]

@[req "REQ-29212-B.3.3.3-006" "REQ-29212-B.3.3.3-008" "REQ-29212-B.3.3.3-007"
  "REQ-29212-B.3.3.3-009"]
def defaultBearerQos (initial : PdpContext) (preemption : Bool × Bool) :
    Nat × Nat × Bool × Bool := (initial.qci, initial.arp, preemption.1, preemption.2)

/-- QCI may be derived from a table; its characteristics and the other UMTS values follow from
it (table B.3.3.3.2 and TS 23.203). -/
@[req "REQ-29212-B.3.3.3-010" "REQ-29212-B.3.3.3-020" "REQ-29212-B.3.3.3-021"
  "REQ-29212-B.3.3.3-022"]
def umtsFromQci {α : Type} (table : Nat → α) (qci : Nat) : α := table qci

/-- The authorised QoS is provisioned per flow, APN or default bearer, as in clause 4.5.5. -/
@[req "REQ-29212-B.3.3.3-011" "REQ-29212-B.3.3.3-012" "REQ-29212-B.3.3.3-045"]
def authorisedQosClause : String → Option String
  | "flow" => some "4.5.5.2"
  | "apn" => some "4.5.5.8"
  | "default" => some "4.5.5.9"
  | _ => none

/-- The authorised values of a bearer as mapped into its PDP context: for a non-GBR bearer
without a received APN-AMBR the MBR is the authorised APN-AMBR; a GBR bearer maps MBR and GBR
one to one. -/
@[req "REQ-29212-B.3.3.3-013" "REQ-29212-B.3.3.3-014" "REQ-29212-B.3.3.3-015"]
def pdpFromAuthorised (isGbr : Bool) (ambrReceived : Bool) (apnAmbr : Nat)
    (authorised : GprsBitrates) (previousMbr : Nat) : Nat × Nat :=
  if isGbr then (authorised.gbr, authorised.mbr)
  else (0, if ambrReceived then previousMbr else apnAmbr)

@[req "REQ-29212-B.3.3.3-046"]
def mbrModifiedForClass (trafficClass : String) : Bool :=
  trafficClass == "Interactive" || trafficClass == "Background"

/-- With an SGSN supporting the Evolved ARP it is mapped from the rule's priority; otherwise the
pre-emption AVPs are ignored. -/
@[req "REQ-29212-B.3.3.3-017" "REQ-29212-B.3.3.3-018"]
def pdpArp (evolvedArp : Bool) (priority : Nat) (capability vulnerability : Bool) :
    Nat × Option (Bool × Bool) :=
  (priority, if evolvedArp then some (capability, vulnerability) else none)

/-- ARP binds rules to bearers: only rules with the same ARP setting share a PDP context. -/
@[req "REQ-29212-B.3.3.3-016" "REQ-29212-B.3.3.3-019"]
def mayShareContext (a b : Nat × Bool × Bool) : Bool := a == b

theorem mayShareContext_refl (a : Nat × Bool × Bool) : mayShareContext a a = true := by
  simp [mayShareContext]

/-- A secondary PDP context activation is a UE-initiated resource modification (4.5.1). -/
@[req "REQ-29212-B.3.3.3-047"]
def secondaryActivationProcedure : String := "4.5.1"

/-- The two common flags of a Create or Update PDP context request. -/
structure CommonFlags where
  upgradeSupported : Bool
  noNegotiation : Bool
  deriving DecidableEq, Repr

/-- What the PCEF does with a request. -/
inductive PdpOutcome where
  /-- Accept the requested values without the PCRF. -/
  | acceptRequested
  /-- Answer with these values, without reporting QOS_CHANGE. -/
  | answerWith (mbr : Nat)
  /-- Contact the PCRF. -/
  | askPcrf
  | reject
  deriving DecidableEq, Repr

/-- A Create PDP context request: without upgrade support the PCRF is asked; the values the
PCEF then accepts are the requested ones if within the authorised ones, else the authorised. -/
@[req "REQ-29212-B.3.3.3-023" "REQ-29212-B.3.3.3-024" "REQ-29212-B.3.3.3-025"
  "REQ-29212-B.3.3.3-026"]
def createOutcome (f : CommonFlags) : PdpOutcome :=
  if f.upgradeSupported then .acceptRequested else .askPcrf

@[req "REQ-29212-B.3.3.3-027" "REQ-29212-B.3.3.3-028" "REQ-29212-B.3.3.3-029"]
def acceptedRate (requested authorised : Nat) : Nat :=
  if requested ≤ authorised then requested else authorised

theorem acceptedRate_le (r a : Nat) : acceptedRate r a ≤ a := by
  unfold acceptedRate
  split <;> omega

@[req "REQ-29212-B.3.3.3-030" "REQ-29212-B.3.3.3-031"]
def acceptedPriority (requested authorised : Nat) : Nat :=
  if authorised ≤ requested then requested else authorised

/-- An Update PDP context request for a non-GBR context, from the derived MBR, the last
authorised APN-AMBR and the flags; `qosChanged` says that the QCI or ARP differs and
`gbrChanged` that the GBR differs. -/
@[req "REQ-29212-B.3.3.3-032" "REQ-29212-B.3.3.3-033" "REQ-29212-B.3.3.3-036"
  "REQ-29212-B.3.3.3-040"]
def updateOutcome (f : CommonFlags) (mbr apnAmbr : Nat) (qosChanged gbrChanged : Bool) :
    PdpOutcome :=
  if f.noNegotiation then
    if qosChanged || gbrChanged then .reject
    else if mbr ≤ apnAmbr then .acceptRequested else .reject
  else if mbr ≤ apnAmbr then .acceptRequested else .answerWith apnAmbr

/-- Within the authorised APN-AMBR the request is accepted without the PCRF. -/
@[req "REQ-29212-B.3.3.3-034" "REQ-29212-B.3.3.3-038" "REQ-29212-B.3.3.3-042"]
theorem updateOutcome_within (f : CommonFlags) (m a : Nat) (h : m ≤ a) :
    updateOutcome f m a false false = .acceptRequested := by
  simp [updateOutcome, h]

/-- Above it, the PCEF answers with the authorised APN-AMBR, or rejects when negotiation is not
allowed. -/
@[req "REQ-29212-B.3.3.3-035" "REQ-29212-B.3.3.3-043" "REQ-29212-B.3.3.3-039"
  "REQ-29212-B.3.3.3-037"]
theorem updateOutcome_above (f : CommonFlags) (m a : Nat) (h : a < m) :
    updateOutcome f m a false false = if f.noNegotiation then .reject else .answerWith a := by
  unfold updateOutcome
  have h' : ¬ m ≤ a := Nat.not_le.mpr h
  cases f.noNegotiation <;> simp [h']

/-- With the upgrade flag absent or 0 and negotiation allowed, updates behave as with upgrade
supported. -/
@[req "REQ-29212-B.3.3.3-041" "REQ-29212-B.3.3.3-005" "REQ-29212-B.3.3.3-044"]
theorem updateOutcome_upgrade_independent (u v n : Bool) (m a : Nat) (q g : Bool) :
    updateOutcome ⟨u, n⟩ m a q g = updateOutcome ⟨v, n⟩ m a q g := rfl

end FiveGLean.TS29212
