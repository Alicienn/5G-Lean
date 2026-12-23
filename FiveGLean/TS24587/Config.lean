/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS24554.IE

/-!
# TS 24.587 clause 5: provisioning of the V2X configuration parameters

The configuration parameters of V2X communication over PC5 and over Uu (clause 5.2), their
order of precedence, and the UE-requested V2X policy provisioning procedure with the PCF
(clause 5.3) with its timers T5040, T5041 and T5042.

Contents of the UE policies (TS 24.588) are kept abstract: only the parameters that the
procedures of this specification read are modelled.
-/

namespace FiveGLean.TS24587

open FiveGLean.TS24554.IE (Policy)

/-! ## Precedence (clause 5.2.2) -/

/-- Where a V2X configuration can come from. -/
inductive Source where
  /-- A V2XP delivered by the UE policy delivery service (TS 24.501 annex D). -/
  | v2xp
  /-- A V2X application server, via the V1 reference point. -/
  | v1Server
  | usim
  | preconfigured
  deriving Repr, DecidableEq

/-- The sources in decreasing order of precedence. -/
def precedence : List Source := [.v2xp, .v1Server, .usim, .preconfigured]

/-- The configuration in use: the one of the first source that has one. -/
@[req "REQ-24587-5.2.2-001"]
def selectConfig {α : Type} (available : Source → Option α) : Option α :=
  precedence.findSome? available

@[req "REQ-24587-5.2.2-002"]
theorem v2xp_first {α : Type} (a : Source → Option α) (c : α) (h : a .v2xp = some c) :
    selectConfig a = some c := by
  simp [selectConfig, precedence, h]

@[req "REQ-24587-5.2.2-003"]
theorem v1_second {α : Type} (a : Source → Option α) (c : α) (h₁ : a .v2xp = none)
    (h : a .v1Server = some c) : selectConfig a = some c := by
  simp [selectConfig, precedence, h₁, h]

@[req "REQ-24587-5.2.2-004"]
theorem usim_third {α : Type} (a : Source → Option α) (c : α) (h₁ : a .v2xp = none)
    (h₂ : a .v1Server = none) (h : a .usim = some c) : selectConfig a = some c := by
  simp [selectConfig, precedence, h₁, h₂, h]

@[req "REQ-24587-5.2.2-005"]
theorem preconfigured_last {α : Type} (a : Source → Option α) (h₁ : a .v2xp = none)
    (h₂ : a .v1Server = none) (h₃ : a .usim = none) :
    selectConfig a = a .preconfigured := by
  simp [selectConfig, precedence, h₁, h₂, h₃]

/-! ## Messages and information elements of the provisioning procedure (clause 8.3) -/

/-- UPDS cause values (table 8.3.1.1). -/
inductive UpdsCause where
  | requestRejected | serviceNotSupported | temporarilyOutOfOrder | ptiInUse
  | semanticallyIncorrect | invalidMandatory | messageTypeUnknown | messageTypeIncompatible
  | ieUnknown | conditionalIe | protocolError
  deriving Repr, DecidableEq

def UpdsCause.code : UpdsCause → UInt8
  | .requestRejected => 0x1F | .serviceNotSupported => 0x20 | .temporarilyOutOfOrder => 0x22
  | .ptiInUse => 0x23 | .semanticallyIncorrect => 0x5F | .invalidMandatory => 0x60
  | .messageTypeUnknown => 0x61 | .messageTypeIncompatible => 0x62 | .ieUnknown => 0x63
  | .conditionalIe => 0x64 | .protocolError => 0x6F

def UpdsCause.all : List UpdsCause :=
  [.requestRejected, .serviceNotSupported, .temporarilyOutOfOrder, .ptiInUse,
   .semanticallyIncorrect, .invalidMandatory, .messageTypeUnknown, .messageTypeIncompatible,
   .ieUnknown, .conditionalIe, .protocolError]

/-- The receiver of a UPDS cause: the UE or the network. -/
inductive Receiver where
  | ue | network
  deriving Repr, DecidableEq

/-- Decoding with the rule for other values, which depends on who receives. -/
@[req "REQ-24587-8.3.1-001" "REQ-24587-8.3.1-002"]
def UpdsCause.decode (r : Receiver) (o : UInt8) : UpdsCause :=
  (UpdsCause.all.find? fun c => c.code == o).getD
    (match r with | .ue => .temporarilyOutOfOrder | .network => .protocolError)

theorem UpdsCause.decode_code (r : Receiver) (c : UpdsCause) :
    UpdsCause.decode r c.code = c := by
  cases r <;> cases c <;> decide

/-- The Requested UE policies of the two V2X bits (bits 1 and 2 of octet 3). -/
structure RequestedPolicies where
  pc5 : Bool
  uu : Bool
  deriving Repr, DecidableEq

/-- Octet 3: bit 1 is the PC5 indicator and bit 2 the Uu indicator; the other bits belong
to other specifications (ProSe, A2X, ranging). -/
def RequestedPolicies.octet3 (p : RequestedPolicies) : UInt8 :=
  (if p.pc5 then 1 else 0) ||| (if p.uu then 2 else 0)

def RequestedPolicies.ofOctet3 (o : UInt8) : RequestedPolicies :=
  { pc5 := o &&& 1 != 0, uu := o &&& 2 != 0 }

theorem RequestedPolicies.ofOctet3_octet3 (p : RequestedPolicies) :
    RequestedPolicies.ofOctet3 p.octet3 = p := by
  obtain ⟨a, b⟩ := p
  cases a <;> cases b <;> decide

/-- Octet 5 carries only the multi-hop bit: bits 3 to 8 are spare. -/
@[req "REQ-24587-8.3.2-001"]
def encodeOctet5 (multiHop : Bool) : UInt8 := if multiHop then 1 else 0

theorem encodeOctet5_spare (b : Bool) : encodeOctet5 b &&& 0xFC = 0 := by
  cases b <;> decide

/-! ## The UE-requested V2X policy provisioning procedure (clause 5.3.2) -/

/-- The network side rejects, or a UE policy command comes back with the request's PTI. -/
inductive ProvisioningMsg where
  | request (pti : Nat) (wanted : RequestedPolicies)
  /-- MANAGE UE POLICY COMMAND with the validity timer values of the new policies
  (TS 24.588), if it carries them. -/
  | command (pti : Nat) (pc5 uu : Option Nat)
  | reject (pti : Nat) (cause : UpdsCause)
  deriving Repr, DecidableEq

structure PolicyUe where
  /-- PTI values in use by UE policy delivery procedures. -/
  ptisInUse : List Nat := []
  /-- The procedure in progress: its PTI, request and the retransmissions so far. -/
  pending : Option (Nat × RequestedPolicies × Nat) := none
  /-- Validity of the PC5 policies: T5041 and its value. -/
  t5041 : Option Nat := none
  t5042 : Option Nat := none
  deriving Repr, DecidableEq

/-- A PTI not currently used, following the PTI handling of TS 24.501 clause D.1.2: 0 is
unassigned and 255 reserved, so values run from 1 to 254. -/
@[req "REQ-24587-5.3.2.1-001" "REQ-24587-5.3.2.2-002"]
def allocatePti (inUse : List Nat) : Option Nat :=
  ((List.range 254).map (· + 1)).find? fun p => !inUse.contains p

theorem allocatePti_fresh (l : List Nat) (p : Nat) (h : allocatePti l = some p) :
    p ∉ l ∧ 1 ≤ p ∧ p ≤ 254 := by
  unfold allocatePti at h
  have h₁ := List.find?_some h
  have h₂ := List.mem_of_find?_eq_some h
  simp only [List.mem_map, List.mem_range] at h₂
  obtain ⟨a, ha, rfl⟩ := h₂
  simp at h₁
  exact ⟨h₁, by omega, by omega⟩

/-- Initiating: a request with a fresh PTI and the Requested UE policies, sent by NAS
transport (TS 24.501 clause 5.4.5); T5040 starts (the pending procedure). -/
@[req "REQ-24587-5.3.2.2-001" "REQ-24587-5.3.2.2-003" "REQ-24587-5.3.2.2-004"
  "REQ-24587-5.3.2.2-005"]
def initiateProvisioning (s : PolicyUe) (wanted : RequestedPolicies) :
    Option (PolicyUe × ProvisioningMsg) :=
  if s.pending.isSome then none
  else match allocatePti s.ptisInUse with
    | none => none
    | some pti =>
      some ({ s with ptisInUse := pti :: s.ptisInUse, pending := some (pti, wanted, 0) },
        .request pti wanted)

/-- What the PCF does with a request: a command with the request's PTI if it accepts it, or
a reject with a UPDS cause. -/
structure Pcf where
  accepts : Bool := true
  cause : UpdsCause := .requestRejected
  pc5Validity : Nat := 100
  uuValidity : Nat := 200
  deriving Repr, DecidableEq

/-- The PCF's answer (clauses 5.3.2.3 and 5.3.2.4): the command carries the new policies for
what was asked, or the reject carries the PCF's cause. The transport through the AMF is
not modelled. -/
@[req "REQ-24587-5.3.2.3-001" "REQ-24587-5.3.2.4-001" "REQ-24587-5.3.2.4-002"]
def pcfAnswer (p : Pcf) : ProvisioningMsg → Option ProvisioningMsg
  | .request pti w =>
    some (if p.accepts then
      .command pti (if w.pc5 then some p.pc5Validity else none)
        (if w.uu then some p.uuValidity else none)
    else .reject pti p.cause)
  | _ => none

theorem pcfAnswer_keeps_pti (p : Pcf) (pti : Nat) (w : RequestedPolicies) :
    ∃ m, pcfAnswer p (.request pti w) = some m ∧
      ((∃ a b, m = .command pti a b) ∨ (∃ c, m = .reject pti c)) := by
  cases h : p.accepts <;> simp [pcfAnswer, h]

def releasePti (s : PolicyUe) (pti : Nat) : PolicyUe :=
  { s with ptisInUse := s.ptisInUse.filter (· != pti), pending := none }

/-- A MANAGE UE POLICY COMMAND with the pending PTI stops T5040. -/
@[req "REQ-24587-5.3.2.3-002"]
def onCommandPti (s : PolicyUe) (pti : Nat) : PolicyUe :=
  match s.pending with
  | some (p, _, _) => if p == pti then releasePti s pti else s
  | none => s

/-- New policies replace the old: the validity timer is stopped if running and started with
the received value. -/
@[req "REQ-24587-5.3.2.3-003" "REQ-24587-5.3.2.3-004"]
def adoptPolicies (s : PolicyUe) (pc5 uu : Option Nat) : PolicyUe :=
  { s with t5041 := pc5 <|> s.t5041, t5042 := uu <|> s.t5042 }

/-- What the UE does with a message of the network. -/
@[req "REQ-24587-5.3.2.4-004"]
def onNetworkMsg (s : PolicyUe) : ProvisioningMsg → PolicyUe
  | .command pti a b =>
    if s.pending.any (·.1 == pti) then adoptPolicies (onCommandPti s pti) a b else s
  | .reject pti _ => if s.pending.any (·.1 == pti) then releasePti s pti else s
  | .request .. => s

/-- A command for another procedure changes nothing. -/
theorem stale_command_ignored (s : PolicyUe) (pti : Nat) (a b : Option Nat)
    (h : s.pending.any (·.1 == pti) = false) : onNetworkMsg s (.command pti a b) = s := by
  simp [onNetworkMsg, h]

/-- The PCF aborts when the lower layers report that the reject was not acknowledged. -/
@[req "REQ-24587-5.3.2.5-001"]
def pcfContinues (rejectUnacknowledged : Bool) : Bool := !rejectUnacknowledged

/-- The number of retransmissions of the request. -/
def maxProvisioningRetransmissions : Nat := 4

/-- Expiry of T5040: on each of the first four expiries the request is sent again and T5040
restarts; on the fifth the procedure is aborted and the PTI released. -/
@[req "REQ-24587-5.3.2.6-001" "REQ-24587-5.3.2.6-002"]
def onT5040 (s : PolicyUe) : PolicyUe × Option ProvisioningMsg :=
  match s.pending with
  | some (pti, w, n) =>
    if n < maxProvisioningRetransmissions then
      ({ s with pending := some (pti, w, n + 1) }, some (.request pti w))
    else (releasePti s pti, none)
  | none => (s, none)

/-- `n` expiries of T5040, and the messages they sent. -/
def expiries : Nat → PolicyUe → PolicyUe × List ProvisioningMsg
  | 0, s => (s, [])
  | n + 1, s =>
    let (s₁, m) := onT5040 s
    let (s₂, ms) := expiries n s₁
    (s₂, m.toList ++ ms)

/-- An unanswered request is sent five times in all and then given up, with its PTI free. -/
theorem unanswered_provisioning_ends (s : PolicyUe) (pti : Nat) (w : RequestedPolicies)
    (h : s.pending = some (pti, w, 0)) :
    (expiries 5 s).1.pending = none ∧ pti ∉ (expiries 5 s).1.ptisInUse ∧
    (expiries 5 s).2 = List.replicate 4 (.request pti w) := by
  simp [expiries, onT5040, h, maxProvisioningRetransmissions, releasePti, List.replicate]

/-! ## Configuration parameters used by the procedures (clauses 5.2.3 and 5.2.4) -/

/-- An NR-PC5 unicast security policy. -/
structure SecurityPolicy where
  signallingIntegrity : Policy := .required
  signallingCiphering : Policy := .preferred
  userIntegrity : Policy := .preferred
  userCiphering : Policy := .preferred
  deriving Repr, DecidableEq

/-- Geographical areas are abstract identifiers. -/
abbrev Area := Nat

/-- A V2X service identifier (PSID, ITS-AID). -/
abbrev ServiceId := Nat

/-- A layer-2 ID (24 bits). -/
abbrev L2Id := Nat

end FiveGLean.TS24587
