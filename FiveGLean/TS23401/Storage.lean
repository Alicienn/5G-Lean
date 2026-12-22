/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23401.Dcn

/-!
# TS 23.401 clause 5.7 and annexes E and F: stored information, AMBR and dedicated bearers

Subscription and context information, APN-AMBR with Release 99 QoS, and the combination of
dedicated bearer activation with attach and PDN connectivity.
-/

namespace FiveGLean.TS23401

open FiveGLean.Spec

/-! ## Stored information (clause 5.7) -/

/-- LIPA permission of an APN. -/
inductive LipaPermission where
  | prohibited | only | conditional
  deriving DecidableEq, Repr

/-- A PDN subscription context of the HSS. -/
structure ApnContext where
  apn : String
  wildcard : Bool
  isDefault : Bool
  staticPgw : Option String
  lipa : LipaPermission
  siptoAllowed : Bool
  deriving DecidableEq, Repr

/-- Consistency rules of the subscription contexts: at most one wildcard APN, never on the
default or with a static PDN GW. -/
@[req "REQ-23401-5.7.1-010" "REQ-23401-5.7.1-011" "REQ-23401-5.7.1-012"]
def validSubscriptions (l : List ApnContext) : Bool :=
  decide ((l.filter (·.wildcard)).length ≤ 1) &&
    l.all fun s => !s.wildcard || (!s.isDefault && s.staticPgw.isNone)

/-- LIPA only or conditional requires SIPTO prohibited, and SIPTO allowed requires LIPA
prohibited. -/
@[req "REQ-23401-5.7.1-013" "REQ-23401-5.7.1-014"]
def lipaSiptoConsistent (s : ApnContext) : Bool :=
  (s.lipa == .prohibited) || !s.siptoAllowed

theorem sipto_allowed_means_no_lipa (s : ApnContext) (h : lipaSiptoConsistent s = true)
    (hs : s.siptoAllowed = true) : s.lipa = .prohibited := by
  simp [lipaSiptoConsistent, hs] at h
  exact h

#guard !validSubscriptions [⟨"*", true, true, none, .prohibited, false⟩]

/-- Values that may differ at home and roaming, and the OMC receiving traces. -/
@[req "REQ-23401-5.7.1-001" "REQ-23401-5.7.1-002"]
def omcFor (roaming : Bool) (home visited : String) : String := if roaming then visited else home

@[req "REQ-23401-5.7.2-001" "REQ-23401-5.7.3-001" "REQ-23401-5.7.4-001"]
def traceOmc := omcFor

/-- The APN-OI Replacement of the APN, when present, is used for the PDN GW FQDN instead of
the UE level one. -/
@[req "REQ-23401-5.7.1-003" "REQ-23401-5.7.2-003"]
def apnOi (apnLevel ueLevel : Option String) : Option String :=
  apnLevel.orElse fun _ => ueLevel

#guard apnOi none (some "ue") = some "ue"

/-- WLAN offload indication per APN or PDN connection, possibly per RAT. -/
structure WlanOffload where
  eutra : Bool
  utra : Bool
  deriving DecidableEq, Repr

@[req "REQ-23401-5.7.1-004" "REQ-23401-5.7.1-005" "REQ-23401-5.7.2-004" "REQ-23401-5.7.2-005"]
def offloadAllowed (ind : WlanOffload) (eutra : Bool) : Bool := if eutra then ind.eutra else ind.utra

@[req "REQ-23401-5.7.5-002" "REQ-23401-5.7.5-003"]
def offloadAllowedScef := offloadAllowed

/-- A PDN GW identity is an FQDN or an IP address. -/
inductive PgwIdentity where
  | fqdn (name : String)
  | ip (address : Nat)
  deriving DecidableEq, Repr

@[req "REQ-23401-5.7.1-006" "REQ-23401-5.7.1-007" "REQ-23401-5.7.2-006" "REQ-23401-5.7.2-007"]
def pgwIdentityText : PgwIdentity → String
  | .fqdn n => n
  | .ip a => toString a

@[req "REQ-23401-5.7.2-008"]
def fqdnIdentity (name : String) : PgwIdentity := .fqdn name

/-- The default APN consists of the Network Identifier and the default Operator Identifier. -/
@[req "REQ-23401-5.7.2-002" "REQ-23401-5.7.5-001"]
def defaultApn (ni oi : String) : String := ni ++ "." ++ oi

/-- An expired or cancelled CSG subscription stays in the HSS until removed from the UE's
lists, so that the UE can be updated. -/
@[req "REQ-23401-5.7.1-008" "REQ-23401-5.7.1-009"]
def removeFromHss (removedFromUeList : Bool) (expired : Bool) : Bool := expired && removedFromUeList

theorem cancelled_kept_until_ue_updated : removeFromHss false true = false := rfl

/-- Serving PLMN rate control says whether exception reports may still be sent at the limit. -/
@[req "REQ-23401-5.7.4-002" "REQ-23401-5.7.5-004"]
def exceptionAllowedAtLimit (indication : Bool) (limitReached : Bool) : Bool :=
  !limitReached || indication

/-- Registration and deregistration of PDN GW identities for APNs without a subscription
context. -/
@[req "REQ-23401-5.7.6-001"]
def registerPgw (relations : List (String × Nat)) (apn : String) (pgw : Nat) :
    List (String × Nat) := (apn, pgw) :: relations.filter (·.1 != apn)

@[req "REQ-23401-5.7.6-002"]
def deregisterPgw (relations : List (String × Nat)) (apn : String) : List (String × Nat) :=
  relations.filter (·.1 != apn)

theorem registered (r : List (String × Nat)) (a : String) (p : Nat) :
    (registerPgw r a p).lookup a = some p := by simp [registerPgw]

/-! ## APN-AMBR and Release 99 QoS (annex E) -/

/-- A Release 99 PDP context. -/
structure PdpContext where
  trafficClass : String
  gbr : Bool
  mbr : Nat
  deriving DecidableEq, Repr

/-- When the APN-AMBR changes on E-UTRAN the UE sets MBR of non GBR PDP contexts to it. -/
@[req "REQ-23401-E-001"]
def applyApnAmbr (ambr : Nat) (contexts : List PdpContext) : List PdpContext :=
  contexts.map fun c => if c.gbr then c else { c with mbr := ambr }

/-- The P-GW enforces APN-AMBR over interactive and background contexts. -/
@[req "REQ-23401-E-002"]
def enforcedContexts (contexts : List PdpContext) : List PdpContext :=
  contexts.filter fun c => c.trafficClass = "interactive" || c.trafficClass = "background"

/-- AMBR values may be given to a Gn/Gp SGSN, and are derived from the subscribed MBR when
mapping Release 99 QoS to EPS QoS. -/
@[req "REQ-23401-E-003" "REQ-23401-E-004" "REQ-23401-E-006"]
def apnAmbrFromMbr (subscribedMbr : Nat) : Nat := subscribedMbr

/-- At handover from a Gn/Gp SGSN the APN-AMBR is given to the gateways if not received. -/
@[req "REQ-23401-E-005"]
def apnAmbrAtHandover (received : Option Nat) (subscribedMbr : Nat) : Nat :=
  received.getD (apnAmbrFromMbr subscribedMbr)

/-- For UTRAN/GERAN capable UEs the EPS bearer signalling carries the Release 99 QoS too. -/
@[req "REQ-23401-E-007"]
def bearerQosSignalled (geranUtranSupport mobility : Bool) : List String :=
  "EPS QoS" :: (if geranUtranSupport && mobility then ["Release 99 QoS"] else [])

/-! ## Dedicated bearers with attach or PDN connectivity (annex F) -/

/-- Progress of the combined procedure. -/
structure Combined where
  attachAccepted : Bool
  attachComplete : Bool
  dedicatedPending : Bool
  dedicatedSucceeded : Bool
  deriving DecidableEq, Repr

/-- The PDN GW may activate dedicated bearers during attach or PDN connectivity over
WB-E-UTRAN, and several at once. -/
@[req "REQ-23401-F-001" "REQ-23401-F-005"]
def activatable (wbEutran : Bool) (requested : List Nat) : List Nat :=
  if wbEutran then requested else []

/-- The attach result does not depend on the dedicated bearer, which only counts when the
attach completes. -/
@[req "REQ-23401-F-002" "REQ-23401-F-003"]
def attachResult (c : Combined) : Bool × Bool :=
  (c.attachComplete, c.attachComplete && c.dedicatedSucceeded)

theorem attach_independent (c : Combined) (d : Bool) :
    (attachResult { c with dedicatedSucceeded := d }).1 = (attachResult c).1 := rfl

/-- A Create Bearer Request between Attach Accept and Attach Complete waits for completion. -/
@[req "REQ-23401-F-004"]
def mayContinueDedicated (c : Combined) : Bool := !c.attachAccepted || c.attachComplete

/-- A combined Create Session Response and Create Bearer Request gives one S1 message carrying
both NAS parts. -/
@[req "REQ-23401-F-006" "REQ-23401-F-007"]
def combinedS1Message (attach : Bool) : String × List String :=
  if attach then ("Initial Context Setup Request", ["Attach Accept", "Bearer Setup Request"])
  else ("Bearer Setup Request", ["PDN Connectivity Accept", "Bearer Setup Request"])

/-- The bearer setup answer may come before or after the Uplink NAS Transport messages. -/
@[req "REQ-23401-F-008" "REQ-23401-F-009"]
def combinedDone (got : List String) : Bool :=
  got.contains "response" && got.contains "uplink NAS"

example : combinedDone ["response", "uplink NAS"] = combinedDone ["uplink NAS", "response"] := by
  decide

/-- The NAS messages are handled one by one, in separate RRC messages and possibly several
Uplink NAS Transport messages. -/
@[req "REQ-23401-F-010" "REQ-23401-F-011"]
def separateRrcMessages (nas : List String) : List (List String) := nas.map fun m => [m]

end FiveGLean.TS23401
