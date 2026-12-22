/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23288.Discovery
import FiveGLean.TS23288.Exposure

/-!
# TS 23.288 clause 6.1.5: analytics exposure between PLMNs

The roaming exchange capable NWDAFs (RE-NWDAF) of the home and visited PLMN.
-/

namespace FiveGLean.TS23288

open FiveGLean.Spec

/-- One side of the exchange. -/
inductive Plmn where
  | home
  | visited
  deriving DecidableEq, Repr

def Plmn.other : Plmn → Plmn
  | .home => .visited
  | .visited => .home

theorem Plmn.other_other (p : Plmn) : p.other.other = p := by cases p <;> rfl

/-- Which RE-NWDAF sends analytics to which, when roaming agreements allow it. -/
@[req "REQ-23288-6.1.5.1-001" "REQ-23288-6.1.5.1-002" "REQ-23288-6.1.5.1-003"]
def exchange (agreement : Bool) (provider : Plmn) : Option (Plmn × Plmn) :=
  if agreement then some (provider, provider.other) else none

/-- The NFs of the other PLMN that can use the exchanged analytics, in home routed
roaming. -/
@[req "REQ-23288-6.1.5.1-004" "REQ-23288-6.1.5.1-005" "REQ-23288-6.1.5.1-006"]
def users : Plmn → List (Nf × String)
  | .visited => [(.amf, "slice selection"), (.amf, "SMF selection")]
  | .home => [(.pcf, "QoS control"), (.pcf, "NSSP in URSP rules")]

@[req "REQ-23288-6.1.5.1-007" "REQ-23288-6.1.5.1-008" "REQ-23288-6.1.5.1-009"]
def requestingRole (consumer : Plmn) : String :=
  match consumer with
  | .home => "H-RE-NWDAF requests V-RE-NWDAF (clause 6.1.5.3)"
  | .visited => "V-RE-NWDAF requests H-RE-NWDAF (clause 6.1.5.2)"

/-- A RE-NWDAF that cannot generate the analytics asks other NWDAFs of its PLMN. -/
@[req "REQ-23288-6.1.5.2-001" "REQ-23288-6.1.5.3-007"]
def internalSource (canGenerate : Bool) (others : List NwdafProfile) (a : AnalyticsId) :
    Option NwdafProfile :=
  if canGenerate then none else others.find? (·.analytics.contains a)

/-- Each RE-NWDAF may restrict what it exposes to the other PLMN per its operator policy. -/
@[req "REQ-23288-6.1.5.2-002" "REQ-23288-6.1.5.3-008"]
def restrictExposure (policy : Exposure) (outputs : List (String × String)) :
    List (String × String) :=
  policy.apply outputs

/-- The receiving RE-NWDAF may aggregate the remote analytics with its own. -/
@[req "REQ-23288-6.1.5.2-003" "REQ-23288-6.1.5.3-009"]
def aggregateRemote {α} (combine : List α → α) (remote : List α) (own : Option α) : α :=
  combine (remote ++ own.toList)

/-- How an NWDAF that does not support the roaming exchange capability handles a request
about UEs that turn out to be roaming. -/
inductive NonRoamingHandling where
  | forward (vplmn : String)
  | reject (cause : String)
  deriving DecidableEq, Repr

/-- It forwards the request to an H-RE-NWDAF with the VPLMN ID, or rejects it; either way
it stops handling it. -/
@[req "REQ-23288-6.1.5.3-001" "REQ-23288-6.1.5.3-002" "REQ-23288-6.1.5.3-003"
  "REQ-23288-6.1.5.3-004"]
def handleRoamingRequest (reNwdaf : Option String) (vplmn : String) : NonRoamingHandling :=
  match reNwdaf with
  | some _ => .forward vplmn
  | none => .reject "NO_ROAMING_SUPPORT"

/-- After forwarding or rejecting, the remaining steps of the procedure are not performed. -/
@[req "REQ-23288-6.1.5.3-005"]
def continuesLocally (_h : NonRoamingHandling) : Bool := false

/-- The H-RE-NWDAF may obtain from UDM the NFs serving the roaming UEs in the VPLMN and give
their identifiers. -/
@[req "REQ-23288-6.1.5.3-006"]
def servingNfIds (udm : List (String × String)) (ues : List String) : List String :=
  ((udm.filter fun p => ues.contains p.1).map (·.2)).eraseDups

/-! ## Contents of the exposure in roaming (clause 6.1.5.4) -/

/-- A request or subscription involving roaming UEs. -/
structure RoamingRequest where
  /-- PLMN of the NWDAF the request is sent to. -/
  nwdafPlmn : String
  consumerPlmn : String
  analytics : AnalyticsId
  ueHomePlmns : List String := []
  ueServingPlmns : List String := []
  hplmnId : Option String := none
  vplmnId : Option String := none
  /-- Parameters about aggregation, analytics transfer or ML model selection. -/
  aggregationParams : List String := []
  deriving DecidableEq, Repr

/-- A consumer sends it to an RE-NWDAF of its own PLMN, without parameters on aggregation,
transfer or model selection. -/
@[req "REQ-23288-6.1.5.4-001" "REQ-23288-6.1.5.4-002" "REQ-23288-6.1.5.4-003"]
def RoamingRequest.wellFormed (r : RoamingRequest) : Bool :=
  r.nwdafPlmn == r.consumerPlmn && r.aggregationParams.isEmpty

/-- The targeted UEs share one home PLMN (for HPLMN analytics) or one serving PLMN (for
VPLMN analytics). -/
@[req "REQ-23288-6.1.5.4-004"]
def RoamingRequest.sameRemotePlmn (r : RoamingRequest) (wanted : Plmn) : Bool :=
  match wanted with
  | .home => r.ueHomePlmns.eraseDups.length ≤ 1
  | .visited => r.ueServingPlmns.eraseDups.length ≤ 1

/-- The consumer may name the HPLMN. -/
@[req "REQ-23288-6.1.5.4-005"]
def RoamingRequest.withHplmn (r : RoamingRequest) (id : String) : RoamingRequest :=
  { r with hplmnId := some id }

/-- The request from one RE-NWDAF to the other: analytics ID and the PLMN ID of the
requester, and no aggregation metadata. -/
@[req "REQ-23288-6.1.5.4-006" "REQ-23288-6.1.5.4-007" "REQ-23288-6.1.5.4-008"]
def toVplmn (r : RoamingRequest) (hplmn : String) : RoamingRequest :=
  { r with hplmnId := some hplmn, aggregationParams := [] }

@[req "REQ-23288-6.1.5.4-009" "REQ-23288-6.1.5.4-010" "REQ-23288-6.1.5.4-011"
  "REQ-23288-6.1.5.4-012"]
def toHplmn (r : RoamingRequest) (vplmn : String) : RoamingRequest :=
  { r with vplmnId := some vplmn, aggregationParams := [] }

theorem toHplmn_no_aggregation (r v) : (toHplmn r v).aggregationParams = [] := rfl

theorem toVplmn_analytics (r h) : (toVplmn r h).analytics = r.analytics := rfl

end FiveGLean.TS23288
