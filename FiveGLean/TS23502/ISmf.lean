/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.502: I-SMF and V-SMF insertion, change and removal (clause 4.23)

The mobility decisions of the SMF chain (anchor SMF, I-SMF or V-SMF), the local
PDU Session Anchors, and the access mobility of sessions with an intermediate SMF.
-/

namespace FiveGLean.TS23502.ISmf

open FiveGLean.Spec

/-- The mobility cases of a home routed PDU Session. -/
inductive HrCase where
  | leaveVsmfArea
  | changeVplmn
  | betweenHomeAndVisited
  deriving DecidableEq, Repr

/-- The session data that drive the SMF mobility decisions. -/
structure Session where
  hSupportsVsmfChange : Bool := true
  redundantOrTsc : Bool := false
  ladn : Bool := false
  roaming : Bool := false
  lomAllowed : Bool := false
  deriving DecidableEq, Repr

/-- Decision when the UE moves. -/
inductive Mobility where
  | keep
  | changeSmf
  | release
  deriving DecidableEq, Repr

/-- Each home routed case is a potential V-SMF change; when the H-SMF cannot
change V-SMF, the AMF releases the session instead. -/
@[req "REQ-23502-4.23.1-001" "REQ-23502-4.23.1-002" "REQ-23502-4.23.1-003"
  "REQ-23502-4.23.1-004"]
def onHrMove (_c : HrCase) (s : Session) : Mobility :=
  if s.hSupportsVsmfChange then .changeSmf else .release

/-- Without H-SMF support no V-SMF change is ever triggered. -/
@[req "REQ-23502-4.23.1-005"]
theorem no_vsmf_change_unsupported (c : HrCase) (s : Session)
    (h : s.hSupportsVsmfChange = false) : onHrMove c s = .release := by simp [onHrMove, h]

/-- A redundant or time sensitive session leaving the SMF service area may be
released after the mobility by local policy. -/
@[req "REQ-23502-4.23.1-006"]
def releaseAfterMove (s : Session) (leftArea localPolicyRelease : Bool) : Bool :=
  s.redundantOrTsc && leftArea && localPolicyRelease

/-- An I-SMF may be inserted for local offloading even inside the SMF service
area. -/
@[req "REQ-23502-4.23.1-007"]
def mayInsertForOffload (s : Session) (inLomArea : Bool) : Bool := s.lomAllowed && inLomArea

/-- Information sent by the I-SMF in a service request without I-SMF change. -/
structure UpActivate where
  location : Option Nat
  timeZone : Option Int
  rat : Option Nat
  access : Option Nat
  deriving DecidableEq, Repr

/-- The I-SMF adds only the values that changed, with operation type "UP
Activate". -/
@[req "REQ-23502-4.23.4.2-001"]
def changedOnly {α : Type} [DecidableEq α] (old new : α) : Option α :=
  if old = new then none else some new

/-- A policy trigger met under dynamic PCC causes an SMF initiated policy
modification. -/
@[req "REQ-23502-4.23.4.2-002" "REQ-23502-4.23.4.3-009" "REQ-23502-4.23.4.3-010"
  "REQ-23502-4.23.4.3-013"]
def policyUpdateNeeded (dynamicPcc triggerMet : Bool) : Bool := dynamicPcc && triggerMet

/-- The AMF includes the UE Time Zone when it changed since last reported. -/
@[req "REQ-23502-4.23.4.3-001" "REQ-23502-4.23.4.3-004" "REQ-23502-4.23.4.3-014"]
def reportedTimeZone (last current : Int) : Option Int := changedOnly last current

/-- On an I-SMF change the SMF replaces the SM Context ID; on I-SMF insertion a LADN
session is released after the procedure. -/
@[req "REQ-23502-4.23.4.3-002"]
def replaceContextId (stored : Option Nat) (new : Nat) : Option Nat :=
  stored.map fun _ => new

/-- LADN sessions do not survive an I-SMF insertion. -/
@[req "REQ-23502-4.23.4.3-003" "REQ-23502-4.23.7.3.3-001" "REQ-23502-4.23.11.2-004"]
def releaseAfterInsertion (s : Session) (inserted : Bool) : Bool := inserted && s.ladn

/-- A new I-UPF is selected when the PSA does not serve the UE location; otherwise
N3 information is allocated on the PSA, which buffers downlink data. -/
inductive UpfChoice where
  | newIUpf
  | psaN3
  deriving DecidableEq, Repr

/-- UPF choice by PSA coverage. -/
@[req "REQ-23502-4.23.4.3-005" "REQ-23502-4.23.4.3-006" "REQ-23502-4.23.4.3-007"
  "REQ-23502-4.23.11.4-001"]
def chooseUpf (psaCovers : Bool) : UpfChoice := if psaCovers then .psaN3 else .newIUpf

/-- N2 SM information is forwarded to the new I-SMF of its PDU Session, and updated
PCC rules may trigger N4 modification towards the PSA. -/
@[req "REQ-23502-4.23.4.3-008" "REQ-23502-4.23.4.3-011" "REQ-23502-4.23.4.3-012"]
def forwardN2 (info : List (Nat × List UInt8)) (newSmf : Nat → Option Nat) :
    List (Nat × List UInt8) :=
  info.filterMap fun (id, b) => (newSmf id).map fun smf => (smf, b)

/-- Establishment with an I-SMF: the session may arrive by access mobility, and a
redundant or time sensitive session may be rejected. -/
@[req "REQ-23502-4.23.5.1-001" "REQ-23502-4.23.5.1-002"]
def acceptWithISmf (s : Session) (rejectByPolicy : Bool) : Bool :=
  !(s.redundantOrTsc && rejectByPolicy)

/-- QoS monitoring information the I-SMF passes on. -/
structure Monitoring where
  toRan : Bool
  toIUpf : Bool
  reportsToSmf : List Nat
  deriving DecidableEq, Repr

/-- The I-SMF puts QoS monitoring in the N2 information and policy also to the
I-UPF, and forwards its reports to the SMF. -/
@[req "REQ-23502-4.23.5.3-001" "REQ-23502-4.23.5.3-002" "REQ-23502-4.23.5.3-003"]
def relayMonitoring (indication policy : Bool) (reports : List Nat) : Monitoring :=
  ⟨indication, policy, reports⟩

/-- DNAIs of the PCC rules may make the SMF subscribe to UE mobility and choose a
target DNAI for the current location. -/
@[req "REQ-23502-4.23.5.4-001" "REQ-23502-4.23.5.4-002" "REQ-23502-4.23.5.4-003"
  "REQ-23502-4.23.5.4-004"]
def targetDnai (dnais : List Nat) (applicable : Nat → Bool) : Option Nat :=
  (dnais.filter applicable).head?

/-- The chosen DNAI is applicable at the UE location. -/
theorem targetDnai_applicable (dnais : List Nat) (f : Nat → Bool) (d : Nat)
    (h : targetDnai dnais f = some d) : f d = true := by
  have : d ∈ dnais.filter f := List.mem_of_mem_head? (by simpa [targetDnai] using h)
  exact (List.mem_filter.1 this).2

/-- The target information announces I-SMF selection or removal with a DNAI, and
the new I-SMF should reuse the RAN tunnel received from the old one. -/
@[req "REQ-23502-4.23.5.4-005" "REQ-23502-4.23.5.4-006"]
def ranTunnel (received : Option Nat) (fresh : Nat) : Nat := received.getD fresh

/-- UP path change is indicated to the SMF, which may wait for the AF. -/
@[req "REQ-23502-4.23.6.3-001" "REQ-23502-4.23.6.3-002"]
def waitForAf (afAcknowledgeRequired : Bool) : Bool := afAcknowledgeRequired

/-- End markers are sent by the anchor on every tunnel of the old path once the
path is switched, and forwarded by the source NG-RAN. -/
@[req "REQ-23502-4.23.7.2.3-001" "REQ-23502-4.23.7.3.3-002" "REQ-23502-4.23.11.2-001"
  "REQ-23502-4.23.11.2-002"]
def endMarkers (oldTunnels : List Nat) (packets : Nat) : List Nat :=
  oldTunnels.flatMap fun t => List.replicate packets t

/-- Every old tunnel gets an end marker. -/
@[req "REQ-23502-4.23.11.4-002" "REQ-23502-4.23.11.4-003"]
theorem endMarkers_cover (ts : List Nat) (n t : Nat) (h : t ∈ ts) (hn : 0 < n) :
    t ∈ endMarkers ts n := by
  simp only [endMarkers, List.mem_flatMap, List.mem_replicate]
  exact ⟨t, h, Nat.ne_of_gt hn, rfl⟩

/-- Indirect forwarding may use a UPF other than the I-UPF or PSA involved. -/
@[req "REQ-23502-4.23.7.3.2-001" "REQ-23502-4.23.7.3.2-002" "REQ-23502-4.23.7.3.2-003"
  "REQ-23502-4.23.7.3.2-004"]
def forwardingUpf (involved : Nat) (other : Option Nat) : Nat := other.getD involved

/-- The same applies on the source side. -/
@[req "REQ-23502-4.23.7.3.2-005" "REQ-23502-4.23.7.3.2-006"]
theorem forwardingUpf_default (u : Nat) : forwardingUpf u none = u := rfl

/-- The packet delay budget of the core network may be updated in the response or
by a later modification. -/
@[req "REQ-23502-4.23.11.2-003" "REQ-23502-4.23.11.3-002" "REQ-23502-4.23.11.4-004"]
def updatePdb (inResponse : Bool) (pdb : Nat) : Nat × String :=
  (pdb, if inResponse then "response" else "PDU Session Modification")

/-- DNAI lists between SMF and I-SMF. -/
structure DnaiState where
  supported : List Nat
  ofInterest : List Nat
  deriving DecidableEq, Repr

/-- The SMF may update the DNAIs of interest at any time, from the I-SMF's list or
new PCC rules, and push N4 information. -/
@[req "REQ-23502-4.23.9.0-001" "REQ-23502-4.23.9.0-002" "REQ-23502-4.23.9.0-003"
  "REQ-23502-4.23.11.3-001"]
def updateInterest (s : DnaiState) (pccDnais : List Nat) : DnaiState :=
  { s with ofInterest := pccDnais.filter (s.supported.contains ·) }

/-- Only supported DNAIs are of interest. -/
theorem updateInterest_supported (s : DnaiState) (p : List Nat) (d : Nat)
    (h : d ∈ (updateInterest s p).ofInterest) : d ∈ s.supported := by
  simp only [updateInterest, List.mem_filter] at h
  simpa using h.2

/-- The I-SMF may at any time report the N4 events of a local UPF. -/
@[req "REQ-23502-4.23.9.0-004"]
def relayEvents (events : List Nat) : List Nat := events

/-- The local anchors controlled by an I-SMF, and the DNAIs or IPv6 prefixes they
serve. -/
structure LocalPsa where
  psa : Nat
  dnai : Nat
  prefix_ : Option Nat := none
  deriving DecidableEq, Repr

/-- The user plane under the I-SMF. -/
structure Offload where
  iUpf : Nat
  branching : Option Nat := none
  psas : List LocalPsa := []
  deriving DecidableEq, Repr

/-- The I-SMF may add several local PSAs with a UL CL or Branching Point that
replaces the I-UPF. -/
@[req "REQ-23502-4.23.9.1-001" "REQ-23502-4.23.9.1-002" "REQ-23502-4.23.9.1-003"]
def addPsas (o : Offload) (ulcl : Nat) (new : List LocalPsa) : Offload :=
  { iUpf := ulcl, branching := some ulcl, psas := o.psas ++ new }

/-- Added anchors keep the previous ones. -/
theorem addPsas_keeps (o : Offload) (u : Nat) (n : List LocalPsa) (p : LocalPsa)
    (h : p ∈ o.psas) : p ∈ (addPsas o u n).psas := by simp [addPsas, h]

/-- The DNAIs of the new anchors select the PCC rules applied under the I-SMF; the
SMF may notify the AF, update PSA1 forwarding and give a new PSA1 tunnel. -/
@[req "REQ-23502-4.23.9.1-004" "REQ-23502-4.23.9.1-005" "REQ-23502-4.23.9.1-006"
  "REQ-23502-4.23.9.1-008"]
def rulesAtISmf (rules : List (Nat × Nat)) (psas : List LocalPsa) : List Nat :=
  (rules.filter fun r => psas.any (·.dnai == r.2)).map (·.1)

/-- N4 information may leave the RAN tunnel for the I-SMF to fill, and the response
carries what the local UPF returned. -/
@[req "REQ-23502-4.23.9.1-007" "REQ-23502-4.23.9.1-009" "REQ-23502-4.23.9.2-005"
  "REQ-23502-4.23.9.3-005"]
def fillTunnel (ruleTunnel : Option Nat) (ranTunnelAtISmf : Nat) : Nat :=
  ruleTunnel.getD ranTunnelAtISmf

/-- Removing local PSAs lets the I-SMF choose a new I-UPF for the former UL CL, and
the SMF moves all traffic back to PSA1. -/
@[req "REQ-23502-4.23.9.2-001" "REQ-23502-4.23.9.2-002" "REQ-23502-4.23.9.2-003"
  "REQ-23502-4.23.9.2-004"]
def removePsas (o : Offload) (newIUpf : Nat) (gone : List Nat) : Offload :=
  { iUpf := newIUpf, branching := none, psas := o.psas.filter fun p => !gone.contains p.psa }

/-- The I-SMF announces a change of traffic offload; several local PSAs may change
and the SMF may update policy and notify the AF early. -/
@[req "REQ-23502-4.23.9.3-001" "REQ-23502-4.23.9.3-002" "REQ-23502-4.23.9.3-003"
  "REQ-23502-4.23.9.3-004"]
def changePsas (o : Offload) (gone : List Nat) (new : List LocalPsa) : Offload :=
  { o with psas := (o.psas.filter fun p => !gone.contains p.psa) ++ new }

/-- The simultaneous changes follow an N2 or Xn handover. -/
@[req "REQ-23502-4.23.9.4-001" "REQ-23502-4.23.9.5-001"]
def triggeredByHandover (n2 xn : Bool) : Bool := n2 || xn

/-- A session moving between non-3GPP access or EPS and 3GPP access over 5GC may
need the I-SMF inserted or removed. -/
@[req "REQ-23502-4.23.13.1-001" "REQ-23502-4.23.15-001"]
def removeISmfOnMove (to3gpp insertedOver3gpp : Bool) : Bool := !to3gpp && insertedOver3gpp

/-- Outcome of the handover of a session between accesses with an I-SMF. -/
structure TargetQos where
  inN1 : List Nat
  inN2 : List Nat
  deriving DecidableEq, Repr

/-- With an I-SMF or new V-SMF, all QoS information applicable on the target access
is returned so that it can be put in the N1 and N2 containers. -/
@[req "REQ-23502-4.23.16.1-001" "REQ-23502-4.23.16.1-002" "REQ-23502-4.23.16.3.1-001"
  "REQ-23502-4.23.16.3.1-002"]
def allQos (flows : List Nat) : TargetQos := ⟨flows, flows⟩

/-- N1 and N2 carry the same flows. -/
theorem allQos_consistent (f : List Nat) : (allQos f).inN1 = (allQos f).inN2 := rfl

/-- The procedure is repeated for every PDU Session to be moved. -/
@[req "REQ-23502-4.23.16.2-001" "REQ-23502-4.23.16.3.1-003"]
def moveAll (sessions : List Nat) (move : Nat → Nat) : List Nat := sessions.map move

/-- Every session is moved. -/
theorem moveAll_length (s : List Nat) (f : Nat → Nat) : (moveAll s f).length = s.length := by
  simp [moveAll]

/-- With trusted non-3GPP access, TNAP and TNGF replace the untrusted access and
N3IWF, and clause 4.9.3 replaces 4.9.2. -/
@[req "REQ-23502-4.23.16.3.1-004" "REQ-23502-4.23.16.3.1-005" "REQ-23502-4.23.16.3.1-006"
  "REQ-23502-4.23.16.3.1-007"]
def trustedSubstitution (trusted : Bool) : String × String × String :=
  if trusted then ("TNAP", "TNGF", "4.9.3") else ("untrusted AN", "N3IWF", "4.9.2")

/-- The new or target V-SMF may apply VPLMN QoS policies. -/
@[req "REQ-23502-4.23.17-001" "REQ-23502-4.23.17-002" "REQ-23502-4.23.17-003"]
def vplmnQos (apply_ : Bool) (home visited : Nat) : Nat :=
  if apply_ then min home visited else home

end FiveGLean.TS23502.ISmf
