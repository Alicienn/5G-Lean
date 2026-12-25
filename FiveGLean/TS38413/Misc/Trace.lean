/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Engine

/-!
# Trace procedures (TS 38.413 clause 8.11)

Trace Start, Trace Failure Indication, Deactivate Trace and Cell Traffic Trace.
The NG-RAN node keeps its trace sessions per UE (`NodeState.traces`) and knows
which UEs are being handed over (`NodeState.handover`, an input of the
environment): an ongoing handover prevents the start or the stop of a session
and is reported with a Trace Failure Indication.
-/

namespace FiveGLean.TS38413.Misc

open FiveGLean.ASN1 FiveGLean.Spec

/-- The Trace Failure Indication of a UE. -/
def mkTraceFailure (amfUe ranUe : Nat) (traceId : Val) (cause : Cause) : NgMsg :=
  mkMsg .traceFailureIndication .initiating
    [(idNGRANTraceID, traceId), (idCause, causeVal cause)] (some amfUe) (some ranUe)

/-- The MDT activation of the configuration that applies to the node: the NR
configuration for a gNB, the E-UTRA one for an ng-eNB. -/
def mdtActivationOf (cfg : Cfg) (c : MdtConf) : Option MdtActivation :=
  if cfg.isGnb then c.nr.map (·.activation) else c.eutraActivation

/-- A gNB needs at least the MDT Configuration-NR IE, an ng-eNB the
MDT Configuration-EUTRA IE. -/
@[req "REQ-38413-8.11.1.2-009"]
def mdtWellFormed (cfg : Cfg) (c : MdtConf) : Bool :=
  if cfg.isGnb then c.nr.isSome else c.eutraPresent

/-- The sessions to start for a TRACE START. A trace session is started unless
the MDT activation is MDT only; an MDT session is started if MDT is supported;
for MDT only the Interfaces To Trace and Trace Depth are ignored; the optional
MDT items and area scopes are taken into account if supported, the PNI-NPN Area
Scope of MDT being ignored when the Area Scope of MDT is PNI-NPN based and the
Network Slice Area Scope of MDT being ignored for Logged MDT only. -/
@[req "REQ-38413-8.11.1.2-002" "REQ-38413-8.11.1.2-003" "REQ-38413-8.11.1.2-005"
  "REQ-38413-8.11.1.2-010" "REQ-38413-8.11.1.2-011"
  "REQ-38413-8.11.1.2-013" "REQ-38413-8.11.1.3-001" "REQ-38413-8.11.1.3-002"]
def tracePlan (cfg : Cfg) (mdt : Option MdtConf) : TracePlan :=
  let act := mdt.bind (mdtActivationOf cfg)
  let mdtOnly := act == some .immediateOnly || act == some .loggedOnly
  let mdtOk := mdt.isSome && cfg.supported idMDTConfiguration
  let nr := if cfg.isGnb then mdt.bind (·.nr) else none
  let pniBased := match nr with | some n => n.areaScopePniNpn | none => false
  { traceSession := !mdtOnly,
    mdtSession := mdtOk,
    ignoreInterfacesAndDepth := mdtOnly,
    items := match mdt with
      | some c => if mdtOk then (cfg.mdtItems c.raw).filter cfg.itemSupported else []
      | none => [],
    plmnList := if mdtOk && mdtOnly then
        (if cfg.isGnb then nr.bind (·.plmnList) else mdt.bind (·.eutraPlmnList))
      else none,
    pniNpnScope := if mdtOk && cfg.supported idPNINPNAreaScopeofMDT && !pniBased
      then nr.bind (·.pniNpnScope) else none,
    usesAreaScopePniNpn := mdtOk && cfg.supported idPNINPNAreaScopeofMDT && pniBased,
    sliceScope := if mdtOk && cfg.supported idNetworkSliceAreaScopeofMDT && act != some .loggedOnly
      then nr.bind (·.sliceScope) else none,
    mnOnly := mdtOk && cfg.supported idMNonlyMDTcollection &&
      (match mdt with | some c => c.mnOnly | none => false) }

/-- Whether the MDT configuration applies to the MN only: the UE is configured with MR-DC
(`mrDc`) and the session plan of the TRACE START says "MN only" (IE included, supported). -/
@[req "REQ-38413-8.11.1.2-012"]
def mnOnlyApplies (cfg : Cfg) (c : MdtConf) (mrDc : Bool) : Bool :=
  mrDc && (tracePlan cfg (some c)).mnOnly

/-- Handling of a TRACE START by the NG-RAN node. -/
@[req "REQ-38413-8.11.1.2-001" "REQ-38413-8.11.1.2-009" "REQ-38413-8.11.1.2-015"]
def traceStartRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match traceAct? cfg.decodeOpen m, m.amfUeId, m.ranUeId with
  | some ta, some a, some r =>
    if st.handover.contains r then
      (st, [.inl (mkTraceFailure a r ta.traceId cfg.traceCause)])
    else if !(ta.mdt.all (mdtWellFormed cfg)) then (st, effs [.ignored m .logicalError])
    else
      let plan := tracePlan cfg ta.mdt
      ({ st with traces := st.traces ++ [⟨r, ta.traceId⟩] },
        effs [.startTrace r ta.traceId plan])
  | _, _, _ => (st, effs [.ignored m .logicalError])

/-- Handling of a DEACTIVATE TRACE by the NG-RAN node. -/
@[req "REQ-38413-8.11.3.2-001" "REQ-38413-8.11.3.2-002"]
def deactivateRx (cfg : Cfg) (st : NodeState) (m : NgMsg) : R :=
  match m.find? idNGRANTraceID, m.amfUeId, m.ranUeId with
  | some tid, some a, some r =>
    if st.handover.contains r then (st, [.inl (mkTraceFailure a r tid cfg.traceCause)])
    else
      ({ st with traces := st.traces.filter fun t => !(t.ranUe == r && t.traceId == tid) },
        effs [.stopTrace r tid])
  | _, _, _ => (st, effs [.ignored m .logicalError])

/-- Reception by the AMF: a Trace Failure Indication is acted upon according to
its cause; a Cell Traffic Trace carrying the Privacy Indicator is used for the
anonymisation of MDT data. -/
@[req "REQ-38413-8.11.2.2-001" "REQ-38413-8.11.4.2-001"]
def traceAmfRx (st : NodeState) (m : NgMsg) : R :=
  match m.ep with
  | .traceFailureIndication => (st, effs [.act m])
  | .cellTrafficTrace =>
    (st, effs ([.act m] ++ (match m.find? idPrivacyIndicator with
      | some v => [.privacy v] | none => [])))
  | _ => (st, effs [.unexpected m])

/-- Reception of the messages of clause 8.11. -/
def traceRx (cfg : Cfg) (side : Side) (st : NodeState) (m : NgMsg) : R :=
  match m.ep, side with
  | .traceStart, .gnb => traceStartRx cfg st m
  | .deactivateTrace, .gnb => deactivateRx cfg st m
  | .traceFailureIndication, .amf | .cellTrafficTrace, .amf => traceAmfRx st m
  | _, _ => (st, effs [.unexpected m])

end FiveGLean.TS38413.Misc
