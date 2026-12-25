/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Misc.Machine

/-!
# Executable scenarios of the miscellaneous procedures

The NG-RAN node (`A`) and the AMF (`B`) are run together with `Machine.connect`.
A scenario is the list of scheduling steps: environment input to `A` (`envA`) or
`B` (`envB`), delivery of the oldest message `A→B` (`deliverAB`) or `B→A`
(`deliverBA`). Nested values (transfers) are given structured, and decoded by
the default `Cfg.decodeOpen`, which leaves structured values unchanged.
-/

namespace FiveGLean.TS38413.Misc.Tests

open FiveGLean.ASN1 FiveGLean.Core

/-! ## Harness -/

def cellsOfVal (v : Val) : List Nat := (V.elems v).filterMap V.nat?

def cfgG : Cfg := { cellsOf := cellsOfVal, allCells := [1, 2, 3] }
def cfgA : Cfg := { cellsOf := cellsOfVal, allCells := [1, 2, 3] }

abbrev NI := NetInput Env Env

def run (cg ca : Cfg) (is : List NI) :=
  let n := Machine.connect .reliable (gnb cg) (amf ca)
  n.run n.init is

/-- Effects emitted by the NG-RAN node. -/
def gE (r : Net NodeState NodeState NgMsg NgMsg × List (Eff ⊕ Eff)) : List Eff :=
  r.2.filterMap fun | .inl e => some e | .inr _ => none
/-- Effects emitted by the AMF. -/
def aE (r : Net NodeState NodeState NgMsg NgMsg × List (Eff ⊕ Eff)) : List Eff :=
  r.2.filterMap fun | .inr e => some e | .inl _ => none

def areas (cs : List Nat) : Val := .seqOf (cs.map fun (c : Nat) => Val.int (c : Int))
def bits16 (n : Nat) : Val := .bits ((List.range 16).map fun i => n.testBit (15 - i))
def ist (n : Nat) : Val := .int (n : Int)
def mid : Val := bits16 0x1100
def ser : Val := bits16 0x3000
def ser2 : Val := bits16 0x3001

def wrw (ie : List (Nat × Val)) : NgMsg :=
  mkMsg .writeReplaceWarning .initiating
    ([(idMessageIdentifier, mid), (idSerialNumber, ser), (idRepetitionPeriod, ist 10),
      (idNumberOfBroadcastsRequested, ist 2)] ++ ie)

def pendW : Pend := pendOf (wrw [])

def countIf (p : Eff → Bool) (es : List Eff) : Nat := (es.filter p).length

def accepted (m : NgMsg) : Bool := m.kind == .successful

/-! ## 8.9 Warning message transmission -/

-- Nominal: broadcast in the listed cells, response with the completed list.
def w1 := run cfgG cfgA
  [.envB (.initiate (wrw [(idWarningAreaList, areas [1, 2]), (idDataCodingScheme, .bits []),
      (idWarningMessageContents, .octets [1])])),
   .deliverBA, .envA (.decide pendW (.accept [(idBroadcastCompletedAreaList, areas [1, 2])])),
   .deliverAB]
#guard w1.1.a.bcasts.length == 2
#guard (gE w1).any fun | .broadcast p => p.cells == [1, 2] && p.secondary && !p.primary | _ => false
#guard (gE w1).head? == some .prioritise
#guard (aE w1).any fun | .warnOutcome _ _ [1, 2] [1, 2] false => true | _ => false
#guard w1.1.a.serving.isEmpty && w1.1.b.awaiting.isEmpty && w1.1.a.awaiting.isEmpty

-- No Warning Area List: all the cells.
def w2 := run cfgG cfgA [.envB (.initiate (wrw [])), .deliverBA]
#guard w2.1.a.bcasts.map (·.cell) == [1, 2, 3]

-- A different message in a cell without the concurrent indicator replaces it.
def wrw2 (ie : List (Nat × Val)) : NgMsg :=
  mkMsg .writeReplaceWarning .initiating
    ([(idMessageIdentifier, mid), (idSerialNumber, ser2), (idRepetitionPeriod, ist 10),
      (idNumberOfBroadcastsRequested, ist 2), (idWarningAreaList, areas [1])] ++ ie)
def w3 := run cfgG cfgA
  [.envB (.initiate (wrw [(idWarningAreaList, areas [1, 2])])), .deliverBA,
   .envB (.initiate (wrw2 [])), .deliverBA]
#guard w3.1.a.bcasts.map (fun b => (b.cell, b.serial == ser2)) == [(2, false), (1, true)]
#guard (gE w3).any fun | .stopAllBroadcasts [1] => true | _ => false

-- With the concurrent indicator the new message is scheduled next to the old one.
def w4 := run cfgG cfgA
  [.envB (.initiate (wrw [(idWarningAreaList, areas [1, 2])])), .deliverBA,
   .envB (.initiate (wrw2 [(idConcurrentWarningMessageInd, .enum 0)])), .deliverBA]
#guard w4.1.a.bcasts.length == 3

-- Same identifiers again: nothing new is started, the response lists the ongoing areas.
def w5 := run cfgG cfgA
  [.envB (.initiate (wrw [(idWarningAreaList, areas [1, 2])])), .deliverBA,
   .envB (.initiate (wrw [(idWarningAreaList, areas [1, 2])])), .deliverBA, .deliverAB]
#guard w5.1.a.bcasts.length == 2
#guard w5.1.ba.isEmpty && w5.1.b.awaiting.length == 1
#guard (aE w5).any fun | .outcome _ r => r.find? idBroadcastCompletedAreaList == some (areas [1, 2]) | _ => false

-- Abnormal conditions 8.9.1.4.
def sec (rep nb : Nat) (conc : Bool) : Bool :=
  secondaryAllowed ((writeReq? (mkMsg .writeReplaceWarning .initiating
    ([(idMessageIdentifier, mid), (idSerialNumber, ser), (idRepetitionPeriod, ist rep),
      (idNumberOfBroadcastsRequested, ist nb)] ++
     (if conc then [(idConcurrentWarningMessageInd, .enum 0)] else [])))).getD default)
#guard !sec 10 0 false      -- number of broadcasts 0 without the indicator
#guard sec 10 0 true
#guard !sec 0 5 true && sec 0 1 true && sec 0 1 false
#guard !sec 0 5 false

-- Warning type: primary notification; indefinite broadcast.
def w6 := run cfgG cfgA
  [.envB (.initiate (mkMsg .writeReplaceWarning .initiating
    [(idMessageIdentifier, mid), (idSerialNumber, ser), (idRepetitionPeriod, ist 10),
     (idNumberOfBroadcastsRequested, ist 0), (idConcurrentWarningMessageInd, .enum 0),
     (idWarningType, .bits [true]), (idWarningAreaCoordinates, .octets [9])])), .deliverBA]
#guard (gE w6).any fun | .broadcast p => p.primary && p.indefinite && p.coords == some (.octets [9]) | _ => false

-- The AMF considers the broadcast unsuccessful everywhere without the completed list.
def w7 := run cfgG cfgA
  [.envB (.initiate (wrw [(idWarningAreaList, areas [1])])), .deliverBA,
   .envA (.decide pendW (.accept [])), .deliverAB]
#guard (aE w7).any fun | .warnOutcome _ _ _ [] true => true | _ => false

-- PWS Cancel.
def cancelM (extra : List (Nat × Val)) : NgMsg :=
  mkMsg .pwsCancel .initiating ([(idMessageIdentifier, mid), (idSerialNumber, ser)] ++ extra)
def c1 := run cfgG cfgA
  [.envB (.initiate (wrw [(idWarningAreaList, areas [1, 2])])), .deliverBA,
   .envB (.initiate (cancelM [(idWarningAreaList, areas [2, 3])])), .deliverBA, .deliverAB]
#guard c1.1.a.bcasts.map (·.cell) == [1]
#guard (aE c1).any fun | .cancelOutcome _ _ [2, 3] [2] false => true | _ => false
#guard noneToStopAreas [2, 3] [2] == [3]
-- Cancel-all: every message in all cells, Number of Broadcasts 0.
def c2 := run cfgG cfgA
  [.envB (.initiate (wrw [(idWarningAreaList, areas [1, 2])])), .deliverBA,
   .envB (.initiate (cancelM [(idCancelAllWarningMessages, .enum 0)])), .deliverBA, .deliverAB]
#guard c2.1.a.bcasts.isEmpty
#guard (aE c2).any fun | .outcome _ r => r.find? idBroadcastCancelledAreaList == some (cfgG.cancelledVal [1, 2] true) | _ => false
-- Nothing to cancel: no list, the AMF learns that nothing was stopped.
def c3 := run cfgG cfgA [.envB (.initiate (cancelM [])), .deliverBA, .deliverAB]
#guard (aE c3).any fun | .cancelOutcome _ _ [1, 2, 3] [] true => true | _ => false

-- PWS Restart and Failure Indication.
def p1 := run cfgG cfgA
  [.envA (.initiate (mkPwsRestart (areas [1]) (areas [7]) (.bits [true]) (some (areas [5])))), .deliverAB,
   .envA (.initiate (mkPwsFailure (areas [1]) (.bits [true]))), .deliverAB]
#guard (aE p1).length == 2
#guard (mkPwsRestart (areas [1]) (areas [7]) (.bits [true]) (some (areas [5]))).has idEmergencyAreaIDListForRestart
#guard !(mkPwsRestart (areas [1]) (areas [7]) (.bits [true]) none).has idEmergencyAreaIDListForRestart

/-! ## 8.10 NRPPa -/

def rid : Val := .octets [1, 2]
def nrppaUl (ue : Bool) : NgMsg :=
  if ue then mkMsg .uplinkUEAssociatedNRPPaTransport .initiating
      [(idRoutingID, rid), (idNRPPaPDU, .octets [7])] (some 10) (some 20)
  else mkMsg .uplinkNonUEAssociatedNRPPaTransport .initiating [(idRoutingID, rid), (idNRPPaPDU, .octets [7])]

def n1 := run cfgG cfgA
  [.envA (.newConn 20 10), .envB (.newConn 10 20),
   .envA (.initiate (nrppaUl true)), .deliverAB,
   .envA (.initiate (nrppaUl false)), .deliverAB]
-- unknown Routing IDs are ignored
#guard countIf (fun | .ignored _ .unknownRouting => true | _ => false) (aE n1) == 2
#guard !(aE n1).any fun | .nrppa .. => true | _ => false
def n2 := run cfgG cfgA
  [.envA (.newConn 20 10), .envB (.newConn 10 20), .envB (.route rid true), .envB (.ueRoute 10 rid true),
   .envA (.initiate (nrppaUl true)), .deliverAB, .envA (.initiate (nrppaUl false)), .deliverAB]
#guard countIf (fun | .nrppa .. => true | _ => false) (aE n2) == 2
-- Downlink to the NG-RAN node.
def n3 := run cfgG cfgA
  [.envA (.newConn 20 10), .envB (.newConn 10 20),
   .envB (.initiate (mkMsg .downlinkUEAssociatedNRPPaTransport .initiating
      [(idRoutingID, rid), (idNRPPaPDU, .octets [7])] (some 10) (some 20))), .deliverBA,
   .envB (.initiate (mkMsg .downlinkNonUEAssociatedNRPPaTransport .initiating
      [(idRoutingID, rid), (idNRPPaPDU, .octets [8])])), .deliverBA]
#guard countIf (fun | .nrppa .. => true | _ => false) (gE n3) == 2

/-! ## UE-associated connections (10.6) -/

-- A UE-associated message with an unknown pair raises an AP ID error.
def ap1 := run cfgG cfgA [.envB (.newConn 10 20), .envA (.initiate (nrppaUl true))]
#guard (gE ap1).any fun | .refused .noConnection => true | _ => false
def ap2 := run cfgG cfgA [.envA (.newConn 20 10), .envB (.newConn 10 21), .envA (.initiate (nrppaUl true)), .deliverAB]
#guard (aE ap2).any fun | .apError .. => true | _ => false

/-! ## 8.11 Trace -/

def tid : Val := .octets [1, 2, 3, 4, 5, 6, 7, 8]
def mdtNrV (act : Nat) (ext : List Val) (scope : Val := .choice 0 .null) : Val :=
  .seq [some (.enum act), some scope, some (.choice 0 .null), none, if ext.isEmpty then none else some (.seqOf ext)] []
def extItem (id : Nat) (v : Val) : Val := .seq [some (.int (id : Int)), some (.enum 1), some v] []
def mdtConfV (act : Nat) (nrExt : List Val) (top : List Val := []) : Val :=
  .seq [some (mdtNrV act nrExt), none, if top.isEmpty then none else some (.seqOf top)] []
def traceActV (mdt : Option Val) : Val :=
  .seq [some tid, some (.bits [true]), some (.enum 0), some (.bits [true]),
        mdt.map fun v => .seqOf [extItem idMDTConfiguration v]] []
def traceStartM (mdt : Option Val) : NgMsg :=
  mkMsg .traceStart .initiating [(idTraceActivation, traceActV mdt)] (some 10) (some 20)
def tr0 : List NI := [.envA (.newConn 20 10), .envB (.newConn 10 20)]

def t1 := run cfgG cfgA (tr0 ++ [.envB (.initiate (traceStartM none)), .deliverBA])
#guard (gE t1).any fun | .startTrace 20 _ p => p.traceSession && !p.mdtSession | _ => false
#guard t1.1.a.traces.length == 1
-- MDT only: no trace session, Interfaces To Trace and Trace Depth ignored.
def t2 := run cfgG cfgA (tr0 ++ [.envB (.initiate (traceStartM (some (mdtConfV 0 [])))), .deliverBA])
#guard (gE t2).any fun | .startTrace _ _ p => !p.traceSession && p.mdtSession && p.ignoreInterfacesAndDepth | _ => false
-- Immediate MDT and Trace: both.
def t3 := run cfgG cfgA (tr0 ++ [.envB (.initiate (traceStartM (some (mdtConfV 2 [])))), .deliverBA])
#guard (gE t3).any fun | .startTrace _ _ p => p.traceSession && p.mdtSession && !p.ignoreInterfacesAndDepth | _ => false
-- Network slice scope is ignored for logged MDT only, used otherwise.
def sl := extItem idNetworkSliceAreaScopeofMDT (.octets [5])
def t4 := run cfgG cfgA (tr0 ++ [.envB (.initiate (traceStartM (some (mdtConfV 1 [sl])))), .deliverBA])
#guard (gE t4).any fun | .startTrace _ _ p => p.sliceScope.isNone | _ => false
def t5 := run cfgG cfgA (tr0 ++ [.envB (.initiate (traceStartM (some (mdtConfV 0 [sl])))), .deliverBA])
#guard (gE t5).any fun | .startTrace _ _ p => p.sliceScope == some (.octets [5]) | _ => false
-- The PNI-NPN Area Scope of MDT is ignored only when the Area Scope of MDT is PNI-NPN
-- based (identifier 410), not for another `choice-Extensions` scope (here 411).
def pniScope := extItem idPNINPNAreaScopeofMDT (.octets [6])
def areaExt (id : Nat) : Val := .choice 4 (.seq [some (.int (id : Int)), some (.enum 1), some .null] [])
def pniPlan (scope : Val) :=
  tracePlan cfgG (mdtConf? (.seq [some (mdtNrV 2 [pniScope] scope), none, none] []))
#guard (pniPlan (areaExt 410)).pniNpnScope.isNone && (pniPlan (areaExt 410)).usesAreaScopePniNpn
#guard (pniPlan (areaExt 411)).pniNpnScope == some (.octets [6]) && !(pniPlan (areaExt 411)).usesAreaScopePniNpn
-- Unsupported MDT: no MDT session.
def t6 := run { cfgG with supported := fun i => i != idMDTConfiguration } cfgA
  (tr0 ++ [.envB (.initiate (traceStartM (some (mdtConfV 2 [])))), .deliverBA])
#guard (gE t6).any fun | .startTrace _ _ p => p.traceSession && !p.mdtSession | _ => false
-- A gNB needs the NR configuration: the AMF refuses to send a configuration without it.
def euOnly : Val := .seq [none, some (.seq [some (.enum 0), some (.choice 0 .null), some (.octets [])] []), none] []
def t7 := run cfgG cfgA (tr0 ++ [.envB (.initiate (traceStartM (some euOnly)))])
#guard (aE t7).any fun | .refused .senderRule => true | _ => false
-- Handover in progress: Trace Failure Indication, nothing started.
def t8 := run cfgG cfgA (tr0 ++ [.envA (.handover 20 true), .envB (.initiate (traceStartM none)), .deliverBA, .deliverAB])
#guard t8.1.a.traces.isEmpty
#guard (aE t8).any fun | .act m => m.ep == .traceFailureIndication | _ => false
-- Deactivate trace.
def dm : NgMsg := mkMsg .deactivateTrace .initiating [(idNGRANTraceID, tid)] (some 10) (some 20)
def t9 := run cfgG cfgA (tr0 ++ [.envB (.initiate (traceStartM none)), .deliverBA, .envB (.initiate dm), .deliverBA])
#guard t9.1.a.traces.isEmpty && (gE t9).any fun | .stopTrace 20 _ => true | _ => false
def t10 := run cfgG cfgA (tr0 ++ [.envB (.initiate (traceStartM none)), .deliverBA,
  .envA (.handover 20 true), .envB (.initiate dm), .deliverBA, .deliverAB])
#guard t10.1.a.traces.length == 1 && (aE t10).any fun | .act m => m.ep == .traceFailureIndication | _ => false
-- Establishment of the UE-associated connection by Trace Start.
def t11 := run cfgG cfgA [.envB (.initiate (traceStartM none)), .deliverBA]
#guard t11.1.a.conns == [⟨some 20, some 10⟩] && t11.1.b.conns == [⟨some 10, some 20⟩]
-- Cell traffic trace with privacy indicator.
def ct : NgMsg := mkMsg .cellTrafficTrace .initiating
  [(idNGRANTraceID, tid), (idNGRANCGI, .octets [1]), (idTraceCollectionEntityIPAddress, .bits [true]),
   (idPrivacyIndicator, .enum 0)] (some 10) (some 20)
def t12 := run cfgG cfgA (tr0 ++ [.envA (.initiate ct), .deliverAB])
#guard (aE t12).any fun | .privacy _ => true | _ => false

/-! ## 8.12 Location reporting -/

def lrt (ev : Nat) (aoi : Option (List Nat)) (cancel : Option Nat) (ext : List Val := []) : Val :=
  .seq [some (.enum ev), some (.enum 0),
        aoi.map (fun rs => .seqOf (rs.map fun r => .seq [some (.int 1), some (ist r)] [])),
        cancel.map ist, if ext.isEmpty then none else some (.seqOf ext)] []
def lrc (t : Val) : NgMsg :=
  mkMsg .locationReportingControl .initiating [(idLocationReportingRequestType, t)] (some 10) (some 20)
def uli : Val := .octets [9]

def l1 := run cfgG cfgA (tr0 ++ [.envB (.initiate (lrc (lrt 0 none none))), .deliverBA,
  .envA (.location 20 uli none false), .deliverAB, .envA (.location 20 uli none false), .deliverAB])
#guard countIf (fun | .act m => m.ep == .locationReport | _ => false) (aE l1) == 1
#guard l1.1.a.locs.isEmpty
-- Change of serving cell: reports at every change, PSCell changes only if requested.
def l2 := run cfgG cfgA (tr0 ++ [.envB (.initiate (lrc (lrt 1 none none))), .deliverBA,
  .envA (.location 20 uli none false), .envA (.location 20 uli none false), .envA (.location 20 uli none true),
  .deliverAB, .deliverAB])
#guard (aE l2).length == 2
def l3 := run cfgG cfgA (tr0 ++ [.envB (.initiate (lrc (lrt 1 none none [extItem idLocationReportingAdditionalInfo (.enum 0)]))), .deliverBA,
  .envA (.location 20 uli none true), .deliverAB])
#guard (aE l3).length == 1 && (gE l3).any fun | .locationAction 20 .changeOfServeCell true => true | _ => false
-- Presence in the area of interest: stored; stop with the cancelled reference.
def l4 := run cfgG cfgA (tr0 ++ [.envB (.initiate (lrc (lrt 2 (some [1, 2]) none))), .deliverBA])
#guard l4.1.a.locs.map (·.refs) == [[1, 2]]
def l5 := run cfgG cfgA (tr0 ++ [.envB (.initiate (lrc (lrt 2 (some [1, 2]) none))), .deliverBA,
  .envB (.initiate (lrc (lrt 4 none (some 1)))), .deliverBA])
#guard l5.1.a.locs.map (·.refs) == [[2]]
def l6 := run cfgG cfgA (tr0 ++ [.envB (.initiate (lrc (lrt 2 (some [1, 2]) none))), .deliverBA,
  .envB (.initiate (lrc (lrt 4 none (some 1) [extItem idAdditionalCancelledlocationReportingReferenceIDList (.seqOf [ist 2])]))),
  .deliverBA])
#guard l6.1.a.locs.isEmpty
-- Same reference ID twice: failure indication.
def l7 := run cfgG cfgA (tr0 ++ [.envB (.initiate (lrc (lrt 2 (some [1, 1]) none))), .deliverBA, .deliverAB])
#guard l7.1.a.locs.isEmpty && (aE l7).any fun | .act m => m.ep == .locationReportingFailureIndication | _ => false
-- Area of interest with a direct event is ignored, the procedure continues.
def l8 := run cfgG cfgA (tr0 ++ [.envB (.initiate (lrc (lrt 0 (some [3]) none))), .deliverBA])
#guard (gE l8).any (fun | .ignored _ .aoiList => true | _ => false) && l8.1.a.locs.map (·.refs) == [[]]
-- Cancel.
def l9 := run cfgG cfgA (tr0 ++ [.envB (.initiate (lrc (lrt 1 none none))), .deliverBA,
  .envB (.initiate (lrc (lrt 5 none none))), .deliverBA])
#guard l9.1.a.locs.isEmpty
-- Failure of an ongoing aerial UE flight information reporting.
def l10 := run cfgG cfgA (tr0 ++ [.envA (.locationFailed 20 (.radioNetwork 1) (some (.enum 0))), .deliverAB])
#guard (aE l10).any fun | .act m => m.ep == .locationReportingFailureIndication && m.has idAerialUEFlightInformationOngoingReportingfailed | _ => false

/-! ## 8.13 UE TNLA binding release -/

def b1 := run cfgG cfgA (tr0 ++ [.envA (.ueContext 20),
  .envB (.initiate (mkMsg .uetnlaBindingRelease .initiating [] (some 10) (some 20))), .deliverBA])
#guard b1.1.a.bound.isEmpty && b1.1.a.kept == [20]

/-! ## 8.14 UE radio capability -/

def cap : Val := .octets [1, 2, 3]
def rcc (ie : List (Nat × Val)) : NgMsg :=
  mkMsg .ueRadioCapabilityCheck .initiating ie (some 10) (some 20)
def pendRcc : Pend := pendOf (rcc [])
def r1 := run cfgG cfgA [.envB (.initiate (rcc [(idUERadioCapability, cap)])), .deliverBA,
  .envA (.decide pendRcc (.accept [(idIMSVoiceSupportIndicator, imsSupported)])), .deliverAB]
#guard (gE r1).any (fun | .determineIms c => c == cap | _ => false)
#guard (aE r1).any fun | .outcome _ r => r.find? idIMSVoiceSupportIndicator == some imsSupported | _ => false
#guard r1.1.a.conns == [⟨some 20, some 10⟩]
-- A response without the mandatory IMS Voice Support Indicator is refused.
def r2 := run cfgG cfgA [.envB (.initiate (rcc [(idUERadioCapability, cap)])), .deliverBA,
  .envA (.decide pendRcc (.accept []))]
#guard (gE r2).any fun | .refused (.badResponse [30]) => true | _ => false
-- Neither capability nor capability ID, none known: request from the UE, then Info Indication.
def r3 := run cfgG cfgA [.envB (.initiate (rcc [])), .deliverBA, .envA (.ueCapability 20 cap), .deliverAB]
#guard (gE r3).any (fun | .requestUeCapability 20 => true | _ => false)
#guard (aE r3).any (fun | .storeCapability 10 c => c == cap | _ => false)
#guard r3.1.b.capStore == [(10, cap)]
def r4 := run cfgG cfgA [.envA (.ueCapKnown 20 true), .envB (.initiate (rcc [])), .deliverBA]
#guard !(gE r4).any fun | .requestUeCapability _ => true | _ => false
def r5 := run cfgG cfgA [.envB (.initiate (rcc [(idUERadioCapabilityID, .octets [4])])), .deliverBA]
#guard (gE r5).any fun | .use _ 264 _ => true | _ => false
-- Info indication: stored capability replaced; paging, E-UTRA format, XR used.
def pg : Val := .seq [some (.octets [1]), some (.octets [2])] []
def ci (c : Val) := mkCapInfo 10 20 c (some pg) (some (.octets [3])) (some (.enum 0))
def r6 := run cfgG cfgA (tr0 ++ [.envA (.initiate (ci cap)), .deliverAB, .envA (.initiate (ci (.octets [8]))), .deliverAB])
#guard r6.1.b.capStore == [(10, .octets [8])]
#guard countIf (fun | .use _ 118 _ => true | _ => false) (aE r6) == 2
#guard (aE r6).any fun | .use _ 265 _ => true | _ => false
#guard (aE r6).any fun | .use _ 428 _ => true | _ => false
-- ID mapping.
def idm : NgMsg := mkMsg .ueRadioCapabilityIDMapping .initiating [(idUERadioCapabilityID, .octets [4])]
def r7 := run cfgG cfgA [.envA (.initiate idm), .deliverAB,
  .envB (.decide (pendOf idm) (.accept [(idUERadioCapability, cap)])), .deliverBA]
#guard (gE r7).any fun | .outcome _ r => r.find? idUERadioCapability == some cap | _ => false
def r8 := run cfgG cfgA [.envA (.initiate idm), .deliverAB, .envB (.decide (pendOf idm) (.accept []))]
#guard (aE r8).any fun | .refused (.badResponse [117]) => true | _ => false

/-! ## 8.15 Secondary RAT data usage, 8.16 RIM -/

def usageItem (id : Nat) (withInfo : Bool) : Val :=
  .seq [some (ist id), some (.seq [if withInfo then some (.seqOf []) else none, none] []), none] []
def s1 := run cfgG cfgA (tr0 ++ [.envA (.initiate (mkSecRat cfgG 10 20
  (.seqOf [usageItem 1 true, usageItem 2 false]) (some (.enum 0)) (some uli))), .deliverAB])
-- sent because of a handover: every PDU session's transfer is buffered
#guard (aE s1).any (fun | .smfUsage 1 _ true => true | _ => false)
#guard (aE s1).any (fun | .smfUsage 2 _ true => true | _ => false)
-- not for a handover: only the sessions whose transfer holds usage information
def s1b := run cfgG cfgA (tr0 ++ [.envA (.initiate (mkSecRat cfgG 10 20
  (.seqOf [usageItem 1 true, usageItem 2 false]) none (some uli))), .deliverAB])
#guard (aE s1b).any (fun | .smfUsage 1 _ false => true | _ => false)
#guard !(aE s1b).any (fun | .smfUsage 2 _ _ => true | _ => false)
#guard (mkSecRat cfgG 10 20 (.seqOf []) none (some uli)).has idUserLocationInformation
#guard !(mkSecRat { cfgG with supported := fun i => i != idUserLocationInformation } 10 20 (.seqOf []) none (some uli)).has idUserLocationInformation

def rimV : Val := .seq [some (.octets [5]), some (.octets [6]), some (.octets [7])] []
def rm1 := run cfgG cfgA [.envA (.initiate (mkMsg .uplinkRIMInformationTransfer .initiating [(idRIMInformationTransfer, rimV)])), .deliverAB,
  .envB (.initiate (mkMsg .downlinkRIMInformationTransfer .initiating [(idRIMInformationTransfer, rimV)])), .deliverBA]
#guard (aE rm1).any (fun | .forwardRim t m => t == .octets [5] && m.find? idRIMInformationTransfer == some rimV | _ => false)
#guard (gE rm1).any fun | .rim v => v == rimV | _ => false

/-! ## 8.17 and 8.18 MBS -/

def sess : Val := .seq [some (.octets [0, 0, 1]), none, none] []
def tnlU : Val := .octets [4, 4]
def tf (fields : List (Nat × Val)) : Val := .seq [some (.seqOf (fields.map fun (i, v) => extItem i v))] []
def bsr (ie : List (Nat × Val)) : NgMsg :=
  mkMsg .broadcastSessionSetup .initiating
    ([(idMBSSessionID, sess), (idSNSSAI, .octets [1]), (idMBSServiceArea, .octets [2]),
      (idMBSSessionSetupRequestTransfer, tf [(idMBSQoSFlowsToBeSetupModList, .octets [1]),
        (idMBSSessionFSAIDList, .octets [3]), (idSupportedUETypeList, .octets [4])])] ++ ie)
def m1 := run cfgG cfgA [.envB (.initiate (bsr [(idAssociatedSessionID, .octets [9])])), .deliverBA,
  .envA (.decide (pendOf (bsr [])) (.accept [(idMBSSessionSetupResponseTransfer, .octets [1])])), .deliverAB]
#guard countIf (fun | .use .. => true | _ => false) (gE m1) == 4
#guard m1.1.a.mbs.map (·.broadcast) == [true] && (gE m1).any fun | .mbsEstablish _ true => true | _ => false
-- Failure.
def m2 := run cfgG cfgA [.envB (.initiate (bsr [])), .deliverBA,
  .envA (.decide (pendOf (bsr [])) (.reject (.radioNetwork 3) [])), .deliverAB]
#guard m2.1.a.mbs.isEmpty && (aE m2).any fun | .outcome _ r => r.kind == .unsuccessful | _ => false
-- Unsupported optional IEs are not used.
def m3 := run { cfgG with supported := fun i => i != idSupportedUETypeList && i != idAssociatedSessionID } cfgA
  [.envB (.initiate (bsr [(idAssociatedSessionID, .octets [9])])), .deliverBA]
#guard countIf (fun | .use .. => true | _ => false) (gE m3) == 2
-- Modification, then release.
def bmod (ie : List (Nat × Val)) : NgMsg :=
  mkMsg .broadcastSessionModification .initiating ([(idMBSSessionID, sess)] ++ ie)
def m4 := run cfgG cfgA [.envB (.initiate (bsr [])), .deliverBA,
  .envA (.decide (pendOf (bsr [])) (.accept [(idMBSSessionSetupResponseTransfer, .octets [1])])), .deliverAB,
  .envB (.initiate (bmod [(idMBSServiceArea, .octets [8]),
     (idMBSSessionModificationRequestTransfer, tf [(idMBSNGUFailureIndication, .enum 0)])])), .deliverBA,
  .envA (.decide (pendOf (bmod [])) (.accept [])), .deliverAB]
#guard (gE m4).any (fun | .use _ 434 _ => true | _ => false) && (aE m4).any fun | .outcome _ r => accepted r | _ => false
def brel := mkMsg .broadcastSessionRelease .initiating [(idMBSSessionID, sess), (idCause, causeVal (.radioNetwork 1))]
def m5 := run cfgG cfgA [.envB (.initiate (bsr [])), .deliverBA,
  .envA (.decide (pendOf (bsr [])) (.accept [(idMBSSessionSetupResponseTransfer, .octets [1])])), .deliverAB,
  .envB (.initiate brel), .deliverBA, .deliverAB]
#guard m5.1.a.mbs.isEmpty && m5.1.b.awaiting.isEmpty && (gE m5).any fun | .mbsRelease _ => true | _ => false
-- Modification of an unknown session fails with "not compatible with receiver state".
def m6 := run cfgG cfgA [.envB (.initiate (bmod [])), .deliverBA, .deliverAB]
#guard (aE m6).any fun | .outcome _ r => r.kind == .unsuccessful && r.find? idCause == some (causeVal (.protocol .messageNotCompatibleWithReceiverState)) | _ => false
-- Release Required: the AMF initiates the release with the same cause.
def m7 := run cfgG cfgA [.envA (.initiate (mkMsg .broadcastSessionReleaseRequired .initiating
  [(idMBSSessionID, sess), (idCause, causeVal (.radioNetwork 9))])), .deliverAB, .deliverBA]
#guard m7.1.b.awaiting.length == 1 && !((gE m7).any fun | .ignored .. => true | _ => false)
-- Transport.
def btr := mkMsg .broadcastSessionTransport .initiating
  [(idMBSSessionID, sess), (idBroadcastTransportRequestTransfer,
    .seq [some sess, some (.choice 0 tnlU), none] [])]
def m8 := run cfgG cfgA [.envA (.initiate btr), .deliverAB,
  .envB (.decide (pendOf btr) (.accept [(idBroadcastTransportResponseTransfer, .octets [1])])), .deliverBA]
#guard (aE m8).any (fun | .mbSmf _ "downlinkTermination" u => u == tnlU | _ => false)
#guard (gE m8).any fun | .outcome _ r => accepted r | _ => false
-- Location dependent: every item of the list reaches the MB-SMF with its area.
def tnlItem (area : Int) : Val := .seq [some (.int area), some tnlU, none] []
def btrL := mkMsg .broadcastSessionTransport .initiating
  [(idMBSSessionID, sess), (idBroadcastTransportRequestTransfer,
    .seq [some sess, some (.choice 1 (.seqOf [tnlItem 1, tnlItem 2])), none] [])]
def m8L := run cfgG cfgA [.envA (.initiate btrL), .deliverAB]
#guard ((aE m8L).filterMap fun | .mbSmf _ "downlinkTermination" u => some u | _ => none) ==
  [tnlItem 1, tnlItem 2]
def m9 := run cfgG cfgA [.envA (.initiate btr), .deliverAB,
  .envB (.decide (pendOf btr)
    (.reject (.transport 0) [(idBroadcastTransportFailureTransfer, .octets [1])])), .deliverBA]
#guard (gE m9).any fun | .outcome _ r => r.kind == .unsuccessful | _ => false
-- without the mandatory failure transfer the AMF does not send the failure
def m10 := run cfgG cfgA [.envA (.initiate btr), .deliverAB,
  .envB (.decide (pendOf btr) (.reject (.transport 0) [])), .deliverBA]
#guard !(gE m10).any fun | .outcome .. => true | _ => false

-- Distribution setup: unicast, multicast, location dependent.
def areaS : Val := .int 3
def dsr (uni : Bool) (area : Bool) (tai : Bool) : NgMsg :=
  mkMsg .distributionSetup .initiating
    ([(idMBSSessionID, sess)] ++ (if area then [(idMBSAreaSessionID, areaS)] else []) ++
     [(idMBSDistributionSetupRequestTransfer,
        .seq [some sess, none, if uni then some tnlU else none,
              if tai then some (.seqOf [extItem idTAIMBSSupportList (.octets [1])]) else none] [])])
def dsrPend (u a t : Bool) := pendOf (dsr u a t)
def respT (multi : Bool) : Val :=
  .seq [some sess, none, if multi then some (.octets [6]) else none, some (.seqOf []), some (.enum 0), none, none] []
def d1 := run cfgG cfgA [.envA (.mbsSession sess true), .envA (.initiate (dsr true true true)), .deliverAB,
  .envB (.decide (dsrPend true true true) (.accept [(idMBSDistributionSetupResponseTransfer, respT false)])), .deliverBA]
#guard (aE d1).any (fun | .mbSmf _ "downlinkTermination" _ => true | _ => false)
#guard (aE d1).any (fun | .mbSmf _ "taiMbsSupport" _ => true | _ => false)
#guard (gE d1).any fun | .outcome _ r => r.find? idMBSAreaSessionID == some areaS | _ => false
#guard d1.1.a.mbs.map (·.unicast) == [true]
-- A location dependent session needs the MBS Area Session ID.
def d2 := run cfgG cfgA [.envA (.mbsSession sess true), .envA (.initiate (dsr true false false))]
#guard (gE d2).any fun | .refused .senderRule => true | _ => false
-- Without unicast TNL the response must carry the multicast TNL.
def d3 := run cfgG cfgA [.envA (.initiate (dsr false false false)), .deliverAB,
  .envB (.decide (dsrPend false false false) (.accept [(idMBSDistributionSetupResponseTransfer, respT false)]))]
#guard (aE d3).any fun | .refused (.badResponse _) => true | _ => false
def d4 := run cfgG cfgA [.envA (.initiate (dsr false false false)), .deliverAB,
  .envB (.decide (dsrPend false false false) (.accept [(idMBSDistributionSetupResponseTransfer, respT true)])), .deliverBA]
#guard (gE d4).any fun | .outcome _ r => accepted r | _ => false
def d5 := run cfgG cfgA [.envA (.initiate (dsr true false false)), .deliverAB,
  .envB (.decide (dsrPend true false false) (.reject (.transport 1) [(idMBSDistributionSetupUnsuccessfulTransfer, .octets [1])])), .deliverBA]
#guard (gE d5).any fun | .outcome _ r => r.kind == .unsuccessful | _ => false
-- Distribution release: unicast needs the TNL information.
def drel (tnl : Bool) : NgMsg :=
  mkMsg .distributionRelease .initiating
    [(idMBSSessionID, sess), (idMBSDistributionReleaseRequestTransfer,
      .seq [some sess, none, if tnl then some tnlU else none, some (causeVal (.radioNetwork 1))] []),
     (idCause, causeVal (.radioNetwork 1))]
def d6 := run cfgG cfgA [.envA (.mbsSession sess false), .envA (.initiate (dsr true false false)), .deliverAB,
  .envB (.decide (dsrPend true false false) (.accept [(idMBSDistributionSetupResponseTransfer, respT false)])), .deliverBA,
  .envA (.initiate (drel false))]
#guard (gE d6).any fun | .refused .senderRule => true | _ => false
def d7 := run cfgG cfgA [.envA (.mbsSession sess false), .envA (.initiate (dsr true false false)), .deliverAB,
  .envB (.decide (dsrPend true false false) (.accept [(idMBSDistributionSetupResponseTransfer, respT false)])), .deliverBA,
  .envA (.initiate (drel true)), .deliverAB, .envB (.decide (pendOf (drel true)) (.accept [])), .deliverBA]
#guard (aE d7).any (fun | .mbSmf _ "releaseSharedNgu" _ => true | _ => false) && d7.1.a.mbs.map (·.unicast) == [false]

-- Multicast activation, deactivation, update.
def mact := mkMsg .multicastSessionActivation .initiating [(idMBSSessionID, sess), (idMulticastSessionActivationRequestTransfer, .octets [1])]
def mdeact := mkMsg .multicastSessionDeactivation .initiating [(idMBSSessionID, sess), (idMulticastSessionDeactivationRequestTransfer, .octets [1])]
def mupd (area : Bool) := mkMsg .multicastSessionUpdate .initiating
  ([(idMBSSessionID, sess)] ++ (if area then [(idMBSAreaSessionID, areaS)] else []) ++
   [(idMulticastSessionUpdateRequestTransfer,
      tf [(idMBSServiceArea, .octets [1]), (idMBSQoSFlowsToBeSetupModList, .octets [2]),
          (idMBSQoSFlowToReleaseList, .octets [3]), (idMBSSessionTNLInfo5GC, .octets [4]),
          (idMBSUPFailureIndication, .enum 0)])])
def k0 : List NI := [.envA (.mbsSession sess false), .envB (.mbsSession sess false)]
def k1 := run cfgG cfgA (k0 ++ [.envB (.initiate mact), .deliverBA, .envA (.decide (pendOf mact) (.accept [])), .deliverAB])
#guard k1.1.a.mbs.map (·.active) == [true] && (gE k1).any fun | .mbsActivate _ => true | _ => false
def k2 := run cfgG cfgA (k0 ++ [.envB (.initiate mact), .deliverBA, .envA (.decide (pendOf mact) (.reject (.radioNetwork 4) [])), .deliverAB])
#guard k2.1.a.mbs.map (·.active) == [false] && (aE k2).any fun | .outcome _ r => r.kind == .unsuccessful | _ => false
def k3 := run cfgG cfgA (k0 ++ [.envB (.initiate mact), .deliverBA, .envA (.decide (pendOf mact) (.accept [])), .deliverAB,
  .envB (.initiate mdeact), .deliverBA, .deliverAB])
#guard k3.1.a.mbs.map (·.active) == [false] && (gE k3).any fun | .mbsDeactivate _ => true | _ => false
-- Deactivation of inactive resources: nothing to deactivate, still answered.
def k4 := run cfgG cfgA (k0 ++ [.envB (.initiate mdeact), .deliverBA, .deliverAB])
#guard !(gE k4).any (fun | .mbsDeactivate _ => true | _ => false) && (aE k4).any fun | .outcome _ r => accepted r | _ => false
def k5 := run cfgG cfgA (k0 ++ [.envB (.initiate (mupd false)), .deliverBA, .envA (.decide (pendOf (mupd false)) (.accept [])), .deliverAB])
#guard countIf (fun | .use .. => true | _ => false) (gE k5) == 5
def k6 := run cfgG cfgA [.envB (.mbsSession sess true), .envB (.initiate (mupd false))]
#guard (aE k6).any fun | .refused .senderRule => true | _ => false
def k7 := run cfgG cfgA (k0 ++ [.envB (.initiate (mupd true)), .deliverBA, .envA (.decide (pendOf (mupd true)) (.reject (.radioNetwork 4) [])), .deliverAB])
#guard (aE k7).any fun | .outcome _ r => r.kind == .unsuccessful && r.find? idMBSAreaSessionID == some areaS | _ => false

/-! ## 8.19 Timing synchronisation, 8.20 A-IoT -/

def tssReq (start : Bool) : NgMsg :=
  mkMsg .timingSynchronisationStatus .initiating [(idRoutingID, rid), (idRANTSSRequestType, .enum (if start then 0 else 1))]
def x1 := run cfgG cfgA [.envB (.initiate (tssReq true)), .deliverBA, .envA (.decide (pendOf (tssReq true)) (.accept [])), .deliverAB]
#guard x1.1.a.tss == [rid] && (gE x1).any fun | .tssStart _ => true | _ => false
def x2 := run cfgG cfgA [.envB (.initiate (tssReq true)), .deliverBA, .envA (.decide (pendOf (tssReq true)) (.accept [])), .deliverAB,
  .envB (.initiate (tssReq false)), .deliverBA, .envA (.decide (pendOf (tssReq false)) (.accept [])), .deliverAB]
#guard x2.1.a.tss.isEmpty && (gE x2).any fun | .tssStop _ => true | _ => false
def x3 := run cfgG cfgA [.envB (.initiate (tssReq true)), .deliverBA, .envA (.decide (pendOf (tssReq true)) (.reject (.radioNetwork 1) [])), .deliverAB]
#guard x3.1.a.tss.isEmpty && (aE x3).any fun | .outcome _ r => r.kind == .unsuccessful | _ => false
def x4 := run cfgG cfgA [.envA (.initiate (mkMsg .timingSynchronisationStatusReport .initiating
  [(idRoutingID, rid), (idRANTimingSynchronisationStatusInfo, .seq [] []), (idRANTSSScope, .choice 0 .null)])), .deliverAB]
#guard (aE x4).any fun | .act m => m.ep == .timingSynchronisationStatusReport | _ => false

def aid : AiotId := ⟨.octets (List.replicate 16 1), ist 7⟩
def invReq (follow : Bool) : NgMsg :=
  mkMsg .inventoryRequest .initiating
    [(idAIOTFIdentifier, aid.aiotf), (idAIoTCorrelationIdentifier, aid.corr),
     (idInventoryRequestTransfer, tf ([(idAIoTInventoryAssistanceInformation, .octets [1])] ++
        (if follow then [(idAIoTFollowonCommandIndication, .enum 0)] else [])))]
def devItem (withId : Bool) : Val := .seq [some (.octets [1]), if withId then some (ist 5) else none, none] []
def invRep (withId complete : Bool) : NgMsg :=
  mkMsg .inventoryReport .initiating
    [(idAIOTFIdentifier, aid.aiotf), (idAIoTCorrelationIdentifier, aid.corr),
     (idInventoryReportTransfer,
       .seq [some aid.corr, some (.octets []), some (.seqOf [.seq [some (ist 0), some (.seqOf [devItem withId]), none] []]),
             if complete then some (.enum 0) else none, none] [])]
def invOk : Decision := .accept [(idInventoryResponseTransfer, .octets [1])]
-- Inventory without follow-on, complete report: the AMF releases the session.
def y1 := run cfgG cfgA [.envB (.initiate (invReq false)), .deliverBA, .envA (.decide (pendOf (invReq false)) invOk), .deliverAB,
  .envA (.initiate (invRep false true)), .deliverAB]
#guard (aE y1).any (fun | .aiotComplete _ => true | _ => false)
#guard y1.1.b.awaiting.map (·.1.ep) == [.aiotSessionRelease]
-- Release command: the node releases and answers complete, the AMF forgets the session.
def y2 := y1.1
def y3 := run cfgG cfgA [.envB (.initiate (invReq false)), .deliverBA, .envA (.decide (pendOf (invReq false)) invOk), .deliverAB,
  .envA (.initiate (invRep false true)), .deliverAB, .deliverBA, .deliverAB]
#guard y3.1.a.aiot.isEmpty && y3.1.b.aiot.isEmpty && y3.1.b.awaiting.isEmpty && (gE y3).any fun | .aiotRelease _ => true | _ => false
-- With follow-on commands the report must identify the devices; release waits.
def y4 := run cfgG cfgA [.envB (.initiate (invReq true)), .deliverBA, .envA (.decide (pendOf (invReq true)) invOk), .deliverAB,
  .envA (.initiate (invRep false false))]
#guard (gE y4).any fun | .refused .senderRule => true | _ => false
def y5 := run cfgG cfgA [.envB (.initiate (invReq true)), .deliverBA, .envA (.decide (pendOf (invReq true)) invOk), .deliverAB,
  .envA (.initiate (invRep true true)), .deliverAB]
#guard y5.1.b.awaiting.isEmpty && (aE y5).any fun | .aiotComplete _ => true | _ => false
def y6 := run cfgG cfgA [.envB (.initiate (invReq true)), .deliverBA, .envA (.decide (pendOf (invReq true)) invOk), .deliverAB,
  .envA (.initiate (invRep true true)), .deliverAB, .envB (.followOnDone aid)]
#guard y6.1.b.awaiting.map (·.1.ep) == [.aiotSessionRelease]
-- A report for an unknown session is refused.
def y7 := run cfgG cfgA [.envA (.initiate (invRep false false))]
#guard (gE y7).any fun | .refused .senderRule => true | _ => false
-- Inventory failure.
def y8 := run cfgG cfgA [.envB (.initiate (invReq false)), .deliverBA,
  .envA (.decide (pendOf (invReq false)) (.reject (.radioNetwork 2) [(idInventoryFailureTransfer, .octets [1])])), .deliverAB]
#guard y8.1.a.aiot.isEmpty && y8.1.b.aiot.isEmpty
-- Command request.
def cmd : NgMsg := mkMsg .commandRequest .initiating
  [(idAIOTFIdentifier, aid.aiotf), (idAIoTCorrelationIdentifier, aid.corr), (idRANAIOTDeviceNGAPID, ist 5),
   (idCommandRequestTransfer, .octets [1])]
def y9 := run cfgG cfgA [.envB (.initiate (invReq false)), .deliverBA, .envA (.decide (pendOf (invReq false)) invOk), .deliverAB,
  .envB (.initiate cmd), .deliverBA, .envA (.decide (pendOf cmd) (.accept [(idCommandResponseTransfer, .octets [2])])), .deliverAB]
#guard (aE y9).any fun | .outcome _ r => accepted r && r.find? idRANAIOTDeviceNGAPID == some (ist 5) | _ => false
def y10 := run cfgG cfgA [.envB (.initiate (invReq false)), .deliverBA, .envA (.decide (pendOf (invReq false)) invOk), .deliverAB,
  .envB (.initiate cmd), .deliverBA, .envA (.decide (pendOf cmd) (.reject (.radioNetwork 2) [(idCommandFailureTransfer, .octets [1])])), .deliverAB]
#guard (aE y10).any fun | .outcome _ r => r.kind == .unsuccessful | _ => false
-- Release request from the NG-RAN node.
def y11 := run cfgG cfgA [.envA (.initiate (mkMsg .aiotSessionReleaseRequest .initiating
  [(idAIOTFIdentifier, aid.aiotf), (idAIoTCorrelationIdentifier, aid.corr), (idAIOTSessionReleaseRequestTransfer, .octets [1])])), .deliverAB]
#guard y11.1.b.awaiting.map (·.1.ep) == [.aiotSessionRelease]
-- An ng-eNB does not support A-IoT.
def y12 := run { cfgG with isGnb := false } cfgA [.envB (.initiate (invReq false)), .deliverBA]
#guard (gE y12).any fun | .unexpected _ => true | _ => false

/-! ## Direction and state checks -/

-- A response without a pending request, and a message of the wrong direction.
def z1 := run cfgG cfgA [.envB (.initiate (mkMsg .pwsCancel .successful [(idMessageIdentifier, mid), (idSerialNumber, ser)]))]
#guard (aE z1).any fun | .refused .notInitiable => true | _ => false
def z2 := run cfgG cfgA [.envA (.initiate (wrw []))]
#guard (gE z2).any fun | .refused .notInitiable => true | _ => false
def z3 := run cfgG cfgA [.envA (.decide pendW (.accept []))]
#guard (gE z3).any fun | .refused .noRequest => true | _ => false
-- A failure for a procedure without a failure message is refused and keeps the request.
def z4 := run cfgG cfgA [.envB (.initiate (cancelM [])), .deliverBA]
#guard z4.1.a.serving.isEmpty
def z5 := run cfgG cfgA [.envB (.initiate (rcc [(idUERadioCapability, cap)])), .deliverBA,
  .envA (.decide pendRcc (.reject (.radioNetwork 1) []))]
#guard (gE z5).any (fun | .refused .noFailureMessage => true | _ => false) && z5.1.a.serving.length == 1
-- A missing mandatory IE is refused by the initiator.
def z6 := run cfgG cfgA [.envB (.initiate (mkMsg .pwsCancel .initiating [(idMessageIdentifier, mid)]))]
#guard (aE z6).any fun | .refused (.missingIEs [95]) => true | _ => false

end FiveGLean.TS38413.Misc.Tests
