/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.Iface.Machine

/-!
# Scenarios for the NG interface procedures (TS 38.413 clauses 8.5 to 8.8)

The NG-RAN node and the AMF run together over a reliable link (`Machine.connect`):
nominal operation, failures, abnormal conditions of the clauses and Time to Wait.
-/

namespace FiveGLean.TS38413.Iface.Tests

open FiveGLean.Core FiveGLean.ASN1 FiveGLean.TS38413

def gOuts (os : List (GnbOut ⊕ AmfOut)) : List GnbOut :=
  os.filterMap fun | .inl o => some o | .inr _ => none
def aOuts (os : List (GnbOut ⊕ AmfOut)) : List AmfOut :=
  os.filterMap fun | .inl _ => none | .inr o => some o

def cellA : Cell := ⟨10, ⟨1, 100⟩⟩
def cellB : Cell := ⟨11, ⟨1, 101⟩⟩
def cellC : Cell := ⟨12, ⟨1, 200⟩⟩
def guami1 : Guami := ⟨1, 2, 3, 4⟩
def guami2 : Guami := ⟨1, 2, 3, 5⟩

def gcfg : GnbCfg := { cells := [cellA, cellB, cellC] }
def acfg : AmfCfg :=
  { plmns := [1], servedGuamis := [guami1], name := [65, 77, 70], plmnSupport := [1] }

def setupReq : SetupReq :=
  { ranNodeId := .choice 0 .null, name := some [71], tacs := [100, 101], plmns := [1] }

def nas1 : Val := .octets [1, 2, 3]
def nas2 : Val := .octets [4, 5]
def uli : Val := .null

def initUe : InitialUeParams := { nas := nas1, uli := uli, rrcCause := 3 }

/-- Setup, then one UE: INITIAL UE MESSAGE, DOWNLINK NAS TRANSPORT. -/
def setupSched : List NetIn := [.envA (.startSetup setupReq)] ++ settle 2

def ueSched : List NetIn :=
  setupSched ++ [.envA (.initialUe initUe), .deliverAB, .envB (.downlinkNas ⟨1, nas2, none, []⟩),
    .deliverBA]

/-! ### NG Setup -/

#guard
  let n := runNet gcfg acfg setupSched
  n.a.phase == .up && n.b.phase == .up && n.a.amfName == some [65, 77, 70] &&
    n.a.servedGuamis == [guami1] && n.a.plmnSupport == [1] && n.b.ran.tacs == [100, 101] &&
    n.b.ran.plmns == [1] && n.b.ran.name == some [71]

-- The setup is the first procedure: no UE message before it.
#guard (runNetOut gcfg acfg [.envA (.initialUe initUe)]).2 == [.inl (.refused .initialUEMessage)]

-- Unknown PLMN: rejected with a Time to Wait; the node waits before re-initiating.
#guard
  let ca := { acfg with plmns := [9], failWait := some 3 }
  let n := runNet gcfg ca setupSched
  n.a.phase == .down && n.a.waitSetup == 0 && n.b.phase == .down

#guard
  let ca := { acfg with plmns := [1], accept := false, failWait := some 3 }
  let n := runNet gcfg ca setupSched
  n.a.phase == .down && n.a.waitSetup == 10 &&
    (runNetOut gcfg ca (setupSched ++ [.envA (.startSetup setupReq)])).2.getLast? ==
      some (.inl (.refused .ngSetup))

#guard
  let ca := { acfg with accept := false, failWait := some 3 }
  let n := runNet gcfg ca (setupSched ++ (List.replicate 10 (.envA .tick)))
  n.a.waitSetup == 0

-- None of the RATs supported.
#guard
  let ca := { acfg with ratSupported := fun r => r == 1 }
  (runNet gcfg ca setupSched).a.phase == .down

-- A response without a pending request is a local error.
#guard (Gnb.onMsg gcfg {} (Amf.setupFailureMsg (.misc 5) none)).2 == [.inr (.localError .ngSetup)]

/-! ### NAS transport -/

#guard
  let n := runNet gcfg acfg ueSched
  n.a.conns == [⟨some 1, some 1⟩] && n.b.conns == [⟨some 1, some 1⟩] &&
    n.a.ues.length == 1

#guard
  let r := runNetOut gcfg acfg ueSched
  (aOuts r.2).any (fun | .deliverNas 1 1 v => v == nas1 | _ => false) &&
  (gOuts r.2).any (fun | .deliverNas 1 v => v == nas2 | _ => false)

-- Uplink NAS after the connection is established; a refusal before the first returned message.
#guard
  let r := runNetOut gcfg acfg (ueSched ++ [.envA (.uplinkNas 1 nas1 uli), .deliverAB])
  (aOuts r.2).any (fun | .deliverNas 1 1 _ => true | _ => false)

#guard
  (runNetOut gcfg acfg (setupSched ++ [.envA (.initialUe initUe), .envA (.uplinkNas 1 nas1 uli)])).2.getLast?
    == some (.inl (.refused .uplinkNASTransport))

-- NAS non delivery.
#guard
  let r := runNetOut gcfg acfg (ueSched ++
    [.envA (.nasNotDelivered 1 nas2 (.radioNetwork causeXnHandoverTriggered)), .deliverAB])
  (aOuts r.2).any (fun | .nasNonDelivered 1 1 _ c => c == .radioNetwork 33 | _ => false)

-- UE context request triggers the Initial Context Setup; rerouted flag.
#guard
  let p := { initUe with extra := [ie idUEContextRequest .ignore (.enum 0)] }
  let r := runNetOut gcfg acfg (setupSched ++ [.envA (.initialUe p), .deliverAB])
  (aOuts r.2).any (fun | .triggerInitialContextSetup 1 1 => true | _ => false)

-- Expected 5G-S-TMSI missing: the procedure fails and no connection is created.
#guard
  let ca := { acfg with tmsiExpected := fun _ => true }
  let n := runNet gcfg ca (setupSched ++ [.envA (.initialUe initUe), .deliverAB])
  n.b.conns == []

-- 5G-S-TMSI, GUAMI and requested NSSAI from the radio interface are included.
#guard
  let p := { initUe with tmsi := some (.int 7), guami := some (guamiVal guami1),
                          requestedNssai := some (.int 9) }
  let m := Gnb.initialUeMsg 5 p
  m.has idFiveGSTMSI && m.has idGUAMI && m.has idRequestedNSSAI && !m.has idGUAMIType

-- Partially Allowed NSSAI overlapping the Allowed NSSAI: the procedure fails.
def sn (n : Nat) : SNssai := ⟨n, none⟩
#guard
  let m := mkMsg .initialUEMessage .initiating
    [ranIdIE 1, ie idNASPDU .reject nas1, ie idAllowedNSSAI .reject (nssaiListVal [sn 1, sn 2]),
     ie idPartiallyAllowedNSSAI .ignore (nssaiListVal [sn 2])]
  nssaiViolation m &&
    (Amf.onInitialUe acfg { phase := .up } m).2 == [.inr (.procedureFailed .initialUEMessage)]

#guard !nssaiViolation (mkMsg .initialUEMessage .initiating
    [ie idAllowedNSSAI .reject (nssaiListVal [sn 1]),
     ie idPartiallyAllowedNSSAI .ignore (nssaiListVal [sn 2])])

#guard nssaiViolation (mkMsg .initialUEMessage .initiating
    [ie idAllowedNSSAI .reject (nssaiListVal ((List.range 5).map sn)),
     ie idPartiallyAllowedNSSAI .ignore (nssaiListVal ((List.range 4).map (sn ∘ (· + 10))))])

-- Downlink NAS with a Mobility Restriction List: overwritten, the later one wins.
#guard
  let st := (runNet gcfg acfg ueSched).a
  let m1 := mkMsg .downlinkNASTransport .initiating
    [amfIdIE 1, ranIdIE 1, ie idNASPDU .reject nas2, ie idMobilityRestrictionList .ignore (.int 1)]
  let m2 := mkMsg .downlinkNASTransport .initiating
    [amfIdIE 1, ranIdIE 1, ie idNASPDU .reject nas2, ie idMobilityRestrictionList .ignore (.int 2)]
  let st1 := (Gnb.onDlNas gcfg st m1).1
  let st2 := (Gnb.onDlNas gcfg st1 m2).1
  ((st1.ues.lookup 1).bind (·.mrl)) == some (.int 1) && ((st2.ues.lookup 1).bind (·.mrl)) == some (.int 2)

-- Downlink NAS with an unknown RAN UE NGAP ID: Error Indication "unknown local UE NGAP ID".
#guard
  let st := (runNet gcfg acfg ueSched).a
  let m := mkMsg .downlinkNASTransport .initiating [amfIdIE 1, ranIdIE 77, ie idNASPDU .reject nas2]
  match (Gnb.onDlNas gcfg st m).2 with
  | [.inl e] => e.ep == .errorIndication && e.amfUeId == some 1 && e.ranUeId == some 77 &&
      (e.find? idCause).bind causeOf == some (.radioNetwork 14)
  | _ => false

-- Downlink NAS with a wrong remote ID: "inconsistent remote UE NGAP ID".
#guard
  let st := (runNet gcfg acfg ueSched).a
  let m := mkMsg .downlinkNASTransport .initiating [amfIdIE 9, ranIdIE 1, ie idNASPDU .reject nas2]
  match (Gnb.onDlNas gcfg st m).2 with
  | [.inl e] => (e.find? idCause).bind causeOf == some (.radioNetwork 15)
  | _ => false

-- UE capability request: the indication is triggered once the information is retrieved.
#guard
  let st := (runNet gcfg acfg ueSched).a
  let m := mkMsg .downlinkNASTransport .initiating
    [amfIdIE 1, ranIdIE 1, ie idNASPDU .reject nas2, ie idUECapabilityInfoRequest .ignore (.enum 0)]
  let st1 := (Gnb.onDlNas gcfg st m).1
  (Gnb.onUeCapRetrieved st1 1).2 == [.inr (.triggerUeCapInfo 1)] &&
    (Gnb.onUeCapRetrieved (Gnb.onUeCapRetrieved st1 1).1 1).2 == []

-- UE-AMBR only when not sent before.
#guard
  let st := (runNet gcfg acfg ueSched).b
  let d : DlNas := ⟨1, nas2, some (.int 5), []⟩
  let (st1, o1) := Amf.onDownlinkNas st d
  let (_, o2) := Amf.onDownlinkNas st1 d
  match o1, o2 with
  | [.inl a], [.inl b] => a.has idUEAggregateMaximumBitRate && !b.has idUEAggregateMaximumBitRate
  | _, _ => false

-- Downlink NAS toward a UE without connection: the AMF allocates an AMF UE NGAP ID.
#guard
  let st := (runNet gcfg acfg setupSched).b
  match Amf.onDownlinkNas st ⟨7, nas2, none, []⟩ with
  | (st1, [.inl m]) => m.amfUeId == some 1 && m.ranUeId == some 7 && st1.conns == [⟨some 1, some 7⟩]
  | _ => false

-- Reroute NAS request.
#guard
  let sched := setupSched ++ [.envA (.initialUe initUe), .deliverAB,
    .envB (.rerouteNas 1 (some 1) (.octets [9]) (.bits [true]) (some [sn 1]) none none), .deliverBA]
  let r := runNetOut gcfg acfg sched
  (gOuts r.2).any (fun | .reroute _ m => m.ep == .initialUEMessage && m.has idAMFSetID && m.has idAllowedNSSAI
                         | _ => false)

/-! ### Paging -/

#guard
  let sched := setupSched ++ [.envB (.page (.int 1) [⟨1, 100⟩, ⟨1, 200⟩]
    [ie idPagingDRX .ignore (.enum 1)]), .deliverBA]
  let r := runNetOut gcfg acfg sched
  (gOuts r.2).filterMap (fun | .page c _ _ => some c | _ => none) == [10, 12]

#guard
  let sched := setupSched ++ [.envB (.page (.int 1) [⟨1, 100⟩] []), .deliverBA]
  ((gOuts (runNetOut gcfg acfg sched).2).filter (fun | .page .. => true | _ => false)).length == 1

-- CE-mode-B Restricted not used when Enhanced Coverage Restriction is "restricted".
#guard
  let m := Amf.pagingMsg (.int 1) [⟨1, 100⟩]
    [ie idEnhancedCoverageRestriction .ignore (.enum 0), ie idCEmodeBrestricted .ignore (.enum 0)]
  match (Gnb.onPaging gcfg { phase := .up } m).2 with
  | [.inr (.page _ _ used)] => !(used.any (·.id == idCEmodeBrestricted))
  | _ => false

-- Unsupported optional IEs are not used.
#guard
  let c := { gcfg with supports := fun i => i != idPagingPriority }
  let m := Amf.pagingMsg (.int 1) [⟨1, 100⟩] [ie idPagingPriority .ignore (.enum 0)]
  match (Gnb.onPaging c { phase := .up } m).2 with
  | [.inr (.page _ _ used)] => !(used.any (·.id == idPagingPriority))
  | _ => false

-- Paging before NG Setup: logical error.
#guard
  match (Gnb.onMsg gcfg {} (Amf.pagingMsg (.int 1) [⟨1, 100⟩] [])).2 with
  | [.inl e] => e.ep == .errorIndication
  | _ => false

-- Multicast group paging: all occasions when no UE paging list.
#guard
  let m := mkMsg .multicastGroupPaging .initiating
    [ie idMBSSessionID .ignore (.octets [1]),
     ie idMulticastGroupPagingAreaList .ignore (.seqOf [mkSeq [some .null, none, none]])]
  match (Gnb.onMulticastPaging gcfg { phase := .up } m).2 with
  | [.inr (.mcastPage _ _ all)] => all
  | _ => false

/-! ### RAN and AMF Configuration Update -/

#guard
  let u : RanCfgUpdate := { tacs := some [300], plmns := [1], name := some [72] }
  let n := runNet gcfg acfg (setupSched ++ [.envA (.ranConfigUpdate u)] ++ settle 2)
  n.b.ran.tacs == [300] && n.b.ran.name == some [72] && n.b.ran.pagingDrx == some 0 &&
    n.a.ranCfgPending == none

-- No change when an IE is absent.
#guard
  let u : RanCfgUpdate := { name := some [72] }
  let n := runNet gcfg acfg (setupSched ++ [.envA (.ranConfigUpdate u)] ++ settle 2)
  n.b.ran.tacs == [100, 101]

-- AMF refuses the update with a Time to Wait.
#guard
  let ca := { acfg with ranUpdateVerdict := fun _ => some (.misc 5, some 2) }
  let u : RanCfgUpdate := { name := some [72] }
  let n := runNet gcfg ca (setupSched ++ [.envA (.ranConfigUpdate u)] ++ settle 2)
  n.a.waitRanCfg == 5 && n.a.ranCfgPending == none

-- No outcome: only an identical update can be re-initiated.
#guard
  let u : RanCfgUpdate := { name := some [72] }
  let r := runNetOut gcfg acfg (setupSched ++ [.envA (.ranConfigUpdate u), .envA (.ranConfigUpdate u),
    .envA (.ranConfigUpdate { name := some [73] })])
  (gOuts r.2).getLast? == some (.refused .ranConfigurationUpdate) &&
    ((gOuts r.2).filter (fun | .refused _ => true | _ => false)).length == 1

#guard
  let add : List Endpoint := [⟨[true, false], none⟩, ⟨[false], none⟩]
  let rm : List (Endpoint × Option Endpoint) := [(⟨[true], none⟩, none)]
  let u : AmfCfgUpdate := { guamis := some [guami1, guami2], name := some [66], tnlToAdd := add, tnlToRemove := rm }
  let n := runNet gcfg acfg (setupSched ++ [.envB (.startCfgUpdate u)] ++ settle 2)
  n.a.servedGuamis == [guami1, guami2] && n.a.amfName == some [66] &&
    n.a.tnl.map (·.amf.addr) == [[true, false], [false]] && n.b.cfgPending == none

-- A failed TNL association is reported; the update is acknowledged.
#guard
  let cg := { gcfg with tnlEstablish := fun a => if a == [false] then some (.transport 0) else none }
  let u : AmfCfgUpdate := { tnlToAdd := [⟨[true, false], none⟩, ⟨[false], none⟩] }
  let r := runNetOut cg acfg (setupSched ++ [.envB (.startCfgUpdate u)] ++ settle 2)
  let n := (runNet cg acfg (setupSched ++ [.envB (.startCfgUpdate u)] ++ settle 2))
  n.a.tnl.map (·.amf.addr) == [[true, false]] && n.b.cfgPending == none &&
    (gOuts r.2).any (fun | .establishTnl [false] => true | _ => false)

-- The NG-RAN node cannot accept the update: failure with a Time to Wait; AMF waits.
#guard
  let cg := { gcfg with amfUpdateVerdict := fun _ => some (.misc 5, some 1) }
  let u : AmfCfgUpdate := { name := some [66] }
  let n := runNet cg acfg (setupSched ++ [.envB (.startCfgUpdate u)] ++ settle 2)
  n.b.waitCfg == 2 && n.a.amfName == some [65, 77, 70] &&
    (runNetOut cg acfg (setupSched ++ [.envB (.startCfgUpdate u)] ++ settle 2 ++
      [.envB (.startCfgUpdate u)])).2.getLast? == some (.inr (.refused .amfConfigurationUpdate))

-- AMF Configuration Update without outcome: re-initiated with identical content.
#guard
  let u : AmfCfgUpdate := { name := some [66] }
  let r := runNetOut gcfg acfg (setupSched ++ [.envB (.startCfgUpdate u), .envB .retryCfgUpdate])
  (aOuts r.2).getLast? != some (.refused .amfConfigurationUpdate)

#guard
  let u : AmfCfgUpdate := { name := some [66] }
  let n := runNet gcfg acfg (setupSched ++ [.envB (.startCfgUpdate u), .envB .retryCfgUpdate])
  n.ba.length == 2 && n.ba.head? == n.ba.getLast?

/-! ### NG Reset -/

-- The AMF resets one UE association (by AMF UE NGAP ID): the node releases it and acknowledges.
#guard
  let sched := ueSched ++ [.envB (.startReset (.misc 5) (.part [(some 1, none), (none, none), (some 9, some 8)])),
    .deliverBA, .deliverAB]
  let n := runNet gcfg acfg sched
  n.a.conns == [] && n.b.conns == [] && n.b.resetPending == 0 && n.a.ues == []

-- Reset all.
#guard
  let n := runNet gcfg acfg (ueSched ++ [.envA (.startReset (.misc 5) .all), .deliverAB, .deliverBA])
  n.a.conns == [] && n.b.conns == [] && n.a.resetPending == 0 && n.a.phase == .up

-- The acknowledgement lists the items in the order received, including unknown connections.
#guard
  let items : List ConnItem := [(some 9, some 8), (some 1, none), (none, none), (none, some 4)]
  match (Gnb.onReset gcfg (runNet gcfg acfg ueSched).a (resetMsg (.misc 5) (.part items))).2.getLast? with
  | some (.inl m) =>
    ((m.find? idUEAssociatedLogicalNGConnectionList).bind elems?).map (·.map resetItemOf) ==
      some [(some 9, some 8), (some 1, none), (none, some 4)]
  | _ => false

-- Empty items returned when configured.
#guard
  let c := { gcfg with echoEmpty := true }
  match (Gnb.onReset c {phase := .up} (resetMsg (.misc 5) (.part [(none, none)]))).2.getLast? with
  | some (.inl m) => ((m.find? idUEAssociatedLogicalNGConnectionList).bind elems?).map (·.length) == some 1
  | _ => false

-- NG Reset crossing: both nodes reset; each answers the other's.
#guard
  let sched := ueSched ++ [.envA (.startReset (.misc 5) .all), .envB (.startReset (.misc 5) .all)] ++
    settle 3
  let n := runNet gcfg acfg sched
  n.a.resetPending == 0 && n.b.resetPending == 0 && n.a.conns == [] && n.b.conns == []

/-! ### Error Indication -/

#guard
  (EiContent.toMsg {}).isNone &&
  (EiContent.toMsg { cause := some (.misc 5) }).isSome &&
  (EiContent.toMsg { diag := some { procedureCode := some 1 } }).isSome

#guard
  match (EiContent.toMsg { ids := some (3, 4), cause := some (.radioNetwork 14), tmsi := some (.int 1) }) with
  | some m => m.amfUeId == some 3 && m.ranUeId == some 4 && m.has idFiveGSTMSI
  | none => false

#guard
  let r := runNetOut gcfg acfg (setupSched ++ [.envA (.reportError (some (3, 4)) (some (.protocol .semanticError)) none),
    .deliverAB])
  (aOuts r.2).any (fun | .errorIndicationRx (some 3) (some 4) _ (some (.protocol .semanticError)) _ => true | _ => false)

-- Error Indication in the NG-RAN node with the 5G-S-TMSI identifies the UE by it.
#guard
  let m := (EiContent.toMsg { cause := some (.misc 5), tmsi := some (.int 1) }).get!
  (eiOf m).map (·.ueRef) == some (.byTmsi (.int 1))

-- Invalid report (neither cause nor diagnostics): nothing is sent.
#guard (runNet gcfg acfg (setupSched ++ [.envA (.reportError none none none)])).ab == []

/-! ### AMF Status Indication, Overload -/

def unav : List Unavail := [⟨guami1, true, some (.chars [66]), none⟩, ⟨guami2, false, none, none⟩]

#guard
  let n := runNet gcfg acfg (setupSched ++ [.envB (.statusIndication unav)] ++ settle 1)
  n.a.unavailable == [guami1, guami2]

#guard
  let r := runNetOut gcfg acfg (setupSched ++ [.envB (.statusIndication unav)] ++ settle 1)
  (gOuts r.2).any (fun | .amfReselect is => is.length == 2 && is.head?.map (·.timer) == some true | _ => false)

def ovl (a : Nat) (gs : List Guami) : List NgIE :=
  [ie idAMFOverloadResponse .reject (.choice 0 (.enum a)),
   ie idAMFTrafficLoadReductionIndication .ignore (.int 50)] ++
  (if gs.isEmpty then [] else [ie idGUAMIList .ignore (guamiListVal gs)])

#guard
  let n := runNet gcfg acfg (setupSched ++ [.envB (.overloadStart (ovl 1 []))] ++ settle 1)
  n.a.amfOverloaded && n.a.overloads.length == 1 && (n.a.overloads.head?.bind (·.action)) == some 1

-- A further OVERLOAD START replaces the ongoing action.
#guard
  let n := runNet gcfg acfg (setupSched ++ [.envB (.overloadStart (ovl 1 [])),
    .envB (.overloadStart (ovl 2 []))] ++ settle 2)
  n.a.overloads.length == 1 && (n.a.overloads.head?.bind (·.action)) == some 2

-- Per GUAMI actions and stop of one GUAMI; an unknown GUAMI is ignored.
#guard
  let n := runNet gcfg acfg (setupSched ++ [.envB (.overloadStart (ovl 1 [guami1, guami2]))] ++ settle 1 ++
    [.envB (.overloadStop (some [guami1, ⟨9, 9, 9, 9⟩]))] ++ settle 1)
  n.a.amfOverloaded && (n.a.overloads.map (·.guamis)) == [[guami2]]

#guard
  let n := runNet gcfg acfg (setupSched ++ [.envB (.overloadStart (ovl 1 [])), .envB (.overloadStop none)] ++
    settle 2)
  !n.a.amfOverloaded && n.a.overloads == []

-- NG Setup clears the overload state.
#guard
  let n := runNet gcfg acfg (setupSched ++ [.envB (.overloadStart (ovl 1 []))] ++ settle 1 ++
    [.envA .tnlUp, .envB .tnlUp] ++ setupSched)
  !n.a.amfOverloaded

/-! ### NG Removal -/

#guard
  let sched := setupSched ++ [.envA (.startRemoval (.choice 0 .null))] ++ settle 2
  let n := runNet gcfg acfg sched
  n.a.phase == .down && n.b.phase == .down && n.a.amfName == none && !n.a.removalPending

#guard
  let ca := { acfg with removalRefusal := some (.misc 5) }
  let n := runNet gcfg ca (setupSched ++ [.envA (.startRemoval (.choice 0 .null))] ++ settle 2)
  n.a.phase == .up && !n.a.removalPending && n.b.phase == .up

/-! ### Configuration transfer -/

#guard
  let son := ie idSONConfigurationTransferUL .ignore (mkSeq [some (.choice 0 .null), none, none])
  let r := runNetOut gcfg acfg (setupSched ++ [.envA (.uplinkSon [son]), .deliverAB])
  (aOuts r.2).any (fun | .forwardSon _ m => m.ep == .downlinkRANConfigurationTransfer && m.has idSONConfigurationTransferDL
                         | _ => false)

#guard
  let son := ie idSONConfigurationTransferDL .ignore (.int 1)
  let r := runNetOut { gcfg with ipsecStar := true } acfg (setupSched ++ [.envB (.downlinkSon [son]), .deliverBA])
  (gOuts r.2).any (fun | .sonTransfer _ true => true | _ => false)

-- Inter-system SON information with "No Reporting": the message is ignored.
#guard
  let request := Val.choice 1 (mkSeq [some (.choice 2 .null), none, none, none])
  let v := mkSeq [some (.enum 0), some (.choice 1 (mkSeq
    [some (.int idIntersystemSONInformationRequest), some (.enum 1), some request]))]
  let r := runNetOut gcfg acfg (setupSched ++ [.envB (.downlinkSon [ie idIntersystemSONConfigurationTransferDL .ignore v]),
    .deliverBA])
  ((gOuts r.2).filter (fun | .sonTransfer .. => true | _ => false)) == []

/-! ### AMF-initiated procedures before NG Setup -/

#guard
  match (Gnb.onMsg gcfg {} (mkMsg .overloadStart .initiating (ovl 1 []))).2 with
  | [.inl e] => e.ep == .errorIndication && (e.find? idCause).bind causeOf == some (.protocol .messageNotCompatibleWithReceiverState)
  | _ => false

/-! ### Review triage fixes -/

def gB : Guami := ⟨1, 2, 3, 6⟩

-- F1, F2: the AMF includes the Backup AMF Name and the Extended Backup AMF Name of a served
-- GUAMI in the NG SETUP RESPONSE; the NG-RAN node stores them (the extended one if supported).
def acfgB : AmfCfg :=
  { acfg with servedGuamis := [guami1, gB], backupNames := [(guami1, [66])],
              extBackupNames := [(guami1, [67, 68])] }

-- guami1 has both names: the Backup AMF Name is ignored.
#guard
  let n := runNet gcfg acfgB setupSched
  n.a.servedGuamis == [guami1, gB] && n.a.backupAmfs == [] && n.a.extBackupAmfs == [[67, 68]]

-- An extended name that the node does not comprehend does not hide the basic one.

#guard
  let cg := { gcfg with supports := fun i => i != idExtendedBackupAMFName }
  let n := runNet cg acfgB setupSched
  n.a.backupAmfs == [.chars [66]] && n.a.extBackupAmfs == []

-- The names are on the wire in the Served GUAMI List.
#guard
  let outs := (Amf.onSetupRequest acfgB {} (Gnb.setupReqMsg setupReq)).2
  let ms := outs.filterMap fun | .inl m => some m | .inr _ => none
  ms.any fun m => m.ep == EP.ngSetup && m.kind == MsgKind.successful &&
    (m.find? idServedGUAMIList).bind (servedGuamiListOf defaultOpenDec) ==
      some [ServedGuami.mk guami1 (some [66]) (some [67, 68]), ⟨gB, none, none⟩]

-- Round trip of the view of a served GUAMI item.
#guard
  [ServedGuami.mk guami1 none none, ⟨guami1, some [66], none⟩, ⟨gB, none, some [1, 2]⟩,
   ⟨guami2, some [70], some [71]⟩].all fun s =>
    servedGuamiOf defaultOpenDec (servedGuamiVal s) == some s

-- AMF Configuration Update: the served GUAMI list is overwritten with its names.
#guard
  let u : AmfCfgUpdate := { guamis := some [gB], backupNames := [(gB, [90])] }
  let n := runNet gcfg acfg (setupSched ++ [.envB (.startCfgUpdate u)] ++ settle 2)
  n.a.servedGuamis == [gB] && n.a.backupAmfs == [.chars [90]] && n.a.extBackupAmfs == []

-- The GUAMI Type is an extension of a served GUAMI item: it is stored and handed over for AMF
-- selection, and an AMF Configuration Update replaces it with the new served GUAMI list.
def guamiTypedItem (g : Guami) (t : Nat) : Val :=
  mkSeq [some (guamiVal g), none, some (.seqOf [extItemVal idGUAMIType .ignore (.enum t)])]

def typedSetupResponse : NgMsg :=
  mkMsg .ngSetup .successful
    [ie idAMFName .reject (.chars [65]),
     ie idServedGUAMIList .reject (.seqOf [guamiTypedItem guami1 1, servedGuamiVal ⟨gB, none, none⟩]),
     ie idPLMNSupportList .reject (plmnItemListVal [{ plmn := 1 }] [])]

def typedTypes : Val := .seqOf [mkSeq [some (guamiVal guami1), some (.enum 1)]]

#guard
  let r := Gnb.onSetupResponse gcfg { phase := .setupPending } typedSetupResponse
  r.1.guamiType == some typedTypes &&
    (r.2.filterMap fun | .inr (.useIe _ id v) => some (id, v) | _ => none).contains
      (idGUAMIType, typedTypes)

#guard
  let st := (Gnb.onSetupResponse gcfg { phase := .setupPending } typedSetupResponse).1
  let u (items : List Val) : NgMsg :=
    mkMsg .amfConfigurationUpdate .initiating [ie idServedGUAMIList .ignore (.seqOf items)]
  (Gnb.onAmfCfgUpdate gcfg st (u [guamiTypedItem gB 0])).1.guamiType ==
      some (.seqOf [mkSeq [some (guamiVal gB), some (.enum 0)]]) &&
    (Gnb.onAmfCfgUpdate gcfg st (u [servedGuamiVal ⟨gB, none, none⟩])).1.guamiType == none &&
    (Gnb.onAmfCfgUpdate gcfg st (mkMsg .amfConfigurationUpdate .initiating [])).1.guamiType ==
      some typedTypes

-- F3: TNL association removal by AMF endpoint and NG-RAN node endpoint, with port number rules.
def epA : Endpoint := ⟨[true, false], none⟩
def twoAssoc : List NetIn :=
  setupSched ++ [.envB (.startCfgUpdate
    { tnlToAdd := [⟨[true, false], some 5000⟩, ⟨[true, false], none⟩, ⟨[false], none⟩] })] ++ settle 2

def gcfgRan : GnbCfg := { gcfg with ranEndpointFor := fun e => ⟨[true, true], e.port⟩ }

#guard (runNet gcfgRan acfg twoAssoc).a.tnl.map (·.amf) ==
  [⟨[true, false], some 5000⟩, ⟨[true, false], some defaultNgcPort⟩, ⟨[false], some defaultNgcPort⟩]

-- Without port: all ports of the address; with a port: that endpoint only.
#guard (runNet gcfgRan acfg (twoAssoc ++ [.envB (.startCfgUpdate { tnlToRemove := [(epA, none)] })] ++
  settle 2)).a.tnl.map (·.amf.addr) == [[false]]
#guard (runNet gcfgRan acfg (twoAssoc ++
  [.envB (.startCfgUpdate { tnlToRemove := [(⟨[true, false], some 5000⟩, none)] })] ++
  settle 2)).a.tnl.map (·.amf.port) == [some defaultNgcPort, some defaultNgcPort]
-- With an NG-RAN node endpoint: only the associations with that endpoint.
#guard (runNet gcfgRan acfg (twoAssoc ++
  [.envB (.startCfgUpdate { tnlToRemove := [(epA, some ⟨[false, false], none⟩)] })] ++
  settle 2)).a.tnl.length == 3
#guard (runNet gcfgRan acfg (twoAssoc ++
  [.envB (.startCfgUpdate { tnlToRemove := [(epA, some ⟨[true, true], some 5000⟩)] })] ++
  settle 2)).a.tnl.map (·.amf.port) == [some defaultNgcPort, some defaultNgcPort]

-- F7: SNPN support, NID and Onboarding Support in the PLMN Support List.
def snpn1 : PlmnItem := ⟨1, some 0x123456789, true⟩

#guard
  let ca := { acfg with snpnSupport := [snpn1] }
  let n := runNet gcfg ca setupSched
  n.a.plmnSupport == [1] && n.a.snpnSupport == [snpn1]

#guard
  let ca := { acfg with snpnSupport := [snpn1] }
  let cg := { gcfg with supports := fun i => i != idOnboardingSupport }
  (runNet cg ca setupSched).a.snpnSupport == [{ snpn1 with onboarding := false }]

#guard plmnItemListOf defaultOpenDec (plmnItemListVal [⟨1, none, false⟩, snpn1]) ==
  some [⟨1, none, false⟩, snpn1]

-- AMF Configuration Update with SNPN support (overwrites the list).
#guard
  let u : AmfCfgUpdate := { plmnSupport := some [], snpnSupport := [snpn1] }
  let n := runNet gcfg acfg (setupSched ++ [.envB (.startCfgUpdate u)] ++ settle 2)
  n.a.plmnSupport == [] && n.a.snpnSupport == [snpn1]

-- NG SETUP REQUEST / RAN CONFIGURATION UPDATE: the S-NSSAIs supported for a TAC and an SNPN.
def snp : SnpnTaSupport := ⟨100, 1, 42, [⟨1, none⟩, ⟨2, some 7⟩]⟩

#guard (runNet gcfg acfg [.envA (.startSetup { setupReq with snpn := [snp] })]).b.ran.snpnTa == []
#guard (runNet gcfg acfg ([.envA (.startSetup { setupReq with snpn := [snp] })] ++ settle 2)).b.ran.snpnTa == [snp]
#guard
  let u : RanCfgUpdate := { tacs := some [100], plmns := [1], snpn := [{ snp with nid := 43 }] }
  (runNet gcfg acfg (setupSched ++ [.envA (.ranConfigUpdate u)] ++ settle 2)).b.ran.snpnTa ==
    [{ snp with nid := 43 }]

-- An SNPN is identified by its PLMN identity and NID, not by the PLMN identity alone.
#guard
  let req := { setupReq with plmns := [], snpn := [snp] }
  (runNet gcfg acfg ([.envA (.startSetup req)] ++ settle 2)).a.phase == .down
#guard
  let ca := { acfg with plmns := [], snpnSupport := [⟨1, some 43, false⟩] }
  let req := { setupReq with plmns := [], snpn := [snp] }
  (runNet gcfg ca ([.envA (.startSetup req)] ++ settle 2)).a.phase == .down
#guard
  let ca := { acfg with plmns := [], snpnSupport := [⟨1, some 42, false⟩] }
  let req := { setupReq with plmns := [], snpn := [snp] }
  (runNet gcfg ca ([.envA (.startSetup req)] ++ settle 2)).a.phase == .up

-- A node that only supports A-IoT ignores the AMF-only IEs of the NG SETUP RESPONSE.
#guard
  let n := runNet { gcfg with aiotOnly := true } acfg setupSched
  n.a.phase == .up && n.a.amfName == none && n.a.servedGuamis == [] && n.a.plmnSupport == []
#guard (runNet gcfg acfg setupSched).a.amfName == some acfg.name

-- F5: the traffic that is rejected or reduced during an overload.
def gOv (a : Option Nat) (red : Option Nat) (gs : List Guami := []) : GnbState :=
  { phase := .up, overloads := [{ guamis := gs, action := a, reduction := red, nssai := none }] }

#guard (Gnb.admission gcfg (gOv (some 0) none) 4 none []) == .reject      -- mo-Data
#guard (Gnb.admission gcfg (gOv (some 0) none) 3 none []) == .admit       -- mo-Signalling
#guard (Gnb.admission gcfg (gOv (some 1) none) 3 none []) == .reject
#guard (Gnb.admission gcfg (gOv (some 1) none) 2 none []) == .admit       -- mt-Access
#guard (Gnb.admission gcfg (gOv (some 2) none) 0 none []) == .admit       -- emergency
#guard (Gnb.admission gcfg (gOv (some 2) none) 1 none []) == .reject
#guard (Gnb.admission gcfg (gOv (some 3) none) 8 none []) == .admit       -- mps-PriorityAccess
#guard (Gnb.admission gcfg (gOv (some 3) none) 0 none []) == .reject
#guard (Gnb.admission gcfg (gOv (some 0) (some 40)) 4 none []) == .reduce 40
#guard (Gnb.admission gcfg (gOv (some 0) (some 40)) 0 none []) == .admit
#guard (Gnb.admission gcfg (gOv none none) 4 none []) == .admit
-- GUAMI scope: only the traffic of the listed GUAMIs.
#guard (Gnb.admission gcfg (gOv (some 0) none [guami1]) 4 (some guami1) []) == .reject
#guard (Gnb.admission gcfg (gOv (some 0) none [guami1]) 4 (some guami2) []) == .admit
-- Slice overload: UEs whose requested NSSAI only includes listed S-NSSAIs.
def sliceOv (red : Option Nat) : GnbState :=
  let item := mkSeq [some (.seqOf [mkSeq [some (snssaiVal ⟨1, none⟩), none]]), none,
    red.map (fun x => Val.int x), none]
  let o : Overload := { guamis := [], action := none, reduction := none, nssai := some (.seqOf [item]) }
  { phase := .up, overloads := [o] }
#guard (Gnb.admission gcfg (sliceOv none) 4 none [⟨1, none⟩]) == .reject
#guard (Gnb.admission gcfg (sliceOv none) 4 none [⟨1, none⟩, ⟨2, none⟩]) == .admit
#guard (Gnb.admission gcfg (sliceOv (some 30)) 4 none [⟨1, none⟩]) == .reduce 30
#guard (Gnb.admission gcfg (sliceOv (some 30)) 4 none [⟨3, none⟩]) == .admit

-- The decision applies to the INITIAL UE MESSAGE: rejected, or reduced when the request is shed.
def ueP : InitialUeParams := { nas := nas1, uli := uli, rrcCause := 4 }
#guard (Gnb.onInitialUe gcfg (gOv (some 0) none) ueP).2 == [.inr (.rrcRejected 4)]
#guard (Gnb.onInitialUe gcfg (gOv (some 0) (some 40)) ueP).2.length == 1 &&
  (Gnb.onInitialUe gcfg (gOv (some 0) (some 40)) ueP).2 != [.inr (.rrcRejected 4)]
#guard (Gnb.onInitialUe { gcfg with shed := fun x => x == 40 } (gOv (some 0) (some 40)) ueP).2 ==
  [.inr (.rrcRejected 4)]
#guard (Gnb.onInitialUe gcfg (gOv (some 0) none) { ueP with rrcCause := 3 }).2.length == 1 &&
  (Gnb.onInitialUe gcfg (gOv (some 0) none) { ueP with rrcCause := 3 }).2 != [.inr (.rrcRejected 3)]

-- F13: roaming and CAG access only if the Allowed PNI-NPN List is in the message.
def mrlWith (ext : List Val) : Val :=
  mkSeq [some (.octets [0, 0, 1]), none, none, none, none,
    if ext.isEmpty then none else some (.seqOf ext)]
def pniExt : Val := extItemVal idNPNMobilityInformation .reject
  (.choice 1 (mkSeq [some (.seqOf []), none]))

#guard
  let m := mkMsg .downlinkNASTransport .initiating
    [amfIdIE 1, ranIdIE 1, ie idNASPDU .reject nas1, ie idMobilityRestrictionList .ignore (mrlWith [pniExt])]
  Gnb.cagAccessAllowed (Gnb.applyDl gcfg m {})
#guard
  let m := mkMsg .downlinkNASTransport .initiating
    [amfIdIE 1, ranIdIE 1, ie idNASPDU .reject nas1, ie idMobilityRestrictionList .ignore (mrlWith [])]
  !Gnb.cagAccessAllowed (Gnb.applyDl gcfg m {})
#guard !Gnb.cagAccessAllowed {}

-- F14: the NR CGI of the Target RAN Node ID identifies the target (if supported).
def targetWithCgi : Val :=
  mkSeq [some (.choice 0 .null), none, some (.seqOf [extItemVal idNRCGI .ignore (.int 99)])]

#guard Amf.sonTarget acfg idSONConfigurationTransferUL (mkSeq [some targetWithCgi, none, none]) ==
  .nrCgi (.int 99)
#guard Amf.sonTarget { acfg with supports := fun i => i != idNRCGI } idSONConfigurationTransferUL
    (mkSeq [some targetWithCgi, none, none]) == .node targetWithCgi
#guard Amf.sonTarget acfg idSONConfigurationTransferUL
    (mkSeq [some (mkSeq [some (.choice 0 .null), none, none]), none, none]) ==
  .node (mkSeq [some (.choice 0 .null), none, none])

end FiveGLean.TS38413.Iface.Tests
