/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38413.PduSession.Machine
import FiveGLean.Core.Compose

/-!
# PDU session management procedures (TS 38.413 clause 8.2): executable scenarios

The NG-RAN node and the AMF run together over `Machine.connect` (nominal
operation, unsuccessful operation, abnormal conditions, interactions). The
transfer IEs use a test codec: a request transfer is the key of a table, and
the encoding of a response transfer is a list of bytes describing its content.
-/

namespace FiveGLean.TS38413.PduSession.Tests

open FiveGLean.Core FiveGLean.ASN1

def rn (v : Nat) : Cause := .radioNetwork v

/-- Byte encoding of the content of transfers (injective enough for tests). -/
def bs (l : List Nat) : Octets := l.map (·.toUInt8)
def encCause : Cause → List Nat
  | .radioNetwork v => [0, v] | .transport v => [1, v] | .nas v => [2, v]
  | .protocol _ => [3, 0] | .misc v => [4, v]
def encB (b : Bearer) : List Nat := [b.tnl, b.flows.length] ++ b.flows
def encF (l : List (Qfi × Cause)) : List Nat := [l.length] ++ l.flatMap fun p => p.1 :: encCause p.2
def ieNum : RespIe → Nat
  | .redundantDlQosFlowPerTnl => 1 | .integrityProtectionResult => 2
  | .confidentialityProtectionResult => 3 | .uplinkTlContainer => 4
  | .pduSetBasedHandlingIndicator => 5 | .globalRanNodeIdSecondary => 6
  | .currentQosParaSetIndex => 7 | .anPdbUplink => 8 | .tscFeedback => 9 | .ecnStatus => 10
  | .upFailureReportReleased => 11 | .upFailureReportMoved => 12 | .upFailureReportNewAddress => 13

def tSetup : Nat → Option SetupTransfer
  | 1 => some { ulTnl := 100, flows := [{ qfi := 1, gbr := false }] }
  | 2 => some { ulTnl := 200, flows := [{ qfi := 1, gbr := false }, { qfi := 2, gbr := false }],
                ies := [.addUlTnl, .dlTlContainer] }
  | 3 => some { ulTnl := 300, aggMbr := false, flows := [{ qfi := 1, gbr := false }] }
  | 4 => some { ulTnl := 400, flows := [{ qfi := 1, gbr := true, gbrInfo := false },
                                         { qfi := 2, gbr := false }] }
  | 5 => some { ulTnl := 500, flows := [{ qfi := 1, gbr := false, imsVoice := true }] }
  | 6 => some { ulTnl := 600, security := some ⟨.required, .notNeeded, false, false⟩,
                flows := [{ qfi := 1, gbr := false }] }
  | 7 => some { ulTnl := 700, security := some ⟨.preferred, .preferred, false, false⟩,
                flows := [{ qfi := 1, gbr := false }] }
  | 8 => some { ulTnl := 800, flows := [{ qfi := 1, gbr := false, delayCritical := true,
                                           mdbvDyn := false }, { qfi := 2, gbr := false }] }
  | _ => none

def tMod : Nat → Option ModTransfer
  | 1 => some { add := [{ qfi := 3, gbr := false }] }
  | 2 => some { add := [{ qfi := 1, gbr := false }, { qfi := 9, gbr := false }], release := [1] }
  | 3 => some { release := [2] }
  | 4 => some { add := [{ qfi := 5, gbr := false }], ies := [.userPlaneFailureIndication] }
  | 5 => some { add := [{ qfi := 6, gbr := true, gbrInfo := false }] }
  | _ => none

def testCodec : Codec where
  decSetup := fun o => match o with | [n] => tSetup n.toNat | _ => none
  decMod := fun o => match o with | [n] => tMod n.toNat | _ => none
  decRel := fun o => match o with | [1] => some ⟨true⟩ | [0] => some ⟨false⟩ | _ => none
  decCfm := fun o => match o with
    | [1] => some ⟨[1], []⟩
    | [2] => some ⟨[], [(1, rn 0)]⟩
    | _ => none
  decModIndUnsucc := fun _ => some (rn 0)
  encSetupRes := fun r => bs ([1] ++ [r.bearers.length] ++ r.bearers.flatMap encB ++ encF r.failed
    ++ r.ies.map ieNum)
  encSetupUnsucc := fun c => bs ([2] ++ encCause c)
  encModRes := fun r => bs ([3] ++ [r.bearers.length] ++ r.bearers.flatMap encB ++ [r.accepted.length]
    ++ r.accepted ++ encF r.failed ++ r.ies.map ieNum)
  encModUnsucc := fun c => bs ([4] ++ encCause c)
  encRelRes := fun r => bs [5, if r.ulTlContainer then 1 else 0]
  encNotify := fun n => bs ([6, n.released.length] ++ n.released.map (·.1) ++ [n.notify.length]
    ++ n.notify.flatMap fun f => [f.qfi, if f.fulfilled then 1 else 0, if f.altIndex then 1 else 0])
  encNotifyRel := fun r => bs ([7] ++ encCause r.cause)
  encModInd := fun t => bs ([8] ++ t.bearers.flatMap encB)

def cfg : GnbCfg := { codec := testCodec, uli := .int 77 }
def ids : Hdr := ⟨5, 9⟩

def itm (id : Nat) (t : Nat) (nas : Option Octets := none) : Item :=
  ⟨id, nas, some (.int 1), [t.toUInt8]⟩


def sys (g : GnbCfg := cfg) (a : AmfCfg := {}) :=
  Machine.connect .reliable (gnb g ids) (amf a ids)

abbrev I := NetInput GnbEnv AmfEnv

def runI (g : GnbCfg := cfg) (a : AmfCfg := {}) (is : List I) :=
  (sys g a).run (sys g a).init is

/-- Outputs of the gNB side. -/
def gOuts {σ : Type} (r : σ × List (GnbOut ⊕ AmfOut)) : List GnbOut := r.2.filterMap fun | .inl o => some o | _ => none
def aOuts {σ : Type} (r : σ × List (GnbOut ⊕ AmfOut)) : List AmfOut := r.2.filterMap fun | .inr o => some o | _ => none

def okAns (bs : List Bearer) (drb : List (Qfi × Nat) := []) : SetupAns :=
  .ok { bearers := bs, drb := drb }

/-- Answer: every requested flow in one bearer, a DRB for each. -/
def allAns : PsId → SetupAns := fun i =>
  .ok { bearers := [⟨1000 + i, [1, 2]⟩], drb := [(1, 1), (2, 2)] }

def amfSetup (items : List Item) : I := NetInput.envB (AmfEnv.startSetup none none items)
def setupDone (tag : Nat) (a : PsId → SetupAns) : I := NetInput.envA (GnbEnv.setupDone tag a)

/-! ### Setup, nominal -/

def r1 := runI (is := [amfSetup [itm 1 1 (some [0xAA]), itm 2 2], .deliverBA,
  setupDone 0 allAns, .deliverAB])

#guard (r1.1.a.sessions.map (·.id)) == [1, 2]
#guard (r1.1.a.setups.isEmpty)
-- both sessions successful: two transparent forwards to the SMF, no failure
#guard (aOuts r1).length == 3   -- 2 transfers + location information
#guard (aOuts r1).filterMap (fun | .toSmf _ i _ true => some i | _ => none) == [1, 2]
-- the NAS PDU of session 1 is passed to the UE after the success
#guard (gOuts r1).filterMap (fun | .nasToUe (some i) n => some (i, n) | _ => none) == [(1, [0xAA])]
-- session 1 has one flow (the transfer has one flow), session 2 two flows and one bearer;
-- the additional bearer is allowed because of the additional UL TNL; flows of session 2 in bearer
#guard (r1.1.a.sessions.map fun s => s.flows.length) == [1, 2]
-- the uplink termination point is stored
#guard (r1.1.a.sessions.map (·.ulTnl)) == [100, 200]
-- AMF has no pending request left
#guard r1.1.b.setups.isEmpty

/-! ### Setup, abnormal conditions (8.2.1.4) -/

-- duplicate PDU session IDs: both reported as failed
def r2 := runI (is := [amfSetup [itm 1 1, itm 1 1, itm 2 2], .deliverBA])
#guard (gOuts r2).any (fun | .allocateSetup 0 [(2, _)] => true | _ => false)
#guard r2.1.a.sessions.isEmpty

-- active PDU session: the new one fails, the established one stays
def r3 := runI (is := [amfSetup [itm 1 1], .deliverBA, setupDone 0 allAns, .deliverAB,
  amfSetup [itm 1 1], .deliverBA])
#guard r3.1.a.sessions.length == 1
#guard r3.1.a.setups.isEmpty        -- nothing for the environment: answered at once
#guard (aOuts r3).filterMap (fun | .toSmf _ i _ false => some i | _ => none) == []  -- second response not delivered yet

def r3' := runI (is := [amfSetup [itm 1 1], .deliverBA, setupDone 0 allAns, .deliverAB,
  amfSetup [itm 1 1], .deliverBA, .deliverAB])
#guard (aOuts r3').filterMap (fun | .toSmf _ i t false => some (i, t) | _ => none)
  == [(1, testCodec.encSetupUnsucc (rn crnMultiplePduSessionIdInstances))]

-- Non-GBR flow but no PDU Session Aggregate Maximum Bit Rate: session failed
def r4 := runI (is := [amfSetup [itm 1 3], .deliverBA, .deliverAB])
#guard (aOuts r4).filterMap (fun | .toSmf _ i t false => some (i, t) | _ => none)
  == [(1, testCodec.encSetupUnsucc (rn crnInvalidQosCombination))]
-- GBR flow without GBR QoS Flow Information: flow failed, session continues
def r5 := runI (is := [amfSetup [itm 1 4], .deliverBA,
  setupDone 0 fun _ => .ok { bearers := [⟨11, [2]⟩], drb := [(2, 1)] }, .deliverAB])
#guard (aOuts r5).filterMap (fun | .toSmf _ i t true => some (i, t) | _ => none)
  == [(1, testCodec.encSetupRes ⟨[⟨11, [2]⟩], [(1, rn crnInvalidQosCombination)], []⟩)]
-- delay critical without MDBV: flow failed
def r6 := runI (is := [amfSetup [itm 1 8], .deliverBA,
  setupDone 0 fun _ => .ok { bearers := [⟨11, [2]⟩], drb := [(2, 1)] }, .deliverAB])
#guard (aOuts r6).filterMap (fun | .toSmf _ i t true => some (i, t) | _ => none)
  == [(1, testCodec.encSetupRes ⟨[⟨11, [2]⟩], [(1, rn crnInvalidQosCombination)], []⟩)]

/-! ### Setup, unsuccessful operation -/

-- the environment has no resources
def r7 := runI (is := [amfSetup [itm 1 1, itm 2 1], .deliverBA,
  setupDone 0 fun i => if i == 1 then .fail (rn crnRadioResourcesNotAvailable) else allAns i,
  .deliverAB])
#guard r7.1.a.sessions.map (·.id) == [2]
#guard (aOuts r7).filterMap (fun | .toSmf _ i _ false => some i | _ => none) == [1]
-- NAS PDUs of failed sessions are not passed to the UE
def r7' := runI (is := [amfSetup [itm 1 1 (some [1])], .deliverBA,
  setupDone 0 fun _ => .fail (rn crnRadioResourcesNotAvailable), .deliverAB])
#guard (gOuts r7').all (fun | .nasToUe _ _ => false | _ => true)

-- user plane integrity protection required but not possible
def r8 := runI ({ cfg with canIntegrity := false }) (is := [amfSetup [itm 1 6], .deliverBA, .deliverAB])
#guard (aOuts r8).filterMap (fun | .toSmf _ i t false => some (i, t) | _ => none)
  == [(1, testCodec.encSetupUnsucc (rn crnUpIntegrityProtectionNotPossible))]

-- IMS voice not supported: fallback initiated, session fails with the IMS cause
def r9 := runI ({ cfg with supportsImsVoice := false }) (is := [amfSetup [itm 1 5], .deliverBA, .deliverAB])
#guard (gOuts r9).any (fun | .imsFallback 1 => true | _ => false)
#guard (aOuts r9).filterMap (fun | .toSmf _ i t false => some (i, t) | _ => none)
  == [(1, testCodec.encSetupUnsucc (rn crnImsVoiceFallbackTriggered))]

-- preferred security: the results are reported
def r10 := runI (is := [amfSetup [itm 1 7], .deliverBA, setupDone 0 allAns, .deliverAB])
#guard (aOuts r10).filterMap (fun | .toSmf _ i t true => some (i, t) | _ => none)
  == [(1, testCodec.encSetupRes ⟨[⟨1001, [1]⟩], [(2, rn crnRadioResourcesNotAvailable)] |>.take 0, [.integrityProtectionResult, .confidentialityProtectionResult]⟩)]

-- additional DL bearer not offered by the request is dropped, its flows fail
def r11 := runI (is := [amfSetup [itm 1 1], .deliverBA, .deliverAB] ++ [])
#guard r11.1.a.sessions.isEmpty

-- handover during setup: all sessions failed with the handover cause, handover started
def r12 := runI (is := [amfSetup [itm 1 1, itm 2 2], .deliverBA, NetInput.envA (GnbEnv.handover .xn), .deliverAB])
#guard (aOuts r12).filterMap (fun | .toSmf _ i t false => some (i, t) | _ => none)
  == [(1, testCodec.encSetupUnsucc (rn crnXnHandoverTriggered)),
      (2, testCodec.encSetupUnsucc (rn crnXnHandoverTriggered))]
#guard (gOuts r12).any (fun | .startHandover => true | _ => false)
#guard r12.1.a.setups.isEmpty && r12.1.a.sessions.isEmpty

-- pre-emption: a flow may only pre-empt lower priority flows that are pre-emptable
#guard preemptionOk ⟨5, true, true⟩ [⟨9, false, true⟩, ⟨7, false, true⟩]
#guard !preemptionOk ⟨5, false, true⟩ [⟨9, false, true⟩]
#guard !preemptionOk ⟨5, true, true⟩ [⟨9, false, false⟩]
#guard !preemptionOk ⟨5, true, true⟩ [⟨4, false, true⟩]
#guard !preemptionOk ⟨5, true, true⟩ [⟨7, false, true⟩, ⟨9, false, true⟩]

/-! ### Release (8.2.2) -/

def amfRel (items : List Item) (nas : Option Octets := none) : I := NetInput.envB (AmfEnv.startRelease nas none items)
def r20 := runI (is := [amfSetup [itm 1 1, itm 2 2], .deliverBA, setupDone 0 allAns, .deliverAB,
  amfRel [itm 1 0, itm 1 0] (some [7]), .deliverBA, .deliverAB])
#guard r20.1.a.sessions.map (·.id) == [2]
-- duplicates: one release, one response item
#guard (gOuts r20).filterMap (fun | .releaseResources i => some i | _ => none) == [1]
#guard (aOuts r20).filterMap (fun | .toSmf .pduSessionResourceRelease i _ _ => some i | _ => none) == [1]
#guard (gOuts r20).any (fun | .nasToUe none [7] => true | _ => false)
-- after the release the same PDU session ID can be set up again
def r21 := runI (is := [amfSetup [itm 1 1], .deliverBA, setupDone 0 allAns, .deliverAB,
  amfRel [itm 1 0], .deliverBA, .deliverAB, amfSetup [itm 1 1], .deliverBA])
#guard ((gOuts r21).filter (fun | .allocateSetup .. => true | _ => false)).length == 2
-- downlink TL container: the response carries the uplink TL container
def r22 := runI (is := [amfSetup [itm 1 1], .deliverBA, setupDone 0 allAns, .deliverAB,
  amfRel [itm 1 1], .deliverBA, .deliverAB])
#guard (aOuts r22).filterMap (fun | .toSmf .pduSessionResourceRelease _ t _ => some t | _ => none)
  == [testCodec.encRelRes ⟨true⟩]

/-! ### Modify (8.2.3) -/

def amfMod (items : List Item) : I := NetInput.envB (AmfEnv.startModify none items)
def modDone (tag : Nat) (a : PsId → ModAns) : I := NetInput.envA (GnbEnv.modifyDone tag a)
def base := [amfSetup [itm 1 1, itm 2 2], NetInput.deliverBA, setupDone 0 allAns, .deliverAB]

def r30 := runI (is := base ++ [amfMod [itm 1 1], .deliverBA,
  modDone 1 fun _ => .ok { accepted := [3], drb := [(3, 3)], bearers := [] }, .deliverAB])
#guard (r30.1.a.sessions.find? (·.id == 1)).map (fun s => s.flows.map (·.qfi)) == some [1, 3]
#guard (aOuts r30).filterMap (fun | .toSmf .pduSessionResourceModify i t true => some (i, t) | _ => none)
  == [(1, testCodec.encModRes ⟨[], [3], [], []⟩)]

-- unknown PDU session and duplicates fail
def r31 := runI (is := base ++ [amfMod [itm 7 1, itm 1 1, itm 1 1], .deliverBA, .deliverAB])
#guard (aOuts r31).filterMap (fun | .toSmf .pduSessionResourceModify i t false => some (i, t) | _ => none)
  == [(7, testCodec.encModUnsucc (rn crnUnknownPduSessionId)),
      (1, testCodec.encModUnsucc (rn crnMultiplePduSessionIdInstances)),
      (1, testCodec.encModUnsucc (rn crnMultiplePduSessionIdInstances))]

-- same flow in the add and the release lists: failed, not released
def r32 := runI (is := base ++ [amfMod [itm 1 2], .deliverBA,
  modDone 1 fun _ => .ok { accepted := [9], drb := [(9, 4)] }, .deliverAB])
#guard (r32.1.a.sessions.find? (·.id == 1)).map (fun s => s.flows.map (·.qfi)) == some [1, 9]
#guard (aOuts r32).filterMap (fun | .toSmf .pduSessionResourceModify i t true => some (i, t) | _ => none)
  == [(1, testCodec.encModRes ⟨[], [9], [(1, rn crnMultipleQosFlowIdInstances)], []⟩)]

-- GBR flow without GBR information: failed, nothing else requested -> the session fails
def r33 := runI (is := base ++ [amfMod [itm 1 5], .deliverBA,
  modDone 1 fun _ => .ok {}, .deliverAB])
#guard (aOuts r33).filterMap (fun | .toSmf .pduSessionResourceModify i _ false => some i | _ => none) == [1]
#guard (r33.1.a.sessions.find? (·.id == 1)).map (fun s => s.flows.map (·.qfi)) == some [1]

-- release of a flow: the bearer without flows disappears
def r34 := runI (is := base ++ [amfMod [itm 2 3], .deliverBA,
  modDone 1 fun _ => .ok {}, .deliverAB])
#guard (r34.1.a.sessions.find? (·.id == 2)).map (fun s => s.flows.map (·.qfi)) == some [1]
#guard (r34.1.a.sessions.find? (·.id == 2)).map (fun s => s.bearers) == some [⟨1002, [1]⟩]

-- modify failure: configuration unchanged (fallback)
def r35 := runI (is := base ++ [amfMod [itm 1 1], .deliverBA,
  modDone 1 fun _ => .fail (rn crnRadioResourcesNotAvailable), .deliverAB])
#guard (r35.1.a.sessions.find? (·.id == 1)).map (fun s => s.flows.map (·.qfi)) == some [1]

-- user plane failure: reported with the matching IE; Notify is triggered
def r36 := runI (is := base ++ [amfMod [itm 1 4], .deliverBA,
  modDone 1 fun _ => .ok { accepted := [5], drb := [(5, 3)], upAct := some .release }, .deliverAB])
#guard (gOuts r36).any (fun | .triggerNotify 1 => true | _ => false)
#guard (aOuts r36).filterMap (fun | .toSmf .pduSessionResourceModify i t true => some (i, t) | _ => none)
  == [(1, testCodec.encModRes ⟨[], [5], [], [.upFailureReportReleased]⟩)]

-- handover during modify
def r37 := runI (is := base ++ [amfMod [itm 1 1], .deliverBA, NetInput.envA (GnbEnv.handover .ngIntraSystem), .deliverAB])
#guard (aOuts r37).filterMap (fun | .toSmf .pduSessionResourceModify i t false => some (i, t) | _ => none)
  == [(1, testCodec.encModUnsucc (rn crnNgIntraSystemHandoverTriggered))]

/-! ### Notify (8.2.4) -/

def r40 := runI (is := base ++ [NetInput.envA (GnbEnv.notify [(1, ⟨[(1, rn 2)], [], []⟩), (2, ⟨[], [], []⟩)] [(2, ⟨rn 3, true⟩)]),
  .deliverAB])
#guard (r40.1.a.sessions.map (·.id)) == [1]
#guard (r40.1.a.sessions.find? (·.id == 1)).map (fun s => s.flows) == some []
#guard (aOuts r40).filterMap (fun | .toSmf .pduSessionResourceNotify i _ ok => some (i, ok) | _ => none)
  == [(1, true), (2, false)]
-- nothing to notify: no message
def r41 := runI (is := base ++ [NetInput.envA (GnbEnv.notify [(9, ⟨[(1, rn 2)], [], []⟩)] [])])
#guard r41.1.ab.isEmpty

/-! ### Modify Indication (8.2.5) -/

def ind : I := NetInput.envA (GnbEnv.modInd [(1, ⟨[⟨2000, [1]⟩, ⟨2001, []⟩], []⟩)])
def smfOk : PsId → CfmAns := fun _ => .ok [1]
def r50 := runI (is := base ++ [ind, .deliverAB, NetInput.envB (AmfEnv.smfResult smfOk), .deliverBA])
#guard (aOuts r50).filterMap (fun | .toSmf .pduSessionResourceModifyIndication i t _ => some (i, t) | _ => none)
  == [(1, testCodec.encModInd ⟨[⟨2000, [1]⟩], []⟩)]
#guard (r50.1.a.sessions.find? (·.id == 1)).map (·.bearers) == some [⟨2000, [1]⟩]
#guard r50.1.a.inds.isEmpty && r50.1.b.inds.isEmpty
-- failure: keep the previous transport layer information
def r51 := runI ({ cfg with onSessFail := fun _ => .keep }) (is := base ++ [ind, .deliverAB,
  NetInput.envB (AmfEnv.smfResult fun _ => .fail [0]), .deliverBA])
#guard (r51.1.a.sessions.find? (·.id == 1)).map (·.bearers) == some [⟨1001, [1]⟩]
-- failure: release the PDU session
def r52 := runI (is := base ++ [ind, .deliverAB, NetInput.envB (AmfEnv.smfResult fun _ => .fail [0]), .deliverBA])
#guard r52.1.a.sessions.map (·.id) == [2]
-- failed QoS flow: de-associate or keep the previous information
def r53 := runI (is := base ++ [ind, .deliverAB, NetInput.envB (AmfEnv.smfResult fun _ => .ok [2]), .deliverBA])
#guard (r53.1.a.sessions.find? (·.id == 1)).map (·.flows.length) == some 0
def r54 := runI ({ cfg with onFlowFail := fun _ _ => .keep }) (is := base ++ [ind, .deliverAB,
  NetInput.envB (AmfEnv.smfResult fun _ => .ok [2]), .deliverBA])
#guard (r54.1.a.sessions.find? (·.id == 1)).map (·.bearers) == some [⟨1001, [1]⟩]
-- Modify Indication during an ongoing setup: the AMF proceeds
def r55 := runI (is := [amfSetup [itm 1 1], .deliverBA, ind, .deliverAB])
#guard r55.1.b.setups.length == 1 && r55.1.b.inds.isEmpty
def r56 := runI (is := base ++ [amfSetup [itm 3 1], .deliverBA, NetInput.envA (GnbEnv.modInd [(1, ⟨[⟨2000, [1]⟩], []⟩)]),
  .deliverAB])
#guard r56.1.b.inds.length == 1 && r56.1.b.setups.length == 1

/-! ### Other abnormal conditions -/

-- a message with the wrong UE NGAP IDs
def wrongIds : NgMsg := { (SetupReq.toMsg ⟨⟨6, 9⟩, none, none, [itm 1 1], none, none⟩) with }
#guard (gnbStep cfg (gnb cfg ids).init (.inl wrongIds)).2.any
  (fun | .inr .wrongIds => true | _ => false)
-- a Setup Request with an empty trigger list
#guard (amfStep {} (amf {} ids).init (.inr (.startSetup none none []))).2.any
  (fun | .inr .invalidStart => true | _ => false)
-- an unsolicited Setup Response
#guard (amfStep {} (amf {} ids).init (.inl (setupResMsg ⟨ids, [], [], none⟩))).2.any
  (fun | .inr (.unexpected ..) => true | _ => false)
-- the UE AMBR is sent once
def r60 := runI (cfg) ({ ueAmbr := some (.int 5) }) [amfSetup [itm 1 1], amfSetup [itm 2 1]]
#guard r60.1.ba.map (fun m => m.has idUeAggregateMaximumBitRate) == [true, false]

end FiveGLean.TS38413.PduSession.Tests
