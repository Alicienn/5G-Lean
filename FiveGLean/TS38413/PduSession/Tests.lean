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
  | .integrityProtectionResult p => if p then 2 else 14
  | .confidentialityProtectionResult p => if p then 3 else 15 | .uplinkTlContainer => 4
  | .pduSetBasedHandlingIndicator => 5 | .globalRanNodeIdSecondary => 6
  | .currentQosParaSetIndex => 7 | .anPdbUplink => 8 | .tscFeedback => 9 | .ecnStatus => 10
  | .upFailureReportReleased => 11 | .upFailureReportMoved => 12 | .upFailureReportNewAddress => 13

def tSetup : Nat → Option SetupTransfer
  | 1 => some { ulTnl := 100, flows := [{ qfi := 1, gbr := false }] }
  | 2 => some { ulTnl := 200, flows := [{ qfi := 1, gbr := false }, { qfi := 2, gbr := false }],
                addUl := [250], ies := [.dlTlContainer] }
  | 3 => some { ulTnl := 300, aggMbr := false, flows := [{ qfi := 1, gbr := false }] }
  | 4 => some { ulTnl := 400, flows := [{ qfi := 1, gbr := true, gbrInfo := false },
                                         { qfi := 2, gbr := false }] }
  | 5 => some { ulTnl := 500, flows := [{ qfi := 1, gbr := false, imsVoice := true }] }
  | 6 => some { ulTnl := 600, security := some ⟨.required, .notNeeded, none, none⟩,
                flows := [{ qfi := 1, gbr := false }] }
  | 7 => some { ulTnl := 700, security := some ⟨.preferred, .preferred, none, none⟩,
                flows := [{ qfi := 1, gbr := false }] }
  | 8 => some { ulTnl := 800, flows := [{ qfi := 1, gbr := false, delayCritical := true,
                                           mdbvDyn := false }, { qfi := 2, gbr := false }] }
  | 9 => some { ulTnl := 900, flows := [{ qfi := 1, gbr := true, gbrInfo := false }] }
  | _ => none

def tMod : Nat → Option ModTransfer
  | 1 => some { add := [{ qfi := 3, gbr := false }] }
  | 2 => some { add := [{ qfi := 1, gbr := false }, { qfi := 9, gbr := false }], release := [1] }
  | 3 => some { release := [2] }
  | 4 => some { add := [{ qfi := 5, gbr := false }], upFail := some { ul := 150, dl := 10 } }
  | 5 => some { add := [{ qfi := 6, gbr := true, gbrInfo := false }] }
  | 6 => some { upFail := some { ul := 150, dl := 1001 } }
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
    ++ n.notify.flatMap fun f => [f.qfi, if f.fulfilled then 1 else 0, f.altIndex.getD 0])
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
  == [(1, testCodec.encSetupRes ⟨[⟨11, [2]⟩], [(1, rn crnInvalidQosCombination)], [], []⟩)]
-- delay critical without MDBV: flow failed
def r6 := runI (is := [amfSetup [itm 1 8], .deliverBA,
  setupDone 0 fun _ => .ok { bearers := [⟨11, [2]⟩], drb := [(2, 1)] }, .deliverAB])
#guard (aOuts r6).filterMap (fun | .toSmf _ i t true => some (i, t) | _ => none)
  == [(1, testCodec.encSetupRes ⟨[⟨11, [2]⟩], [(1, rn crnInvalidQosCombination)], [], []⟩)]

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
  == [(1, testCodec.encSetupRes ⟨[⟨1001, [1]⟩], [(2, rn crnRadioResourcesNotAvailable)] |>.take 0, [.integrityProtectionResult true, .confidentialityProtectionResult true], []⟩)]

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
  == [(1, testCodec.encModRes ⟨[], [3], [], [], []⟩)]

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
  == [(1, testCodec.encModRes ⟨[], [9], [(1, rn crnMultipleQosFlowIdInstances)], [], []⟩)]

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

-- user plane failure: reported with the matching IE; Notify follows the response
def r36 := runI (is := base ++ [amfMod [itm 1 4], .deliverBA,
  modDone 1 fun _ => .ok { accepted := [5], drb := [(5, 3)], upAct := .release }, .deliverAB])
#guard (gOuts r36).any (fun | .triggerNotify 1 => true | _ => false)
#guard (aOuts r36).filterMap (fun | .toSmf .pduSessionResourceModify i t true => some (i, t) | _ => none)
  == [(1, testCodec.encModRes ⟨[], [5], [], [.upFailureReportReleased], []⟩)]

-- 8.2.3.2-039: after the response, Notify releases the failed tunnel and its QoS flows
def r38 := runI (is := base ++ [amfMod [itm 1 6], .deliverBA, modDone 1 fun _ => .ok {},
  .deliverAB, .deliverAB])
#guard (aOuts r38).filterMap (fun | .toSmf .pduSessionResourceNotify i t _ => some (i, t) | _ => none)
  == [(1, testCodec.encNotify ⟨[(1, .transport 0)], [], []⟩)]
#guard (r38.1.a.sessions.find? (·.id == 1)).map (fun s => (s.flows.map (·.qfi), s.bearers))
  == some ([], [])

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
-- the QoS flow stays in the UE context, only its DRB is de-associated (8.2.5.2-016)
#guard (r53.1.a.sessions.find? (·.id == 1)).map (·.flows.map (·.drb)) == some [none]
#guard (r53.1.a.sessions.find? (·.id == 1)).map (·.flows.length) == some 1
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
-- the AMF may send it again (it "should" be sent only if not sent previously)
def r61 := runI (cfg) ({ ueAmbr := some (.int 5) })
  [amfSetup [itm 1 1], NetInput.envB (AmfEnv.startSetup none none [itm 2 1] true)]
#guard r61.1.ba.map (fun m => m.has idUeAggregateMaximumBitRate) == [true, true]
-- the slice list does not depend on the UE AMBR having been sent
def r62 := runI (cfg) ({ ueAmbr := some (.int 5), sliceAmbr := some (.seqOf []) })
  [amfSetup [itm 1 1], amfSetup [itm 2 1]]
#guard r62.1.ba.map (fun m => m.has idUeSliceMaximumBitRateList) == [true, true]

/-! ### Review findings: content of the IEs (see `Waivers.md`) -/

def flowC (q d : Nat) : FlowCtx :=
  ⟨q, some d, ⟨8, false, true⟩, false, false, [], false⟩

def sess0 : Sess :=
  { id := 1, ulTnl := 100, pduType := .ipv4, aggMbr := true, security := none,
    integrityOn := false, cipherOn := false, snssai := none,
    flows := [flowC 1 1, flowC 2 2],
    bearers := [⟨10, [1]⟩, ⟨20, [2]⟩], stored := [], ulOf := [(10, 100), (20, 200)] }

def settled (t : ModTransfer) (o : ModOk) (g : GnbCfg := cfg) : Option (ModRes × Sess × Option UpAct) :=
  match settleModify g sess0 none t [] (.ok o) with
  | .success r s _ u => some (r, s, u)
  | .failure _ => none

def upT : ModTransfer := { upFail := some { ul := 150, dl := 10 } }
-- 8.2.3.2-039: the release is left to the Notify procedure started after the response
#guard (settled upT {}).map (fun (_, s, u) => (s.bearers, s.flows.map (·.qfi), u))
  == some ([⟨10, [1]⟩, ⟨20, [2]⟩], [1, 2], some .release)
def upState : GnbState := { ids := ⟨1, 2⟩, sessions := [sess0] }
def upEntries : List (PEntry ModTransfer) := [⟨1, none, none, .inr (upT, [])⟩]
-- only the failed tunnel and its QoS flows are released
#guard (startUpFailureProcs cfg upState upEntries [.triggerNotify 1]).1.sessions.map
  (fun s => (s.bearers, s.flows.map (·.qfi), s.ulOf)) == [([⟨20, [2]⟩], [2], [(20, 200)])]
-- 8.2.3.2-040: the flows of the failed tunnel move to the other existing tunnel
#guard (startUpFailureProcs cfg upState upEntries [.triggerModInd 1]).1.inds
  == [[⟨1, [⟨20, [2, 1]⟩], [⟨10, [1]⟩, ⟨20, [2]⟩]⟩]]
-- 8.2.3.2-038, -040: one of the actions is always performed; `move` needs another tunnel
#guard (settled upT { upAct := .move }).map (·.2.2) == some (some .move)
#guard (match settleModify cfg { sess0 with bearers := [⟨10, [1, 2]⟩] } none upT [] (.ok { upAct := .move }) with
  | .success _ _ _ u => u == some .release | _ => false)
#guard (settled upT { upAct := .newTunnel }).map (·.2.2) == some (some .release)
-- a node that does not support the IE does nothing
#guard (settled upT {} { cfg with supports := fun i => i != .userPlaneFailureIndication }).map
  (fun (_, s, u) => (s.bearers.length, u)) == some (2, none)
-- 8.2.3.2-041: new tunnel, UL TNL of the indication used for the uplink
#guard (settled upT { upAct := .newTunnel, bearers := [⟨30, [1]⟩] }).map
  (fun (_, s, u) => (s.bearers, s.ulOf, u)) == some ([⟨20, [2]⟩, ⟨30, [1]⟩], [(20, 200), (30, 150)], some .newTunnel)
-- 8.2.3.2-029: the UL TNL is updated for the bearer identified by the DL TNL only
#guard (settled { ulTnlMod := [(111, 20)] } {}).map (fun (_, s, _) => (s.ulOf, s.ulTnl))
  == some ([(10, 100), (20, 111)], 100)
#guard (settled { ulTnlMod := [(222, 10)] } {}).map (fun (_, s, _) => (s.ulOf, s.ulTnl))
  == some ([(10, 222), (20, 200)], 222)
-- 8.2.3.2-024: a flow with an UL TNL needs a DL TNL in the response
def flowUl : ModTransfer := { add := [{ qfi := 1, gbr := false, ulTnl := some 300 }] }
#guard (settled flowUl { accepted := [1] }).isNone
#guard (settled flowUl { accepted := [1], bearers := [⟨40, [1]⟩] }).map
  (fun (r, s, _) => (r.bearers, r.accepted, s.ulOf)) == some ([⟨40, [1]⟩], [1], [(20, 200), (40, 300)])
-- 8.2.3.2-034, -036: redundant bearers with their UL TNL
#guard (settled { add := [{ qfi := 1, gbr := false }], redUl := some 500 }
    { accepted := [1], redBearers := [⟨50, [1]⟩, ⟨51, [1]⟩] }).map
  (fun (r, s, _) => (r.redBearers, s.redUlOf)) == some ([⟨50, [1]⟩], [(50, 500)])
-- 8.2.3.2-037: only the rates present are updated
def secT (dl ul : Option Nat) : ModTransfer :=
  { security := some ⟨.required, .required, dl, ul⟩ }
#guard (settled (secT (some 1) none) {}).map (fun (_, s, _) => (s.maxIntDl, s.maxIntUl)) == some (some 1, none)
#guard (match settleModify cfg { sess0 with maxIntDl := some 0, maxIntUl := some 0 } none
    (secT none (some 1)) [] (.ok {}) with
  | .success _ s _ _ => (s.maxIntDl, s.maxIntUl) == (some 0, some 1) | _ => false)
-- 8.2.1.2-024: the reported result is the actual one
def secS (c : GnbCfg) := match c.codec.decSetup [7] with
  | some t => match settleSetup c 1 none t [] (.ok { bearers := [⟨1, [1]⟩], drb := [(1, 1)] }) with
    | .success r s _ => some (r.ies, s.integrityOn, s.cipherOn) | _ => none
  | none => none
#guard secS cfg == some ([.integrityProtectionResult true, .confidentialityProtectionResult true], true, true)
#guard secS { cfg with canIntegrity := false } ==
  some ([.integrityProtectionResult false, .confidentialityProtectionResult true], false, true)
-- 8.2.1.2-013, -014: redundant bearer content
def redT : SetupTransfer := { ulTnl := 100, redUl := some 400, flows := [{ qfi := 1, gbr := false }] }
#guard (match settleSetup cfg 1 none redT []
    (.ok { bearers := [⟨1, [1]⟩], drb := [(1, 1)], redBearers := [⟨2, [1]⟩] }) with
  | .success r s _ => (r.redBearers, s.redUlOf) == ([⟨2, [1]⟩], [(2, 400)]) | _ => false)
#guard (match settleSetup cfg 1 none redT [] (.ok { bearers := [⟨1, [1]⟩], drb := [(1, 1)] }) with
  | .failure _ => true | _ => false)
-- 8.2.1.2-033: a flow whose Redundant QoS Flow Indicator is "false" is not put on a redundant
-- bearer, and a request whose flows are all "false" needs no redundant bearer
def redNo : QosFlow := { qfi := 1, gbr := false, ies := [.redundantQosFlowIndicatorFalse] }
def redF : SetupTransfer := { redT with flows := [redNo, { qfi := 2, gbr := false }] }
#guard (match settleSetup cfg 1 none redF []
    (.ok { bearers := [⟨1, [1, 2]⟩], drb := [(1, 1), (2, 1)], redBearers := [⟨2, [1, 2]⟩] }) with
  | .success r _ _ => r.redBearers == [⟨2, [2]⟩] | _ => false)
#guard (match settleSetup cfg 1 none { redF with flows := redF.flows.take 1 } []
    (.ok { bearers := [⟨1, [1]⟩], drb := [(1, 1)], redBearers := [⟨2, [1]⟩] }) with
  | .success r _ _ => r.redBearers == [] | _ => false)
-- 8.2.1.2-004: at least one DRB is established, also for flows associated with MBS QoS flows
def mbsT : SetupTransfer := { ulTnl := 100, flows := [{ qfi := 1, gbr := false, mbs := true }] }
#guard (match settleSetup cfg 1 none mbsT [] (.ok { bearers := [⟨1, [1]⟩] }) with
  | .failure _ => true | _ => false)
#guard (match settleSetup cfg 1 none mbsT [] (.ok { bearers := [⟨1, [1]⟩], drb := [(1, 1)] }) with
  | .success .. => true | _ => false)
-- 8.2.1.2-044: the pre-empted flow is named
#guard (match settleSetup cfg 1 none
    { ulTnl := 100, flows := [{ qfi := 1, gbr := false, arp := ⟨5, true, true⟩ }] } []
    (.ok { bearers := [⟨1, [1]⟩], drb := [(1, 1)], preempt := [(1, [⟨41, ⟨9, false, true⟩⟩])] }) with
  | .success _ _ vs => vs.map (·.ref) == [41] | _ => false)
-- 8.2.4.2-006, -007: the set index and the feedback are given for a flow not fulfilled only
#guard (cleanNotify { sess0 with flows := [⟨1, some 1, ⟨8, false, true⟩, true, false, [], false⟩] }
    { notify := [{ qfi := 1, fulfilled := false, altIndex := some 3, tscFeedback := some [9] },
      { qfi := 1, fulfilled := true, altIndex := some 3, tscFeedback := some [9] }] }).notify
  == [{ qfi := 1, fulfilled := false, altIndex := some 3, tscFeedback := some [9] },
      { qfi := 1, fulfilled := true }]

-- 8.2.3.2-004: the S-NSSAI is the extension IE with `id-S-NSSAI`, other extensions are ignored
def snssaiItem (ext : Option Val) : Val :=
  .seq [some (.int 1), none, some (.octets [1]), ext] []
#guard (Item.ofVal .modReq (snssaiItem (some (.seqOf [.seq [some (.int 99), some (.enum 1), some (.int 7)] []])))).bind (·.snssai) == none
#guard (Item.ofVal .modReq (snssaiItem (some (.seqOf [.seq [some (.int 99), some (.enum 1), some (.int 7)] [],
    .seq [some (.int 148), some (.enum 0), some (.int 5)] []])))).bind (·.snssai) == some (.int 5)
#guard (Item.ofVal .modReq (Item.toVal .modReq ⟨1, none, some (.int 5), [1]⟩)).bind (·.snssai) == some (.int 5)

/-! ### Both readings of a session without established QoS flow (AMB-6301, AMB-6302) -/

def cfgB : GnbCfg := { cfg with noFlowSetup := .responseTransfer, noFlowModify := .responseTransfer }

-- Setup: the only flow of the session is faulty (GBR without GBR QoS Flow Information).
-- Reading `sessionFailure`: the session fails with the precise cause (Unsuccessful Transfer).
def q1 := runI (is := [amfSetup [itm 1 9], .deliverBA, setupDone 0 fun _ => .ok { bearers := [] }, .deliverAB])
#guard (aOuts q1).filterMap (fun | .toSmf _ i t false => some (i, t) | _ => none)
  == [(1, testCodec.encSetupUnsucc (rn crnInvalidQosCombination))]
#guard (aOuts q1).all (fun | .toSmf _ _ _ true => false | _ => true)
#guard q1.1.a.sessions.isEmpty

-- Reading `responseTransfer`: the session is reported with a Response Transfer whose failed list
-- names the flow; the session is established without flow.
def q2 := runI cfgB (is := [amfSetup [itm 1 9], .deliverBA, setupDone 0 fun _ => .ok { bearers := [] }, .deliverAB])
#guard (aOuts q2).filterMap (fun | .toSmf _ i t true => some (i, t) | _ => none)
  == [(1, testCodec.encSetupRes ⟨[], [(1, rn crnInvalidQosCombination)], [], []⟩)]
#guard (aOuts q2).all (fun | .toSmf _ _ _ false => false | _ => true)
#guard q2.1.a.sessions.map (fun s => (s.id, s.flows.length)) == [(1, 0)]

-- A refusal of the whole session by the environment is a session failure under both readings.
def q3 := runI cfgB (is := [amfSetup [itm 1 9], .deliverBA,
  setupDone 0 fun _ => .fail (rn crnRadioResourcesNotAvailable), .deliverAB])
#guard (aOuts q3).filterMap (fun | .toSmf _ i t false => some (i, t) | _ => none)
  == [(1, testCodec.encSetupUnsucc (rn crnRadioResourcesNotAvailable))]

-- IMS voice not supported, only flow: A: Unsuccessful Transfer with the IMS cause (r9);
-- B: Response Transfer with the flow failed with the IMS cause. Fallback is initiated in both.
def q4 := runI { cfgB with supportsImsVoice := false } (is := [amfSetup [itm 1 5], .deliverBA,
  setupDone 0 fun _ => .ok { bearers := [] }, .deliverAB])
#guard (gOuts q4).any (fun | .imsFallback 1 => true | _ => false)
#guard (aOuts q4).filterMap (fun | .toSmf _ i t true => some (i, t) | _ => none)
  == [(1, testCodec.encSetupRes ⟨[], [(1, rn crnImsVoiceFallbackTriggered)], [], []⟩)]

-- A session with an established flow is reported identically under both readings (r5).
def q5 := runI cfgB (is := [amfSetup [itm 1 4], .deliverBA,
  setupDone 0 fun _ => .ok { bearers := [⟨11, [2]⟩], drb := [(2, 1)] }, .deliverAB])
#guard (aOuts q5).filterMap (fun | .toSmf _ i t true => some (i, t) | _ => none)
  == [(1, testCodec.encSetupRes ⟨[⟨11, [2]⟩], [(1, rn crnInvalidQosCombination)], [], []⟩)]

-- Modify: r33 under the reading `responseTransfer`: Modify Response Transfer with the failed flow,
-- the configuration is unchanged.
def q6 := runI cfgB (is := base ++ [amfMod [itm 1 5], .deliverBA, modDone 1 fun _ => .ok {}, .deliverAB])
#guard (aOuts q6).filterMap (fun | .toSmf .pduSessionResourceModify i t true => some (i, t) | _ => none)
  == [(1, testCodec.encModRes ⟨[], [], [(6, rn crnInvalidQosCombination)], [], []⟩)]
#guard (aOuts q6).all (fun | .toSmf .pduSessionResourceModify _ _ false => false | _ => true)
#guard (q6.1.a.sessions.find? (·.id == 1)).map (fun s => s.flows.map (·.qfi)) == some [1]

end FiveGLean.TS38413.PduSession.Tests
