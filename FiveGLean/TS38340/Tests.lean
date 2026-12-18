/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38340.Entity

/-!
# TS 38.340: tests

`#guard` checks of the BAP PDU codecs (bit layouts of figures 6.2.2-1 and 6.2.3.x-1, read
with `tools/emf_text.py`) and of runs of the BAP entity.
-/

namespace FiveGLean.TS38340.Tests

open FiveGLean.Core

/-! ## Codecs -/

#guard (DataHeader.mk 1 2).encode = [0x80, 0x04, 0x02]
#guard (DataHeader.mk 1023 682).encode = [0x8F, 0xFE, 0xAA]
#guard DataHeader.decode [0x8F, 0xFE, 0xAA, 0x45] = .ok (⟨1023, 682⟩, [0x45])
-- reserved bits R (bits 7 to 5 of octet 1) are ignored
#guard DataHeader.decode [0xF0, 0x04, 0x02] = .ok (DataHeader.mk 1 2, [])
#guard (DataHeader.decode [0x00, 0x04, 0x02]).toBool = false
#guard (DataHeader.decode [0x80, 0x04]).toBool = false

#guard ControlPdu.fcPolling.encode = [0x10]
#guard ControlPdu.bhRlfIndication.encode = [0x18]
#guard ControlPdu.bhRlfDetection.encode = [0x20]
#guard ControlPdu.bhRlfRecovery.encode = [0x28]
#guard (ControlPdu.fcPerChannel []).encode = [0x00]
#guard (ControlPdu.fcPerChannel [⟨0x0102, 0x030405⟩]).encode = [0x00, 1, 2, 3, 4, 5]
#guard (ControlPdu.fcPerRoutingId [⟨⟨3, 4⟩, 0x010203⟩]).encode = [0x08, 0x00, 0xC0, 0x40, 1, 2, 3]
#guard ControlPdu.decode [0x00, 1, 2, 3, 4, 5, 0, 9, 0, 0, 1] =
  .ok (.fcPerChannel [⟨0x0102, 0x030405⟩, ⟨9, 1⟩])
#guard ControlPdu.decode [0x08, 0x00, 0xC0, 0x4F, 1, 2, 3] =
  .ok (.fcPerRoutingId [⟨⟨3, 4⟩, 0x010203⟩])
-- reserved PDU types, wrong D/C, partial entry, body on a body-less PDU
#guard (ControlPdu.decode [0x30]).toBool = false
#guard (ControlPdu.decode [0x78]).toBool = false
#guard (ControlPdu.decode [0x80]).toBool = false
#guard (ControlPdu.decode [0x00, 1, 2, 3]).toBool = false
#guard (ControlPdu.decode [0x10, 0]).toBool = false
#guard (ControlPdu.decode []).toBool = false
#guard BapPdu.decode [0x10] = .ok (.control .fcPolling)
#guard BapPdu.decode [0x80, 0x04, 0x02, 7] = .ok (.data ⟨1, 2⟩ [7])

-- round trips over a sample of headers and entries
#guard (List.range 1024).all fun d => [0, 1, 255, 256, 511, 1023].all fun p =>
  match (⟨(⟨d % 1024, by omega⟩ : BapAddr), (⟨p % 1024, by omega⟩ : PathId)⟩ : DataHeader) with
  | h => DataHeader.decode (h.encode ++ [1]) == .ok (h, [1])

/-! ## Entity -/

def r (a p : Nat) : RoutingId := ⟨⟨a % 1024, by omega⟩, ⟨p % 1024, by omega⟩⟩
def h (a p : Nat) : DataHeader := ⟨⟨a % 1024, by omega⟩, ⟨p % 1024, by omega⟩⟩
def ci (n : Nat) : ChanId := ⟨n % 65536, by omega⟩

/-- An IAB-DU of an intermediate node: own BAP address 7 on every link; routes for address
10 (path 1 to link 5, path 2 to link 6) and address 11 (link 6). -/
def duCfg : Config where
  isMt := false
  boundary := false
  own := fun _ a => a.val == 7
  routes := [⟨r 10 1, 5, false⟩, ⟨r 10 2, 6, false⟩, ⟨r 11 1, 6, false⟩]
  routesReconfigured := true
  defaultUlCh := none
  defaultUlRid := none
  ulRid := []
  ulRidReconfigured := true
  ulCh := []
  ulChReconfigured := true
  dlRid := []
  dlCh := []
  chanMap := [⟨9, ci 1, 5, ci 101⟩]
  channels := [(5, ci 100), (5, ci 101), (6, ci 200)]
  rewrites := []
  linkNonF1 := fun _ => false
  reroutingEnable := false
  fcPerChannel := false
  fcPerRoutingId := false
  ctrlCh := fun l => if l = 5 then some (ci 150) else none
  duLinks := [5, 6]
  bufThreshold := 100
  actOnFeedback := true
  sendRlfIndication := true
  sendRlfDetection := true

def src : FcSource := fun _ => ([⟨ci 100, 50⟩], [⟨r 10 1, 70⟩])

def mk (cfg : Config) := machine Choice.first src cfg

def runs (cfg : Config) (is : List Input) : List Output := ((mk cfg).run (mk cfg).init is).2
def final (cfg : Config) (is : List Input) : State := ((mk cfg).run (mk cfg).init is).1

-- own address: delivered to upper layers, header removed (clause 5.2.2)
#guard runs duCfg [.establish duCfg, .rxPdu 9 (ci 1) ((h 7 3).encode ++ [0xAB])] = [.deliverUp [0xAB]]
-- other address: passed to the collocated entity
#guard runs duCfg [.establish duCfg, .rxPdu 9 (ci 1) ((h 10 1).encode ++ [0xAB])] =
  [.toCollocated 9 (ci 1) (h 10 1) [0xAB]]
-- routing: entry for (10, 1) -> link 5, channel from the BH RLC channel mapping (9, 1) -> 101
#guard runs duCfg [.establish duCfg, .fromCollocated 9 (ci 1) (h 10 1) [0xAB]] =
  [.toLower 5 (ci 101) ((h 10 1).encode ++ [0xAB])]
-- other ingress channel: any channel of the egress link (the first one here)
#guard runs duCfg [.establish duCfg, .fromCollocated 9 (ci 2) (h 10 1) [0xAB]] =
  [.toLower 5 (ci 100) ((h 10 1).encode ++ [0xAB])]
-- path 2 -> link 6
#guard runs duCfg [.establish duCfg, .fromCollocated 9 (ci 2) (h 10 2) [0xAB]] =
  [.toLower 6 (ci 200) ((h 10 2).encode ++ [0xAB])]
-- no entry for the path: another entry of the same BAP address is chosen
#guard runs duCfg [.establish duCfg, .fromCollocated 9 (ci 2) (h 10 9) [0xAB]] =
  [.toLower 5 (ci 100) ((h 10 9).encode ++ [0xAB])]
-- unknown address: discarded (clause 5.5)
#guard runs duCfg [.establish duCfg, .fromCollocated 9 (ci 1) (h 99 1) [0xAB]] = [.discard .noRoute]
-- not established: ignored
#guard runs duCfg [.rxPdu 9 (ci 1) ((h 7 3).encode ++ [0xAB])] = []

-- BH RLF detection indication from link 5 makes it unavailable: (10,1) goes to the other entry
#guard runs duCfg [.establish duCfg, .rxPdu 5 (ci 1) [0x20], .fromCollocated 9 (ci 2) (h 10 1) [1]] =
  [.toLower 6 (ci 200) ((h 10 1).encode ++ [1])]
-- ... and recovery makes it available again
#guard runs duCfg [.establish duCfg, .rxPdu 5 (ci 1) [0x20], .rxPdu 5 (ci 1) [0x28],
    .fromCollocated 9 (ci 2) (h 10 1) [1]] =
  [.toLower 5 (ci 100) ((h 10 1).encode ++ [1])]
-- own BH RLF on link 5
#guard runs duCfg [.establish duCfg, .linkRlf 5 true, .fromCollocated 9 (ci 2) (h 10 1) [1]] =
  [.toLower 6 (ci 200) ((h 10 1).encode ++ [1])]
-- BH RLF indication received: upper layers told
#guard runs duCfg [.establish duCfg, .rxPdu 5 (ci 1) [0x18]] = [.rlfIndicationUp 5]
-- reserved control PDU type: discarded
#guard runs duCfg [.establish duCfg, .rxPdu 5 (ci 1) [0x38]] = [.discard .invalid]

-- flow control feedback per routing ID marks congestion: buffer 70 < threshold 100
#guard (final duCfg [.establish duCfg,
    .rxPdu 5 (ci 1) (ControlPdu.fcPerRoutingId [⟨r 10 1, 70⟩]).encode]).links.congested = [(5, r 10 1)]
-- the (10,1) entry is then unavailable and the (10,*) fallback picks another entry
#guard runs duCfg [.establish duCfg,
    .rxPdu 5 (ci 1) (ControlPdu.fcPerRoutingId [⟨r 10 1, 70⟩]).encode,
    .fromCollocated 9 (ci 2) (h 10 1) [1]] =
  [.toLower 6 (ci 200) ((h 10 1).encode ++ [1])]
-- enough buffer: not congested
#guard (final duCfg [.establish duCfg,
    .rxPdu 5 (ci 1) (ControlPdu.fcPerRoutingId [⟨r 10 1, 500⟩]).encode]).links.congested = []

-- DU / donor-DU sends polling on the configured control channel of link 5, any channel of 6
#guard runs duCfg [.establish duCfg, .sendPolling 5] = [.toLower 5 (ci 150) [0x10]]
#guard runs duCfg [.establish duCfg, .sendPolling 6] = [.toLower 6 (ci 200) [0x10]]
-- BH RLF indications of the DU (clause 5.4.1)
#guard runs duCfg [.establish duCfg, .mtRlfRecoveryFailure] =
  [.toLower 5 (ci 150) [0x18], .toLower 6 (ci 200) [0x18]]
#guard runs duCfg [.establish duCfg, .mtRlfAll, .mtRlfRecovered] =
  [.toLower 5 (ci 150) [0x20], .toLower 6 (ci 200) [0x20],
   .toLower 5 (ci 150) [0x28], .toLower 6 (ci 200) [0x28]]
-- recovery indication only on links where the detection was sent
#guard runs duCfg [.establish duCfg, .mtRlfRecovered] = []

/-- An IAB-MT: feedback per BH RLC channel and per routing ID, rerouting enabled. -/
def mtCfg : Config :=
  { duCfg with isMt := true, fcPerChannel := true, fcPerRoutingId := true, reroutingEnable := true,
               routes := [⟨r 10 1, 5, false⟩, ⟨r 12 3, 6, false⟩] }

-- polling received: feedback PDUs on the link
#guard runs mtCfg [.establish mtCfg, .rxPdu 5 (ci 1) [0x10]] =
  [.toLower 5 (ci 150) (ControlPdu.fcPerChannel [⟨ci 100, 50⟩]).encode,
   .toLower 5 (ci 150) (ControlPdu.fcPerRoutingId [⟨r 10 1, 70⟩]).encode]
#guard runs mtCfg [.establish mtCfg, .bufferTrigger 6] =
  [.toLower 6 (ci 200) (ControlPdu.fcPerChannel [⟨ci 100, 50⟩]).encode,
   .toLower 6 (ci 200) (ControlPdu.fcPerRoutingId [⟨r 10 1, 70⟩]).encode]
-- re-routing: no entry for address 99, but an available link with an entry: header rewritten
#guard runs mtCfg [.establish mtCfg, .fromCollocated 9 (ci 2) (h 99 1) [1]] =
  [.toLower 5 (ci 100) ((h 10 1).encode ++ [1])]
-- re-routing disabled: discarded
#guard runs { mtCfg with reroutingEnable := false } [.establish mtCfg, .reconfigure { mtCfg with reroutingEnable := false },
    .fromCollocated 9 (ci 2) (h 99 1) [1]] = [.discard .noRoute]

-- F1: the PDU type sits right after D/C (bits 7 to 4 of octet 1)
#guard ControlPdu.octet1 .bhRlfRecovery = 0x28
#guard (ControlPdu.decode [0x28]) = .ok .bhRlfRecovery
#guard (ControlPdu.decode [0x50]).toBool = false  -- type 10 is reserved
#guard (ControlPdu.decode [0x87]).toBool = false  -- D/C = 1 is not a control PDU
-- F2: an entry exists for the address but its link is unavailable (BH RLF): not a 5.5 discard
#guard runs duCfg [.establish duCfg, .linkRlf 6 true, .fromCollocated 9 (ci 2) (h 10 2) [1]] =
  [.toLower 5 (ci 100) ((h 10 2).encode ++ [1])]
#guard runs { duCfg with routes := [⟨r 10 1, 5, false⟩] }
    [.establish duCfg, .reconfigure { duCfg with routes := [⟨r 10 1, 5, false⟩] },
     .linkRlf 5 true, .fromCollocated 9 (ci 2) (h 10 1) [1]] = [.noEgressLink]
#guard runs duCfg [.establish duCfg, .linkRlf 5 true, .linkRlf 6 true,
    .fromCollocated 9 (ci 2) (h 99 1) [1]] = [.discard .noRoute]
-- F5: the BH RLF indications are optional
#guard runs { duCfg with sendRlfIndication := false, sendRlfDetection := false }
    [.establish duCfg, .reconfigure { duCfg with sendRlfIndication := false, sendRlfDetection := false },
     .mtRlfRecoveryFailure, .mtRlfAll, .mtRlfRecovered] = []
#guard runs { duCfg with sendRlfDetection := false }
    [.establish duCfg, .reconfigure { duCfg with sendRlfDetection := false },
     .mtRlfRecoveryFailure, .mtRlfAll, .mtRlfRecovered] =
  [.toLower 5 (ci 150) [0x18], .toLower 6 (ci 200) [0x18]]

/-- An IAB-donor-DU: downstream SDUs routed by destination IP. -/
def donorCfg : Config :=
  { duCfg with dlRid := [⟨⟨77, none, none, none⟩, r 10 1⟩], dlCh := [⟨⟨77, none, some 5, none⟩, 5, ci 101⟩] }

#guard runs donorCfg [.establish donorCfg, .sdu (.dl ⟨false, 77, 0, 5⟩) [0xEE]] =
  [.toLower 5 (ci 101) ((h 10 1).encode ++ [0xEE])]
-- DSCP does not match the channel mapping entry: any channel of the link
#guard runs donorCfg [.establish donorCfg, .sdu (.dl ⟨false, 77, 0, 6⟩) [0xEE]] =
  [.toLower 5 (ci 100) ((h 10 1).encode ++ [0xEE])]
-- F3: IPv6 address prefix entry (2001:db8::/32) matches the addresses within it only
def pfxCfg : Config :=
  { donorCfg with dlRid := [⟨⟨0x20010DB8 * 2 ^ 96, none, none, some 32⟩, r 10 1⟩] }
#guard runs pfxCfg [.establish pfxCfg, .sdu (.dl ⟨true, 0x20010DB8 * 2 ^ 96 + 12345, 0, 0⟩) [1]] =
  [.toLower 5 (ci 100) ((h 10 1).encode ++ [1])]
#guard runs pfxCfg [.establish pfxCfg, .sdu (.dl ⟨true, 0x20010DB9 * 2 ^ 96, 0, 0⟩) [1]] = [.noMapping]
#guard (DlMatch.mk 0xAB00 none none (some 120)).matches ⟨true, 0xAB42, 0, 0⟩
#guard !(DlMatch.mk 0xAB00 none none none).matches ⟨true, 0xAB42, 0, 0⟩
-- a prefix length is ignored for IPv4
#guard !(DlMatch.mk 0xAB00 none none (some 120)).matches ⟨false, 0xAB42, 0, 0⟩
-- no mapping for the destination IP
#guard runs donorCfg [.establish donorCfg, .sdu (.dl ⟨false, 78, 0, 6⟩) [0xEE]] = [.noMapping]

/-- An IAB-node MT with default UL routing (F1AP mapping not yet configured, clause
5.2.1.2.1). -/
def ulCfg : Config :=
  { mtCfg with ulRidReconfigured := false, defaultUlRid := some (r 10 1),
               routesReconfigured := false, defaultUlCh := some (5, ci 150),
               ulChReconfigured := false }

#guard runs ulCfg [.establish ulCfg, .sdu (.ul (.nonF1 1)) [0xDD]] =
  [.toLower 5 (ci 150) ((h 10 1).encode ++ [0xDD])]
-- after F1AP configuration, the mapping entries are used
def ulCfg2 : Config :=
  { ulCfg with ulRidReconfigured := true, ulRid := [⟨.f1u 5 6, r 12 3, false⟩],
               routesReconfigured := true, ulChReconfigured := true,
               ulCh := [⟨.f1u 5 6, 6, ci 201⟩] }

#guard runs ulCfg2 [.establish ulCfg2, .sdu (.ul (.f1u 5 6)) [0xDD]] =
  [.toLower 6 (ci 201) ((h 12 3).encode ++ [0xDD])]

/-- A boundary IAB-node MT with header rewriting. -/
def bCfg : Config :=
  { mtCfg with boundary := true, routes := [⟨r 10 1, 5, false⟩, ⟨r 12 3, 6, true⟩], rewrites := [⟨r 10 1, r 12 3, true⟩],
               linkNonF1 := fun l => l == 6 }

#guard runs bCfg [.establish bCfg, .fromCollocated 9 (ci 2) (h 10 1) [1]] =
  [.toLower 6 (ci 200) ((h 12 3).encode ++ [1])]

-- The two collocated entities of a node, end to end: the MT receives a packet for address
-- 10 and the DU forwards it. The outputs of one are inputs of the other.
#guard
  let o1 := runs mtCfg [.establish mtCfg, .rxPdu 9 (ci 1) ((h 10 1).encode ++ [0xAB])]
  match o1 with
  | [.toCollocated l c hd sdu] =>
    runs duCfg [.establish duCfg, .fromCollocated l c hd sdu] =
      [.toLower 5 (ci 101) ((h 10 1).encode ++ [0xAB])]
  | _ => false

end FiveGLean.TS38340.Tests
