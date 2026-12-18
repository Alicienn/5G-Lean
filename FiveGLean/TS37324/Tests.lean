/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37324.Entity

/-!
# TS 37.324: tests

`#guard` checks of the SDAP header codecs and of runs of the entity machine.
Values follow the bit layouts of figures 6.2.2.2-1, 6.2.2.3-1, 6.2.2.4-1 and
6.2.3-1 (read with `tools/emf_text.py`).
-/

namespace FiveGLean.TS37324.Tests

open FiveGLean.Core

/-! ## Codecs -/

-- UL header: D/C = 1, R = 0, QFI = 5 -> 1000 0101
#guard UlHeader.encode ⟨5⟩ = [0x85]
-- UL header, QFI = 63
#guard UlHeader.encode ⟨63⟩ = [0xBF]
-- DL header: RDI = 1, RQI = 0, QFI = 9 -> 1000 1001
#guard DlHeader.encode ⟨true, false, 9⟩ = [0x89]
-- DL header: RDI = 0, RQI = 1, QFI = 1 -> 0100 0001
#guard DlHeader.encode ⟨false, true, 1⟩ = [0x41]
-- SL header: D/C = 1, PQFI = 2
#guard SlHeader.encode ⟨2⟩ = [0x82]
-- End-marker: D/C = 0, R = 0, QFI = 5
#guard EndMarker.encode ⟨5⟩ = [0x05]

#guard UlHeader.decode [0x85, 0xAA, 0xBB] = .ok (⟨5⟩, [0xAA, 0xBB])
#guard DlHeader.decode [0xC9, 0x01] = .ok (⟨true, true, 9⟩, [0x01])
#guard EndMarker.decode [0x05] = .ok (⟨5⟩, [])
-- Reserved bit R set by a sender: ignored (clause 6.3.5)
#guard UlHeader.decode [0xC5, 0x01] = .ok (⟨5⟩, [0x01])
#guard EndMarker.decode [0x45] = .ok (⟨5⟩, [])
-- D/C mismatch
#guard (UlHeader.decode [0x05]).toBool = false
#guard (EndMarker.decode [0x85]).toBool = false
-- truncated input
#guard (UlHeader.decode []).toBool = false

-- Round trip over every header value.
#guard (List.finRange 64).all fun q =>
  UlHeader.decode (UlHeader.encode ⟨q⟩ ++ [7]) == .ok (⟨q⟩, [7]) &&
  EndMarker.decode (EndMarker.encode ⟨q⟩ ++ [7]) == .ok (⟨q⟩, [7]) &&
  SlHeader.decode (SlHeader.encode ⟨q⟩ ++ [7]) == .ok (⟨q⟩, [7]) &&
  [false, true].all fun a => [false, true].all fun b =>
    DlHeader.decode (DlHeader.encode ⟨a, b, q⟩ ++ [7]) == .ok (⟨a, b, q⟩, [7])

/-! ## Entity runs -/

/-- DRB 1: default, headers both ways. DRB 2: no UL header, DL header, maps QFI 5 and 6. -/
def cfgDefault : SdapConfig := ⟨1, true, true, true, [], []⟩
def cfgDrb2 : SdapConfig := ⟨2, false, true, false, [5, 6], []⟩

def run (sl : Mode) (is : List Input) : State × List Output :=
  (machine sl).run (machine sl).init is

def outs (is : List Input) : List Output := (run .uu is).2

-- Establishment sends no PDU; UL SDU of a mapped flow goes to DRB 2, without header.
#guard outs [.establish [cfgDefault, cfgDrb2], .ulSdu 5 [0xAA]] = [.ulPdu 2 [0xAA]]
-- Unmapped flow goes to the default DRB, with header.
#guard outs [.establish [cfgDefault, cfgDrb2], .ulSdu 7 [0xAA]] = [.ulPdu 1 [0x87, 0xAA]]
-- Not established: everything but `establish` is ignored.
#guard outs [.ulSdu 7 [0xAA]] = []
-- No default and no rule: undefined case reported.
#guard outs [.establish [cfgDrb2], .ulSdu 7 [0xAA]] = [.ulNoMapping 7]

-- Reflective mapping: DL PDU on DRB 2 with RDI = 1, QFI = 7: end-marker on the default DRB
-- (no stored rule for QFI 7), rule stored, next UL SDU of QFI 7 goes on DRB 2.
#guard outs [.establish [cfgDefault, cfgDrb2], .dlPdu 2 [0x87, 0x11], .ulSdu 7 [0xAA]] =
  [.ulPdu 1 [0x07], .dlSdu (some 7) [0x11], .ulPdu 2 [0xAA]]
-- RQI = 1: NAS informed.
#guard outs [.establish [cfgDefault, cfgDrb2], .dlPdu 2 [0x45, 0x11]] =
  [.nasRqi 5, .dlSdu (some 5) [0x11]]
-- RDI = 1 and RQI = 1.
#guard outs [.establish [cfgDefault, cfgDrb2], .dlPdu 2 [0xC8, 0x11]] =
  [.ulPdu 1 [0x08], .nasRqi 8, .dlSdu (some 8) [0x11]]
-- Remapping: QFI 5 is on DRB 2 (no UL header). DL PDU with RDI on DRB 1 (UL header): no
-- end-marker (old DRB has no UL header), rule moves to DRB 1 (header).
#guard outs [.establish [cfgDefault, cfgDrb2], .dlPdu 1 [0x85, 0x11], .ulSdu 5 [0xAA]] =
  [.dlSdu (some 5) [0x11], .ulPdu 1 [0x85, 0xAA]]
-- Remapping back: the old DRB 1 has a UL header, so an end-marker goes out on DRB 1.
#guard outs [.establish [cfgDefault, cfgDrb2], .dlPdu 1 [0x85, 0x11], .dlPdu 2 [0x85, 0x12]] =
  [.dlSdu (some 5) [0x11], .ulPdu 1 [0x05], .dlSdu (some 5) [0x12]]
-- DL PDU without header configured: delivered as is.
#guard outs [.establish [cfgDefault, ⟨3, false, false, false, [], []⟩], .dlPdu 3 [1, 2, 3]] =
  [.dlSdu none [1, 2, 3]]
-- MRB: no header.
#guard outs [.establish [cfgDefault], .dlPduMrb [1, 2]] = [.dlSdu none [1, 2]]
-- RRC configures a rule once established: end-marker on the default DRB for the new flow.
#guard outs [.establish [cfgDefault], .configure cfgDrb2] =
  [.ulPdu 1 [0x05], .ulPdu 1 [0x06]]
-- Reconfiguring a flow from DRB 2 (no UL header) to DRB 3: no end-marker.
#guard outs [.establish [cfgDefault, cfgDrb2], .configure ⟨3, false, false, false, [5], []⟩] = []
-- Release of a mapping rule: back to the default DRB.
#guard outs [.establish [cfgDefault, cfgDrb2], .configure ⟨2, false, true, false, [], [5]⟩,
  .ulSdu 5 [0xAA]] = [.ulPdu 1 [0x85, 0xAA]]
-- DRB release removes its rules.
#guard outs [.establish [cfgDefault, cfgDrb2], .releaseDrb 2, .ulSdu 5 [0xAA]] =
  [.ulPdu 1 [0x85, 0xAA]]
-- Entity release.
#guard outs [.establish [cfgDefault], .release, .ulSdu 5 [0xAA]] = []

-- Sidelink: SL-DRB with SDAP header, no reflective mapping.
#guard (run .slUnicast [.establish [⟨1, true, true, true, [3], []⟩], .ulSdu 3 [9], .dlPdu 1 [0x83, 4]]).2 =
  [.ulPdu 1 [0x83, 9], .dlSdu (some 3) [4]]

-- F1: end-marker control PDUs only for unicast of NR sidelink communication (clause 5.5.1).
-- A second rule for PC5 QoS flow 3 moves it from SL-DRB 1 (header) to SL-DRB 2; a rule for a
-- new flow 4 with a default SL-DRB would also trigger one.
def slA : SdapConfig := ⟨1, true, true, true, [3], []⟩
def slB : SdapConfig := ⟨2, false, true, true, [3, 4], []⟩
#guard (run .slUnicast [.establish [slA], .configure slB]).2 = [.ulPdu 1 [0x03], .ulPdu 1 [0x04]]
#guard (run .slGroupcast [.establish [slA], .configure slB]).2 = []
#guard (run .slBroadcast [.establish [slA], .configure slB]).2 = []
-- the rules are still stored without the end-marker
#guard (run .slGroupcast [.establish [slA], .configure slB]).1.rules 3 = some 2
#guard (run .uu [.establish [slA], .configure slB]).2 = [.ulPdu 1 [0x03], .ulPdu 1 [0x04]]

-- Two entities in one UE are independent.
#guard ((ueMachine .uu).run (ueMachine .uu).init
  [(1, .establish [cfgDefault]), (2, .establish [cfgDrb2]), (2, .ulSdu 5 [1]), (1, .ulSdu 5 [2])]).2 =
  [(2, .ulPdu 2 [1]), (1, .ulPdu 1 [0x85, 2])]

-- Replay of an observed trace.
#guard ((machine .uu).replay (machine .uu).init
  [(.establish [cfgDefault], []), (.ulSdu 9 [1], [.ulPdu 1 [0x89, 1]])]).isSome
#guard ((machine .uu).replay (machine .uu).init
  [(.establish [cfgDefault], []), (.ulSdu 9 [1], [.ulPdu 1 [1]])]).isNone

end FiveGLean.TS37324.Tests
