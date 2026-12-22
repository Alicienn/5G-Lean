/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24526.AndspPolicy

/-!
# TS 24.526: executable ANDSP examples
-/

namespace FiveGLean.TS24526.Tests

open FiveGLean.Core FiveGLean.TS24526

def plmn : Bytes := [0x02, 0xF8, 0x01]

def wlan : WlanRule :=
  ⟨1, 10, false, [⟨1, false, none, [.ssids [⟨1, some [104, 111, 109, 101], none⟩]]⟩],
    some [.gpp [(plmn, [⟨1, [0, 0, 1]⟩])]], none⟩

def n3an : N3anConfig :=
  ⟨[⟨plmn, 0, false, 0⟩, ⟨anyPlmn, 1, false, 0⟩],
    [.homeN3iwf [.ipv4 [10, 0, 0, 1]], .homeEpdg [.fqdn [101, 112]]]⟩

def andsp : List AndspInfo := [.wlansp [wlan], .n3an n3an]

#guard (andspContents.decode (andspContents.encode andsp)).toOption == some (andsp, [])

#guard selectionCorrect true plmn n3an.selection
#guard !selectionCorrect true [1, 2, 3] n3an.selection

#guard (activeRule (fun a b => a.toNat < b.toNat)
  ⟨false, fun _ => true, fun _ => true⟩
  [⟨wlan, false⟩, ⟨{ wlan with id := 2, priority := 5 }, false⟩]).map (·.rule.id) == some 2

#guard (andspFor .wagf andsp).isEmpty

end FiveGLean.TS24526.Tests
