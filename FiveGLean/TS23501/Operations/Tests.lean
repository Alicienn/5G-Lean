/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Operations.Selection
import FiveGLean.TS23501.Services.Emergency

/-!
# TS 23.501: executable checks of the operations and selection models
-/

namespace FiveGLean.TS23501.Operations

/-- Two SMFs, only one serving the slice 1 in area 7. -/
def testSmfs : List Smf :=
  [⟨1, [10], [1], [7], true⟩, ⟨2, [10], [2], [7], false⟩]

#guard (smfCandidates 10 1 7 true testSmfs).map (·.instanceId) == [1]
#guard (smfCandidates 99 1 7 false testSmfs).map (·.instanceId) == [1]
#guard preferredConnectivity [.s2a, .fiveG] == some .fiveG
#guard imsNodes .epdg false == [.epdg, .n3iwf]
#guard imsNodes .n3iwf true == [.epdg]

/- A UE abroad, registered to PLMN 3, which the selection information lists. -/
private def abroad : PlmnContext :=
  { country := some 2, homeCountry := 1, hplmn := 10, registered := some 3,
    info := [10, 3, 4], countryOf := fun p => if p == 10 then 1 else 2 }

#guard imsPlmnOrder abroad (some [5, 4]) (some [6]) == [3, 4, 5, 6]
/- An empty candidate list falls back to the listed PLMNs of the country, then home. -/
#guard imsPlmnOrder { abroad with registered := none } (some []) none == [3, 4, 10]
/- No DNS response at all stops the selection. -/
#guard imsPlmnOrder { abroad with registered := none } none none == []
/- A non-IMS selection tries every N3IWF before any ePDG. -/
#guard nonImsAttempts [3, 5] [3] == [(3, .n3iwf), (5, .n3iwf), (3, .epdg)]
/- A visited country that answers nothing stops an SNPN selection. -/
#guard snpnSelect (some 2) 1 none == .stop
#guard snpnSelect (some 2) 1 (some []) == .configured
#guard bestSliceMatch [1, 2] [([1], 100), ([1, 2], 200)] == some ([1, 2], 200)
/- Trusted access abroad: the home PLMN only if the country does not mandate a local one. -/
#guard trustedPlmn { atHome := false, hplmn := 10, selector := [3] } [10, 3] == .trusted 10
#guard trustedPlmn { atHome := false, hplmn := 10, selector := [3], mustSelectVisited := true }
  [10, 3] == .trusted 3
/- The GUAMI owner failed: its failure backup is chosen, not its removal backup. -/
private def amfs : List AmfInstance :=
  [{ instanceId := 1, setId := 5, guamis := [100], status := .failed },
   { instanceId := 2, setId := 5, guamis := [], removalBackupFor := [100] },
   { instanceId := 3, setId := 5, guamis := [], failureBackupFor := [100] }]

#guard (amfByGuami amfs 100 5).map (·.instanceId) == [3]
/- An unknown GUAMI falls back to the AMF Set. -/
#guard (amfByGuami amfs 101 5).map (·.instanceId) == [2, 3]
/- The default Routing Indicator takes any home AUSF when none declares it. -/
#guard (selectAusf 0 0 [⟨1, [7]⟩]).map (·.instanceId) == some 1
#guard selectAusf 0 8 [⟨1, [7]⟩] == none
#guard reuseSmf (some 4) false true 9 == 4
#guard burstArrival 100 [(false, 5), (false, 7), (true, 3), (false, 9)] == 112
#guard latestOffset 500 100 200 == 300
#guard commonDnai [[1, 2, 3], [3, 2], [2]] == some 2
#guard userPlaneStack false true == ["PDU", "GRE", "IPsec", "UDP"]
#guard startUac [true, false] false false == false
#guard startUac [true, true] false false == true
#guard protect .required false == none

end FiveGLean.TS23501.Operations
