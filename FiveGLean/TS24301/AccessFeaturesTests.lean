/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24301.UeModes
import FiveGLean.TS24301.SatelliteAccess
import FiveGLean.TS24301.Discontinuous
import FiveGLean.TS24301.DisasterRoaming

/-! Executable checks of the clause 4 models. -/

namespace FiveGLean.TS24301

#guard UeModes.ueSuspends (.serviceRequest true) = false
#guard UeModes.nbUeValue true .emm 15 = 255
#guard UeModes.nbUeValue false .emm 15 = 15
#guard UeModes.nbMmeValue true false .esm 8 = 8
#guard ((UeModes.Procedure.mk none).after 10 .start).value = some 10
#guard ((UeModes.Procedure.mk (some 10)).after 20 .conditionsChanged).value = some 10
#guard ((UeModes.Procedure.mk (some 10)).after 20 .abort).value = none
#guard UeModes.operationMode true true = .csPs1
#guard UeModes.operationMode false false = .ps2
#guard UeModes.originatingDomains true true .imsPreferred = some [.ims, .cs]
#guard UeModes.onImsAvailability .ps1 .imsPreferred true
  ⟨false, false, false, false, false, false, false, false⟩ false false =
  [.toCsPs .csPs1, .combinedTauWithImsiAttach]
#guard UeModes.onImsAvailability .csPs1 .imsPreferred true
  ⟨false, false, false, false, false, false, false, false⟩ true false = []
#guard UeModes.mmeSuspendsForHandover false true false false
#guard UeModes.mmeSuspendsForHandover true false false false
#guard !UeModes.mmeSuspendsForHandover true false false true
#guard UeModes.emergencyWithoutCsfb false false true true = none
#guard UeModes.emergencyWithoutCsfb false true true false =
  some [.selectGeranUtran, .establish]
#guard (UeModes.onPreference .csPs1 .csOnly .imsPreferred
  ⟨false, false, false, false, false, false, false, false⟩ true true).2
#guard UeModes.ceUeValue false ⟨true, true, false, false, false⟩ 10 20 = 10
#guard (Satellite.insert .plmnList 3 [⟨1, 0, 5⟩] ⟨1, 0, 9⟩).length = 1
#guard (Satellite.insert .lspList 3 [⟨1, 0, 5⟩] ⟨1, 1, 9⟩).length = 2
#guard Satellite.selectFromTacs 1 [3, 4] (fun t => t.tac = 4) (fun _ => false) none = [⟨1, 4⟩]
#guard Satellite.selectFromTacs 1 [3, 4] (fun _ => false) (fun t => t.tac = 3) none = [⟨1, 4⟩]
#guard Satellite.resumeAtSwitchOn (some 10) true (some 20) = none
#guard Coverage.t3452Value 1 100 5400 0 true = 100
#guard Coverage.t3452Value 2 100 5400 0 true = 1800
#guard Coverage.stopsOffset .paging
#guard Disaster.onSelected none 3 = .attachNow
#guard Disaster.registrationFor true = .tau true

#guard Satellite.periodicScan .reenableAndStayInNbIot ⟨1, 1, false⟩
  [⟨1, 1, false⟩, ⟨2, 1, true⟩] = [⟨2, 1, true⟩]
#guard Satellite.disableNbAfterReject true .attachReject 15 true true true [] 7 = some ⟨true, [7]⟩
#guard Satellite.disableNbAfterReject true .attachReject 3 true true true [] 7 = none
#guard (Satellite.storeEntry .satelliteEutra 3 {} 7 0 (some 60) 10).plmnList = [⟨7, 0, 60⟩]
#guard (Satellite.storeEntry .eutra 3 {} 7 1 none 10).lspList = [⟨7, 1, 10⟩]

#guard Satellite.listCapacity 1 = 3
#guard Satellite.removes ⟨7, 0, 9⟩ (some ⟨7, true⟩) false
#guard Satellite.removes ⟨7, 0, 9⟩ (some ⟨7, false⟩) false = false

end FiveGLean.TS24301
