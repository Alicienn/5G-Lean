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
#guard UeModes.nbUeValue .emm 15 = 255
#guard UeModes.modeBoth true = .csPs1
#guard (Satellite.insert false [⟨1, 0, 5⟩] ⟨1, 0, 9⟩).length = 1
#guard Satellite.select [3, 4] (fun t => t = 4) (fun _ => false) none = some 4
#guard Satellite.select [3, 4] (fun _ => false) (fun t => t = 3) none = some 4
#guard Satellite.resume 10 (some 20) = none
#guard Coverage.t3452Value 1 100 5400 0 true = 100
#guard Coverage.t3452Value 2 100 5400 0 true = 1800
#guard Coverage.stopsOffset .paging
#guard Disaster.onSelected none 3 = .attachNow
#guard Disaster.registrationFor true = .tau true

end FiveGLean.TS24301
