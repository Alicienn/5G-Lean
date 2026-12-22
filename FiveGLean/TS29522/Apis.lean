/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/

import FiveGLean.TS29522.Api04
import FiveGLean.TS29522.Api05
import FiveGLean.TS29522.Api06
import FiveGLean.TS29522.Api07
import FiveGLean.TS29522.Api08
import FiveGLean.TS29522.Api09
import FiveGLean.TS29522.Api10
import FiveGLean.TS29522.Api11
import FiveGLean.TS29522.Api12
import FiveGLean.TS29522.Api13
import FiveGLean.TS29522.Api14
import FiveGLean.TS29522.Api15
import FiveGLean.TS29522.Api16
import FiveGLean.TS29522.Api17
import FiveGLean.TS29522.Api18
import FiveGLean.TS29522.Api19
import FiveGLean.TS29522.Api20
import FiveGLean.TS29522.Api21
import FiveGLean.TS29522.Api22
import FiveGLean.TS29522.Api23
import FiveGLean.TS29522.Api24
import FiveGLean.TS29522.Api25
import FiveGLean.TS29522.Api26
import FiveGLean.TS29522.Api27
import FiveGLean.TS29522.Api28
import FiveGLean.TS29522.Api29
import FiveGLean.TS29522.Api30
import FiveGLean.TS29522.Api31
import FiveGLean.TS29522.Api32
import FiveGLean.TS29522.Api33
import FiveGLean.TS29522.Api34
import FiveGLean.TS29522.Api35
import FiveGLean.TS29522.Api36
import FiveGLean.TS29522.Api37
import FiveGLean.TS29522.Api38
import FiveGLean.TS29522.Api39
import FiveGLean.TS29522.Api40
import FiveGLean.TS29522.Api42
import FiveGLean.TS29522.Api43
import FiveGLean.TS29522.Api44
import FiveGLean.TS29522.Api45
import FiveGLean.TS29522.Api46
import FiveGLean.TS29522.Api47
import FiveGLean.TS29522.Api48

/-!
# TS 29.522: the northbound APIs
-/

namespace FiveGLean.TS29522

/-- Every API of clause 5. -/
def apis : List Api :=
  [Api4.api, Api5.api, Api6.api, Api7.api, Api8.api, Api9.api, Api10.api, Api11.api, Api12.api, Api13.api, Api14.api, Api15.api, Api16.api, Api17.api, Api18.api, Api19.api, Api20.api, Api21.api, Api22.api, Api23.api, Api24.api, Api25.api, Api26.api, Api27.api, Api28.api, Api29.api, Api30.api, Api31.api, Api32.api, Api33.api, Api34.api, Api35.api, Api36.api, Api37.api, Api38.api, Api39.api, Api40.api, Api42.api, Api43.api, Api44.api, Api45.api, Api46.api, Api47.api, Api48.api]

/-- The API names differ, so the first path segment identifies the API of a request. -/
theorem apiNames_nodup : (apis.map (·.name)).Nodup := by decide

end FiveGLean.TS29522
