/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23273.Positioning
import FiveGLean.TS37355.Session

/-!
# LPP inside the location procedure of TS 23.273

A downlink positioning step of TS 23.273 clause 6.11.1 (`DownlinkPositioning`) is carried by LPP
requests. `requests_initial` shows that the first step of the stage 2 procedure gives exactly the
requests of the LPP exchange `Session.plan`, and `every_step_closed` that the target ends each
transaction a step opens.

Assistance data pushed by the server is not a request and opens no transaction here.
-/

namespace FiveGLean.TS37355.Location

open FiveGLean.TS23273.Positioning FiveGLean.TS37355.Procedures FiveGLean.TS37355.Session

/-- The LPP requests carried by one downlink positioning step, for the methods the server
wants. -/
def requests (d : DownlinkPositioning) (wanted : List Method) : List Request :=
  (if d.queryCapabilities then [.capabilities ⟨⟨.locationServer, 0⟩, some wanted⟩] else []) ++
    (if d.requestLocation then [.location ⟨.locationServer, 1⟩ wanted] else [])

/-- The first step of TS 23.273 is the plan of the LPP exchange: the capability query is sent
exactly when the AMF did not give the capabilities. -/
theorem requests_initial (fromAmf : Option String) (wanted : List Method) :
    requests (initialDownlink fromAmf) wanted = plan (fromAmf.map fun _ => wanted) wanted := by
  cases fromAmf <;> rfl

/-- Whatever a step asks and the target supports, each transaction it opens is ended by an
answer carrying the same identifier. -/
theorem every_step_closed (d : DownlinkPositioning) (supported available wanted : List Method) :
    ∀ r ∈ requests d wanted,
      ∃ m ∈ (requests d wanted).flatMap (answer supported available),
        m.transaction = r.transaction ∧ m.endTransaction = true := by
  intro r hr
  obtain ⟨m, hm, ht, he⟩ := answer_closes supported available r
  exact ⟨m, List.mem_flatMap.2 ⟨r, hr, by simp [hm]⟩, ht, he⟩

/-- A step that asks nothing opens no LPP transaction. -/
theorem assistance_only (wanted : List Method) :
    requests { assistanceData := true } wanted = [] := rfl

end FiveGLean.TS37355.Location
