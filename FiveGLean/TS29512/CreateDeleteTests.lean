/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.CreateSmf
import FiveGLean.TS29512.Delete

/-! Executable checks of SM Policy Association establishment and termination. -/

namespace FiveGLean.TS29512

private def cfg : PcfConfig :=
  { apiRoot := "https://pcf"
    knownUser := fun u => u == "imsi-1"
    authorize := fun c => if c.dnn == some "banned" then .deniedByPolicy else .authorized {} }

private def smf : SmfSessionInfo :=
  { supi := some "imsi-1", pduSessionId := some 5, dnn := some "internet",
    notificationUri := "https://smf/n" }

private def ctx : SmPolicyContextData := buildContext [] smf

private def first := pcfCreate cfg [] {} (some 10) ctx

#guard first.2 == .created "https://pcf/npcf-smpolicycontrol/v1/sm-policies/0" {}
#guard (pcfCreate cfg [] first.1 (some 9) ctx).2 == .error .lateOverlappingRequest
#guard (pcfCreate cfg [] first.1 (some 11) ctx).2.status == 201
#guard (pcfCreate cfg [] first.1 none ctx).1.resources.length == 1
#guard (pcfCreate cfg [] {} none { ctx with supi := some "imsi-2" }).2.status == 400
#guard (pcfCreate cfg [] {} none { ctx with dnn := some "banned" }).2
  == .error .policyContextDenied
#guard (pcfDelete [] none first.1 0).2 == .noContent
#guard (pcfDelete [] none first.1 0).1.resources == []
#guard (pcfDelete [] none first.1 7).2 == .notFound
#guard (pcfDelete ["ES3XX"] (some "u") first.1 0).2 == .redirect "u"

#guard smfOnCreateSmContext true true true [] none smf {} none == none
#guard (smfOnCreateSmContext false true true [] none smf {} (some 3)).map (·.header)
  == some (some 3)
#guard signalledBurstVolume true true 5000 == (none, some 5000)
#guard signalledBurstVolume true false 5000 == (some 4095, none)
#guard smfAccNetChId true none (2 ^ 32) == none

#guard authorizeSessAmbr { ambr := id, qos := id } (some ⟨10, 20⟩) ⟨50, 15⟩ == ⟨10, 15⟩

end FiveGLean.TS29512
