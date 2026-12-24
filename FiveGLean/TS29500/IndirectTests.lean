/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.IndirectAuth

/-!
# Executable tests for TS 29.500 clause 6.10
-/

namespace FiveGLean.TS29500

private def amf : ProducerProfile :=
  { instanceId := "a1", nfType := "AMF", services := ["namf-comm"], apiMajors := [1] }

#guard match forwardDepth (some 0) 5 with | .error (502, "MAX_SCP_HOPS_REACHED") => true | _ => false
#guard match forwardDepth (some 3) 5 with | .ok 2 => true | _ => false
#guard forwardVia true "scp1" ["SCP-scp1"] = .reject 400 "MSG_LOOP_DETECTED"
#guard selectProducer { factors := { targetNfType := some "AMF" }, apiMajor := 2 } [amf] =
  .error 400 "INVALID_API" [1]
#guard selectProducer { factors := { targetNfType := some "AMF" } } [amf] = .selected amf
#guard selectProducer { factors := { targetNfType := some "AMF" } } [{ amf with reachable := false }]
  = .error 504 "TARGET_NF_NOT_REACHABLE" []
#guard (scpError "scp1" (.nrfError 503 none)).status = 502
#guard callbackHeader "Namf_Communication_N1MessageNotify" 1 = "Namf_Communication_N1MessageNotify"
#guard onChallenge .fromConsumer false = .forwardToConsumer

end FiveGLean.TS29500
