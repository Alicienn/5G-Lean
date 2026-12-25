/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29500.IndirectAuth
import FiveGLean.TS29500.ScpRouting

/-!
# Executable tests for TS 29.500 clause 6.10
-/

namespace FiveGLean.TS29500

private def amf : ProducerProfile :=
  { instanceId := "a1", nfType := "AMF", services := ["namf-comm"], apiMajors := [1] }

#guard match forwardDepth (some 0) 5 with | .error (502, "MAX_SCP_HOPS_REACHED") => true | _ => false
#guard match forwardDepth (some 3) 5 with | .ok 2 => true | _ => false
#guard forwardVia true "scp1" ["SCP-scp1"] = .reject 400 "MSG_LOOP_DETECTED"
#guard forwardVia true "scp1.a.com" ["HTTP/2.0 SCP-SCP1.a.com"] = .reject 400 "MSG_LOOP_DETECTED"
#guard forwardVia true "scp1" ["2.0 SCP-scp2"] =
  .forward none ["2.0 SCP-scp2", "SCP-scp1"]
#guard selectProducer { factors := { targetNfType := some "AMF" }, apiMajor := 2 } [amf] =
  .error 400 "INVALID_API" [1]
#guard selectProducer { factors := { targetNfType := some "AMF" } } [amf] = .selected amf
#guard selectProducer { factors := { targetNfType := some "AMF" } } [{ amf with reachable := false }]
  = .error 504 "TARGET_NF_NOT_REACHABLE" []
#guard (scpError "scp1" (.nrfError 503 none)).status = 502
#guard callbackHeader "Namf_Communication_N1MessageNotify" 1 = "Namf_Communication_N1MessageNotify"
#guard indirectCallbackOk "Op" 2 [("3gpp-Sbi-Callback", "Op; apiversion=2")]
#guard !indirectCallbackOk "Op" 2 [("3gpp-Sbi-Callback", "Op")]
#guard !indirectCallbackOk "Op" 1 []
#guard interPlmnIdentityHeadersOk true true "s" "t"
  [("3gpp-Sbi-Discovery-target-snpn", "t"), ("3gpp-Sbi-Discovery-requester-snpn-list", "s")]
#guard !interPlmnIdentityHeadersOk false false "s" "t"
  [("3gpp-Sbi-Discovery-target-plmn-list", "t")]
#guard resolveLocation true "https://a.b/x/v1/ues" "42" = "https://a.b/x/v1/42"
#guard resolveLocation true "https://a.b/x/v1/ues" "../v2/./ues/42" = "https://a.b/x/v2/ues/42"
#guard resolveLocation true "https://a.b/x/v1/ues" "/y/.." = "https://a.b/"
#guard resolveLocation false "https://a.b/x/v1/ues" "42" = "42"
#guard reselectionMayUse false false .bindingInformation
#guard !reselectionMayUse true false .bindingInformation
#guard resourceRetryScope true { status := 500, cause := some "INSUFFICIENT_RESOURCES" }
  = some .otherPath
#guard resourceRetryScope false { status := 404 } = none
#guard scpOnRedirect "https://a.b/x/v1/ues?q=1" "https://c.d/x/v1/ues" true
#guard !scpOnRedirect "https://a.b/x/v1/ues" "https://c.d/x/v2/ues" true
#guard seppRedirect true false { scheme := .https, host := "s" } "l" = none
#guard onChallenge .fromConsumer false = .forwardToConsumer

private def plmnA : PlmnId := { mcc := "001", mnc := "01" }
private def plmnB : PlmnId := { mcc := "001", mnc := "02" }
private def smfAddress : ServiceAddress := { fqdn := some "smf", ip := some "10.0.0.1" }
private def smfNames : InterPlmnNames := { service := "smf.b", callback := "cb", linkRelation := "l" }

#guard requestAuthority plmnA plmnA smfAddress smfNames false (some 80) .targetService =
  some ⟨.fqdn "smf" none, some 80⟩
#guard requestAuthority plmnA plmnB smfAddress smfNames false none .targetService =
  some ⟨.fqdn "smf.b" (some plmnB), none⟩

-- on an existing resource context the discovery headers are needed for authorization
#guard !contextRequestOk true { factors := {}, requestedService := "namf-comm" }
#guard contextRequestOk false { factors := {}, requestedService := "namf-comm" }

end FiveGLean.TS29500
