/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.5.4: further steps of a handover

The steps before and after the radio configuration that are not covered by
`MobilityExecution.lean`.
-/

namespace FiveGLean.TS36331.HandoverSteps

inductive Step
  | removeConditional
  | clearRlfReport
  | accessBarringAlleviation
  | synchronise
  | acquireMib
  | waitSourceStop
  | applyCrnti (newUeIdentity : Nat)
  | applyCommon
  | rachSkip
  | reportTimingAdvance
  | additionalFields
  | radioResource
  | deriveRrcInt
  | deriveRrcEncUpEnc
  | forwardNas
  | mrDcRelease
  | keyUpdate
  | nrReconfiguration
  | radioBearer1
  | radioBearer2
  | applyUpIntegrity
  | scellAddMod
  | scellGroupAddMod
  | sib1
  | sib31
  | measConfig
  | otherConfig
  | sidelink
  | wlanOffload
  | wlanSteering
  | lwa
  | lwip
  | v2x
  | end_
  deriving Repr, DecidableEq

private def when_ (b : Bool) (s : List Step) : List Step := if b then s else []

@[req "REQ-36331-5.3.5.4-005" "REQ-36331-5.3.5.4-014"]
def start (conditional daps t316 t309 : Bool) : List Step :=
  when_ conditional [.removeConditional] ++ when_ (!daps && t316) [.clearRlfReport] ++
  when_ t309 [.accessBarringAlleviation]

@[req "REQ-36331-5.3.5.4-015" "REQ-36331-5.3.5.4-018" "REQ-36331-5.3.5.4-019"]
def access (blOrCe sameSfnIndication makeBeforeBreak : Bool) : List Step :=
  [.synchronise] ++ when_ (blOrCe && !sameSfnIndication) [.acquireMib] ++
  when_ makeBeforeBreak [.waitSourceStop]

@[req "REQ-36331-5.3.5.4-035" "REQ-36331-5.3.5.4-037" "REQ-36331-5.3.5.4-038"
  "REQ-36331-5.3.5.4-039"]
def lowerLayers (newUeIdentity : Nat) (rachSkip supportsTaReport taReportIncluded : Bool) :
    List Step :=
  [.applyCrnti newUeIdentity, .applyCommon] ++ when_ rachSkip [.rachSkip] ++
  when_ (supportsTaReport && taReportIncluded) [.reportTimingAdvance]

@[req "REQ-36331-5.3.5.4-040" "REQ-36331-5.3.5.4-044" "REQ-36331-5.3.5.4-054"]
def configure (dedicated nasContainer : Bool) : List Step :=
  [.additionalFields] ++ when_ dedicated [.radioResource] ++ when_ nasContainer [.forwardNas]

@[req "REQ-36331-5.3.5.4-051" "REQ-36331-5.3.5.4-053" "REQ-36331-5.3.5.4-067"]
def keys (securityConfigHo securityAlgorithmConfig relayNode : Bool) : List Step :=
  when_ (securityConfigHo && !securityAlgorithmConfig) [.deriveRrcInt, .deriveRrcEncUpEnc] ++
  when_ relayNode [.applyUpIntegrity]

@[req "REQ-36331-5.3.5.4-062" "REQ-36331-5.3.5.4-063" "REQ-36331-5.3.5.4-064"
  "REQ-36331-5.3.5.4-065"]
def nr (nrConfigRelease endcReleaseAndAdd skCounter nrConfig bearer1 : Bool) : List Step :=
  when_ (nrConfigRelease || endcReleaseAndAdd) [.mrDcRelease] ++ when_ skCounter [.keyUpdate] ++
  when_ nrConfig [.nrReconfiguration] ++ when_ bearer1 [.radioBearer1]

@[req "REQ-36331-5.3.5.4-066" "REQ-36331-5.3.5.4-068" "REQ-36331-5.3.5.4-069"
  "REQ-36331-5.3.5.4-070"]
def cellsAndSib (bearer2 scells groups sib1 : Bool) : List Step :=
  when_ bearer2 [.radioBearer2] ++ when_ scells [.scellAddMod] ++
  when_ groups [.scellGroupAddMod] ++ when_ sib1 [.sib1]

@[req "REQ-36331-5.3.5.4-071" "REQ-36331-5.3.5.4-073" "REQ-36331-5.3.5.4-076"
  "REQ-36331-5.3.5.4-077"]
def configurations (sib31 meas other slDiscConfig slCommConfig : Bool) : List Step :=
  when_ sib31 [.sib31] ++ when_ meas [.measConfig] ++ when_ other [.otherConfig] ++
  when_ (slDiscConfig || slCommConfig) [.sidelink]

@[req "REQ-36331-5.3.5.4-078" "REQ-36331-5.3.5.4-081" "REQ-36331-5.3.5.4-082"
  "REQ-36331-5.3.5.4-083"]
def offload (wlan rclwi lwa lwip : Bool) : List Step :=
  when_ wlan [.wlanOffload] ++ when_ rclwi [.wlanSteering] ++ when_ lwa [.lwa] ++
  when_ lwip [.lwip]

@[req "REQ-36331-5.3.5.4-084"]
def finish (slV2xConfig mobilityControlInfoV2x : Bool) : List Step :=
  when_ (slV2xConfig || mobilityControlInfoV2x) [.v2x] ++ [.end_]

theorem finish_ends (a b : Bool) : (finish a b).getLast? = some .end_ := by
  cases a <;> cases b <;> rfl

end FiveGLean.TS36331.HandoverSteps
