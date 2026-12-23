/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.7.2: the remaining re-establishment initiation steps

Suspending the bearers, releasing the dual connectivity cells, the default
configurations and the release of a DAPS source.
-/

namespace FiveGLean.TS36331.ReestablishmentSteps

inductive Step
  | suspendRbs
  | resetMac
  | releaseScells
  | releaseScellGroups
  | physicalDefault
  | spsDefault
  | releaseRnSubframe
  | releaseLwa
  | releaseLwip
  | releasePur
  | discardPur
  | releaseSourceMac
  | reestablishSourceRlc
  | releaseSourceRlc
  | releaseDaps
  | releaseSourcePdcp
  | releaseSourceSrbRlc
  | releaseSourcePhysical
  deriving Repr, DecidableEq

private def when_ (b : Bool) (s : List Step) : List Step := if b then s else []

@[req "REQ-36331-5.3.7.2-012" "REQ-36331-5.3.7.2-013" "REQ-36331-5.3.7.2-014"
  "REQ-36331-5.3.7.2-015"]
def suspend (scells groups : Bool) : List Step :=
  [.suspendRbs, .resetMac] ++ when_ scells [.releaseScells] ++
  when_ groups [.releaseScellGroups]

/-- The semi-persistent scheduling default is not applied by NB-IoT. -/
@[req "REQ-36331-5.3.7.2-016" "REQ-36331-5.3.7.2-017"]
def defaults (nbIot : Bool) : List Step := .physicalDefault :: when_ (!nbIot) [.spsDefault]

@[req "REQ-36331-5.3.7.2-031" "REQ-36331-5.3.7.2-032" "REQ-36331-5.3.7.2-033"]
def releases (rn lwa lwip : Bool) : List Step :=
  when_ rn [.releaseRnSubframe] ++ when_ lwa [.releaseLwa] ++ when_ lwip [.releaseLwip]

@[req "REQ-36331-5.3.7.2-038" "REQ-36331-5.3.7.2-039"]
def purReleases (stored : Bool) : List Step := when_ stored [.releasePur, .discardPur]

@[req "REQ-36331-5.3.7.2-040" "REQ-36331-5.3.7.2-041" "REQ-36331-5.3.7.2-042"
  "REQ-36331-5.3.7.2-043"]
def dapsBearer : List Step := [.releaseSourceMac, .reestablishSourceRlc, .releaseSourceRlc,
  .releaseDaps]

@[req "REQ-36331-5.3.7.2-044" "REQ-36331-5.3.7.2-045" "REQ-36331-5.3.7.2-046"]
def dapsSrb : List Step := [.releaseSourcePdcp, .releaseSourceSrbRlc, .releaseSourcePhysical]

@[req "REQ-36331-5.3.7.2-002"]
def initiate (scells groups nbIot rn lwa lwip pur : Bool) : List Step :=
  suspend scells groups ++ defaults nbIot ++ releases rn lwa lwip ++ purReleases pur

theorem nbiot_no_sps (s g r a b p : Bool) : .spsDefault ∉ initiate s g true r a b p := by
  cases s <;> cases g <;> cases r <;> cases a <;> cases b <;> cases p <;> decide

end FiveGLean.TS36331.ReestablishmentSteps
