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
def suspend (condReconf : Bool) (scells groups : Bool) : List Step :=
  when_ (!condReconf) ([.suspendRbs, .resetMac] ++ when_ scells [.releaseScells] ++
  when_ groups [.releaseScellGroups])

/-- The semi-persistent scheduling default is not applied by NB-IoT. -/
@[req "REQ-36331-5.3.7.2-016" "REQ-36331-5.3.7.2-017"]
def defaults (condReconf : Bool) (nbIot : Bool) : List Step :=
  when_ (!condReconf) (.physicalDefault :: when_ (!nbIot) [.spsDefault])

@[req "REQ-36331-5.3.7.2-031" "REQ-36331-5.3.7.2-032" "REQ-36331-5.3.7.2-033"]
def releases (condReconf : Bool) (rn lwa lwip : Bool) : List Step :=
  when_ (!condReconf) (when_ rn [.releaseRnSubframe] ++ when_ lwa [.releaseLwa] ++ when_ lwip [.releaseLwip])

@[req "REQ-36331-5.3.7.2-038" "REQ-36331-5.3.7.2-039"]
def purReleases (condReconf stored otherCell : Bool) : List Step :=
  when_ (!condReconf) (when_ (stored && otherCell) [.releasePur, .discardPur])

def initiate (condReconf scells groups nbIot rn lwa lwip pur otherCell : Bool) : List Step :=
  suspend condReconf scells groups ++ defaults condReconf nbIot ++
  releases condReconf rn lwa lwip ++ purReleases condReconf pur otherCell

theorem nbiot_no_sps (c s g r a b p o : Bool) :
    Step.spsDefault ∉ initiate c s g true r a b p o := by
  cases c <;> cases s <;> cases g <;> cases r <;> cases a <;> cases b <;> cases p <;> cases o <;>
    decide

/-- Re-establishment is only initiated with AS security, or by an NB-IoT UE
that supports it for the control plane CIoT optimisation. -/
@[req "REQ-36331-5.3.7.2-001"]
def mayInitiate (securityActivated nbIotCpReestablishment : Bool) : Bool :=
  securityActivated || nbIotCpReestablishment

end FiveGLean.TS36331.ReestablishmentSteps
