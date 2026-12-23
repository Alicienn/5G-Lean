/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.5.8: releases of a full configuration

The default configurations applied, the PDCP handling of each SRB and the
release of the DRBs, in EPC and in 5GC.
-/

namespace FiveGLean.TS36331.FullConfigRelease

inductive Step
  | physicalDefault
  | spsDefault
  | macDefault
  | specified
  | rlcDefault
  | logicalChannelDefault
  | replaceNrPdcp
  | associateRlc
  | pdcpDefault
  | releaseRlc
  | releaseDcch
  | releasePdcp
  | releaseAnyPdcp
  | releaseDtch
  | releaseDrbIdentity
  | releaseSdap
  | indicateUpRelease
  deriving Repr, DecidableEq

@[req "REQ-36331-5.3.5.8-020" "REQ-36331-5.3.5.8-021" "REQ-36331-5.3.5.8-022"
  "REQ-36331-5.3.5.8-023"]
def common : List Step := [.physicalDefault, .spsDefault, .macDefault, .specified]

@[req "REQ-36331-5.3.5.8-024" "REQ-36331-5.3.5.8-025" "REQ-36331-5.3.5.8-026"
  "REQ-36331-5.3.5.8-027"]
def srb (nrPdcp : Bool) : List Step :=
  [.rlcDefault, .logicalChannelDefault] ++
  (if nrPdcp then [.replaceNrPdcp, .associateRlc] else []) ++ [.pdcpDefault]

/-- The default values of the SRB are the specified ones. -/
@[req "REQ-36331-5.3.5.8-028"]
theorem srb_pdcp_default (n : Bool) : (srb n).getLast? = some .pdcpDefault := by
  cases n <;> rfl

@[req "REQ-36331-5.3.5.8-029" "REQ-36331-5.3.5.8-030" "REQ-36331-5.3.5.8-031"]
def releaseSrb : List Step := [.releaseRlc, .releaseDcch, .releasePdcp]

@[req "REQ-36331-5.3.5.8-032" "REQ-36331-5.3.5.8-033" "REQ-36331-5.3.5.8-034"
  "REQ-36331-5.3.5.8-035"]
def releaseDrb : List Step := [.releaseAnyPdcp, .releaseRlc, .releaseDtch, .releaseDrbIdentity]

/-- In 5GC the release goes by PDU session. -/
@[req "REQ-36331-5.3.5.8-037" "REQ-36331-5.3.5.8-038" "REQ-36331-5.3.5.8-039"
  "REQ-36331-5.3.5.8-040"]
def releaseSession (drbs : List Nat) : List Step :=
  .releaseSdap :: (drbs.flatMap fun _ => releaseDrb) ++ [.indicateUpRelease]

@[req "REQ-36331-5.3.5.8-041" "REQ-36331-5.3.5.8-042" "REQ-36331-5.3.5.8-043"]
theorem session_indicates (d : List Nat) : .indicateUpRelease ∈ releaseSession d := by
  simp [releaseSession]

/-- A DRB of a PDU session, released on its own. -/
@[req "REQ-36331-5.3.5.8-044" "REQ-36331-5.3.5.8-045" "REQ-36331-5.3.5.8-046"
  "REQ-36331-5.3.5.8-047"]
def releaseSessionDrb : List Step := releaseDrb

@[req "REQ-36331-5.3.5.8-048"]
theorem session_drb_releases_identity : .releaseDrbIdentity ∈ releaseSessionDrb := by decide

end FiveGLean.TS36331.FullConfigRelease
