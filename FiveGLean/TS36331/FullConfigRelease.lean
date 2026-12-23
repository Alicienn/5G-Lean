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
  deriving Repr, DecidableEq

/-- The default configurations of an SRB; with EPC an NR PDCP entity is replaced,
with 5GC the default PDCP configuration applies. -/
@[req "REQ-36331-5.3.5.8-024" "REQ-36331-5.3.5.8-025" "REQ-36331-5.3.5.8-026"
  "REQ-36331-5.3.5.8-027"]
def srb (epc nrPdcp : Bool) : List Step :=
  [.rlcDefault, .logicalChannelDefault] ++
  (if nrPdcp && epc then [.replaceNrPdcp, .associateRlc]
    else if epc then [] else [.pdcpDefault])

def releaseDrb : List Step := [.releaseAnyPdcp, .releaseRlc, .releaseDtch, .releaseDrbIdentity]

/-- In 5GC the release goes by PDU session, except for NB-IoT. -/
@[req "REQ-36331-5.3.5.8-037" "REQ-36331-5.3.5.8-038" "REQ-36331-5.3.5.8-039"
  "REQ-36331-5.3.5.8-040"]
def releaseSessions (nbIot : Bool) (sessions : List (List Nat)) : List Step :=
  if nbIot then []
  else sessions.flatMap fun drbs => .releaseSdap :: drbs.flatMap fun _ => releaseDrb

end FiveGLean.TS36331.FullConfigRelease
