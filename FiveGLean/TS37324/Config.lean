/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS37324.Pdu

/-!
# SDAP configuration (what RRC provides)

TS 37.324 does not define the configuration IEs; RRC (TS 38.331) provides them
to the SDAP entity. This module models them as plain structures that the RRC
formalization will fill later. The field names follow the RRC `SDAP-Config` IE:
`defaultDRB`, `sdap-HeaderUL`, `sdap-HeaderDL`, `mappedQoS-FlowsToAdd`,
`mappedQoS-FlowsToRelease`.

For NR sidelink communication the same structure describes an SL-DRB: the
mapped flows are PC5 QoS flows and `headerUL` tells whether the SL SDAP data
PDU has a header (see `Entity.lean`).
-/

namespace FiveGLean.TS37324

/-- Identity of a DRB (or SL-DRB), as configured by RRC. -/
abbrev DrbId := Nat

/-- The SDAP configuration of one DRB of a PDU session (RRC `SDAP-Config`). -/
structure SdapConfig where
  /-- The DRB this configuration is for. -/
  drb : DrbId
  /-- `defaultDRB`: this is the default DRB of the PDU session. -/
  defaultDRB : Bool
  /-- `sdap-HeaderDL` present: DL SDAP data PDUs of this DRB carry a header. -/
  headerDL : Bool
  /-- `sdap-HeaderUL` present: UL SDAP data PDUs of this DRB carry a header. -/
  headerUL : Bool
  /-- `mappedQoS-FlowsToAdd`: UL QoS flow to DRB mapping rules to configure. -/
  mappedQoSFlowsToAdd : List QFI
  /-- `mappedQoS-FlowsToRelease`: UL mapping rules to release. -/
  mappedQoSFlowsToRelease : List QFI
  deriving DecidableEq, Repr

/-- What the SDAP entity remembers about a configured DRB. -/
structure DrbInfo where
  /-- DRB identity. -/
  drb : DrbId
  /-- DL header present. -/
  headerDL : Bool
  /-- UL header present. -/
  headerUL : Bool
  deriving DecidableEq, Repr

/-- The part of an `SdapConfig` kept per DRB. -/
def SdapConfig.info (c : SdapConfig) : DrbInfo := ⟨c.drb, c.headerDL, c.headerUL⟩

end FiveGLean.TS37324
