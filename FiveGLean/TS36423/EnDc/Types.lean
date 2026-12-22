/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33501.AlgSelection

/-!
# EN-DC over X2: the parts of the X2AP information elements that the procedures read

TS 36.423 clause 8.7. The MeNB is the LTE eNB that holds the RRC connection and the en-gNB
is the NR node that provides the secondary cell group. Only the information elements that a
behaviour of clause 8.7 depends on are kept. Transport layer addresses, TEIDs, containers and
other opaque values are natural numbers.
-/

namespace FiveGLean.TS36423.EnDc

open FiveGLean.TS33501 (AlgId)

/-- `E-RAB-ID ::= INTEGER (0..15, ...)`, root values. -/
abbrev ErabId := Fin 16

/-- A GTP tunnel endpoint (transport layer address and TEID), opaque. -/
abbrev Tunnel := Nat

/-- The `EN-DC Resource Configuration` IE: where the PDCP entity of the bearer is and which
radio resources it uses. -/
structure ResourceConfig where
  pdcpAtSgNB : Bool
  mcgResources : Bool
  scgResources : Bool
  deriving DecidableEq, Repr

/-- The `Integrity Protection Indication` IE of the `Security Indication`. -/
inductive Integrity where
  | required
  | preferred
  | notNeeded
  deriving DecidableEq, Repr

/-- The cause values of the `Cause` IE that the model uses (names of `CauseRadioNetwork`
and `CauseProtocol`). -/
inductive Cause where
  | multipleErabIdInstances
  | invalidQosCombination
  | upIntegrityProtectionNotPossible
  | noRadioResourcesAvailable
  | notSupportedQciValue
  | encryptionAndOrIntegrityProtectionAlgorithmsNotSupported
  | unknownPairOfUeX2apId
  | tDcPrepExpiry
  | tDcOverallExpiry
  | procedureCancelled
  | messageNotCompatibleWithReceiverState
  | unspecified
  deriving DecidableEq, Repr

/-- The NR UE security capabilities: the 128-NEA1 to NEA3 and 128-NIA1 to NIA3 bits that are
set, as algorithm identities 1 to 3. NEA0 has no bit because every UE supports it. -/
structure NrSecurityCapabilities where
  encryption : List AlgId
  integrity : List AlgId
  deriving DecidableEq, Repr

/-- An E-RAB of `E-RABs To Be Added List`. -/
structure ErabToAdd where
  id : ErabId
  config : ResourceConfig
  /-- The QCI is a GBR one (TS 23.203). -/
  gbrQci : Bool := false
  /-- `GBR QoS Information` is present. -/
  gbrInfo : Bool := false
  security : Option Integrity := none
  /-- `Bearer Type` is "non IP". -/
  nonIp : Bool := false
  /-- `Ethernet Type` is "True". -/
  ethernet : Bool := false
  /-- `DL Forwarding` is included (the MeNB proposes downlink data forwarding). -/
  dlForwarding : Bool := false
  /-- `S1 UL GTP Tunnel Endpoint` (PDCP at the en-gNB). -/
  s1UlTunnel : Option Tunnel := none
  /-- `MeNB DL GTP Tunnel Endpoint at MCG` (PDCP at the en-gNB, MCG resources). -/
  meNbDlAtMcg : Option Tunnel := none
  /-- `Secondary MeNB UL GTP Tunnel Endpoint at PDCP` with `Duplication Activation`
  (PDCP at the MeNB). -/
  secondaryMeNbUl : Option Tunnel := none
  /-- `RLC Mode` the MeNB used when it hosted the bearer. -/
  rlcModeAtMeNB : Option Bool := none
  deriving DecidableEq, Repr

/-- An item of `E-RABs Admitted To Be Added List`. -/
structure ErabAdmitted where
  id : ErabId
  /-- The `EN-DC Resource Configuration`. -/
  config : ResourceConfig
  /-- `Integrity Protection result`: `some true` when user plane integrity protection is
  performed. `none` when the request had no preference to report. -/
  integrityResult : Option Bool := none
  /-- Whether user plane integrity protection is performed (not an IE). -/
  integrityPerformed : Bool := false
  /-- Whether IP header compression is applied (not an IE). -/
  ipHeaderCompression : Bool := true
  /-- Header compression takes the Ethernet PDU type into account (not an IE). -/
  ethernetHeaderCompression : Bool := false
  dlForwardingTunnel : Option Tunnel := none
  ulForwardingTunnel : Option Tunnel := none
  /-- `SgNB UL GTP Tunnel Endpoint at PDCP`. -/
  sgNbUlAtPdcp : Option Tunnel := none
  /-- `S1 DL GTP Tunnel Endpoint at the SgNB`. -/
  s1DlAtSgNB : Option Tunnel := none
  /-- `RLC Mode` of the en-gNB. -/
  rlcMode : Option Bool := none
  pdcpSnLength : Option Nat := none
  /-- `Secondary SgNB DL GTP Tunnel Endpoint at SCG` and `LCID`. -/
  secondarySgNbDl : Option (Tunnel × Nat) := none
  /-- `QoS Mapping Information` of the GTP tunnel endpoint, for the DSCP and flow label of
  downlink packets sent by the MeNB. -/
  qosMapping : Option Nat := none
  /-- UL S1-U address the en-gNB uses (not an IE). -/
  usedS1Ul : Option Tunnel := none
  /-- DL X2-U address the en-gNB uses for DL PDCP PDUs (not an IE). -/
  usedDlX2U : Option Tunnel := none
  deriving DecidableEq, Repr

/-- The `SgNB Resource Coordination Information`: the UL and DL coordination information and
the coordination assistance information. -/
structure SnCoordination where
  ul : Option Nat := none
  dl : Option Nat := none
  assistance : Option Nat := none
  deriving DecidableEq, Repr

/-- An item of `E-RABs Not Admitted List`. -/
structure ErabNotAdmitted where
  id : ErabId
  cause : Cause
  deriving DecidableEq, Repr

end FiveGLean.TS36423.EnDc
