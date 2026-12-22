/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.502 clause 6.1.8: feature negotiation

The features of the Nsmf_PDUSession service, their numbers, the `supportedFeatures` bit mask
(TS 29.571: feature `n` is bit `n - 1`) and the behaviour each negotiated feature conditions.
-/

namespace FiveGLean.TS29502.Features

open FiveGLean.Spec

/-- The features, in the order of their numbers. -/
inductive Feature where
  | ciot | mapdu | dtssa | carpt | ctxtr | vqos | hofail | es3xx | dce2er | aasn | enedge
  | scpbu | enpn | spae | v5gsat | upipe | biumr | acscr | psetr | dlset | n9fsc | dtssaExt1
  | v5gsatb | hrSbo | n3gps | nsrp | upcsmt | pser | scid | pdush | emeci | uepsm | sar | qme
  | nlirn16 | ismfLom | n1n2bger | subdmig | amfResynched | v5gsatAccess | avabit
  deriving DecidableEq, Repr

namespace Feature

/-- The feature number. -/
def number : Feature → Nat
  | .ciot => 1
  | .mapdu => 2
  | .dtssa => 3
  | .carpt => 4
  | .ctxtr => 5
  | .vqos => 6
  | .hofail => 7
  | .es3xx => 8
  | .dce2er => 9
  | .aasn => 10
  | .enedge => 11
  | .scpbu => 12
  | .enpn => 13
  | .spae => 14
  | .v5gsat => 15
  | .upipe => 16
  | .biumr => 17
  | .acscr => 18
  | .psetr => 19
  | .dlset => 20
  | .n9fsc => 21
  | .dtssaExt1 => 22
  | .v5gsatb => 23
  | .hrSbo => 24
  | .n3gps => 25
  | .nsrp => 26
  | .upcsmt => 27
  | .pser => 28
  | .scid => 29
  | .pdush => 30
  | .emeci => 31
  | .uepsm => 32
  | .sar => 33
  | .qme => 34
  | .nlirn16 => 35
  | .ismfLom => 36
  | .n1n2bger => 37
  | .subdmig => 38
  | .amfResynched => 39
  | .v5gsatAccess => 40
  | .avabit => 41

/-- The feature name of the table. -/
def name : Feature → String
  | .ciot => "CIOT"
  | .mapdu => "MAPDU"
  | .dtssa => "DTSSA"
  | .carpt => "CARPT"
  | .ctxtr => "CTXTR"
  | .vqos => "VQOS"
  | .hofail => "HOFAIL"
  | .es3xx => "ES3XX"
  | .dce2er => "DCE2ER"
  | .aasn => "AASN"
  | .enedge => "EnEDGE"
  | .scpbu => "SCPBU"
  | .enpn => "ENPN"
  | .spae => "SPAE"
  | .v5gsat => "5GSAT"
  | .upipe => "UPIPE"
  | .biumr => "BIUMR"
  | .acscr => "ACSCR"
  | .psetr => "PSETR"
  | .dlset => "DLSET"
  | .n9fsc => "N9FSC"
  | .dtssaExt1 => "DTSSA-Ext1"
  | .v5gsatb => "5GSATB"
  | .hrSbo => "HR-SBO"
  | .n3gps => "N3GPS"
  | .nsrp => "NSRP"
  | .upcsmt => "UPCSMT"
  | .pser => "PSER"
  | .scid => "SCID"
  | .pdush => "PDUSH"
  | .emeci => "EMECI"
  | .uepsm => "UEPSM"
  | .sar => "SAR"
  | .qme => "QME"
  | .nlirn16 => "NLIRN16"
  | .ismfLom => "ISMF-LOM"
  | .n1n2bger => "N1N2BGER"
  | .subdmig => "SUBDMIG"
  | .amfResynched => "AMF-RESYNCHED"
  | .v5gsatAccess => "5GSAT-ACCESS"
  | .avabit => "AVABIT"

/-- Features that the table marks mandatory. -/
def mandatory : Feature → Bool
  | .hofail | .es3xx | .aasn | .scid => true
  | _ => false

def all : List Feature :=
  [.ciot, .mapdu, .dtssa, .carpt, .ctxtr, .vqos, .hofail, .es3xx, .dce2er, .aasn, .enedge,
  .scpbu, .enpn, .spae, .v5gsat, .upipe, .biumr, .acscr, .psetr, .dlset, .n9fsc, .dtssaExt1,
  .v5gsatb, .hrSbo, .n3gps, .nsrp, .upcsmt, .pser, .scid, .pdush, .emeci, .uepsm, .sar, .qme,
  .nlirn16, .ismfLom, .n1n2bger, .subdmig, .amfResynched, .v5gsatAccess, .avabit]

theorem number_pos (f : Feature) : 0 < f.number := by cases f <;> decide

end Feature

/-- A `supportedFeatures` value as a bit mask. -/
abbrev Mask := Nat

def has (m : Mask) (f : Feature) : Bool := m.testBit (f.number - 1)

def maskOf (l : List Feature) : Mask := l.foldl (fun m f => m ||| 2 ^ (f.number - 1)) 0

/-- The features applicable to a resource: those both sides support. The consumer indicates its
own features in the POST request, again when the consumer changes, and the SMF returns the
result in the representation of the resource. -/
@[req "REQ-29502-6.1.8-001" "REQ-29502-6.1.8-002" "REQ-29502-6.1.8-003" "REQ-29502-6.1.8-004"]
def negotiate (consumer smf : Mask) : Mask := consumer &&& smf

theorem negotiate_has (c s : Mask) (f : Feature) :
    has (negotiate c s) f = (has c f && has s f) := by
  simp [has, negotiate, Nat.testBit_and]

/-- The SMF triggers a feature dependent procedure only if the consumer indicated support. -/
@[req "REQ-29502-6.1.8-010" "REQ-29502-6.1.8-012" "REQ-29502-6.1.8-015" "REQ-29502-6.1.8-017"]
def mayTrigger (consumer : Mask) (f : Feature) : Bool := has consumer f

/-- The SMF registers its support of CIOT and of ENPN in its NRF profile. -/
@[req "REQ-29502-6.1.8-005" "REQ-29502-6.1.8-018"]
def registeredInProfile (smf : Mask) (f : Feature) : Bool :=
  has smf f

/-- A session with Control Plane CIoT optimisation needs an SMF with CIOT; remote provisioning in
an onboarding network needs an SMF with ENPN. -/
@[req "REQ-29502-6.1.8-006" "REQ-29502-6.1.8-019"]
def selectable (smf : Mask) (cpCiot onboarding : Bool) : Bool :=
  (!cpCiot || has smf .ciot) && (!onboarding || has smf .enpn)

/-- An obligation that supporting a feature brings: the clauses to be supported. -/
structure Obligation where
  feature : Feature
  clauses : String
  deriving DecidableEq, Repr

@[req "REQ-29502-6.1.8-007"]
def mapduObligation : Obligation :=
  ⟨.mapdu, "TS 23.501 and TS 23.502, ATSSS"⟩

@[req "REQ-29502-6.1.8-008"]
def dtssaObligation : Obligation :=
  ⟨.dtssa, "TS 23.501 5.34, TS 23.502 4.23"⟩

@[req "REQ-29502-6.1.8-009"]
def carptObligation : Obligation :=
  ⟨.carpt, "TS 29.502 5.2.2.5.1, CN assisted RAN parameters"⟩

@[req "REQ-29502-6.1.8-011"]
def vqosObligation : Obligation :=
  ⟨.vqos, "VPLMN QoS"⟩

@[req "REQ-29502-6.1.8-013"]
def es3xxObligation : Obligation :=
  ⟨.es3xx, "HTTP 307 and 308 redirection for every operation"⟩

@[req "REQ-29502-6.1.8-014"]
def dce2erObligation : Obligation :=
  ⟨.dce2er, "TS 23.501 5.33.2.1"⟩

@[req "REQ-29502-6.1.8-016"]
def enedgeObligation : Obligation :=
  ⟨.enedge, "target DNAI signalling and AF coordination"⟩

@[req "REQ-29502-6.1.8-020"]
def upipeObligation : Obligation :=
  ⟨.upipe, "TS 23.502 4.11.1 and 4.11.5.3"⟩

@[req "REQ-29502-6.1.8-024"]
def n9fscObligation : Obligation :=
  ⟨.n9fsc, "TS 23.502 4.23.9.4 and 4.23.9.5"⟩

@[req "REQ-29502-6.1.8-025"]
def dtssaExt1Obligation : Obligation :=
  ⟨.dtssaExt1, "full list of DNAIs of interest"⟩

@[req "REQ-29502-6.1.8-026"]
def hrSboObligation : Obligation :=
  ⟨.hrSbo, "TS 23.548 6.7"⟩

@[req "REQ-29502-6.1.8-027"]
def n3gpsObligation : Obligation :=
  ⟨.n3gps, "non-3GPP access path switching"⟩

@[req "REQ-29502-6.1.8-028"]
def nsrpObligation : Obligation :=
  ⟨.nsrp, "TS 23.501 5.15.19"⟩

@[req "REQ-29502-6.1.8-029"]
def pserObligation : Obligation :=
  ⟨.pser, "rejection with the cause received from the consumer"⟩

@[req "REQ-29502-6.1.8-032"]
def pdushObligation : Obligation :=
  ⟨.pdush, "TS 23.501 5.37.5"⟩

@[req "REQ-29502-6.1.8-033"]
def emeciObligation : Obligation :=
  ⟨.emeci, "TS 23.501 5.37.3 and 5.37.4"⟩

@[req "REQ-29502-6.1.8-034"]
def uepsmObligation : Obligation :=
  ⟨.uepsm, "TS 23.501 5.37.8"⟩

@[req "REQ-29502-6.1.8-037"]
def qmeObligation : Obligation :=
  ⟨.qme, "NG RAN QoS monitoring capabilities for delay and congestion"⟩

@[req "REQ-29502-6.1.8-038"]
def nlirn16Obligation : Obligation :=
  ⟨.nlirn16, "TS 29.502 5.2.2.8.3.12"⟩

@[req "REQ-29502-6.1.8-039"]
def ismfLomObligation : Obligation :=
  ⟨.ismfLom, "TS 23.548, I-SMF based local offloading management"⟩

@[req "REQ-29502-6.1.8-040"]
def n1n2BgerObligation : Obligation :=
  ⟨.n1n2bger, "N1/N2 information in 502 Bad Gateway"⟩

@[req "REQ-29502-6.1.8-041"]
def subdmigObligation : Obligation :=
  ⟨.subdmig, "UDM re-discovery and resynchronization"⟩

@[req "REQ-29502-6.1.8-042"]
def amfResynchedObligation : Obligation :=
  ⟨.amfResynched, "Data Restoration resynchronization"⟩

@[req "REQ-29502-6.1.8-043"]
def avabitObligation : Obligation :=
  ⟨.avabit, "available bitrate monitoring"⟩

/-- A consumer and I-SMF or V-SMF of this release supports ACSCR when it supports DTSSA. -/
@[req "REQ-29502-6.1.8-021"]
def consumerSupportsAcscr (consumer : Mask) : Bool :=
  !has consumer .dtssa || has consumer .acscr

/-- With ACSCR the AMF may skip fetching `smfUri` or `hSmfUri` from the NRF. -/
@[req "REQ-29502-6.1.8-022"]
def maySkipSmfUriDiscovery (amf smf : Mask) : Bool :=
  has (negotiate amf smf) .acscr

/-- An SMF of this release should support PSETR (a recommendation, not a condition). -/
@[req "REQ-29502-6.1.8-023"]
def recommendedForSmf : List Feature :=
  [.psetr]

/-- With the SAR feature the S-NSSAI subject to slice area restriction is handled. -/
@[req "REQ-29502-6.1.8-035"]
def sarApplies (amf smf : Mask) (restricted : Bool) : Bool :=
  restricted && has (negotiate amf smf) .sar

/-- After a move to an AMF without SAR the S-NSSAI is no longer subject to area restriction. -/
@[req "REQ-29502-6.1.8-036"]
def stillRestricted (newAmf : Mask) (restricted : Bool) : Bool :=
  restricted && has newAmf .sar

/-- An H-SMF indicates SCID when the SMF, PCF and CHF of the HPLMN handle string based Charging
Identifiers. -/
@[req "REQ-29502-6.1.8-030"]
def hsmfIndicatesScid (smf pcf chf : Bool) : Bool :=
  smf && pcf && chf

/-- A V-SMF indicates SCID when the SMF and CHF of the VPLMN handle them. -/
@[req "REQ-29502-6.1.8-031"]
def vsmfIndicatesScid (smf chf : Bool) : Bool :=
  smf && chf

#guard maskOf [.ciot, .mapdu] == 3
#guard has (negotiate (maskOf [.ciot, .vqos]) (maskOf [.ciot])) .ciot
#guard !has (negotiate (maskOf [.ciot, .vqos]) (maskOf [.ciot])) .vqos
#guard Feature.all.map Feature.number == (List.range 41).map (· + 1)

end FiveGLean.TS29502.Features
