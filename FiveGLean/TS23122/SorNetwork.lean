/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.SorCmci

/-!
# TS 23.122 annex C: what the network does for steering of roaming

The obligations of the UDM, the SOR application function (SOR-AF) and the AMF in
the flows of annex C: the stored "ME support" indicators, what may be put in the
steering of roaming information, and when an acknowledgement is requested. The
messages of the service based interfaces themselves are in other specifications.

The end result links the two sides: a home network that follows these rules,
behind a visited network that only relays, never makes a UE conclude that its
steering of roaming information was removed.

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23122

open FiveGLean.Spec

/-! ## The "ME support" indicators stored by the UDM -/

structure Indicators where
  cmci : Bool := false
  snpnSi : Bool := false
  snpnSiLs : Bool := false
  deriving DecidableEq, Repr

inductive RegType where
  | initial
  | emergency
  | mobility
  deriving DecidableEq, Repr

/-- An initial or emergency registration in a VPLMN deletes the three indicators. -/
@[req "REQ-23122-C.2-001"]
def onRegistrationPlmn (t : RegType) (i : Indicators) : Indicators :=
  if t == .mobility then i else {}

/-- In an SNPN the SOR-SNPN-SI support, which comes with the 5GMM capability, is
kept. -/
@[req "REQ-23122-C.5-001"]
def onRegistrationSnpn (t : RegType) (i : Indicators) : Indicators :=
  if t == .mobility then i else { snpnSi := i.snpnSi }

theorem onRegistration_mobility (i : Indicators) :
    onRegistrationPlmn .mobility i = i ∧ onRegistrationSnpn .mobility i = i := ⟨rfl, rfl⟩

/-- An acknowledgement in a PLMN after registration or during it: each indicator
is stored when "supported" and deleted otherwise. -/
@[req "REQ-23122-C.2-054" "REQ-23122-C.2-055" "REQ-23122-C.2-056"]
def onAckPlmn (c : AckContainer) : Indicators :=
  { cmci := c.cmci, snpnSi := c.snpnSi, snpnSiLs := c.snpnSiLs }

@[req "REQ-23122-C.3-035" "REQ-23122-C.3-036" "REQ-23122-C.3-037"]
theorem onAckPlmn_fields (c : AckContainer) : (onAckPlmn c).cmci = c.cmci ∧
    (onAckPlmn c).snpnSi = c.snpnSi ∧ (onAckPlmn c).snpnSiLs = c.snpnSiLs := ⟨rfl, rfl, rfl⟩

@[req "REQ-23122-C.7-014" "REQ-23122-C.7-015" "REQ-23122-C.7-016"]
theorem onAckPlmn_deletes : onAckPlmn ⟨false, false, false⟩ = {} := rfl

/-- In the SNPN flows the acknowledgement updates the SOR-CMCI and SOR-SNPN-SI-LS
indicators only. -/
@[req "REQ-23122-C.5-037" "REQ-23122-C.5-038" "REQ-23122-C.6-020" "REQ-23122-C.6-021"]
def onAckSnpn (c : AckContainer) (i : Indicators) : Indicators :=
  { i with cmci := c.cmci, snpnSiLs := c.snpnSiLs }

/-- The acknowledgement of an SOR-CMCI update carries the SOR-CMCI and
SOR-SNPN-SI support. -/
@[req "REQ-23122-C.4.3-012" "REQ-23122-C.4.3-013"]
def onAckCmci (c : AckContainer) (i : Indicators) : Indicators :=
  { i with cmci := c.cmci, snpnSi := c.snpnSi }

/-- The indicators the UDM includes towards the SOR-AF are the stored ones. -/
@[req "REQ-23122-C.2-057" "REQ-23122-C.2-058" "REQ-23122-C.2-059"]
def reportToAf (i : Indicators) : Indicators := i

@[req "REQ-23122-C.3-038" "REQ-23122-C.3-039" "REQ-23122-C.3-040"]
theorem reportToAf_plmn (c : AckContainer) : reportToAf (onAckPlmn c) = onAckPlmn c := rfl

@[req "REQ-23122-C.5-039" "REQ-23122-C.5-040" "REQ-23122-C.6-022" "REQ-23122-C.6-023"]
theorem reportToAf_snpn (c : AckContainer) (i : Indicators) :
    (reportToAf (onAckSnpn c i)).cmci = c.cmci ∧
      (reportToAf (onAckSnpn c i)).snpnSiLs = c.snpnSiLs := ⟨rfl, rfl⟩

@[req "REQ-23122-C.4.3-014" "REQ-23122-C.4.3-015" "REQ-23122-C.7-017" "REQ-23122-C.7-018"]
theorem reportToAf_cmci (c : AckContainer) (i : Indicators) :
    (reportToAf (onAckCmci c i)).cmci = c.cmci ∧ (reportToAf (onAckCmci c i)).snpnSi = c.snpnSi :=
  ⟨rfl, rfl⟩

@[req "REQ-23122-C.8-012"]
theorem reportToAf_snpnSi (i : Indicators) : (reportToAf i).snpnSi = i.snpnSi := rfl

/-- A UE using equivalent SNPNs without SOR-SNPN-SI support, in an equivalent of
its subscribed SNPN, is the one case where the support is not stored; the AMF
tells the UDM. -/
@[req "REQ-23122-C.5-002" "REQ-23122-C.8-011" "REQ-23122-C.1.2-005"]
def storesSnpnSi (equivalents meSupports inEquivalent : Bool) : Bool :=
  !(equivalents && !meSupports && inEquivalent)

theorem storesSnpnSi_supporting (e i : Bool) : storesSnpnSi e true i = true := by
  cases e <;> cases i <;> rfl

/-- In the subscribed SNPN the indication of the REGISTRATION REQUEST replaces
the stored one. -/
@[req "REQ-23122-C.1.2-004" "REQ-23122-C.1.2-017" "REQ-23122-C.1.2-018"]
def onSubscribedSnpnRegistration (indicated : Bool) (i : Indicators) : Indicators :=
  { i with snpnSi := indicated }

/-- The SOR-SNPN-SI is provided after registration only to a UE that indicated
support, by policy. -/
def mayProvideSnpnSi (i : Indicators) (policy : Bool) : Bool := i.snpnSi && policy

theorem not_indicated_no_snpnSi (i : Indicators) (p : Bool) :
    mayProvideSnpnSi (onSubscribedSnpnRegistration false i) p = false := rfl

/-! ## The steering of roaming content -/

/-- What can be steered. -/
structure SorPayload where
  list : Option (List SelectorEntry) := none
  snpnSi : Bool := false
  snpnSiLs : Bool := false
  cmci : Option Cmci := none
  storeInMe : Option Bool := none
  securedPacket : Bool := false
  packetCmci : Bool := false

/-- The SOR-AF answers with plain content, a secured packet or neither. -/
@[req "REQ-23122-C.2-005" "REQ-23122-C.2-006" "REQ-23122-C.2-007" "REQ-23122-C.2-008"]
inductive AfAnswer where
  | content (p : SorPayload)
  | securedPacket (cmciInside : Bool)
  | neither

/-- The SOR-AF puts in only what the ME (and for a secured packet the USIM)
supports. -/
@[req "REQ-23122-C.2-009" "REQ-23122-C.3-001" "REQ-23122-C.5-009" "REQ-23122-C.5-010"]
def afRestrict (i : Indicators) (usimCmci : Bool) (p : SorPayload) : SorPayload :=
  { p with
    cmci := if i.cmci then p.cmci else none,
    storeInMe := if i.cmci then p.storeInMe else none,
    snpnSiLs := i.snpnSiLs && p.snpnSiLs,
    packetCmci := i.cmci && usimCmci && p.packetCmci }

theorem afRestrict_noCmci (i : Indicators) (u : Bool) (p : SorPayload) (h : i.cmci = false) :
    (afRestrict i u p).cmci = none ∧ (afRestrict i u p).storeInMe = none ∧
      (afRestrict i u p).packetCmci = false := by simp [afRestrict, h]

/-- A secured packet carries SOR-CMCI only with both ME and USIM support. -/
@[req "REQ-23122-C.3-002" "REQ-23122-C.3-003"]
theorem afRestrict_packetCmci (i : Indicators) (u : Bool) (p : SorPayload)
    (h : (afRestrict i u p).packetCmci = true) : i.cmci = true ∧ u = true := by
  simp only [afRestrict, Bool.and_eq_true] at h
  exact h.1

@[req "REQ-23122-C.5-008"]
theorem afRestrict_keeps (i : Indicators) (u : Bool) (p : SorPayload) :
    (afRestrict i u p).snpnSi = p.snpnSi ∧ (afRestrict i u p).list = p.list := ⟨rfl, rfl⟩

/-- The UDM obtains SOR-CMCI and SOR-SNPN-SI-LS only for a ME that supports
them. -/
@[req "REQ-23122-C.2-003" "REQ-23122-C.3-004" "REQ-23122-C.5-005" "REQ-23122-C.5-007"]
def udmObtain (i : Indicators) (p : SorPayload) : SorPayload :=
  { p with
    cmci := if i.cmci then p.cmci else none,
    storeInMe := if i.cmci then p.storeInMe else none,
    snpnSiLs := i.snpnSiLs && p.snpnSiLs }

theorem udmObtain_noCmci (i : Indicators) (p : SorPayload) (h : i.cmci = false) :
    (udmObtain i p).cmci = none := by simp [udmObtain, h]

/-- Without an obtained "Store SOR-CMCI in ME" indicator the UDM sends "Do not
store". -/
@[req "REQ-23122-C.3-006" "REQ-23122-C.2-004" "REQ-23122-C.5-006"]
def storeIndicator (obtained : Option Bool) : Bool := obtained.getD false

theorem storeIndicator_default : storeIndicator none = false := rfl

/-- What the UDM obtained goes into the steering of roaming information. -/
@[req "REQ-23122-C.3-005" "REQ-23122-C.6-001" "REQ-23122-C.6-003"]
def formInfo (p : SorPayload) : SorPayload :=
  { p with storeInMe := p.cmci.map fun _ => storeIndicator p.storeInMe }

theorem formInfo_keeps (p : SorPayload) : (formInfo p).cmci = p.cmci ∧
    (formInfo p).snpnSi = p.snpnSi ∧ (formInfo p).snpnSiLs = p.snpnSiLs := ⟨rfl, rfl, rfl⟩

/-- How the UDM can get the content. -/
structure UdmSources where
  udr : Bool
  sorAf : Bool
  deriving Repr

@[req "REQ-23122-C.1.1-010" "REQ-23122-C.1.1-011" "REQ-23122-C.1.2-013"
  "REQ-23122-C.1.2-014"]
def supportsSorSource (s : UdmSources) : Bool := s.udr || s.sorAf

@[req "REQ-23122-C.1.2-015" "REQ-23122-C.1.2-016"]
theorem supportsSorSource_both : supportsSorSource ⟨true, true⟩ = true ∧
    supportsSorSource ⟨false, true⟩ = true := ⟨rfl, rfl⟩

/-! ## Providing the information during registration -/

/-- The HPLMN (or subscribed SNPN) must send it at initial registration when the
subscription says so, and otherwise may. -/
@[req "REQ-23122-C.2-002" "REQ-23122-C.5-003" "REQ-23122-C.5-004" "REQ-23122-C.0-002"]
def provides (t : RegType) (flagged policy : Bool) : Bool := (t == .initial && flagged) || policy

theorem provides_flagged (p : Bool) : provides .initial true p = true := rfl

/-- The content of the information: what was obtained, or else, for a flagged
initial registration, the statement that nothing changes. -/
inductive SorContent where
  | payload (p : SorPayload)
  | noChange

/-- Step 3d of clauses C.2 and C.5: `obtained` is `none` when neither the UDR nor
the SOR-AF gave content, or the SOR-AF did not answer in time. -/
def formAtRegistration (t : RegType) (flagged : Bool) (obtained : Option SorPayload) :
    Option SorContent :=
  match obtained with
  | some p => some (.payload (formInfo p))
  | none => if t == .initial && flagged then some .noChange else none

/-- A visited network forwards it unchanged. -/
@[req "REQ-23122-C.2-012" "REQ-23122-C.5-013"]
theorem amf_relays (c : Option SorContent) : relay c = c := rfl

/-- With an honest home network and a visited network that only relays, a UE
that expects the information at initial registration never detects a removal. -/
theorem honest_network_not_removed (obtained : Option SorPayload) :
    tamper true ((relay (formAtRegistration .initial true obtained)).map
      fun c => ({ content := c, check := .successful } : SorReceived SorContent)) = .ok := by
  cases obtained <;> rfl

/-- An acknowledgement is requested at initial and emergency registration when
the UDM supports SOR-CMCI (or SOR-SNPN-SI-LS), and otherwise may be. -/
@[req "REQ-23122-C.2-010" "REQ-23122-C.2-011" "REQ-23122-C.5-011" "REQ-23122-C.5-012"]
def requestsAck (t : RegType) (udmSupports policy : Bool) : Bool :=
  (t != .mobility && udmSupports) || policy

theorem requestsAck_initial (p : Bool) : requestsAck .initial true p = true := rfl

/-- After registration in an SNPN, sending SOR-CMCI forces the request. -/
@[req "REQ-23122-C.6-002"]
def requestsAckAfter (cmciIncluded policy : Bool) : Bool := cmciIncluded || policy

/-! ## Updates after registration -/

/-- Where the UE is registered when an SOR-CMCI update is sent. -/
inductive CmciTarget where
  | plmn
  | nonSubscribedSnpn
  | subscribedSnpn
  deriving DecidableEq, Repr

/-- The "nothing else changes" statement sent along. -/
inductive NoChange where
  | plmnList
  | snpnSi
  deriving DecidableEq, Repr

@[req "REQ-23122-C.4.3-001" "REQ-23122-C.4.3-002"]
def cmciUpdateContent (target : CmciTarget) (supportsSnpnSi : Bool) : Option NoChange :=
  match target with
  | .plmn => some .plmnList
  | .nonSubscribedSnpn => some .snpnSi
  | .subscribedSnpn => if supportsSnpnSi then some .snpnSi else none

/-- A SOR-SNPN-SI or SOR-SNPN-SI-LS sent in a PLMN says that the PLMN list does
not change. -/
@[req "REQ-23122-C.7-001"]
def snpnSiInPlmn (p : SorPayload) : SorPayload × NoChange := ({ p with list := none }, .plmnList)

/-- The home network may update the signal level thresholds by its policy. -/
@[req "REQ-23122-C.1.1-001"]
def mayUpdateThresholds (operatorPolicy : Bool) : Bool := operatorPolicy

end FiveGLean.TS23122
