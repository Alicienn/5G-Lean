/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 23.501: SSC modes, PDU session types and always-on PDU sessions

Computable models of three clauses of TS 23.501 (packet J8-f):

* clause 5.6.9: the session and service continuity (SSC) modes, which network actions each
  mode permits (`permittedAction`), and the SMF selection of the mode (`selectSscMode`)
  from the UE request, the subscription, the PDU session type and a static address;
* clause 5.6.10: the PDU session types, the IP configuration exchanged with the SMF, the
  Ethernet user-plane handling (MAC learning, VLAN handling at the UPF), the unstructured
  address mapping and the MTU rules;
* clause 5.6.13: the SMF decision for an always-on PDU session and the UE rule for the
  activation of user-plane resources.

Waivers: `FiveGLean/TS23501/WaiversSession.md`.
-/

namespace FiveGLean.TS23501

open FiveGLean.Spec

/-! ## Common types -/

/-- The PDU session types of clause 5.6.10. -/
inductive PduType where
  | ipv4
  | ipv6
  | ipv4v6
  | ethernet
  | unstructured
  deriving DecidableEq, Repr

/-- IP-based PDU session types. -/
def PduType.isIp : PduType → Bool
  | .ipv4 | .ipv6 | .ipv4v6 => true
  | .ethernet | .unstructured => false

/-- The session type carries IPv4 addresses. -/
def PduType.hasIpv4 : PduType → Bool
  | .ipv4 | .ipv4v6 => true
  | _ => false

/-- The session type carries IPv6 prefixes. -/
def PduType.hasIpv6 : PduType → Bool
  | .ipv6 | .ipv4v6 => true
  | _ => false

/-- Access types over which a PDU session can be served. -/
inductive AccessType where
  | threeGpp
  | nonThreeGpp
  deriving DecidableEq, Repr

/-! ## Clause 5.6.9: session and service continuity modes -/

/-- The three SSC modes. -/
inductive SscMode where
  | m1
  | m2
  | m3
  deriving DecidableEq, Repr

/-- Whether an SSC mode can apply to a PDU session type over an access type: modes 1 and 2
apply to any type and any access, mode 3 is excluded for Unstructured and Ethernet. -/
@[req "REQ-23501-5.6.9.2.1-002" "REQ-23501-5.6.9.2.2-003" "REQ-23501-5.6.9.3-006"]
def sscApplies (m : SscMode) (t : PduType) (_a : AccessType) : Bool :=
  match m with
  | .m1 | .m2 => true
  | .m3 => t.isIp

/-- Capabilities of a UE with respect to SSC modes. -/
structure UeSscCaps where
  /-- The SSC modes the UE supports. -/
  modes : List SscMode
  deriving Repr

/-- A UE supporting PDU connectivity supports SSC mode 1. -/
@[req "REQ-23501-5.6.9.2.1-003"]
def UeSscCaps.conformant (c : UeSscCaps) : Bool := decide (SscMode.m1 ∈ c.modes)

/-- Actions of the network on a PDU session that concern the continuity of the service. -/
inductive NetAction where
  /-- Release the PDU session and make the UE establish a new one to the same data network. -/
  | releaseSession
  /-- Allocate or release an additional anchor of a multi-homed or UL CL session. -/
  | changeExtraAnchor
  /-- Allocate a new IPv6 prefix on a new anchor inside the same PDU session (multi-homing). -/
  | newAnchorSameSession
  /-- Allocate the new address or prefix in a new PDU session that the UE is triggered to set up. -/
  | newSession
  deriving DecidableEq, Repr

/-- Which network actions an SSC mode permits. `multi` tells that the session has several
PDU session anchors (multi-homing or UL CL). Mode 1 keeps the anchor, mode 2 releases the
session when it has a single anchor, mode 3 moves to a new anchor before releasing the old one,
either inside the session (IPv6 types) or through a new session. -/
def permittedAction (m : SscMode) (t : PduType) (multi : Bool) : NetAction → Bool
  | .changeExtraAnchor => multi
  | .releaseSession => m == .m2 && !multi
  | .newAnchorSameSession => m == .m3 && t.hasIpv6
  | .newSession => m == .m3 && t.isIp

/-- In mode 1 with multiple anchors, additional anchors may be allocated or released. -/
@[req "REQ-23501-5.6.9.2.1-001"]
theorem mode1_extra_anchor_allowed (t : PduType) :
    permittedAction .m1 t true .changeExtraAnchor = true := rfl

/-- In mode 2 with a single anchor, the network may release the PDU session. -/
@[req "REQ-23501-5.6.9.1-001" "REQ-23501-5.6.9.2.2-001"]
theorem mode2_single_anchor_may_release (t : PduType) :
    permittedAction .m2 t false .releaseSession = true := rfl

/-- In mode 2 with multiple anchors, additional anchors may be allocated or released. -/
@[req "REQ-23501-5.6.9.2.2-002"]
theorem mode2_multi_anchor_extra (t : PduType) :
    permittedAction .m2 t true .changeExtraAnchor = true := rfl

/-- In mode 3 for an IPv6-capable session, a new anchor may be added inside the same session. -/
@[req "REQ-23501-5.6.9.2.3-001"]
theorem mode3_ipv6_same_session (t : PduType) (multi : Bool) (h : t.hasIpv6 = true) :
    permittedAction .m3 t multi .newAnchorSameSession = true := by
  simp [permittedAction, h]

/-- In mode 3 for an IP session, a new address/prefix may be allocated in a new PDU session. -/
@[req "REQ-23501-5.6.9.2.3-002"]
theorem mode3_new_session (t : PduType) (multi : Bool) (h : t.isIp = true) :
    permittedAction .m3 t multi .newSession = true := by
  simp [permittedAction, h]

/-- In mode 3 with multiple anchors, additional anchors may be allocated or released. -/
@[req "REQ-23501-5.6.9.2.3-003"]
theorem mode3_multi_anchor_extra (t : PduType) :
    permittedAction .m3 t true .changeExtraAnchor = true := rfl

/-- In mode 1 the network never releases the session or moves the main anchor. -/
theorem mode1_keeps_anchor (t : PduType) (multi : Bool) :
    permittedAction .m1 t multi .releaseSession = false ∧
    permittedAction .m1 t multi .newAnchorSameSession = false ∧
    permittedAction .m1 t multi .newSession = false := by
  simp [permittedAction]

/-- Only mode 2 allows the network to release the session, and only with a single anchor. -/
theorem release_only_mode2 (m : SscMode) (t : PduType) (multi : Bool)
    (h : permittedAction m t multi .releaseSession = true) : m = .m2 ∧ multi = false := by
  cases m <;> cases multi <;> simp_all [permittedAction]

/-- Mode 3 never releases a session without a replacement. -/
theorem mode3_no_release (t : PduType) (multi : Bool) :
    permittedAction .m3 t multi .releaseSession = false := by
  simp [permittedAction]

/-- Mode 3 is only usable for IP session types: Unstructured and Ethernet sessions allow no
mode-3 action. -/
theorem mode3_actions_ip_only (t : PduType) (h : t.isIp = false) :
    permittedAction .m3 t false .newSession = false ∧
    permittedAction .m3 t false .newAnchorSameSession = false := by
  cases t <;> simp_all [permittedAction, PduType.isIp, PduType.hasIpv6]

/-! ### SSC mode selection (clause 5.6.9.3) -/

/-- The SSC mode subscription of a DNN and S-NSSAI: the allowed modes and the default mode. -/
structure SscSubscription where
  allowed : List SscMode
  default : SscMode
  deriving Repr

/-- A subscription is well formed when its default mode is allowed. -/
def SscSubscription.wf (s : SscSubscription) : Bool := decide (s.default ∈ s.allowed)

/-- The input of the SMF selection of the SSC mode at PDU session establishment. -/
structure SscRequest where
  /-- The SSC mode requested by the UE, if any. -/
  ueMode : Option SscMode
  pduType : PduType
  /-- A static IP address or prefix is allocated from the subscription. -/
  staticIp : Bool
  sub : SscSubscription
  /-- The mode the SMF selects from its local configuration when the subscription default
  cannot be used. -/
  localMode : Option SscMode
  deriving Repr

/-- The outcome of the selection. -/
inductive SscResult where
  /-- The PDU session is accepted with this mode. -/
  | accepted (m : SscMode)
  /-- The request is rejected; the allowed modes are returned to the UE. -/
  | rejected (allowedModes : List SscMode)
  deriving DecidableEq, Repr

/-- A mode is usable for a request: allowed by the subscription and applicable to the PDU
session type. -/
def SscRequest.usable (r : SscRequest) (m : SscMode) : Bool :=
  decide (m ∈ r.sub.allowed) && (m != .m3 || r.pduType.isIp)

/-- The SMF selection of the SSC mode. A static address forces mode 1; a requested mode is
accepted when usable and otherwise rejected with the usable modes; without a request the
subscription default is used, then the local configuration, then any usable mode. -/
@[req "REQ-23501-5.6.9.3-004"]
def selectSscMode (r : SscRequest) : SscResult :=
  if r.staticIp then .accepted .m1
  else match r.ueMode with
    | some m => if r.usable m then .accepted m else .rejected (r.sub.allowed.filter r.usable)
    | none =>
      if r.usable r.sub.default then .accepted r.sub.default
      else match r.localMode with
        | some m => if r.usable m then .accepted m else .rejected (r.sub.allowed.filter r.usable)
        | none => .rejected (r.sub.allowed.filter r.usable)

/-- The SMF informs the UE of the selected mode: the mode of the accepted response. -/
@[req "REQ-23501-5.6.9.3-005"]
def informUe : SscResult → Option SscMode
  | .accepted m => some m
  | .rejected _ => none

/-- An accepted response always tells the UE the mode that `selectSscMode` chose. -/
theorem informUe_selected (r : SscRequest) (m : SscMode) (h : selectSscMode r = .accepted m) :
    informUe (selectSscMode r) = some m := by
  rw [h]; rfl

/-- A static address, whatever the request, gives mode 1. -/
@[req "REQ-23501-5.6.9.3-004"]
theorem static_ip_mode1 (r : SscRequest) (h : r.staticIp = true) :
    selectSscMode r = .accepted .m1 := by
  simp [selectSscMode, h]

/-- The selected mode is allowed by the subscription, provided that a static address only
occurs when mode 1 is subscribed. -/
theorem selected_allowed (r : SscRequest) (m : SscMode)
    (hs : r.staticIp = true → SscMode.m1 ∈ r.sub.allowed)
    (h : selectSscMode r = .accepted m) : m ∈ r.sub.allowed := by
  unfold selectSscMode at h
  split at h
  · rename_i hst
    cases h; exact hs hst
  · split at h
    · rename_i x hx
      split at h
      · rename_i hu; cases h
        simp [SscRequest.usable] at hu; exact hu.1
      · cases h
    · split at h
      · rename_i hu; cases h
        simp [SscRequest.usable] at hu; exact hu.1
      · split at h
        · split at h
          · rename_i hu; cases h
            simp [SscRequest.usable] at hu; exact hu.1
          · cases h
        · cases h

/-- Mode 3 is never assigned to an Unstructured or Ethernet session. -/
@[req "REQ-23501-5.6.9.3-006"]
theorem selected_not_mode3_non_ip (r : SscRequest) (hp : r.pduType.isIp = false)
    (h : selectSscMode r = .accepted .m3) : False := by
  unfold selectSscMode at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i hu; have e := SscResult.accepted.inj h; simp [SscRequest.usable, hp, e] at hu
      · cases h
    · split at h
      · rename_i hu; have e := SscResult.accepted.inj h; simp [SscRequest.usable, hp, e] at hu
      · split at h
        · split at h
          · rename_i hu; have e := SscResult.accepted.inj h; simp [SscRequest.usable, hp, e] at hu
          · cases h
        · cases h

/-- Without a requested mode and without static address, a usable default mode is used. -/
theorem default_used (r : SscRequest) (h1 : r.ueMode = none) (h2 : r.staticIp = false)
    (h3 : r.usable r.sub.default = true) : selectSscMode r = .accepted r.sub.default := by
  simp [selectSscMode, h1, h2, h3]

/-- A usable requested mode is accepted. -/
theorem requested_accepted (r : SscRequest) (m : SscMode) (h1 : r.ueMode = some m)
    (h2 : r.staticIp = false) (h3 : r.usable m = true) : selectSscMode r = .accepted m := by
  simp [selectSscMode, h1, h2, h3]

/-- An unusable requested mode is rejected with the usable modes, all of which are allowed by
the subscription. -/
theorem rejected_allowed (r : SscRequest) (m : SscMode) (h1 : r.ueMode = some m)
    (h2 : r.staticIp = false) (h3 : r.usable m = false) :
    selectSscMode r = .rejected (r.sub.allowed.filter r.usable) := by
  simp [selectSscMode, h1, h2, h3]

/-- The modes returned in a rejection are allowed by the subscription. -/
theorem rejected_subset (r : SscRequest) (l : List SscMode) (h : selectSscMode r = .rejected l)
    (m : SscMode) (hm : m ∈ l) : m ∈ r.sub.allowed := by
  have key : ∀ l', l' = r.sub.allowed.filter r.usable → m ∈ l' → m ∈ r.sub.allowed := by
    intro l' e hm'; subst e; exact (List.mem_filter.mp hm').1
  unfold selectSscMode at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h; exact key _ rfl hm
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · cases h; exact key _ rfl hm
        · cases h; exact key _ rfl hm

/-- UE side: the mode comes from the URSP SSC mode selection component, otherwise from the
UE local configuration, otherwise none (the request then carries no mode). -/
@[req "REQ-23501-5.6.9.3-001" "REQ-23501-5.6.9.3-002"]
def ueRequestedMode (sscmsp localCfg : Option SscMode) : Option SscMode :=
  match sscmsp with
  | some m => some m
  | none => localCfg

/-- The UE never requests mode 3 for an Unstructured or Ethernet session. -/
@[req "REQ-23501-5.6.9.3-006"]
def ueMayRequest (t : PduType) (m : SscMode) : Bool := m != .m3 || t.isIp

/-- After a rejection listing the allowed modes, the UE may retry with the first mode of its
candidate list (the modes of its other URSP rules) that is allowed. -/
@[req "REQ-23501-5.6.9.3-003"]
def reattemptMode (candidates allowedModes : List SscMode) : Option SscMode :=
  candidates.find? (fun m => decide (m ∈ allowedModes))

/-- A retry mode is one of the allowed modes. -/
theorem reattemptMode_allowed (c a : List SscMode) (m : SscMode)
    (h : reattemptMode c a = some m) : m ∈ a := by
  have := List.find?_some h
  simpa using this

/-! ## Clause 5.6.10: PDU session types -/

/-! ### Clause 5.6.10.1: IP PDU session type -/

/-- Configuration the UE may acquire from the SMF during the lifetime of an IP PDU session. -/
@[req "REQ-23501-5.6.10.1-001"]
structure IpConfig where
  /-- Addresses of P-CSCFs. -/
  pcscf : List String := []
  /-- Addresses of DNS servers. -/
  dns : List String := []
  /-- DNS server security information, sent via PCO (only when the UE supports it). -/
  dnsSecurity : Option String := none
  /-- The GPSI of the UE. -/
  gpsi : Option String := none
  /-- The MTU the UE shall consider, given at PDU session establishment. -/
  mtu : Option Nat := none
  deriving Repr

/-- P-CSCF address list carried in the IP configuration. -/
@[req "REQ-23501-5.6.10.1-002"]
def IpConfig.pcscfAddrs (c : IpConfig) : List String := c.pcscf

/-- DNS server address list carried in the IP configuration. -/
@[req "REQ-23501-5.6.10.1-003"]
def IpConfig.dnsAddrs (c : IpConfig) : List String := c.dns

/-- UE GPSI carried in the IP configuration, when provided. -/
@[req "REQ-23501-5.6.10.1-005"]
def IpConfig.gpsiValue (c : IpConfig) : Option String := c.gpsi

/-- MTU value provided to the UE at PDU session establishment. -/
@[req "REQ-23501-5.6.10.1-006"]
def IpConfig.mtuValue (c : IpConfig) : Option Nat := c.mtu

/-- Information the UE may provide to the SMF during the lifetime of a PDU session. -/
@[req "REQ-23501-5.6.10.1-007" "REQ-23501-5.6.10.1-008" "REQ-23501-5.6.10.1-009"]
structure UeSessionInfo where
  /-- Support of P-CSCF re-selection (TS 24.229). -/
  pcscfReselection : Bool := false
  /-- PS data off status. -/
  psDataOff : Bool := false
  deriving Repr

/-- The DNS security information is included in the PCO only when the UE indicated support
and the network wants to enforce it. -/
@[req "REQ-23501-5.6.10.1-004"]
def pcoDnsSecurity (ueSupports networkEnforces : Bool) (info : String) : Option String :=
  if ueSupports && networkEnforces then some info else none

@[req "REQ-23501-5.6.10.1-004"]
theorem pcoDnsSecurity_iff (u n : Bool) (i : String) :
    (pcoDnsSecurity u n i).isSome = (u && n) := by
  cases u <;> cases n <;> simp [pcoDnsSecurity]

/-! ### Clause 5.6.10.2: Ethernet PDU session type -/

/-- How Ethernet traffic is handled on N6 for a DNN (operator configuration). -/
@[req "REQ-23501-5.6.10.2-001" "REQ-23501-5.6.10.2-002" "REQ-23501-5.6.10.2-004"]
inductive N6Config where
  /-- One PDU session per N6 interface (possibly a dedicated tunnel). -/
  | oneToOne
  /-- Several PDU sessions to the same DNN share one N6 interface. -/
  | shared
  deriving DecidableEq, Repr

/-- The PSA must know the MAC addresses of the UE to route downlink frames only in the
shared configuration; in the one-to-one configuration it forwards frames transparently. -/
@[req "REQ-23501-5.6.10.2-003" "REQ-23501-5.6.10.2-005"]
def N6Config.psaNeedsMac : N6Config → Bool
  | .oneToOne => false
  | .shared => true

/-- A MAC address as a number (48 bits). -/
abbrev Mac := Nat

/-- The PSA table associating the MAC addresses received from UEs with PDU sessions. -/
structure MacTable where
  entries : List (Mac × Nat) := []
  deriving Repr

/-- The PSA stores a MAC address received from the UE for the PDU session. -/
@[req "REQ-23501-5.6.10.2-008"]
def MacTable.learn (t : MacTable) (mac : Mac) (sess : Nat) : MacTable :=
  if (mac, sess) ∈ t.entries then t else { entries := (mac, sess) :: t.entries }

/-- The sessions a MAC address is associated with. -/
def MacTable.sessionsOf (t : MacTable) (mac : Mac) : List Nat :=
  (t.entries.filter (fun e => e.1 == mac)).map (·.2)

/-- A learned MAC address is associated with the session. -/
theorem MacTable.learn_associates (t : MacTable) (mac : Mac) (s : Nat) :
    s ∈ (t.learn mac s).sessionsOf mac := by
  unfold MacTable.learn MacTable.sessionsOf
  split
  · rename_i h
    exact List.mem_map.mpr ⟨(mac, s), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩
  · exact List.mem_map.mpr ⟨(mac, s), List.mem_filter.mpr ⟨by simp, by simp⟩, rfl⟩

/-- Learning never forgets an existing association. -/
theorem MacTable.learn_preserves (t : MacTable) (mac mac' : Mac) (s s' : Nat)
    (h : s' ∈ t.sessionsOf mac') : s' ∈ (t.learn mac s).sessionsOf mac' := by
  unfold MacTable.learn MacTable.sessionsOf at *
  split
  · exact h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_filter.mp he).1,
      (List.mem_filter.mp he).2⟩, rfl⟩

/-- The SMF may request the PSA to answer ARP and IPv6 Neighbour Solicitation from a local
cache or to redirect the ARP traffic to the SMF. -/
@[req "REQ-23501-5.6.10.2-007"]
inductive ArpHandling where
  | answerFromCache
  | redirectToSmf
  deriving DecidableEq, Repr

/-- Where the allowed VLAN tags come from. -/
@[req "REQ-23501-5.6.10.2-009"]
inductive VlanSource where
  | dnAaa
  | udm
  | localConfig
  deriving DecidableEq, Repr

/-- At most 16 allowed VLAN tags. -/
@[req "REQ-23501-5.6.10.2-009"]
def allowedVlansWf (tags : List Nat) : Bool := tags.length ≤ 16

/-- At most 16 allowed MAC addresses from the DN-AAA server. -/
@[req "REQ-23501-5.6.10.2-019"]
def allowedMacsWf (macs : List Mac) : Bool := macs.length ≤ 16

/-- VLAN handling instruction determined by the SMF: the tags to insert in uplink (and to
remove in downlink). The source is the local configuration, the UDM or the DN-AAA. -/
@[req "REQ-23501-5.6.10.2-010"]
structure VlanHandling where
  cTag : Option Nat := none
  sTag : Option Nat := none
  source : VlanSource := .localConfig
  deriving Repr

/-- An Ethernet frame reduced to its VLAN tags (outermost first) and payload. -/
structure Frame where
  tags : List Nat
  payload : List UInt8 := []
  deriving DecidableEq, Repr

/-- UPF policy for VLAN tags on a PDU session. -/
structure UpfVlanPolicy where
  /-- Tag inserted in uplink and removed in downlink (S-TAG or tag towards N6). -/
  insertTag : Option Nat := none
  /-- When set, the tag is inserted only if the frame carries no VLAN. -/
  onlyIfUntagged : Bool := false
  /-- Allowed VLAN tags of the session. -/
  allowed : List Nat := []
  /-- Discard traffic without any allowed tag. -/
  discardNoAllowed : Bool := false
  deriving Repr

/-- Uplink processing at the UPF: discard a frame with no allowed tag when configured,
otherwise insert the tag. The tags sent by the UE are never removed. -/
@[req "REQ-23501-5.6.10.2-011" "REQ-23501-5.6.10.2-012" "REQ-23501-5.6.10.2-013"
  "REQ-23501-5.6.10.2-014"]
def upfUplink (p : UpfVlanPolicy) (f : Frame) : Option Frame :=
  if p.discardNoAllowed && !(f.tags.any (fun t => decide (t ∈ p.allowed))) then none
  else match p.insertTag with
    | some t =>
      if !p.onlyIfUntagged || f.tags.isEmpty then some { f with tags := t :: f.tags }
      else some f
    | none => some f

/-- Downlink processing at the UPF: remove the inserted tag; nothing else is removed or
inserted towards the UE. -/
@[req "REQ-23501-5.6.10.2-011" "REQ-23501-5.6.10.2-014"]
def upfDownlink (p : UpfVlanPolicy) (f : Frame) : Frame :=
  match p.insertTag, f.tags with
  | some t, t' :: rest => if t == t' then { f with tags := rest } else f
  | _, _ => f

/-- In uplink the UPF only adds at most one tag in front of the tags of the UE. -/
theorem upfUplink_keeps_ue_tags (p : UpfVlanPolicy) (f g : Frame)
    (h : upfUplink p f = some g) :
    g.tags = f.tags ∨ ∃ t, g.tags = t :: f.tags := by
  unfold upfUplink at h
  split at h
  · cases h
  · split at h
    · rename_i t ht
      split at h
      · cases h; exact Or.inr ⟨t, rfl⟩
      · cases h; exact Or.inl rfl
    · cases h; exact Or.inl rfl

/-- Without the untagged-only option, a frame sent through the UPF in uplink and back in
downlink is unchanged. -/
theorem upfDownlink_uplink (p : UpfVlanPolicy) (f g : Frame) (h0 : p.onlyIfUntagged = false)
    (h : upfUplink p f = some g) : upfDownlink p g = f := by
  unfold upfUplink at h
  split at h
  · cases h
  · cases hp : p.insertTag with
    | none => simp [hp] at h; subst h; simp [upfDownlink, hp]
    | some t =>
      simp [hp, h0] at h; subst h; simp [upfDownlink, hp]

/-- A PSA switches PDUs only within the same VLAN. -/
@[req "REQ-23501-5.6.10.2-015"]
def vlanSwitchOk (src dst : Frame) : Bool := src.tags.head? == dst.tags.head?

/-- Switching is symmetric and reflexive. -/
@[req "REQ-23501-5.6.10.2-015"]
theorem vlanSwitchOk_refl (f : Frame) : vlanSwitchOk f f = true := by simp [vlanSwitchOk]

/-- Ethernet packet filter set: fields of the Ethernet frame structure and the UE MAC. -/
@[req "REQ-23501-5.6.10.2-018"]
structure EthFilter where
  srcMac : Option Mac := none
  dstMac : Option Mac := none
  etherType : Option Nat := none
  vlan : Option Nat := none
  deriving DecidableEq, Repr

/-- A frame header seen by the filters. -/
structure EthHeader where
  srcMac : Mac
  dstMac : Mac
  etherType : Nat
  vlan : Option Nat := none
  deriving DecidableEq, Repr

private def optMatches (o : Option Nat) (v : Nat) : Bool :=
  match o with
  | none => true
  | some x => x == v

/-- A filter matches a header when each present field equals the header field. -/
def EthFilter.matches (f : EthFilter) (h : EthHeader) : Bool :=
  optMatches f.srcMac h.srcMac && optMatches f.dstMac h.dstMac &&
  optMatches f.etherType h.etherType &&
  (match f.vlan with | none => true | some v => h.vlan == some v)

/-- Frames of one Ethernet PDU session may be served with different QoS: the first rule whose
filter matches gives the QoS flow identifier. -/
@[req "REQ-23501-5.6.10.2-017"]
def classifyEth (rules : List (EthFilter × Nat)) (h : EthHeader) (default : Nat) : Nat :=
  match rules.find? (fun r => r.1.matches h) with
  | some r => r.2
  | none => default

/-- A catch-all filter matches every frame. -/
theorem EthFilter.matches_default (h : EthHeader) : ({} : EthFilter).matches h = true := by
  simp [EthFilter.matches, optMatches]

/-- MAC addresses reported to the PCF: all those used as UE address when the PCF activated the
"UE MAC address change" trigger. -/
@[req "REQ-23501-5.6.10.2-020" "REQ-23501-5.6.10.2-021"]
def macReport (triggerActive : Bool) (used : List Mac) : List Mac :=
  if triggerActive then used else []

/-- Triggers of the relocation of the UPF acting as PSA of an Ethernet session. -/
@[req "REQ-23501-5.6.10.2-022" "REQ-23501-5.6.10.2-023"]
inductive RelocTrigger where
  | handover
  | mobility
  | loadBalancing
  | other
  deriving DecidableEq, Repr

/-- Whether the trigger is independent of UE mobility. -/
def RelocTrigger.independentOfMobility : RelocTrigger → Bool
  | .loadBalancing | .other => true
  | .handover | .mobility => false

/-! ### Clause 5.6.10.3: Unstructured PDU session type -/

/-- Point-to-point tunnelling techniques between the UPF and the data network. -/
@[req "REQ-23501-5.6.10.3-001" "REQ-23501-5.6.10.3-002" "REQ-23501-5.6.10.3-003"]
inductive PtpTunnel where
  | udpIp
  | other (name : String)
  deriving DecidableEq, Repr

/-- The address used between the UPF and the DN with the PDU session it maps to. -/
abbrev PtpMap := List (Nat × Nat)

/-- The session a UPF-DN address maps to. -/
def PtpMap.lookup (m : PtpMap) (addr : Nat) : Option Nat := (m.find? (·.1 == addr)).map (·.2)

/-- Addresses are unique, so each maps to a single session. -/
def PtpMap.wf (m : PtpMap) : Bool := (m.map (·.1)).Nodup

/-- With unique addresses the UPF maps each address in the table to its PDU session. -/
@[req "REQ-23501-5.6.10.3-004"]
theorem PtpMap.lookup_mem (m : PtpMap) (hw : m.wf = true) (a s : Nat) (h : (a, s) ∈ m) :
    m.lookup a = some s := by
  unfold PtpMap.lookup
  have hn : (m.map (·.1)).Nodup := by simpa [PtpMap.wf] using hw
  clear hw
  induction m with
  | nil => cases h
  | cons e rest ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases he : e.1 == a
    · have hea : e.1 = a := by simpa using he
      rcases List.mem_cons.mp h with h | h
      · subst h; simp [List.find?]
      · exfalso; exact hn.1 (List.mem_map.mpr ⟨(a, s), h, hea.symm⟩)
    · rcases List.mem_cons.mp h with h | h
      · subst h; simp at he
      · have := ih h hn.2
        simp only [List.find?, he]
        simpa using this

/-! ### Clause 5.6.10.4: MTU considerations -/

/-- What the network-provided size means for a session type. -/
inductive MtuKind where
  /-- IP link MTU. -/
  | linkMtu
  /-- Payload of Ethernet frames. -/
  | ethernetPayload
  /-- Maximum uplink packet size of the unstructured type. -/
  | maxUplinkPacket
  deriving DecidableEq, Repr

/-- The meaning of the value carried in the PCO. -/
@[req "REQ-23501-5.6.10.1-006" "REQ-23501-5.6.10.2-016" "REQ-23501-5.6.10.3-005"
  "REQ-23501-5.6.10.4-002"]
def pcoMtuKind : PduType → MtuKind
  | .ipv4 | .ipv6 | .ipv4v6 => .linkMtu
  | .ethernet => .ethernetPayload
  | .unstructured => .maxUplinkPacket

/-- The MTU the UE sets: the value provided by the network when there is one, otherwise a
local default. -/
@[req "REQ-23501-5.6.10.4-001"]
def ueMtu (provided : Option Nat) (localDefault : Nat) : Nat :=
  match provided with
  | some n => n
  | none => localDefault

theorem ueMtu_provided (n d : Nat) : ueMtu (some n) d = n := rfl

/-- Unstructured sessions: the packet size limit the network uses, at least 128 octets, in
both directions. -/
@[req "REQ-23501-5.6.10.4-003"]
def unstructuredLimit (configured : Nat) : Nat := max 128 configured

@[req "REQ-23501-5.6.10.4-003"]
theorem unstructuredLimit_ge (c : Nat) : 128 ≤ unstructuredLimit c := Nat.le_max_left _ _

/-- A packet size limit is acceptable for the type. -/
def packetLimitOk (t : PduType) (size : Nat) : Bool := t != .unstructured || 128 ≤ size

theorem unstructuredLimit_ok (t : PduType) (c : Nat) :
    packetLimitOk t (unstructuredLimit c) = true := by
  simp [packetLimitOk, unstructuredLimit_ge]

/-- With a separated MT and TE, the TE either uses a preconfigured MTU or the one provided by
the network via the MT. -/
@[req "REQ-23501-5.6.10.4-004"]
inductive TeMtu where
  | preconfigured (n : Nat)
  | fromMt (n : Nat)
  deriving DecidableEq, Repr

/-! ## Clause 5.6.13: always-on PDU session -/

/-- Inputs of the SMF decision for an always-on PDU session. -/
structure AlwaysOnRequest where
  /-- The UE requested an always-on PDU session on indication of upper layers. -/
  ueRequested : Bool
  /-- The SMF local policy accepts it. -/
  smfPolicyOk : Bool
  /-- Home Routed roaming case. -/
  homeRouted : Bool
  /-- The V-SMF local policy accepts it. -/
  vsmfOk : Bool
  deriving Repr

/-- The SMF decision: accept when requested, the SMF agrees, and in the Home Routed case the
V-SMF also agrees. -/
@[req "REQ-23501-5.6.13-001" "REQ-23501-5.6.13-002"]
def alwaysOnDecision (r : AlwaysOnRequest) : Bool :=
  r.ueRequested && r.smfPolicyOk && (!r.homeRouted || r.vsmfOk)

/-- An always-on session needs the UE request, and in the Home Routed case the V-SMF
approval. -/
@[req "REQ-23501-5.6.13-002"]
theorem alwaysOn_needs_vsmf (r : AlwaysOnRequest) (h : alwaysOnDecision r = true) :
    r.ueRequested = true ∧ (r.homeRouted = true → r.vsmfOk = true) := by
  cases a : r.ueRequested <;> cases b : r.smfPolicyOk <;> cases c : r.homeRouted <;>
    cases d : r.vsmfOk <;> simp_all [alwaysOnDecision]

/-- The SMF reactivates an always-on session when the UE enters the NS-AoS of its S-NSSAI
(area-restricted) by running steps 3a to 4a of the Network Triggered Service Request. -/
@[req "REQ-23501-5.6.13-003"]
def mustReactivate (alwaysOn areaRestricted enteredNsAos : Bool) : Bool :=
  alwaysOn && areaRestricted && enteredNsAos

@[req "REQ-23501-5.6.13-003"]
theorem mustReactivate_iff (a b c : Bool) :
    mustReactivate a b c = true ↔ (a = true ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> simp [mustReactivate]

/-- Why a Service Request is sent. -/
inductive ServiceRequestTrigger where
  | uplinkData
  | signallingOnly
  | pagingResponse
  deriving DecidableEq, Repr

/-- The UE requests activation of user-plane resources of a PDU session: always for always-on
sessions, otherwise only if there is pending uplink data. -/
@[req "REQ-23501-5.6.13-004" "REQ-23501-5.6.13-005"]
def ueRequestsUpActivation (alwaysOn ulPending : Bool) (_t : ServiceRequestTrigger) : Bool :=
  alwaysOn || ulPending

theorem always_on_activated (p : Bool) (t : ServiceRequestTrigger) :
    ueRequestsUpActivation true p t = true := by simp [ueRequestsUpActivation]

theorem not_always_on_idle (t : ServiceRequestTrigger) :
    ueRequestsUpActivation false false t = false := by simp [ueRequestsUpActivation]

end FiveGLean.TS23501
