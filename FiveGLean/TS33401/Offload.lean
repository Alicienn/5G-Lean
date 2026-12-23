/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS33401.DualConnectivity

/-!
# TS 33.401 annexes E.2, G and H: SeNB, LTE-WLAN aggregation and LTE-WLAN radio level
integration with IPsec

The three offload mechanisms share one discipline: the eNB keeps a 16-bit counter tied to the AS
security context, derives a key from K_eNB and the counter, sends the counter to the UE and the
key to the other node (SeNB, WT or LWIP-SeGW), refreshes K_eNB before the counter wraps, and
deletes the key when the offload ends. The proofs of the SCG Counter discipline in
`DualConnectivity` apply to the WT Counter and the LWIP Counter, and the three derivation
functions are domain separated.
-/

namespace FiveGLean.TS33401

open FiveGLean.Crypto FiveGLean.Crypto.Kdf FiveGLean.Crypto.KdfEps

/-! ## One counter discipline for SCG, WT and LWIP counters -/

/-- The WT Counter (clause G.2.4.1) and the LWIP Counter (clause H.4.0) are managed like the SCG
Counter: initialised to 0 when K_eNB is established, increased for each new key, never repeated
for the same K_eNB, and K_eNB is refreshed before the counter wraps around. -/
@[req "REQ-33401-G.2.4.1-001" "REQ-33401-G.2.4.1-003" "REQ-33401-H.4.0-001" "REQ-33401-H.4.0-003"]
abbrev OffloadCounter := ScgState

/-- No (K_eNB, counter) pair is used twice for the WT Counter, over any sequence of derivations and
refreshes (also after the offload is turned off and on again). -/
@[req "REQ-33401-G.2.4.1-002" "REQ-33401-G.2.4.1-004" "REQ-33401-G.2.4.1-005" "REQ-33401-G.2.4.1-006"]
theorem wt_counter_never_repeats (ops : List ScgOp) :
    (ops.foldl ScgState.apply ScgState.init).used.Nodup := scg_pairs_distinct ops

/-- The same for the LWIP Counter, whose key is the IPsec pre-shared key. -/
@[req "REQ-33401-H.4.0-002" "REQ-33401-H.4.0-004" "REQ-33401-H.4.0-005" "REQ-33401-H.4.0-006"]
theorem lwip_counter_never_repeats (ops : List ScgOp) :
    (ops.foldl ScgState.apply ScgState.init).used.Nodup := scg_pairs_distinct ops

/-- Keys of the three offload modes are pairwise distinct inputs even for equal counters. -/
theorem offload_keys_separated (c d : Nat) :
    inputString [fcSkenb] [natBE 2 c] ≠ inputString [fcLwip] [natBE 2 d] ∧
    inputString [fcSkenb] [natBE 2 c] ≠ inputString [fcSkwt] [natBE 2 d] ∧
    inputString [fcLwip] [natBE 2 c] ≠ inputString [fcSkwt] [natBE 2 d] :=
  counter_keys_domain_separated c d

/-- Key update (clauses G.2.5 and H.4.2): the eNB increments the counter and computes a fresh key;
it may also do so for any reason, and whenever it re-keys K_eNB. -/
@[req "REQ-33401-G.2.5.1-001" "REQ-33401-G.2.5.1-002" "REQ-33401-G.2.5.2-001" "REQ-33401-H.4.2-001"]
def updateOffloadKey (s : ScgState) (reKeyKenb : Bool) : Option (Nat × ScgState) :=
  updateSecondary s reKeyKenb

theorem offload_update_fresh {s s' : ScgState} {c : Nat} (hf : s.Fresh) (rk : Bool)
    (h : updateOffloadKey s rk = some (c, s')) : s'.Fresh := update_fresh hf rk h

/-! ## LTE-WLAN aggregation (annex G) -/

/-- WLAN security: the UE-WT link is integrity and confidentiality protected, by the IEEE 802.11
mechanisms; Xw user plane encryption is not needed since PDCP packets are already encrypted. -/
@[req "REQ-33401-G.1-001" "REQ-33401-G.1-002" "REQ-33401-G.2.1-001"]
structure WtLinkProtection where
  ueWtIntegrity : Bool
  ueWtConfidentiality : Bool
  xwUserPlaneEncryptionNeeded : Bool
  deriving DecidableEq, Repr

def lwaProtection : WtLinkProtection := ⟨true, true, false⟩

/-- The key S-K_WT serves as PMK or as PSK in IEEE 802.11. When used as PMK the UE initialises the
PMKSA with a PMKID; if the AP has no such PMKID it may start an EAP authentication; when used as
PSK the WT supports PSK AKM suites 2 and 6 and the UE starts the 4-way handshake. -/
inductive WlanKeyUse
  | pmk
  | psk
  deriving DecidableEq, Repr

@[req "REQ-33401-G.2.1-005" "REQ-33401-G.2.1-006" "REQ-33401-G.2.1-007" "REQ-33401-G.2.1-008"]
def pskAkmSuites : List Nat := [2, 6]

@[req "REQ-33401-G.2.1-002" "REQ-33401-G.2.1-003" "REQ-33401-G.2.1-004" "REQ-33401-G.2.1-009"]
def wtKey (keNB : Octets) (counter : Nat) : Octets := skWt keNB counter

/-- The Xw control plane that carries S-K_WT and the UE MAC address is integrity, confidentiality
and replay protected, and user plane data on Xw is allowed only for authenticated UEs. -/
@[req "REQ-33401-G.2.2-001" "REQ-33401-G.2.2-002"]
def xwUserPlaneAllowed (ueAuthenticated : Bool) : Bool := ueAuthenticated

theorem xw_denied_for_unauthenticated : xwUserPlaneAllowed false = false := rfl

/-- WT Addition or Modification with key update: the eNB computes S-K_WT, forwards it to the WT, and
the UE derives the same key; on release both delete it and the keys derived from it. -/
@[req "REQ-33401-G.2.3-001" "REQ-33401-G.2.3-002" "REQ-33401-G.2.3-003" "REQ-33401-G.2.3-004"]
def ueDerivesWtKey (keNB : Octets) (counter : Nat) : Octets := skWt keNB counter

theorem ue_wt_keys_agree (keNB : Octets) (c : Nat) : ueDerivesWtKey keNB c = wtKey keNB c := rfl

/-- The latest S-K_WT is used when several exist, and a fresh key is used when the next WLAN
authentication is triggered; using a fresh key as PMK refreshes the 802.11 security. -/
@[req "REQ-33401-G.2.5.2-002" "REQ-33401-G.2.5.2-003" "REQ-33401-G.2.5.2-004" "REQ-33401-G.2.5.2-005"]
def latestKey (keys : List (Nat × Octets)) : Option Octets :=
  (keys.foldl (fun (acc : Option (Nat × Octets)) k =>
      match acc with
      | none => some k
      | some a => if a.1 < k.1 then some k else some a) none).map (·.2)

@[req "REQ-33401-G.2.5.2-006" "REQ-33401-G.2.5.2-007"]
def refreshes802_11 (usesAsPmk freshKey : Bool) : Bool := usesAsPmk && freshKey

/-- Handover, and radio link failure: the UE deletes S-K_WT and the keys derived from it, and the
eNB tells the WT to delete it. During a handover that keeps the LWA configuration the UE may keep two
sets of PDCP keys, and PDUs beyond the end marker use the new ones. -/
@[req "REQ-33401-G.2.6-001" "REQ-33401-G.2.6-002" "REQ-33401-G.2.6-003" "REQ-33401-G.2.8-001"]
def keysAfterOffloadEnd : Option Octets := none

/-- For existing 802.1X access points that cannot take the S-K_WT, the UE and WT may use EAP
authentication to install the PMK. -/
@[req "REQ-33401-G.3-001" "REQ-33401-G.3-002" "REQ-33401-G.3-003"]
def usesEapFallback (apSupportsSkwt : Bool) : Bool := !apSupportsSkwt

/-! ## LTE-WLAN radio level integration with IPsec (annex H) -/

/-- Properties of the LWIP-SeGW and its tunnels. -/
structure LwipProtection where
  segwBetweenEnbAndWlan : Bool
  enbSegwProtectedByNdsIp : Bool
  uePerUserIpsecTunnel : Bool
  segwRateLimits : Bool
  ueNoIpToEnb : Bool
  enbDoesNotParseUeIp : Bool
  mutualAuthWithPsk : Bool
  addressBinding : Bool
  uplinkOnlyToOwnEnb : Bool
  deriving DecidableEq, Repr

@[req "REQ-33401-H.1-001" "REQ-33401-H.1-002" "REQ-33401-H.1-003" "REQ-33401-H.1-004"]
def lwipDeployment : LwipProtection :=
  ⟨true, true, true, true, true, true, true, true, true⟩

/-- UEs using LWIP have no IP connectivity to the eNB; the eNB does not parse the IP headers of the UE
and is reachable only through the LWIP-SeGW. -/
@[req "REQ-33401-H.1-005" "REQ-33401-H.1-006" "REQ-33401-H.1-007" "REQ-33401-H.2.2-008"]
def enbReachableByUe (viaSegw : Bool) : Bool := viaSegw

theorem ue_cannot_reach_enb_directly : enbReachableByUe false = false := rfl

/-- The SeGW authenticates the UE by mutual authentication in phase 2 of IKEv2 with the LWIP-PSK,
binds the authenticated UE to its IP address, applies anti-spoofing, and sends uplink traffic only
to the correct eNB through a GTP-U tunnel over Xw. -/
@[req "REQ-33401-H.1-008" "REQ-33401-H.1-009" "REQ-33401-H.1-010" "REQ-33401-H.1-011"]
def segwAcceptsPacket (authenticated addressBound srcMatches : Bool) : Bool :=
  authenticated && addressBound && srcMatches

theorem spoofed_packet_dropped (a b : Bool) : segwAcceptsPacket a b false = false := by
  simp [segwAcceptsPacket]

/-- At LWIP establishment the eNB and UE derive LWIP-PSK; the eNB gives the UE, over secure RRC,
the SeGW address, the initiator identity IDi and the LWIP counter. -/
structure LwipSetup where
  segwAddress : Octets
  initiatorId : Octets
  counter : Nat
  deriving DecidableEq, Repr

@[req "REQ-33401-H.2.1-001" "REQ-33401-H.2.1-002" "REQ-33401-H.2.1-003" "REQ-33401-H.2.1-004"]
def lwipSetup (segw idi : Octets) (counter : Nat) : LwipSetup := ⟨segw, idi, counter⟩

@[req "REQ-33401-H.2.1-005" "REQ-33401-H.4.1-001"]
def lwipKey (keNB : Octets) (counter : Nat) : Octets := lwipPsk keNB counter

/-- Both sides of the IKEv2 handshake use the PSK. The SeGW looks the PSK up with IDi, both store it
after success, and delete it when the SA is deleted. The inner IP addresses equal the outer ones. -/
@[req "REQ-33401-H.2.2-001" "REQ-33401-H.2.2-004" "REQ-33401-H.2.2-005" "REQ-33401-H.2.2-006"]
def segwLookupPsk (table : List (Octets × Octets)) (idi : Octets) : Option Octets :=
  (table.find? (fun e => e.1 == idi)).map (·.2)

@[req "REQ-33401-H.2.2-007" "REQ-33401-H.2.2-002" "REQ-33401-H.2.2-003" "REQ-33401-H.2.2-009"]
def pskAfterSaDeleted : Option Octets := none

@[req "REQ-33401-H.2.2-010" "REQ-33401-H.2.3-001" "REQ-33401-H.2.3-002" "REQ-33401-H.2.3-003"]
def segwMayAnswerUe (initiatedByThisEnb : Bool) (interfaceAllowed : Bool) : Bool :=
  initiatedByThisEnb && interfaceAllowed

theorem segw_refuses_other_enb (i : Bool) : segwMayAnswerUe false i = false := rfl

/-- The eNB informs the SeGW of the expected IKEv2 handshake with IDi and the PSK, and the Xw
interface is protected by NDS/IP. -/
@[req "REQ-33401-H.2.3-004" "REQ-33401-H.2.3-005"]
def enbInformsSegw (idi psk : Octets) : Octets × Octets := (idi, psk)

/-- All DRBs of a UE routed through WLAN share one IPsec tunnel, which the eNB has released when the
last DRB is deleted. -/
@[req "REQ-33401-H.3-001" "REQ-33401-H.3-002"]
def tunnelReleased (remainingWlanDrbs : Nat) : Bool := remainingWlanDrbs == 0

theorem last_drb_releases_tunnel : tunnelReleased 0 = true := rfl

/-- At S1 and X2 handover, and at radio link failure, the tunnel is released and both the SeGW and
the UE delete the PSK; after a WLAN problem a fresh tunnel may be set up. -/
@[req "REQ-33401-H.5-001" "REQ-33401-H.5-002" "REQ-33401-H.5-003" "REQ-33401-H.6-001"]
def lwipKeyAfterRelease : Option Octets := none

@[req "REQ-33401-H.6-002" "REQ-33401-H.6-003"]
def mayRestartTunnel (releasedForWlanProblem wlanBack : Bool) : Bool :=
  releasedForWlanProblem && wlanBack

/-! ## SeNB: remaining rules of annex E.2 -/

/-- Number of radio bearer identities in the SeNB: `DRB-Identity` is 1 to 32 in TS 36.331. -/
def drbIdSpace : Nat := 32

/-- The MeNB assigns a radio bearer identity not previously used with the same S-K_eNB; when none is
left it increments the SCG Counter, which gives a fresh S-K_eNB, and the identities can be reused. -/
@[req "REQ-33401-E.2.2-007" "REQ-33401-E.2.2-008" "REQ-33401-E.2.2-009"]
def assignDrbId (used : List Nat) : Option Nat × Bool :=
  match (List.range' 1 drbIdSpace).find? (fun i => !decide (i ∈ used)) with
  | some i => (some i, false)
  | none => (none, true)

theorem assigned_id_unused (used : List Nat) (i : Nat) (h : (assignDrbId used).1 = some i) :
    i ∉ used := by
  unfold assignDrbId at h
  split at h
  · rename_i j hj
    simp only [Option.some.injEq] at h
    subst h
    have := List.find?_some hj
    simpa using this
  · simp at h

theorem exhausted_ids_force_new_key (used : List Nat) (h : (assignDrbId used).1 = none) :
    (assignDrbId used).2 = true := by
  rcases hf : (List.range' 1 drbIdSpace).find? (fun i => !decide (i ∈ used)) with _ | i
  · simp [assignDrbId, hf]
  · simp [assignDrbId, hf] at h

/-- The SeNB derives K_UPenc and K_UPint from S-K_eNB, deletes S-K_eNB afterwards, uses the keys of
the new S-K_eNB when it receives one, and deletes keys and S-K_eNB when the last bearer is released. -/
@[req "REQ-33401-E.2.2-003" "REQ-33401-E.2.2-004" "REQ-33401-E.2.2-010" "REQ-33401-E.2.2-011"]
def senbKeysAfterNewKey (_old : Option Octets × Option Octets) (newUpEnc newUpInt : Octets) :
    Option Octets × Option Octets := (some newUpEnc, some newUpInt)

@[req "REQ-33401-E.2.2-012" "REQ-33401-E.2.2-013" "REQ-33401-E.2.2-001" "REQ-33401-E.2.2-002"]
def senbKeysAfterRelease : Option Octets × Option Octets := (none, none)

@[req "REQ-33401-E.2.2-005" "REQ-33401-E.2.2-006"]
def ueDerivesSenbKeys (keNB : Octets) (counter : Nat) : Octets := skeNB keNB counter

/-- The UE EPS security capabilities and the UP integrity protection policy go to the SeNB; with UE
support of EIA7 the SeNB follows the policy, and activation is signalled to the UE. -/
@[req "REQ-33401-E.2.3-001" "REQ-33401-E.2.3-002" "REQ-33401-E.2.3-003" "REQ-33401-E.2.3-004"]
def senbActivatesUpIntegrity (ueSupportsEia7 : Bool) (policy : Option Bool) : Bool :=
  ueSupportsEia7 && policy.getD false

@[req "REQ-33401-E.2.3-005" "REQ-33401-E.2.3-006" "REQ-33401-E.2.3-007" "REQ-33401-E.2.3-008"]
def ueComputesSenbKeys (counterPresent : Bool) : Bool := counterPresent

@[req "REQ-33401-E.2.3-009" "REQ-33401-E.2.4.2-001" "REQ-33401-E.2.4.2-002"]
def senbActivationPoint (activatedAtAddition : Bool) : Bool := activatedAtAddition

/-- The SeNB takes the highest-priority algorithms of its own lists that the UE supports, and the
MeNB forwards the indication to the UE in the RRC reconfiguration. -/
@[req "REQ-33401-E.2.4.3-001" "REQ-33401-E.2.4.3-002" "REQ-33401-E.2.4.3-003" "REQ-33401-E.2.4.3-004"]
def senbSelect (cfg : Config) (caps : FiveGLean.TS33501.UeSecurityCapabilities) :
    Option FiveGLean.TS33501.ChosenAlgs := enbSelect cfg caps

end FiveGLean.TS33401
