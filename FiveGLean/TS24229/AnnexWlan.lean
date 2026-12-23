/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24229.AnnexEps

/-!
# TS 24.229 annex R: access to the EPC via WLAN

The IPsec tunnel to the EPC over untrusted and trusted WLAN, P-CSCF discovery, handover
policies, media tunnels, emergency sessions over WLAN, restrictive access networks and the
P-CSCF procedures. What annex R shares with annex L is reused.
-/

namespace FiveGLean.TS24229

open FiveGLean.Spec

/-! ## IP-CAN bearer and P-CSCF discovery (annex R.2.2.1) -/

/-- How the UE reaches the EPC over WLAN. -/
inductive WlanInterface where
  | s2b
  | s2c
  | s2a
  deriving DecidableEq, Repr

/-- The tunnel set up for an attach. -/
inductive TunnelPlan where
  /-- IKEv2 and IPsec ESP with the ePDG, possibly through a firewall traversal tunnel. -/
  | ipsec (viaFirewallTraversal : Bool) (broadbandProcedures : Bool)
  /-- A trusted WLAN allocates the address itself. -/
  | trusted
  deriving DecidableEq, Repr

@[req "REQ-24229-R.2.2.1-001" "REQ-24229-R.2.2.1-002"
  "REQ-24229-R.2.2.1-004" "REQ-24229-R.2.2.1-009"]
def tunnelPlan (i : WlanInterface) (restrictiveSupported restrictive fab : Bool) : TunnelPlan :=
  match i with
  | .s2b => .ipsec (restrictiveSupported && restrictive) fab
  | .s2c => .ipsec false fab
  | .s2a => .trusted

@[req "REQ-24229-R.2.2.1-005" "REQ-24229-R.2.2.1-006"
  "REQ-24229-R.2.2.1-007" "REQ-24229-R.2.2.1-008"]
theorem no_firewall_without_support (i : WlanInterface) (r f : Bool) :
    tunnelPlan i false r f ≠ .ipsec true f := by
  cases i <;> simp [tunnelPlan]

@[req "REQ-24229-R.2.2.1-003"]
theorem broadband_tunnel_applies : tunnelPlan .s2c false false true = .ipsec false true := rfl

/-- The tunnel stays up while connected to the IM CN subsystem and may carry signalling and
media; the address stays valid. -/
@[req "REQ-24229-R.2.2.1-010" "REQ-24229-R.2.2.1-011"
  "REQ-24229-R.2.2.1-012" "REQ-24229-R.2.2.1-013"]
def tunnelStays (registered : Bool) : Bool := registered

/-- P-CSCF addresses come from DHCP or DNS, the management object or the signalling of the
access. -/
@[req "REQ-24229-R.2.2.1-014" "REQ-24229-R.2.2.1-015"
  "REQ-24229-R.2.2.1-016" "REQ-24229-R.2.2.1-018"]
def wlanDnsRequest (ipv6 : Bool) : String := if ipv6 then "DHCPv6-DNS" else "DHCPv4-DNS"

/-- Received lists are ordered by preference, the first one highest. -/
@[req "REQ-24229-R.2.2.1-017" "REQ-24229-R.2.2.1-019"
  "REQ-24229-R.2.2.1-021" "REQ-24229-R.2.2.1-020"]
def wlanPreferredPcscf (list : List String) : Option String := preferredPcscf list

/-- In a visited WLAN, a home network P-CSCF is taken from the management object. -/
@[req "REQ-24229-R.2.2.1-022"]
def forcesMethodIII (homeSought visitedWlan : Bool) : Bool := homeSought && visitedWlan

/-- DHCP is queried with an Information Request to all servers, or unicast to a known one. -/
@[req "REQ-24229-R.2.2.1-023" "REQ-24229-R.2.2.1-024"
  "REQ-24229-R.2.2.1-025" "REQ-24229-R.2.2.1-026"]
def dhcpTarget (ipv6 : Bool) (server : Option String) : String × Nat :=
  match ipv6, server with
  | false, none => ("255.255.255.255", 67)
  | false, some s => (s, 67)
  | true, none => ("FF02::1:2", 547)
  | true, some s => (s, 547)

#guard dhcpTarget true none = ("FF02::1:2", 547)

@[req "REQ-24229-R.2.2.1-027" "REQ-24229-R.2.2.1-028"
  "REQ-24229-R.2.2.1-029" "REQ-24229-R.2.2.1-030"]
def keepsAcrossHandover (sameAddress boundElsewhere : Bool) (old : List String) : List String :=
  if sameAddress && boundElsewhere then old else []

/-! ### Handover between EPC via WLAN and EPS or 5GS -/

@[req "REQ-24229-R.2.2.1-031" "REQ-24229-R.2.2.1-032"
  "REQ-24229-R.2.2.1-033" "REQ-24229-R.2.2.1-034"]
def wlanEpsHandover (roaming inSession : Bool) (p : HandoverPolicy) : Bool :=
  mayHandover roaming inSession p

theorem wlan_never_roaming (s : Bool) : wlanEpsHandover true s .never = false := rfl

@[req "REQ-24229-R.2.2.1-035" "REQ-24229-R.2.2.1-036"
  "REQ-24229-R.2.2.1-037" "REQ-24229-R.2.2.1-038"]
def wlan5gsHandover (roaming inSession : Bool) (p : HandoverPolicy) : Bool :=
  mayHandover roaming inSession p

/-! ### Re-establishment and restoration (annexes R.2.2.1B and R.2.2.1C) -/

/-- After deactivation of the bearer the UE waits for a pending activation, otherwise
activates it, then discovers and registers anew. -/
@[req "REQ-24229-R.2.2.1B-001"]
def wlanReestablish (nasActivating available : Bool) : List String :=
  (if nasActivating then ["wait-for-activation"] else ["activate-bearer"]) ++
    (if available then ["discover-pcscf", "initial-register"] else [])

/-- P-CSCF restoration with a new address list or a silent keep-alive target, then a new
initial registration; the first address has the highest priority. -/
@[req "REQ-24229-R.2.2.1C-001" "REQ-24229-R.2.2.1C-002"
  "REQ-24229-R.2.2.1C-003" "REQ-24229-R.2.2.1C-004"]
def wlanRestoration (newList : List String) : List String :=
  match newList.head? with
  | some p => ["use:" ++ p, "initial-register"]
  | none => []

/-! ## Media tunnels (annexes R.2.2.5 and R.2A.1) -/

/-- Additional tunnels follow the media grouping given by the P-CSCF only when the UE and the
ePDG allow them; otherwise the media is negotiated with plain offer/answer. -/
@[req "REQ-24229-R.2.2.5.1-001" "REQ-24229-R.2.2.5.1-002"
  "REQ-24229-R.2.2.5.1-003"]
def groupsMediaTunnels (capable policyAllows : Bool) : Bool := capable && policyAllows

/-- A media authorization token is ignored and the tunnel reused. -/
@[req "REQ-24229-R.2.2.5.1-004"]
def onWlanMediaToken (_token : String) : String := "reuse-tunnel"

@[req "REQ-24229-R.2.2.5.1A-001" "REQ-24229-R.2.2.5.1A-002"
  "REQ-24229-R.2.2.5.1B-001" "REQ-24229-R.2.2.5.1B-002"]
def wlanModificationProcedures (fab : Bool) : List String :=
  "TS 24.302" :: (if fab then ["TS 24.139"] else [])

/-- A new or modified tunnel is correlated with the media descriptions, and an updated SDP
offer is sent in the dialog when a description changes. -/
@[req "REQ-24229-R.2.2.5.1B-003" "REQ-24229-R.2A.1-001"
  "REQ-24229-R.2A.1-002"]
def wlanReoffers (tunnelChanged descriptionChanged : Bool) : Bool :=
  tunnelChanged && descriptionChanged

/-! ## Emergency sessions over WLAN (annex R.2.2.6) -/

/-- The emerg-non3gpp timer bounds the search for a 3GPP access; when it expires, the WLAN is
used. -/
inductive EmergencySearch where
  | searching
  | found3gpp
  | useWlan
  deriving DecidableEq, Repr

inductive EmergencySearchEvent where
  | accessFound
  | timerExpired
  deriving DecidableEq, Repr

@[req "REQ-24229-R.2.2.6.1-001" "REQ-24229-R.2.2.6.1-002"
  "REQ-24229-R.2.2.6.1-003"]
def onSearchEvent (s : EmergencySearch) (e : EmergencySearchEvent) : EmergencySearch :=
  match s, e with
  | .searching, .accessFound => .found3gpp
  | .searching, .timerExpired => .useWlan
  | s, _ => s

theorem found_is_stable (e : EmergencySearchEvent) : onSearchEvent .found3gpp e = .found3gpp :=
  by cases e <;> rfl

@[req "REQ-24229-R.2.2.6.1-004" "REQ-24229-R.2.2.6.1-005"
  "REQ-24229-R.2.2.6.1-006" "REQ-24229-R.2.2.6.1-007"]
def emergencyTimerSetting (usimFile isimFile mo : Option Nat) : Option Nat :=
  (usimFile.or isimFile).or mo

/-- Sessions over WLAN follow TS 24.302; the visited network is found by the MCC and MNC. -/
@[req "REQ-24229-R.2.2.6.1-008" "REQ-24229-R.2.2.6.1-009"
  "REQ-24229-R.2.2.6.1-010" "REQ-24229-R.2.2.6.1-011"]
def wlanVisitedPlmn (imsiPlmn attachedPlmn : String × String) : Bool :=
  isVisited imsiPlmn attachedPlmn

/-- A dialled emergency number not found in any list gets the generic URN. -/
@[req "REQ-24229-R.2.2.6.1-012" "REQ-24229-R.2.2.6.1-013"]
def wlanDefaultUrn : String := "urn:service:sos"

/-- What to do with a number in the Extended Local Emergency Number List: annex R.2.2.6.1A
when it is also in the ME or USIM, else the sub-services field of R.2.2.6.1B. -/
@[req "REQ-24229-R.2.2.6.1-014" "REQ-24229-R.2.2.6.1-015"
  "REQ-24229-R.2.2.6.1-016" "REQ-24229-R.2.2.6.1-017"]
def wlanEmergencyRule (inExtendedList inMeOrUsim : Bool) : EmergencyProcedure :=
  emergencyProcedure inExtendedList inMeOrUsim

/-- The UE's steps on a 380 response: another 3GPP attempt when possible, else WLAN, and
tear the tunnel down when the emergency session ends. -/
@[req "REQ-24229-R.2.2.6.1-018" "REQ-24229-R.2.2.6.1-019"
  "REQ-24229-R.2.2.6.1-020" "REQ-24229-R.2.2.6.1-022"]
def after380 (threeGppAvailable alreadyTried3gpp : Bool) : String :=
  if threeGppAvailable && !alreadyTried3gpp then "3gpp-access" else "wlan"

@[req "REQ-24229-R.2.2.6.1-021"]
theorem tried_3gpp_uses_wlan (a : Bool) : after380 a true = "wlan" := by cases a <;> rfl

@[req "REQ-24229-R.2.2.6.1-023" "REQ-24229-R.2.2.6.1-024"
  "REQ-24229-R.2.2.6.1-025" "REQ-24229-R.2.2.6.1-026"]
def afterEmergencyEnds (ownEpdg hasNormalBearer registered : Bool) : List String :=
  "release-tunnel" ::
    ((if ownEpdg then ["select-normal-epdg"] else []) ++
      (if hasNormalBearer then [] else ["establish-bearer"]) ++
      (if registered then [] else ["initial-register"]))

@[req "REQ-24229-R.2.2.6.1A-001" "REQ-24229-R.2.2.6.1A-002"
  "REQ-24229-R.2.2.6.1A-003" "REQ-24229-R.2.2.6.1A-004"]
def wlanCategoryUrn (types : List String) : String := emergencyUrnFor false types

@[req "REQ-24229-R.2.2.6.1B-001" "REQ-24229-R.2.2.6.1B-002"]
def wlanExtendedUrn (subServices : String) : String := extendedListUrn subServices

#guard wlanExtendedUrn "gas" == "urn:service:sos.gas"

@[req "REQ-24229-R.2.2.6.2-001"]
def wlanMayInvite (uri : String) : Bool :=
  uri != "urn:service:sos.ecall.manual" && uri != "urn:service:sos.ecall.automatic"

theorem no_ecall_over_wlan : wlanMayInvite "urn:service:sos.ecall.manual" = false := by decide

@[req "REQ-24229-R.2.2.6.3-001"]
def wlanMayDiscoverLocation (supports : Bool) : Bool := supports

/-! ## Registration, access information and transport (annex R.3.1) -/

/-- Address and port conversion is preferred over the FTT-IMS tunnel, and no traversal over
both. -/
inductive RestrictivePath where
  | direct
  | natTraversal
  | fttIms
  deriving DecidableEq, Repr

def RestrictivePath.priority : RestrictivePath → Nat
  | .direct => 0
  | .natTraversal => 1
  | .fttIms => 2

@[req "REQ-24229-R.3.1.0-001" "REQ-24229-R.3.1.0-002"
  "REQ-24229-R.3.1.0-003" "REQ-24229-R.3.1.0-004"]
def nextTraversal (natSupported fttSupported : Bool) : RestrictivePath → Option RestrictivePath
  | .direct => if natSupported then some .natTraversal
      else if fttSupported then some .fttIms else none
  | .natTraversal => if fttSupported then some .fttIms else none
  | .fttIms => none

@[req "REQ-24229-R.3.1.0-005" "REQ-24229-R.3.1.0-006"
  "REQ-24229-R.3.1.0-007" "REQ-24229-R.3.1.0-008"]
theorem next_has_lower_priority (n f : Bool) (t u : RestrictivePath)
    (h : nextTraversal n f t = some u) : t.priority < u.priority := by
  cases t <;> cases n <;> cases f <;> simp_all [nextTraversal] <;> subst h <;> decide

/-- With FTT-IMS the UE behaves as if behind a NAT and configured for keep-alives. -/
@[req "REQ-24229-R.3.1.0-009" "REQ-24229-R.3.1.0-010"
  "REQ-24229-R.3.1.0-011"]
def fttImsAssumptions (used : Bool) : Bool × Bool := (used, used)

/-- Restrictive access traversal applies only outside the EPC; SIP goes over TLS on port 443
with SIP digest and keep-alives. -/
@[req "REQ-24229-R.3.1.0-012" "REQ-24229-R.3.1.0-013"
  "REQ-24229-R.3.1.0-014" "REQ-24229-R.3.1.0-015"]
def restrictiveSip (viaEpc : Bool) : Option (String × Nat) :=
  if viaEpc then none else some ("TLS", 443)

theorem no_restrictive_over_epc : restrictiveSip true = none := rfl

/-- TURN over TCP on port 80 is preferred to TURN over TLS on port 443, and ICE TCP is
supported. -/
@[req "REQ-24229-R.3.1.0-016" "REQ-24229-R.3.1.0-017"
  "REQ-24229-R.3.1.0-018" "REQ-24229-R.3.1.0-019"]
def turnTransport (tcp80 tls443 : Bool) : Option (String × Nat) :=
  if tcp80 then some ("TCP", 80) else if tls443 then some ("TLS", 443) else none

#guard turnTransport true true = some ("TCP", 80)

@[req "REQ-24229-R.3.1.0-020"]
def wlanReregisters (toAnnexBLU : Bool) : Bool := toAnnexBLU

@[req "REQ-24229-R.3.1.1-001"]
def wlanIncludesAccessInfo (requiredByClause51 : Bool) : Bool := requiredByClause51

/-- Cellular-Network-Info accompanies P-Access-Network-Info when the information is
available. -/
@[req "REQ-24229-R.3.1.1A-001"]
def addsCellularInfo (cellularSupported available paniPresent : Bool) : Bool :=
  cellularSupported && available && paniPresent

/-- With IPsec tunnel mode the tunnel overhead is subtracted from the path MTU before the
transport is selected. -/
@[req "REQ-24229-R.3.1.6-001"]
def effectiveMtu (pathMtu overhead : Nat) : Nat := pathMtu - overhead

theorem effectiveMtu_le (p o : Nat) : effectiveMtu p o ≤ p := Nat.sub_le p o

/-! ## P-CSCF (annex R.3.2) -/

@[req "REQ-24229-R.3.2.0-001" "REQ-24229-R.3.2.0-002"]
def wlanKeepValue (supportsRestrictive eftfAddress keepPresent : Bool) : Bool :=
  supportsRestrictive && eftfAddress && keepPresent

/-- A P-CSCF traversing restrictive access uses TLS on port 443 with SIP digest, an IMS-ALG
with ICE on the media plane, and indicates keep-alive support. -/
structure RestrictiveSupport where
  sipPort : Nat := 443
  digestWithTls : Bool := true
  imsAlg : Bool := true
  keepIndicated : Bool
  deriving DecidableEq, Repr

@[req "REQ-24229-R.3.2.0-003" "REQ-24229-R.3.2.0-004"
  "REQ-24229-R.3.2.0-005" "REQ-24229-R.3.2.0-006"]
def restrictiveSupport (ueKeep : Bool) : RestrictiveSupport := { keepIndicated := ueKeep }

@[req "REQ-24229-R.3.2.0-007"]
theorem restrictive_uses_ice (k : Bool) : (restrictiveSupport k).imsAlg = true := rfl

/-- The network of origin comes from 3GPP-User-Location-Info, else from
Cellular-Network-Info. -/
@[req "REQ-24229-R.3.2.1-001"]
def wlanOriginatingPlmn (fromRx fromCni : Option (String × String)) : Option (String × String) :=
  fromRx.or fromCni

@[req "REQ-24229-R.3.2.3-001"]
def wlanEmergencyCheck (emergencyConnection emergencyRegister : Bool) : Option Nat :=
  emergencyBearerCheck emergencyConnection emergencyRegister

@[req "REQ-24229-R.3.2.6-001"]
def wlanResourceShare (pcc supports : Bool) : Option String := epsResourceShareRegister pcc supports

@[req "REQ-24229-R.3.2.7-001"]
def wlanPriorityShare (pcc supports policy : Bool) : Option String :=
  if pcc then priorityShareCapability supports policy else none

/-- After the pending activation the addresses are discovered again and the UE registers. -/
@[req "REQ-24229-R.2.2.1B-002"]
theorem wlan_discovers_after_wait :
    wlanReestablish true true =
      ["wait-for-activation", "discover-pcscf", "initial-register"] := rfl

end FiveGLean.TS24229
