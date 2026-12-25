/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29244.SessionCoherence
import FiveGLean.TS29244.Session.Rules
import FiveGLean.TS29244.Ie.Part1
import FiveGLean.TS29244.Ie.Part2
import FiveGLean.TS29244.Ie.Part3
import FiveGLean.TS29244.Ie.Part5
import FiveGLean.TS29244.Ie.Part6

/-!
# TS 29.244 clause 7.5: session messages and IEs as the CP function fills them

The establishment of a session over a reference point, the flags of the PFCPSEReq-Flags and
PFCPSMReq-Flags IEs, the CHOOSE bits of the UE IP Address IE, the UE IP address Pool Identity
IEs, the SDF filters of an Ethernet Packet Filter and the parameters of duplicated packets.
-/

namespace FiveGLean.TS29244.SessionSending

open FiveGLean.Spec
open FiveGLean.TS29244

/-! ## Session Establishment (clause 7.5.2.1) -/

/-- A Session Establishment Request is put on a reference point by the CP function only, and
on the reference points of its message type; the UP function then creates the session. -/
@[req "REQ-29244-7.5.2.1-001"]
def establishOver (iface : Session.Iface) (sender : Session.PfcpRole) (p : N4Pair)
    (rules : List PfcpRule) (valid : PfcpRule → Bool) : N4Pair :=
  if sender == Session.establishmentRequest.sender && Session.establishmentRequest.appl.on iface
  then establishStep p rules valid
  else p

/-! ## Flags (clauses 7.5.2.1 and 7.5.4.1) -/

/-- The single value octet of a flag bitmap, from the flags and whether each is to be set. -/
def flagOctet (bits : List (Ie.Flag × Bool)) : UInt8 :=
  bits.foldl (fun acc b => if b.2 then acc ||| UInt8.ofNat (2 ^ (b.1.bit - 1)) else acc) 0

/-- A flags IE is included when at least one of its flags is set. -/
def flagsIe (type : Nat) (bits : List (Ie.Flag × Bool)) : Option IE :=
  if flagOctet bits == 0 then none else some { kind := type, content := [flagOctet bits] }

/-- What a CP function knows when it fills the PFCPSEReq-Flags. -/
structure EstablishmentFacts where
  reestablishing : Bool := false
  upAllocatesFTeid : Bool := false
  upAllocatesUeIp : Bool := false
  vSmfSupportsHrSbo : Bool := false
  pduSessionInHrSbo : Bool := false
  peerIsVplmnLocalPsa : Bool := false
  smfSset : Bool := false
  upfSset : Bool := false
  smfMpas : Bool := false
  upfMpas : Bool := false
  excludeFromRestoration : Bool := false

/-- The PFCPSEReq-Flags IE of a Session Establishment Request: RESTI on a re-establishment in
which the UP function allocates the F-TEID or the UE address, HRSBOM towards the V-UPF local
PSA of a session in HR-SBO mode, EPRI when both functions support SSET or MPAS and the
session is to be left out of the restoration. -/
@[req "REQ-29244-7.5.2.1-034" "REQ-29244-7.5.2.1-036" "REQ-29244-7.5.2.1-037"]
def establishmentFlags (f : EstablishmentFacts) : Option IE :=
  flagsIe Ie.pfcpseReqFlags.type
    [(Ie.PfcpseReqFlags.resti, f.reestablishing && (f.upAllocatesFTeid || f.upAllocatesUeIp)),
     (Ie.PfcpseReqFlags.hrsbom,
      f.vSmfSupportsHrSbo && f.pduSessionInHrSbo && f.peerIsVplmnLocalPsa),
     (Ie.PfcpseReqFlags.epri,
      (f.smfSset && f.upfSset || f.smfMpas && f.upfMpas) && f.excludeFromRestoration)]

/-- What a CP function knows when it fills the PFCPSMReq-Flags. -/
structure ModificationFacts where
  dropBuffered : Bool := false
  queryAllUrrs : Bool := false
  pauseCharging : Bool := false
  resumeCharging : Bool := false
  vSmfSupportsHrSbo : Bool := false
  pduSessionInHrSbo : Bool := false
  peerIsVplmnLocalPsa : Bool := false

/-- The PFCPSMReq-Flags IE of a Session Modification Request. -/
@[req "REQ-29244-7.5.4.1-047"]
def modificationFlags (f : ModificationFacts) : Option IE :=
  flagsIe Ie.pfcpsmReqFlags.type
    [(Ie.PfcpsmReqFlags.drobu, f.dropBuffered),
     (Ie.PfcpsmReqFlags.qaurr, f.queryAllUrrs),
     (Ie.PfcpsmReqFlags.sumpc, f.pauseCharging),
     (Ie.PfcpsmReqFlags.rumuc, f.resumeCharging),
     (Ie.PfcpsmReqFlags.hrsbom,
      f.vSmfSupportsHrSbo && f.pduSessionInHrSbo && f.peerIsVplmnLocalPsa)]

/-! ## UE IP address requests (clauses 7.5.2.2 and 7.5.2.7) -/

/-- The UE IP Address IE with which the CP function asks the UP function to assign an IPv4
address (CHV4, bit 5) or an IPv6 address or prefix (CHV6, bit 6). -/
@[req "REQ-29244-7.5.2.2-045" "REQ-29244-7.5.2.7-009"]
def chooseUeIpAddress (upSupportsAllocation wantIpv4 wantIpv6 : Bool) : Option IE :=
  flagsIe Ie.ueIpAddress.type
    [(⟨0, 5⟩, upSupportsAllocation && wantIpv4), (⟨0, 6⟩, upSupportsAllocation && wantIpv6)]

/-! ## UE IP address pools (clause 7.5.2.2) -/

/-- The UE IP address Pool Identity IEs for the pool of the IPv4 address and that of the IPv6
address, when each is requested: two IEs when the identities differ, the IPv4 one first. -/
@[req "REQ-29244-7.5.2.2-028"]
def poolIdentityIes (ipv4Pool ipv6Pool : Option (List UInt8)) : List IE :=
  let encode := fun p => Ie.ueIpAddressPoolIdentity.encode [some (.bytes p)]
  if ipv4Pool == ipv6Pool then ipv4Pool.toList.map encode
  else ipv4Pool.toList.map encode ++ ipv6Pool.toList.map encode

/-! ## Ethernet packet filters (clause 7.5.2.2) -/

/-- Ethertypes of an IPv4 and of an IPv6 payload. -/
def ipEthertypes : List Nat := [0x0800, 0x86DD]

/-- The SDF Filter IEs of an Ethernet Packet Filter: when packet filtering is required and the
Ethertype indicates an IP payload, they describe the IP Packet Filter Set, one IE per
filter. -/
@[req "REQ-29244-7.5.2.2-104"]
def ethernetSdfFilters (filteringRequired : Bool) (ethertype : Nat)
    (ipFilterSet : List Ie.Env) : List IE :=
  if filteringRequired && ipEthertypes.contains ethertype then
    ipFilterSet.map Ie.sdfFilter.encode
  else []

/-! ## Duplicated traffic (clause 7.5.2.3) -/

/-- The parameters applied to the duplicated packets: those of the Redundant Transmission
Parameters IE and, for every other IE type, those of the Forwarding Parameters IE. -/
@[req "REQ-29244-7.5.2.3-015"]
def duplicateParameters (forwarding redundant : List IE) : List IE :=
  redundant ++ forwarding.filter (fun f => !redundant.any (·.kind == f.kind))

end FiveGLean.TS29244.SessionSending
