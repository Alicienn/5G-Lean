/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29512.Types

/-!
# TS 29.512 annex C: wireless and wireline convergence access
-/

namespace FiveGLean.TS29512.Wwc

open FiveGLean.TS29512

/-- The 5G-RG may use LTE and EPC interworking, and the PCF and SMF duties of
clause 4.1.3 apply with the exceptions of the annex. -/
@[req "REQ-29512-C.2.1.2-001" "REQ-29512-C.2.1.3.1-001" "REQ-29512-C.2.1.3.2-001"]
def applicableDuties (base exceptions : List String) : List String :=
  base.filter fun d => !exceptions.contains d

/-- For IPTV rules the gate is "mulAccCtrl" of the traffic control data, not
"flowStatus". -/
@[req "REQ-29512-C.2.1.4.2-001"]
def iptvGate (iptv : Bool) (mulAccCtrl flowStatus : Option String) : Option String :=
  if iptv then mulAccCtrl else flowStatus

/-- "PS_DA_OFF" applies to a 5G-RG on W-5GAN in hybrid access. -/
@[req "REQ-29512-C.2.1.5-001"]
def psDataOffApplies (w5gan hybrid : Bool) : Bool := w5gan && hybrid

/-- A PDU session may have several UE addresses. -/
@[req "REQ-29512-C.2.1.6-001"]
def addAddress (addresses : List String) (a : String) : List String :=
  if addresses.contains a then addresses else addresses ++ [a]

/-! ## Create (C.3.2) -/

/-- The equipment identifier of a gateway. -/
inductive Pei where
  | mac (address : String)
  | imei (digits : String)
  | imeisv (digits : String)
  deriving DecidableEq, Repr

/-- A wireline only UE has a MAC address; one with 3GPP access technology its
IMEI or IMEISV. -/
@[req "REQ-29512-C.3.2.1-001" "REQ-29512-C.3.2.1-002" "REQ-29512-C.3.2.1-003"]
def validPei (supports3gpp : Bool) : Pei → Bool
  | .mac _ => !supports3gpp
  | _ => supports3gpp

/-- The wireline access technology may be given. -/
@[req "REQ-29512-C.3.2.1-004"]
def wirelineTechnology (tech : Option String) : List (String × String) :=
  tech.toList.map ("ratType", ·)

/-- With multicast access control information from the UDR, a PCC rule is
authorised for it, at creation and on updates. -/
@[req "REQ-29512-C.3.2.2-001" "REQ-29512-C.3.3.2-001"]
def iptvProvision (info : Option (List (String × Bool))) : Option (List (String × Bool)) := info

/-! ## Update, IPTV and delete (C.3.4, C.3.5) -/

/-- Additional and released IPv6 prefixes by the features. -/
@[req "REQ-29512-C.3.4.1-001" "REQ-29512-C.3.4.1-002"]
def prefixAttributes (f : Features) (released : Bool) (count : Nat) : List String :=
  if f.has "UnlimitedMultiIpv6Prefix" && 1 < count then
    [if released then "multiRelIpv6Prefixes" else "multiIpv6Prefixes"]
  else if f.has "MultiIpv6AddrPrefix" && 0 < count then
    [if released then "addRelIpv6AddrPrefixes" else "addIpv6AddrPrefixes"]
  else []

/-- The wireline location of a user location report. -/
structure WirelineLocation where
  gli : Option String := none
  lineType : Option String := none
  hfcNodeId : Option String := none
  gci : Option String := none
  deriving DecidableEq, Repr

/-- DSL or PON access reports the line identifier and type, cable access the HFC
node identifier; both in "n3gaLocation". -/
@[req "REQ-29512-C.3.4.1-003" "REQ-29512-C.3.4.1-004" "REQ-29512-C.3.4.1-005"
  "REQ-29512-C.3.4.1-006"]
def validLocation (cable : Bool) (l : WirelineLocation) : Bool :=
  if cable then l.hfcNodeId.isSome else l.gli.isSome

/-- Hybrid access is a MA PDU session over NG-RAN and W-5GAN or over EPC and
W-5GAN. -/
@[req "REQ-29512-C.3.4.1-007" "REQ-29512-C.3.4.1-008" "REQ-29512-C.3.4.1-009"]
def hybridAccesses (overEpc : Bool) : List String :=
  [if overEpc then "EPC/E-UTRAN" else "NG-RAN", "W-5GAN"]

/-- On "5G_RG_JOIN" or "5G_RG_LEAVE" with "WWC", the multicast addresses are
reported. -/
@[req "REQ-29512-C.3.4.2-001" "REQ-29512-C.3.4.2-002"]
def multicastReport (f : Features) (joined : Bool) (addresses : List (String × Option String)) :
    Option (String × List (String × Option String)) :=
  if f.has "WWC" then
    some (if joined then "5G_RG_JOIN" else "5G_RG_LEAVE", addresses)
  else none

/-- On deletion the wireline location is given, with the global cable identifier
possibly; RAN and NAS causes do not apply over W-5GAN. -/
@[req "REQ-29512-C.3.5.1-001" "REQ-29512-C.3.5.1-002" "REQ-29512-C.3.5.1-003"
  "REQ-29512-C.3.5.1-004"]
def deleteLocation (cable : Bool) (l : WirelineLocation) : Bool := validLocation cable l

@[req "REQ-29512-C.3.5.1-005" "REQ-29512-C.3.5.1-006"]
def releaseCauses (w5gan : Bool) (causes : List String) : List String :=
  if w5gan then [] else causes

theorem releaseCauses_w5gan (l) : releaseCauses true l = [] := rfl

/-! ## Multicast and hybrid access policy (C.3.6) -/

/-- A PCC rule per multicast channel with its access control value. -/
@[req "REQ-29512-C.3.6.1-001" "REQ-29512-C.3.6.1-002" "REQ-29512-C.3.6.1-003"]
def channelRules (channels : List (String × Bool)) : List (String × String) :=
  channels.map fun c => (c.1, if c.2 then "ALLOWED" else "NOT_ALLOWED")

/-- A single PDU session uses one access at a time; a MA PDU session requested in
EPC keeps ATSSS control on handover to 5GC. -/
@[req "REQ-29512-C.3.6.2.2-001" "REQ-29512-C.3.6.2.4-001"]
def hybridAccessCount (maSession : Bool) : Nat := if maSession then 2 else 1

/-- The PCF may compare the TNAP identifiers of the UDR with that of the
location and apply other policies. -/
@[req "REQ-29512-C.3.6.3-001" "REQ-29512-C.3.6.3-002"]
def atListedTnap (listed : List String) (current : Option String) : Bool :=
  current.any listed.contains

end FiveGLean.TS29512.Wwc
