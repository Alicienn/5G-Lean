/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29274.Conditions.CreateSessionResponse
import FiveGLean.TS29274.Conditions.DeleteSession

/-!
# TS 29.274 clause 7.2.3: when the elements of a Create Bearer Request are sent

The request travels from the PGW on S5, S8, S2a and S2b and from the SGW on S11
and S4. Rules that are the same as in the Create Session Response are linked
there.
-/

namespace FiveGLean.TS29274.CreateBearer

open FiveGLean.Spec
open FiveGLean.TS29274.Conditions
open FiveGLean.TS29274.Transport (Interface)

/-! ## Transaction identity and options -/

/-- What started the bearer procedure. -/
inductive Cause where
  | ueBearerModification | ueBearerAllocation | secondaryPdpContext | network
  deriving DecidableEq, Repr

/-- The Procedure Transaction Id on S5, S8, S4 and S11 when the UE asked for the
resources: the one of the Bearer Resource Command. -/
@[req "REQ-29274-7.2.3-006" "REQ-29274-7.2.3-007"]
def pti (c : Cause) (commandPti : Nat) (i : Interface) : Option Nat :=
  if (toPgw i || fromCore i) && c != .network then some commandPti else none

/-- Options for the UE go in the PCO when the UE or the network lacks ePCO, at
message and at bearer level. -/
@[req "REQ-29274-7.2.3-009" "REQ-29274-7.2.3-063"]
def pco (epcoUe epcoNetwork : Bool) (i : Interface) : Presence :=
  if (toPgw i || fromCore i) && !(epcoUe && epcoNetwork) then .may else .none

/-- The extended options need ePCO support in both the UE and the network. -/
@[req "REQ-29274-7.2.3-064"]
def extendedPco (epcoUe epcoNetwork : Bool) (i : Interface) : Presence :=
  if (toPgw i || i == .s11) && epcoUe && epcoNetwork then .may else .none

/-! ## Reporting actions and flags -/

/-- A Change Reporting, CSG Information Reporting or H(e)NB Information
Reporting action, when that reporting is to start or stop. -/
@[req "REQ-29274-7.2.3-013" "REQ-29274-7.2.3-014" "REQ-29274-7.2.3-015"]
def reportingAction (startOrStop : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i || fromCore i then startOrStop else none

/-- The PGW says that it supports fifteen EPS bearers. -/
@[req "REQ-29274-7.2.3-023"]
def extendedEbiFlag (supportsFifteen : Bool) (i : Interface) : Bool :=
  (toPgw i || fromAccess i) && supportsFifteen

/-- The bearer identity of a bearer to be created is not yet assigned: 0. -/
@[req "REQ-29274-7.2.3-048"]
def requestEbiValid (ebi : Nat) : Bool := ebi == 0

/-! ## PGW Change Info and the restoration that uses it -/

/-- The PGW Change Info on S5, S8 and S2b: sent when the PGW's control plane
address must change, and allowed for any other change of it. -/
@[req "REQ-29274-7.2.3-039" "REQ-29274-7.2.3-040"]
def changeInfoPresence (infoChanges addressChanges : Bool) (i : Interface) : Presence :=
  if !(toPgw i || i == .s2b) then .none
  else if addressChanges then .shall
  else if infoChanges then .may
  else .none

/-- Who triggered the restoration of the PDN connections. -/
inductive Restoration where
  | pgwTriggered | combinedSgwPgw
  deriving DecidableEq, Repr

/-- With PGW Change Info in a restoration, the message may carry the sender's
F-TEID: on S5, S8 and S2b when the PGW triggered it, on S11 for a combined
SGW-C/PGW-C. The value is the TEID the peer is to use in its response. -/
@[req "REQ-29274-7.2.3-043" "REQ-29274-7.2.3-044" "REQ-29274-7.2.3-045"
  "REQ-29274-7.2.3-046"]
def restorationSenderFteid (changeInfo : Bool) (r : Restoration) (responseTeid : Nat)
    (i : Interface) : Option (Presence × Nat) :=
  let right := match r with
    | .pgwTriggered => toPgw i || i == .s2b
    | .combinedSgwPgw => i == .s11
  if changeInfo && right then some (.may, responseTeid) else none

/-- The PGW may include its set FQDN, the alternative addresses or the
alternative FQDNs when that item changed. -/
@[req "REQ-29274-7.2.3-073" "REQ-29274-7.2.3-074" "REQ-29274-7.2.3-076"]
def changedSetItem (changed : Bool) : Presence := if changed then .may else .none

/-- The new control plane address of the PGW, when the old one must change. -/
@[req "REQ-29274-7.2.3-078"]
def newPgwAddress (mustChange : Bool) (address : Nat) : Option Nat :=
  if mustChange then some address else none

/-- A combined SGW/PGW may give its SGW-C address on S11. -/
@[req "REQ-29274-7.2.3-079"]
def newSgwcAddress (combined : Bool) (s11Address : Nat) : Option (Presence × Nat) :=
  if combined then some (.may, s11Address) else none

/-- Where the MME sends the Create Session Request in a combined restoration: the
new SGW-C address when one was given. -/
@[req "REQ-29274-7.2.3-080"]
def sessionRequestTarget (newSgwc : Option Nat) (current : Nat) : Nat := newSgwc.getD current

/-- With a new PGW address, the FQ-CSID and the Group Id whose PDN connections the
MME or ePDG is asked to set up again. -/
@[req "REQ-29274-7.2.3-081" "REQ-29274-7.2.3-082" "REQ-29274-7.2.3-084"
  "REQ-29274-7.2.3-085"]
def reestablishSets (newAddress : Bool) (fqCsid groupId : Option Nat) : Option Nat × Option Nat :=
  if newAddress then (fqCsid, groupId) else (none, none)

/-- With a new PGW address, the old control plane address whose PDN connections
are to be set up again. -/
@[req "REQ-29274-7.2.3-087"]
def reestablishAddress (newAddress : Bool) (oldAddress : Option Nat) : Option Nat :=
  if newAddress then oldAddress else none

/-- The PGW may allocate a new Group Id. -/
@[req "REQ-29274-7.2.3-089"]
def newGroupId (wanted : Bool) : Presence := if wanted then .may else .none

/-- The Group Id the connection has afterwards: a received one replaces the
earlier one, and without one the earlier one stays. -/
@[req "REQ-29274-7.2.3-090" "REQ-29274-7.2.3-091" "REQ-29274-7.2.8-078"]
def groupIdAfter (earlier received : Option Nat) : Option Nat := received.or earlier

/-! ## Bearer contexts -/

/-- The SGW's S1-U endpoint on S11 when S1-U is used. -/
@[req "REQ-29274-7.2.3-049"]
def s1uEndpoint (s1uUsed : Bool) (i : Interface) : Bool := i == .s11 && s1uUsed

/-- The PGW's S5/S8-U endpoint on S4, S5, S8 and S11 with GTP on S5/S8. -/
@[req "REQ-29274-7.2.3-051"]
def pgwUserEndpoint (gtp : Bool) (i : Interface) : Bool := gtp && (fromCore i || toPgw i)

/-- With PMIP the MME and SGSN ignore it. -/
@[req "REQ-29274-7.2.3-052"]
def pgwUserEndpointRead (gtp : Bool) (received : Option Nat) : Option Nat :=
  if gtp then received else none

/-- The SGW's S4-U endpoint on S4 when S4-U is used. -/
@[req "REQ-29274-7.2.3-054"]
def s4uEndpoint (s4uUsed : Bool) (i : Interface) : Bool := i == .s4 && s4uUsed

/-- The PGW's user plane endpoint of an access interface. -/
inductive AccessEndpoint where
  | s2bU | s2aU
  deriving DecidableEq, Repr

/-- Which access user plane endpoint the request has. -/
@[req "REQ-29274-7.2.3-055" "REQ-29274-7.2.3-056"]
def accessUserEndpoint : Interface → Option AccessEndpoint
  | .s2b => some .s2bU
  | .s2a => some .s2aU
  | _ => none

/-- The bearer's Charging Id: on S5, S8, S2a and S2b, and on S4 it may be sent
with GTP on S5/S8 for CAMEL charging. -/
@[req "REQ-29274-7.2.3-057" "REQ-29274-7.2.3-058" "REQ-29274-7.2.3-059"]
def chargingId (gtp : Bool) (i : Interface) : Presence :=
  if toPgw i || fromAccess i then .shall
  else if i == .s4 && gtp then .may
  else .none

/-- The vSRVCC indicator: the PGW may set it on S5 and S8, and the SGW forwards
it on S11. -/
@[req "REQ-29274-7.2.3-061" "REQ-29274-7.2.3-062"]
def vsrvccFlag (pgwNeeds received : Bool) (i : Interface) : Presence :=
  if toPgw i && pgwNeeds then .may
  else if i == .s11 && received then .shall
  else .none

/-- The Maximum Packet Loss Rate the PGW needs to send on S5 and S8. -/
@[req "REQ-29274-7.2.3-065"]
def pgwLossRate (needed : Option Nat) (i : Interface) : Option Nat :=
  if toPgw i then needed else none

/-- The SGW forwards it to the MME on S11. -/
@[req "REQ-29274-7.2.3-066"]
def sgwLossRate (received : Option Nat) (i : Interface) : Option Nat :=
  if i == .s11 then received else none

/-! ## Overload information -/

/-- The Period of Validity of this message's overload information: what is sent
and what the receiver reads. The rule is the one of the Delete Session Request. -/
@[req "REQ-29274-7.2.3-069" "REQ-29274-7.2.3-070" "REQ-29274-7.2.10.1-045"
  "REQ-29274-7.2.10.1-046"]
def periodOfValidity (metric validity : Nat) : Nat × Option Nat :=
  (DeleteSession.periodOfValiditySent metric validity,
    DeleteSession.periodOfValidityRead metric validity)

end FiveGLean.TS29274.CreateBearer
