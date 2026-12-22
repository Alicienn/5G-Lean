/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29507.Update

/-!
# TS 29.507 annex B: wireless and wireline convergence access
-/

namespace FiveGLean.TS29507.Wireline

open FiveGLean.Spec FiveGLean.TS29507
open FiveGLean.TS29571 (WirelineServiceAreaRestriction RestrictionType)

/-- The kinds of residential gateway of annex B. -/
inductive Gateway where
  /-- 5G-BRG, broadband gateway. -/
  | brg5g
  /-- 5G-CRG, cable gateway. -/
  | crg5g
  | fnBrg
  | fnCrg
  deriving DecidableEq, Repr

/-- The access of the gateway. -/
inductive Access where
  | ngRan | wireline
  deriving DecidableEq, Repr

/-- FN gateways only connect over wireline access. -/
def Gateway.fn : Gateway → Bool
  | .fnBrg | .fnCrg => true
  | _ => false

/-- Clause 4.1.2 applies, except that roaming only exists for a 5G-RG over NG-RAN. -/
@[req "REQ-29507-B.2.1.2-001"]
def roamingAllowed (g : Gateway) (a : Access) : Bool := !g.fn && a == .ngRan

theorem fn_never_roams (g : Gateway) (a : Access) (h : g.fn = true) :
    roamingAllowed g a = false := by simp [roamingAllowed, h]

/-- The policy elements of the access and mobility policy. -/
inductive PolicyElement where
  | ueAmbr | rfsp | serviceAreaRestriction | wirelineServiceAreaRestriction
  deriving DecidableEq, Repr

/-- Which policy elements apply to a gateway on an access: over wireline access neither UE-AMBR
nor RFSP; the 3GPP service area restriction only for a 5G-RG over NG-RAN; the wireline
restriction for FN-CRG and 5G-RG over wireline; UE-AMBR control by the visited network only for
a 5G-RG over 3GPP access. -/
@[req "REQ-29507-B.3.2.2.1-001" "REQ-29507-B.3.2.2.1-002" "REQ-29507-B.3.2.2.1-003"
  "REQ-29507-B.3.2.2.1-004"]
def applies (g : Gateway) (a : Access) : PolicyElement → Bool
  | .ueAmbr => a == .ngRan
  | .rfsp => a == .ngRan
  | .serviceAreaRestriction => !g.fn && a == .ngRan
  | .wirelineServiceAreaRestriction => a == .wireline && g != .fnBrg

@[req "REQ-29507-B.3.2.2.1-005" "REQ-29507-B.2.1.3.1-002" "REQ-29507-B.2.1.3.1-003"]
theorem applies_wireline (g : Gateway) :
    applies g .wireline .ueAmbr = false ∧ applies .fnBrg .wireline .serviceAreaRestriction = false ∧
      (applies g .wireline .wirelineServiceAreaRestriction = true ↔ g ≠ .fnBrg) := by
  cases g <;> decide

@[req "REQ-29507-B.2.1.3.2-002"]
def visitedUeAmbrControl (g : Gateway) (a : Access) : Bool := !g.fn && a == .ngRan

/-- The PCF and consumer behaviour of clause 4.1 applies with the modifications of this annex. -/
@[req "REQ-29507-B.2.1.3.1-001" "REQ-29507-B.2.1.3.1-004" "REQ-29507-B.2.1.3.2-001"
  "REQ-29507-B.2.1.3.2-003"]
def modifiedFunctions : List (Actor × String) :=
  [(.pcf, "clause 4.1.3.1 with the modifications of annex B"),
    (.consumer, "clause 4.1.3.2 with the exceptions of annex B")]

/-! ## Create (clause B.3.2.1) -/

/-- The wireline line type. -/
inductive LineType where
  | dsl | pon
  deriving DecidableEq, Repr

/-- The wireline location in `n3gaLocation`: a Global Line ID (BRG over W-5BBAN) or an HFC Node
Identifier (CRG over W-5GCAN). -/
inductive Location where
  | line (lineId operatorId : String) (lineType : Option LineType)
  | hfc (hfcNodeId : String)
  deriving DecidableEq, Repr

/-- The location matching the gateway: BRGs give a line (with the PLMN or operator identifier),
CRGs give an HFC node. -/
@[req "REQ-29507-B.3.2.1-001" "REQ-29507-B.3.2.1-002" "REQ-29507-B.3.2.1-003"
  "REQ-29507-B.3.2.1-004"]
def locationFor (g : Gateway) : Location → Bool
  | .line id op _ => (g == .brg5g || g == .fnBrg) && !id.isEmpty && !op.isEmpty
  | .hfc id => (g == .crg5g || g == .fnCrg) && !id.isEmpty

/-- Over wireline access, only the triggers of clause B.3.4.2 are provided. -/
@[req "REQ-29507-B.3.4.2-002" "REQ-29507-B.3.4.2-003" "REQ-29507-B.3.4.2-004"
  "REQ-29507-B.3.2.1-005"]
def wirelineTriggers : List Trigger := [.servAreaCh, .allowedNssaiCh, .accessTypeCh, .smfSelectCh]

/-- The triggers that can be provisioned for a gateway access: all of clause 4.2.3.2 over NG-RAN,
the reduced list over wireline. -/
@[req "REQ-29507-B.3.4.2-001"]
def triggersFor : Access → List Trigger
  | .ngRan => Trigger.all
  | .wireline => wirelineTriggers

theorem wireline_no_location_trigger :
    .locCh ∉ triggersFor .wireline ∧ .praCh ∉ triggersFor .wireline ∧
      .rfspCh ∉ triggersFor .wireline := by decide

/-- A wireline-only association is not updated because of a location, presence area or RFSP
change. -/
@[req "REQ-29507-B.3.4.1-001"]
def mayUpdateFor (a : Access) (t : Trigger) : Bool :=
  a == .ngRan || !([Trigger.locCh, .praCh, .rfspCh].contains t)

/-- The `wlServAreaRes` of the request (with "WirelineWirelessConvergence", when available),
and in the response when the request carried it. -/
@[req "REQ-29507-B.3.2.1-006" "REQ-29507-B.3.2.1-007" "REQ-29507-B.3.4.1-006"]
def wlServAreaResFor (s : Features) (r : Option WirelineServiceAreaRestriction)
    (authorize : WirelineServiceAreaRestriction → WirelineServiceAreaRestriction) :
    Option WirelineServiceAreaRestriction :=
  if s.contains .wirelineWirelessConvergence then r.map authorize else none

theorem no_wl_without_feature (r : Option WirelineServiceAreaRestriction)
    (f : WirelineServiceAreaRestriction → WirelineServiceAreaRestriction) :
    wlServAreaResFor [] r f = none := rfl

/-- The 3GPP and non-3GPP information of the consumer with "MultipleAccessTypes". -/
@[req "REQ-29507-B.3.2.1-008" "REQ-29507-B.3.2.1-009" "REQ-29507-B.3.2.1-010"]
def multipleAccessAttributes (s : Features) : List R :=
  if s.contains .multipleAccessTypes then
    [shall "ratTypes" (F "available"), shall "accessTypes" (F "available")]
  else []

@[req "REQ-29507-B.3.2.1-011" "REQ-29507-B.3.4.1-004"]
def n3gAllowed : R := shall "n3gAllowedSnssais" (All [F "feature:MultipleAccessTypes",
  Any [F "feature:SliceSupport", F "feature:DNNReplacementControl"], F "non3gppRegistered"])
@[req "REQ-29507-B.3.2.1-012" "REQ-29507-B.3.4.1-005"]
def n3gMapping : R := permitted "mappingSnssais" (All [F "feature:DNNReplacementControl",
  F "feature:MultipleAccessTypes", F "non3gppRegistered"])

/-! ## PEI (clause B.3.2.1) -/

/-- The PEI representations of clause B.3.2.1. -/
inductive PeiForm where
  | macBrg | macCableModem | imei | macFnRg
  deriving DecidableEq, Repr

/-- The PEI of a gateway: the IMEI or IMEISV for a 5G-RG with 3GPP access, the MAC address of the
5G-BRG or of the cable modem when it only has wireline access, the FN-RG MAC address. -/
@[req "REQ-29507-B.3.2.1-013" "REQ-29507-B.3.2.1-014" "REQ-29507-B.3.2.1-015"
  "REQ-29507-B.3.2.1-016"]
def peiForm (g : Gateway) (supports3gpp : Bool) : PeiForm :=
  match g with
  | .brg5g => if supports3gpp then .imei else .macBrg
  | .crg5g => if supports3gpp then .imei else .macCableModem
  | .fnBrg | .fnCrg => .macFnRg

@[req "REQ-29507-B.3.2.1-017"]
theorem fn_pei_is_mac (g : Gateway) (b : Bool) (h : g.fn = true) : peiForm g b = .macFnRg := by
  cases g <;> simp_all [Gateway.fn, peiForm]

/-! ## Wireline service area restriction (clause B.3.2.2.2) -/

/-- The authorized wireline restriction: the two unlimited cases are encoded as for TAs. -/
inductive Decision where
  | unlimitedAllowed
  | unlimitedNotAllowed
  | restricted (r : WirelineServiceAreaRestriction)
  deriving DecidableEq, Repr

@[req "REQ-29507-B.3.2.2.2-001" "REQ-29507-B.3.2.2.2-002" "REQ-29507-B.3.2.2.2-003"
  "REQ-29507-B.3.2.2.2-004"]
def encode (emptyObject : Bool) : Decision → WirelineServiceAreaRestriction
  | .unlimitedAllowed =>
    if emptyObject then {} else { restrictionType := some .notAllowedAreas, areas := some [] }
  | .unlimitedNotAllowed => { restrictionType := some .allowedAreas, areas := some [] }
  | .restricted r => r

theorem encode_unlimited_valid (b : Bool) : (encode b .unlimitedAllowed).valid = true ∧
    (encode b .unlimitedNotAllowed).valid = true := by
  cases b <;> decide

/-! ## Other operations (clauses B.3.3 to B.3.5) -/

/-- UpdateNotify and Delete work as in clauses 4.2.4.2, 4.2.4.3 and 4.2.5; updated policies are
encoded as in clause 4.2.3.3 with `wlServAreaRes` for wireline access. -/
@[req "REQ-29507-B.3.3.1-001" "REQ-29507-B.3.5.1-001" "REQ-29507-B.3.4.3-001"]
def inheritedClauses : List (String × String) :=
  [("UpdateNotify", "4.2.4.2, 4.2.4.3"), ("Delete", "4.2.5"),
    ("encoding", "4.2.3.3 with wlServAreaRes")]

/-- With "MultipleAccessTypes" the update may carry the access and RAT types when they changed
and the trigger was provisioned, and the PCF may provision the access type trigger. -/
@[req "REQ-29507-B.3.4.1-002" "REQ-29507-B.3.4.1-003"]
def reportAccessTypes (s : Features) (changed : Bool) (provisioned : List Trigger) : Bool :=
  s.contains .multipleAccessTypes && changed && provisioned.contains .accessTypeCh

#guard peiForm .crg5g false == .macCableModem
#guard !mayUpdateFor .wireline .rfspCh && mayUpdateFor .ngRan .rfspCh

end FiveGLean.TS29507.Wireline
