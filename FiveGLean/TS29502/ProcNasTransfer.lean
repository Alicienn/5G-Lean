/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29502.Protocol
import FiveGLean.TS29502.ProcUpdateDown

/-!
# TS 29.502 clauses 5.2.1 and 5.2.3: NAS SM transfer, overlapping requests and user location
-/

namespace FiveGLean.TS29502.Procedures.NasTransfer

open FiveGLean.Spec

/-- In Indirect Network Sharing the home routed requirements apply, the H-SMF of the
participating operator acting as anchor; V-SMF and H-SMF then designate those networks. -/
@[req "REQ-29502-5.2.1-001" "REQ-29502-5.2.1-002"]
def homeRoutedRulesApply (homeRouted indirectNetworkSharing : Bool) : Bool :=
  homeRouted || indirectNetworkSharing

/-! ### NAS SM information, clause 5.2.3.1 -/

/-- A NAS SM IE as the V-SMF sees it. -/
structure Ie where
  id : Nat
  known : Bool
  /-- The IE has a value unknown to the release of the V-SMF and not set to "reserved". -/
  unknownValue : Bool := false
  interpretedByVsmf : Bool := false
  deriving DecidableEq, Repr

/-- New NAS SM information can be added for the H-SMF alone: the split below does not depend on
the V-SMF understanding it. -/
@[req "REQ-29502-5.2.3.1.1-001" "REQ-29502-5.2.3.1.1-002"]
def forwardedOnly (ie : Ie) : Bool := ie.known && !ie.interpretedByVsmf

/-- IEs the V-SMF does not comprehend: unknown, or interpreted by it with an unknown value. -/
@[req "REQ-29502-5.2.3.1.2-002"]
def notComprehended (ie : Ie) : Bool := !ie.known || (ie.interpretedByVsmf && ie.unknownValue)

/-- The split into `n1SmInfoFromUe` and `unknownN1SmInfo`. -/
@[req "REQ-29502-5.2.3.1.2-001"]
def splitFromUe (ies : List Ie) : List Ie × List Ie :=
  (ies.filter forwardedOnly, ies.filter notComprehended)

theorem unknown_ie_forwarded (ies : List Ie) (ie : Ie) (h : ie ∈ ies) (hk : ie.known = false) :
    ie ∈ (splitFromUe ies).2 := by
  simp [splitFromUe, notComprehended, h, hk]

/-- The message towards the UE: the IEs the V-SMF knows, at their place in the order of
TS 24.501, then the unknown ones at the end. -/
@[req "REQ-29502-5.2.3.1.2-003" "REQ-29502-5.2.3.1.2-004" "REQ-29502-5.2.3.1.2-005"]
def buildToUe (vsmfIes received : List Ie) : List Ie :=
  (vsmfIes ++ received.filter (·.known)).mergeSort (fun a b => decide (a.id ≤ b.id)) ++
    received.filter fun i => !i.known

theorem unknown_at_end (v r : List Ie) :
    (r.filter fun i => !i.known) <:+ buildToUe v r :=
  List.suffix_append _ _

/-- The H-SMF processes the IEs of `unknownN1SmInfo` that need no interpretation by the V-SMF
and drops the others. -/
@[req "REQ-29502-5.2.3.1.3-001" "REQ-29502-5.2.3.1.3-002"]
def processUnknown (ies : List Ie) : List Ie := ies.filter fun i => !i.interpretedByVsmf

@[req "REQ-29502-5.2.3.1.3-003" "REQ-29502-5.2.3.1.3-004"]
def toUeFromHsmf (ies : List Ie) : List Ie :=
  processUnknown ies |>.mergeSort fun a b => decide (a.id ≤ b.id)

/-- With an I-SMF, the I-SMF and SMF take the roles of the V-SMF and H-SMF. -/
@[req "REQ-29502-5.2.3.2.1-001"]
def intermediateRole (homeRouted : Bool) : String := if homeRouted then "V-SMF" else "I-SMF"

/-! ### Overlapping requests, clause 5.2.3.3 -/

structure Clock where
  ntpSynchronized : Bool
  deriving DecidableEq, Repr

@[req "REQ-29502-5.2.3.3.1.1-001"]
def originatorOk (c : Clock) : Bool := c.ntpSynchronized

/-- The Origination Time Stamp the AMF puts in its request and the V-SMF or I-SMF forwards. -/
@[req "REQ-29502-5.2.3.3.1.2-001" "REQ-29502-5.2.3.3.1.2-002" "REQ-29502-5.2.3.3.1.2-003"]
def originationHeader (enabled : Bool) (fromAmf : Option Nat) : Option Nat :=
  if enabled then fromAmf else none

/-- A colliding establishment is accepted only if more recent; without a time stamp on either
side it counts as more recent. -/
@[req "REQ-29502-5.2.3.3.1.2-004" "REQ-29502-5.2.3.3.1.2-005"]
def moreRecent (incoming existing : Option Nat) : Bool :=
  match incoming, existing with
  | some i, some e => decide (e < i)
  | _, _ => true

@[req "REQ-29502-5.2.3.3.1.2-006"]
def overlapping (incoming existing : Option Nat) : Option (Nat × String) :=
  if moreRecent incoming existing then none else some (403, "LATE_OVERLAPPING_REQUEST")

#guard overlapping (some 1) (some 2) == some (403, "LATE_OVERLAPPING_REQUEST")
#guard overlapping none (some 2) == none

theorem no_stamp_accepted (e : Option Nat) : moreRecent none e = true := rfl

/-- The headers of TS 29.500 6.11.2 that limit the response time. -/
structure ResponseTiming where
  originationTimestamp : Nat
  senderTimestamp : Option Nat
  maxRspTimeMs : Nat
  deriving DecidableEq, Repr

/-- The deadline counts from the sender time stamp if present, else from the origination one. -/
@[req "REQ-29502-5.2.3.3.2.1-001" "REQ-29502-5.2.3.3.2.1-002" "REQ-29502-5.2.3.3.2.1-003"]
def deadline (t : ResponseTiming) : Nat := t.senderTimestamp.getD t.originationTimestamp +
  t.maxRspTimeMs

/-- An intermediate NF that adds its sender time stamp sets the duration that remains. -/
@[req "REQ-29502-5.2.3.3.2.1-004"]
def relay (t : ResponseTiming) (now : Nat) : ResponseTiming :=
  { t with senderTimestamp := some now, maxRspTimeMs := deadline t - now }

theorem relay_keeps_deadline (t : ResponseTiming) (now : Nat) (h : now ≤ deadline t) :
    deadline (relay t now) = deadline t := by
  simp only [relay, deadline, Option.getD_some] at h ⊢
  omega

/-! ### User location, clause 5.2.3.4 -/

/-- The information reported for each access type. -/
inductive Location where
  | nr (tai ncgi : String)
  | eutra (tai ecgi : String)
  | untrustedNon3gpp (tai ueIp : String) (natPort : Option Nat) (n3iwfId : Option String)
  | trustedNon3gpp (tai tnapOrTwapId : String)
  | wireline (tai : String) (id : String ⊕ String ⊕ String) (lineType : Option String)
  deriving Repr

@[req "REQ-29502-5.2.3.4-001" "REQ-29502-5.2.3.4-002"
  "REQ-29502-5.2.3.4-003" "REQ-29502-5.2.3.4-004"]
def tai : Location → String
  | .nr t _ | .eutra t _ | .untrustedNon3gpp t _ _ _ | .trustedNon3gpp t _ | .wireline t _ _ => t

/-- The port is reported when NAT is detected. -/
@[req "REQ-29502-5.2.3.4-004"]
def natPort (detected : Bool) (port : Nat) : Option Nat := if detected then some port else none

/-- Trusted non-3GPP access reports the TNAP or TWAP identity; wireline access the GLI, the
HFC node identity or the GCI. -/
@[req "REQ-29502-5.2.3.4-005" "REQ-29502-5.2.3.4-006"]
def accessIdentity : Location → String
  | .nr _ c => c
  | .eutra _ c => c
  | .untrustedNon3gpp _ ip _ _ => ip
  | .trustedNon3gpp _ i => i
  | .wireline _ (.inl gli) _ => gli
  | .wireline _ (.inr (.inl hfc)) _ => hfc
  | .wireline _ (.inr (.inr gci)) _ => gci

end FiveGLean.TS29502.Procedures.NasTransfer
