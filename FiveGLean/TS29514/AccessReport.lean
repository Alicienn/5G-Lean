/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29514.Core

/-!
# TS 29.514: access network information and access type reports

The PCF reports the same access network information in five procedures: at deletion of a session
context (4.2.4.6, and 4.2.4.10 with the release cause), at deactivation of service data flows
(4.2.5.5), when the signalling path status changes (4.2.5.10) and in the access network
information notification (4.2.5.11). This module models that report once and checks its content
in each procedure.
-/

namespace FiveGLean.TS29514.AccessReport

open FiveGLean.Spec

/-- Identity of a WLAN access point. The SSID is always part of it; the BSSID and the civic
address only when available. -/
structure Wlan where
  ssid : String
  bssid : Option String := none
  civicAddress : Option String := none
  deriving DecidableEq, Repr

/-- The kind of access point of a trusted non-3GPP access. -/
inductive PointKind where
  | tnap
  | twap
  deriving DecidableEq, Repr

/-- The user location that the SMF reports to the PCF. -/
inductive Location where
  | threeGpp (userLocation : String)
  | untrusted (userIp : Option String) (port : Option Nat) (wlan : Option Wlan)
  | trusted (userIp : Option String) (port : Option Nat) (point : PointKind) (wlan : Wlan)
  deriving DecidableEq, Repr

/-- What the PCF knows from the SMF when it builds a report. -/
structure Network where
  location : Option Location
  /-- PLMN identifier, or PLMN identifier and NID of an SNPN. -/
  servingNetwork : String
  timeZone : Option String := none
  releaseCauses : List String := []
  deriving DecidableEq, Repr

/-- What the report has to contain. -/
structure Wanted where
  location : Bool
  timeZone : Bool
  releaseCause : Bool
  deriving DecidableEq, Repr

/-- The access network information of an `EventsNotification`. -/
structure Report where
  ueLoc : Option Location
  plmnId : Option String
  ueTimeZone : Option String
  ranNasRelCauses : List String
  deriving DecidableEq, Repr

/-- The WLAN information of an untrusted access needs the `WLAN_Location` feature. -/
def visible (wlanLocation : Bool) : Location → Location
  | .untrusted ip p w => .untrusted ip p (if wlanLocation then w else none)
  | l => l

/-- The report built from the network information. When the location is wanted but not available
in any access, the serving network identity replaces it. -/
def report (wlanLocation : Bool) (w : Wanted) (n : Network) : Report where
  ueLoc := if w.location then n.location.map (visible wlanLocation) else none
  plmnId := if w.location && n.location.isNone then some n.servingNetwork else none
  ueTimeZone := if w.timeZone then n.timeZone else none
  ranNasRelCauses := if w.releaseCause then n.releaseCauses else []

/-- A report never carries both a location and the serving network identity. -/
theorem location_or_network (f : Bool) (w : Wanted) (n : Network) :
    (report f w n).ueLoc = none ∨ (report f w n).plmnId = none := by
  cases h : n.location <;> simp [report, h]

/-- Without the `WLAN_Location` feature no WLAN information of an untrusted access is sent. -/
theorem no_wlan_without_feature (w : Wanted) (n : Network) (ip : Option String)
    (p : Option Nat) (a : Wlan) :
    (report false w n).ueLoc ≠ some (.untrusted ip p (some a)) := by
  obtain ⟨loc, _, _, _⟩ := n
  cases hw : w.location <;> rcases loc with _ | l <;> simp [report, hw]
  cases l <;> simp [visible]

/-- What the two deletion and notification procedures without release cause want. -/
def wantedInformation (location timeZone : Bool) : Wanted := ⟨location, timeZone, false⟩

/-- What the procedures with release cause want: everything that is available. -/
def wantedWithCause : Wanted := ⟨true, true, true⟩

theorem untrusted_report (w : Wanted) (hw : w.location = true) (n : Network)
    (ip : Option String) (p : Option Nat) (a : Wlan)
    (h : n.location = some (.untrusted ip p (some a))) :
    (report true w n).ueLoc = some (.untrusted ip p (some a)) := by
  simp [report, visible, h, hw]

theorem trusted_report (f : Bool) (w : Wanted) (hw : w.location = true) (n : Network)
    (ip : Option String) (p : Option Nat) (k : PointKind) (a : Wlan)
    (h : n.location = some (.trusted ip p k a)) :
    (report f w n).ueLoc = some (.trusted ip p k a) := by
  simp [report, visible, h, hw]

theorem unavailable_report (f : Bool) (w : Wanted) (hw : w.location = true)
    (htz : w.timeZone = true) (n : Network) (h : n.location = none) :
    (report f w n).plmnId = some n.servingNetwork ∧ (report f w n).ueTimeZone = n.timeZone := by
  simp [report, h, hw, htz]

theorem cause_report (f : Bool) (w : Wanted) (hc : w.releaseCause = true) (n : Network) :
    (report f w n).ranNasRelCauses = n.releaseCauses := by
  simp [report, hc]

/-! ## Clause 4.2.4.6: access network information at deletion -/

/-- Untrusted non-3GPP access: SSID, BSSID and civic address of the WLAN. -/
@[req "REQ-29514-4.2.4.6-015" "REQ-29514-4.2.4.6-016" "REQ-29514-4.2.4.6-017"]
theorem deletion_untrusted_wlan (t : Bool) (n : Network) (ip : Option String) (p : Option Nat)
    (a : Wlan) (h : n.location = some (.untrusted ip p (some a))) :
    (report true (wantedInformation true t) n).ueLoc = some (.untrusted ip p (some a)) :=
  untrusted_report _ rfl n ip p a h

/-- Trusted non-3GPP access: local address, UDP port and TNAP or TWAP identifier. -/
@[req "REQ-29514-4.2.4.6-018" "REQ-29514-4.2.4.6-019" "REQ-29514-4.2.4.6-020"]
theorem deletion_trusted_access (f t : Bool) (n : Network) (ip : Option String) (p : Option Nat)
    (k : PointKind) (a : Wlan) (h : n.location = some (.trusted ip p k a)) :
    (report f (wantedInformation true t) n).ueLoc = some (.trusted ip p k a) :=
  trusted_report f _ rfl n ip p k a h

/-- The TNAP or TWAP identifier consists of SSID, BSSID and civic address. -/
@[req "REQ-29514-4.2.4.6-021" "REQ-29514-4.2.4.6-022" "REQ-29514-4.2.4.6-023"]
theorem deletion_point_identity (f t : Bool) (n : Network) (ip : Option String) (p : Option Nat)
    (k : PointKind) (a : Wlan) (h : n.location = some (.trusted ip p k a)) :
    ∃ b, (report f (wantedInformation true t) n).ueLoc = some (.trusted ip p k b) ∧
      b.ssid = a.ssid ∧ b.bssid = a.bssid ∧ b.civicAddress = a.civicAddress :=
  ⟨a, trusted_report f _ rfl n ip p k a h, rfl, rfl, rfl⟩

/-- Required but unavailable location: serving network identity and time zone instead. -/
@[req "REQ-29514-4.2.4.6-024" "REQ-29514-4.2.4.6-025"]
theorem deletion_without_location (f : Bool) (n : Network) (h : n.location = none) :
    (report f (wantedInformation true true) n).plmnId = some n.servingNetwork ∧
      (report f (wantedInformation true true) n).ueTimeZone = n.timeZone :=
  unavailable_report f _ rfl rfl n h

/-! ## Clause 4.2.4.10: release cause at deletion -/

@[req "REQ-29514-4.2.4.10-009" "REQ-29514-4.2.4.10-010" "REQ-29514-4.2.4.10-011"]
theorem release_untrusted_wlan (n : Network) (ip : Option String) (p : Option Nat)
    (a : Wlan) (h : n.location = some (.untrusted ip p (some a))) :
    (report true wantedWithCause n).ueLoc = some (.untrusted ip p (some a)) :=
  untrusted_report _ rfl n ip p a h

@[req "REQ-29514-4.2.4.10-012" "REQ-29514-4.2.4.10-013" "REQ-29514-4.2.4.10-014"]
theorem release_trusted_access (f : Bool) (n : Network) (ip : Option String) (p : Option Nat)
    (k : PointKind) (a : Wlan) (h : n.location = some (.trusted ip p k a)) :
    (report f wantedWithCause n).ueLoc = some (.trusted ip p k a) :=
  trusted_report f _ rfl n ip p k a h

@[req "REQ-29514-4.2.4.10-015" "REQ-29514-4.2.4.10-016" "REQ-29514-4.2.4.10-017"]
theorem release_point_identity (f : Bool) (n : Network) (ip : Option String) (p : Option Nat)
    (k : PointKind) (a : Wlan) (h : n.location = some (.trusted ip p k a)) :
    ∃ b, (report f wantedWithCause n).ueLoc = some (.trusted ip p k b) ∧
      b.ssid = a.ssid ∧ b.bssid = a.bssid ∧ b.civicAddress = a.civicAddress :=
  ⟨a, trusted_report f _ rfl n ip p k a h, rfl, rfl, rfl⟩

@[req "REQ-29514-4.2.4.10-018" "REQ-29514-4.2.4.10-019" "REQ-29514-4.2.4.10-020"]
theorem release_network_and_cause (f : Bool) (n : Network) (h : n.location = none) :
    (report f wantedWithCause n).plmnId = some n.servingNetwork ∧
      (report f wantedWithCause n).ueTimeZone = n.timeZone ∧
      (report f wantedWithCause n).ranNasRelCauses = n.releaseCauses :=
  ⟨(unavailable_report f _ rfl rfl n h).1, (unavailable_report f _ rfl rfl n h).2,
    cause_report f _ rfl n⟩

/-! ## Clause 4.2.5.5: service data flow deactivation -/

@[req "REQ-29514-4.2.5.5-015" "REQ-29514-4.2.5.5-016" "REQ-29514-4.2.5.5-017"]
theorem deactivation_untrusted_wlan (n : Network) (ip : Option String) (p : Option Nat)
    (a : Wlan) (h : n.location = some (.untrusted ip p (some a))) :
    (report true wantedWithCause n).ueLoc = some (.untrusted ip p (some a)) :=
  untrusted_report _ rfl n ip p a h

@[req "REQ-29514-4.2.5.5-018" "REQ-29514-4.2.5.5-019" "REQ-29514-4.2.5.5-020"]
theorem deactivation_trusted_access (f : Bool) (n : Network) (ip : Option String) (p : Option Nat)
    (k : PointKind) (a : Wlan) (h : n.location = some (.trusted ip p k a)) :
    (report f wantedWithCause n).ueLoc = some (.trusted ip p k a) :=
  trusted_report f _ rfl n ip p k a h

@[req "REQ-29514-4.2.5.5-021" "REQ-29514-4.2.5.5-022" "REQ-29514-4.2.5.5-023"]
theorem deactivation_point_identity (f : Bool) (n : Network) (ip : Option String) (p : Option Nat)
    (k : PointKind) (a : Wlan) (h : n.location = some (.trusted ip p k a)) :
    ∃ b, (report f wantedWithCause n).ueLoc = some (.trusted ip p k b) ∧
      b.ssid = a.ssid ∧ b.bssid = a.bssid ∧ b.civicAddress = a.civicAddress :=
  ⟨a, trusted_report f _ rfl n ip p k a h, rfl, rfl, rfl⟩

@[req "REQ-29514-4.2.5.5-024" "REQ-29514-4.2.5.5-025" "REQ-29514-4.2.5.5-026"]
theorem deactivation_network_and_cause (f : Bool) (n : Network) (h : n.location = none) :
    (report f wantedWithCause n).plmnId = some n.servingNetwork ∧
      (report f wantedWithCause n).ueTimeZone = n.timeZone ∧
      (report f wantedWithCause n).ranNasRelCauses = n.releaseCauses :=
  ⟨(unavailable_report f _ rfl rfl n h).1, (unavailable_report f _ rfl rfl n h).2,
    cause_report f _ rfl n⟩

/-! ## Clause 4.2.5.10: signalling path status -/

@[req "REQ-29514-4.2.5.10-011" "REQ-29514-4.2.5.10-012" "REQ-29514-4.2.5.10-013"]
theorem signalling_untrusted_wlan (n : Network) (ip : Option String) (p : Option Nat)
    (a : Wlan) (h : n.location = some (.untrusted ip p (some a))) :
    (report true wantedWithCause n).ueLoc = some (.untrusted ip p (some a)) :=
  untrusted_report _ rfl n ip p a h

@[req "REQ-29514-4.2.5.10-014" "REQ-29514-4.2.5.10-015" "REQ-29514-4.2.5.10-016"]
theorem signalling_trusted_access (f : Bool) (n : Network) (ip : Option String) (p : Option Nat)
    (k : PointKind) (a : Wlan) (h : n.location = some (.trusted ip p k a)) :
    (report f wantedWithCause n).ueLoc = some (.trusted ip p k a) :=
  trusted_report f _ rfl n ip p k a h

@[req "REQ-29514-4.2.5.10-017" "REQ-29514-4.2.5.10-018" "REQ-29514-4.2.5.10-019"]
theorem signalling_point_identity (f : Bool) (n : Network) (ip : Option String) (p : Option Nat)
    (k : PointKind) (a : Wlan) (h : n.location = some (.trusted ip p k a)) :
    ∃ b, (report f wantedWithCause n).ueLoc = some (.trusted ip p k b) ∧
      b.ssid = a.ssid ∧ b.bssid = a.bssid ∧ b.civicAddress = a.civicAddress :=
  ⟨a, trusted_report f _ rfl n ip p k a h, rfl, rfl, rfl⟩

@[req "REQ-29514-4.2.5.10-020" "REQ-29514-4.2.5.10-021" "REQ-29514-4.2.5.10-022"]
theorem signalling_network_and_cause (f : Bool) (n : Network) (h : n.location = none) :
    (report f wantedWithCause n).plmnId = some n.servingNetwork ∧
      (report f wantedWithCause n).ueTimeZone = n.timeZone ∧
      (report f wantedWithCause n).ranNasRelCauses = n.releaseCauses :=
  ⟨(unavailable_report f _ rfl rfl n h).1, (unavailable_report f _ rfl rfl n h).2,
    cause_report f _ rfl n⟩

/-! ## Clause 4.2.5.11: access network information notification -/

@[req "REQ-29514-4.2.5.11-010" "REQ-29514-4.2.5.11-011" "REQ-29514-4.2.5.11-012"]
theorem notification_untrusted_wlan (t : Bool) (n : Network) (ip : Option String)
    (p : Option Nat) (a : Wlan) (h : n.location = some (.untrusted ip p (some a))) :
    (report true (wantedInformation true t) n).ueLoc = some (.untrusted ip p (some a)) :=
  untrusted_report _ rfl n ip p a h

@[req "REQ-29514-4.2.5.11-013" "REQ-29514-4.2.5.11-014" "REQ-29514-4.2.5.11-015"]
theorem notification_trusted_access (f t : Bool) (n : Network) (ip : Option String)
    (p : Option Nat) (k : PointKind) (a : Wlan) (h : n.location = some (.trusted ip p k a)) :
    (report f (wantedInformation true t) n).ueLoc = some (.trusted ip p k a) :=
  trusted_report f _ rfl n ip p k a h

@[req "REQ-29514-4.2.5.11-016" "REQ-29514-4.2.5.11-017" "REQ-29514-4.2.5.11-018"]
theorem notification_point_identity (f t : Bool) (n : Network) (ip : Option String)
    (p : Option Nat) (k : PointKind) (a : Wlan) (h : n.location = some (.trusted ip p k a)) :
    ∃ b, (report f (wantedInformation true t) n).ueLoc = some (.trusted ip p k b) ∧
      b.ssid = a.ssid ∧ b.bssid = a.bssid ∧ b.civicAddress = a.civicAddress :=
  ⟨a, trusted_report f _ rfl n ip p k a h, rfl, rfl, rfl⟩

@[req "REQ-29514-4.2.5.11-019" "REQ-29514-4.2.5.11-020"]
theorem notification_without_location (f : Bool) (n : Network) (h : n.location = none) :
    (report f (wantedInformation true true) n).plmnId = some n.servingNetwork ∧
      (report f (wantedInformation true true) n).ueTimeZone = n.timeZone :=
  unavailable_report f _ rfl rfl n h

/-! ## Access type reports -/

/-- An access type, with the RAT type when one applies to it. -/
structure AccessType where
  accessType : String
  ratType : Option String := none
  deriving DecidableEq, Repr

/-- What changed on a multi access PDU session since the previous report. -/
inductive MultiAccessChange where
  /-- First report, with the second access when both are available. -/
  | first (second : Option AccessType)
  | added (access : AccessType)
  | released (access : AccessType)
  deriving DecidableEq, Repr

/-- The `ACCESS_TYPE_CHANGE` notification. -/
structure AccessTypeReport where
  accessType : AccessType
  anGwAddr : Option String
  addAccessInfo : Option AccessType := none
  relAccessInfo : Option AccessType := none
  deriving DecidableEq, Repr

/-- The report: the additional and released access attributes only exist with `ATSSS`. -/
def accessTypeReport (atsss : Bool) (current : AccessType) (gateway : Option String)
    (change : Option MultiAccessChange) : AccessTypeReport :=
  let base : AccessTypeReport := { accessType := current, anGwAddr := gateway }
  match atsss, change with
  | true, some (.first second) => { base with addAccessInfo := second }
  | true, some (.added a) => { base with addAccessInfo := some a }
  | true, some (.released a) => { base with relAccessInfo := some a }
  | _, _ => base

/-- The access type, its RAT type and the gateway address are reported as they are. -/
@[req "REQ-29514-4.2.2.2-062" "REQ-29514-4.2.2.2-063" "REQ-29514-4.2.3.2-048"
  "REQ-29514-4.2.3.2-049"]
theorem access_type_reported (atsss : Bool) (c : AccessType) (g : Option String)
    (m : Option MultiAccessChange) :
    (accessTypeReport atsss c g m).accessType = c ∧ (accessTypeReport atsss c g m).anGwAddr = g := by
  unfold accessTypeReport
  split <;> exact ⟨rfl, rfl⟩

/-- The same content in the notification and in the answer to an event subscription. -/
@[req "REQ-29514-4.2.5.2-012" "REQ-29514-4.2.5.2-014" "REQ-29514-4.2.6.2-018"
  "REQ-29514-4.2.6.2-019"]
theorem access_type_notified (c : AccessType) (g : Option String) :
    (accessTypeReport false c g none) = { accessType := c, anGwAddr := g } := rfl

@[req "REQ-29514-4.2.6.3-023" "REQ-29514-4.2.6.3-024"]
theorem access_type_at_subscription (atsss : Bool) (c : AccessType) (g : Option String) :
    (accessTypeReport atsss c g none) = { accessType := c, anGwAddr := g } := by
  cases atsss <;> rfl

/-- A first report with both accesses carries the second one in `addAccessInfo`. -/
@[req "REQ-29514-4.2.5.2-013"]
theorem second_access_added (c a : AccessType) (g : Option String) :
    (accessTypeReport true c g (some (.first (some a)))).addAccessInfo = some a := rfl

end FiveGLean.TS29514.AccessReport
