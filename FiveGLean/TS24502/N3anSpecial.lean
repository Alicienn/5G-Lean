/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24502.N3anSelect

/-!
# TS 24.502 clauses 7.2.5 to 7.2.8: N3AN node selection in special cases

SNPN, emergency services, the N3IWF identifier of a REGISTRATION REJECT and onboarding.
-/

namespace FiveGLean.TS24502.N3an

open FiveGLean.Spec FiveGLean.TS24502
open FiveGLean.TS23003 (PlmnId)

/-! ## SNPN (7.2.5) -/

/-- An SNPN enabled UE's configuration: the N3IWF FQDN of the SNPN and the MCC of its
country. -/
structure SnpnConfig where
  n3iwfName : List Char
  mcc : Nat
  deriving DecidableEq, Repr

/-- The NAPTR answer for the Visited Country FQDN of SNPN N3IWF selection. -/
inductive SnpnNaptr where
  | noResponse
  /-- Records, each an N3IWF FQDN. -/
  | records (names : List (List Char))
  deriving DecidableEq, Repr

/-- The selection: an N3IWF name with the subscribed SNPN selected, or stop. -/
inductive SnpnChoice where
  | use (name : List Char) (subscribedSelected : Bool)
  | stop
  deriving DecidableEq, Repr

/-- In the N3IWF's country the configured FQDN; abroad the DNS answer decides, `pick` being
the implementation's choice among the records. -/
@[req "REQ-24502-7.2.5-001" "REQ-24502-7.2.5-002" "REQ-24502-7.2.5-003" "REQ-24502-7.2.5-004"]
def selectSnpn (c : SnpnConfig) (ueMcc : Option Nat) (dns : SnpnNaptr)
    (pick : List (List Char) → List Char) : SnpnChoice :=
  match ueMcc with
  | none => .stop
  | some m =>
    if m = c.mcc then .use c.n3iwfName true
    else
      match dns with
      | .noResponse => .stop
      | .records [] => .use c.n3iwfName true
      | .records (a :: l) => .use (pick (a :: l)) true

@[req "REQ-24502-7.2.5-005" "REQ-24502-7.2.5-006" "REQ-24502-7.2.5-007" "REQ-24502-7.2.5-008"]
theorem snpn_home_and_records (c : SnpnConfig) (dns : SnpnNaptr) (pick) (m : Nat) (h : m ≠ c.mcc)
    (a : List Char) (l : List (List Char)) :
    selectSnpn c (some c.mcc) dns pick = .use c.n3iwfName true ∧
      selectSnpn c (some m) (.records (a :: l)) pick = .use (pick (a :: l)) true := by
  simp [selectSnpn, h]

@[req "REQ-24502-7.2.5-009" "REQ-24502-7.2.5-010" "REQ-24502-7.2.5-011" "REQ-24502-7.2.5-012"]
theorem snpn_no_records_or_response (c : SnpnConfig) (pick) (m : Nat) (h : m ≠ c.mcc) :
    selectSnpn c (some m) (.records []) pick = .use c.n3iwfName true ∧
      selectSnpn c (some m) .noResponse pick = .stop := by
  simp [selectSnpn, h]

/-! ## Emergency services (7.2.6) -/

/-- The situation when an emergency arises. -/
structure EmergencyContext where
  /-- Connected to an N3IWF in the country the UE is in. -/
  connectedInCountry : Bool
  /-- The AMF indicated emergency services over non-3GPP access. -/
  amfSupportsEmergency : Bool
  connected : Bool
  supportsEpdg : Bool
  deriving DecidableEq, Repr

inductive EmergencyStart where
  | useExisting
  /-- Delete the existing IKE SA if any, then run the selection for emergency services. -/
  | select (deleteExisting : Bool) (withEpdg : Bool)
  deriving DecidableEq, Repr

/-- Reuse the existing N3IWF connection when possible, otherwise release it and select for
emergency services with the procedure for the UE's capabilities. -/
@[req "REQ-24502-7.2.6.1-001" "REQ-24502-7.2.6.1-002" "REQ-24502-7.2.6.1-003" "REQ-24502-7.2.6.1-004"]
def emergencyStart (c : EmergencyContext) : EmergencyStart :=
  if c.connected && c.connectedInCountry && c.amfSupportsEmergency then .useExisting
  else .select c.connected c.supportsEpdg

theorem reuse_needs_support (c : EmergencyContext) (h : emergencyStart c = .useExisting) :
    c.amfSupportsEmergency = true ∧ c.connectedInCountry = true := by
  unfold emergencyStart at h
  split at h
  · simp at *; simp [*]
  · cases h

/-- Visited country, N3IWF only: the best PLMN of the DNS answer, else any of them with the
Operator Identifier format; `none` aborts. -/
@[req "REQ-24502-7.2.6.2-002" "REQ-24502-7.2.6.2-003" "REQ-24502-7.2.6.2-004" "REQ-24502-7.2.6.2-005"]
def emergencyVisited (ue : Ue) (records tried : List PlmnId)
    (pick : List PlmnId → Option PlmnId) : Option Fqdn :=
  let left := records.filter fun p => !tried.contains p
  match ue.config.bind fun c => (highestPriority c ue.forbidden left).map (c, ·) with
  | some (c, p) => some (n3iwfName (formatOf c p) p)
  | none => (pick left).map .n3iwfOperator

/-- Home country: the home procedure of clause 7.2.4.3. -/
@[req "REQ-24502-7.2.6.2-001"]
def emergencyHome (ue : Ue) (dns : Fqdn → DnsAnswer) : Outcome := selectHome .n3iwfOnly ue dns

/-- No record, or every PLMN tried: the procedure is aborted. -/
@[req "REQ-24502-7.2.6.2-006"]
theorem emergency_abort (ue : Ue) (records : List PlmnId) (pick)
    (hp : pick [] = none) : emergencyVisited ue records records pick = none := by
  have h : (records.filter fun p => !records.contains p) = [] := by
    simp [List.filter_eq_nil_iff]
  have hb : (ue.config.bind fun c => (highestPriority c ue.forbidden []).map (c, ·)) = none := by
    cases ue.config with
    | none => rfl
    | some c =>
      cases hh : highestPriority c ue.forbidden [] with
      | none => simp [hh]
      | some p => exact absurd (highestPriority_allowed _ _ _ _ hh).1 (by simp)
  simp only [emergencyVisited, h, hb, hp, Option.map_none]

/-! ### SNPN emergency -/

/-- An entry of the list of subscriber data, as used here. -/
structure SubscriberEntry where
  id : Nat
  valid : Bool
  n3iwf : SnpnConfig
  tried : Bool := false
  deriving DecidableEq, Repr

/-- The options of a UE whose selected entry is not valid: another untried valid entry in
the country of its N3IWF, or abroad, leaving SNPN access mode, or aborting. -/
inductive SnpnEmergencyOption where
  | otherEntryHome (id : Nat)
  | otherEntryVisited (id : Nat)
  | leaveSnpnMode
  | abort
  deriving DecidableEq, Repr

@[req "REQ-24502-7.2.6.2-007" "REQ-24502-7.2.6.2-008" "REQ-24502-7.2.6.2-009" "REQ-24502-7.2.6.2-010"]
def invalidEntryOptions (ueMcc : Nat) (entries : List SubscriberEntry) :
    List SnpnEmergencyOption :=
  (entries.filter fun e => e.valid && !e.tried).map (fun e =>
    if e.n3iwf.mcc = ueMcc then .otherEntryHome e.id else .otherEntryVisited e.id) ++
    [.leaveSnpnMode, .abort]

@[req "REQ-24502-7.2.6.2-011" "REQ-24502-7.2.6.2-012"]
theorem can_always_leave_or_abort (m : Nat) (es : List SubscriberEntry) :
    .leaveSnpnMode ∈ invalidEntryOptions m es ∧ .abort ∈ invalidEntryOptions m es := by
  simp [invalidEntryOptions]

/-- A tried or invalid entry is never offered. -/
theorem offered_is_valid_untried (m : Nat) (es : List SubscriberEntry) (i : Nat)
    (h : .otherEntryHome i ∈ invalidEntryOptions m es) :
    ∃ e ∈ es, e.id = i ∧ e.valid ∧ e.tried = false ∧ e.n3iwf.mcc = m := by
  simp only [invalidEntryOptions, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨e, ⟨he, hv⟩, h⟩ | h
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hv
    split at h
    · cases h; exact ⟨e, he, rfl, hv.1, hv.2, ‹_›⟩
    · cases h
  · simp at h

/-- A valid selected entry: in the home country use the procedure of 7.2.5, abroad query
the Visited Country Emergency SNPN FQDN. -/
inductive SnpnEmergencyStep where
  | homeProcedure
  | queryVisited
  deriving DecidableEq, Repr

@[req "REQ-24502-7.2.6.2-013" "REQ-24502-7.2.6.2-015"]
def validEntryStep (ueMcc : Nat) (e : SubscriberEntry) : SnpnEmergencyStep :=
  if e.n3iwf.mcc = ueMcc then .homeProcedure else .queryVisited

/-- Outcome of trying the SNPNs of the DNS answer. -/
inductive SnpnTry where
  | connect (name : List Char) (address : IpAddr)
  /-- No SNPN worked: the options of bullet a). -/
  | otherEntries
  deriving DecidableEq, Repr

/-- The SNPNs of the answer are tried in the implementation's order: resolve, take an
address of the local IP version and establish; a failed resolution or registration moves to
the next SNPN. -/
@[req "REQ-24502-7.2.6.2-016" "REQ-24502-7.2.6.2-017" "REQ-24502-7.2.6.2-018" "REQ-24502-7.2.6.2-019"]
def trySnpns (localIsV4 : Bool) (dns : List Char → List IpAddr)
    (registers : IpAddr → Bool) : List (List Char) → SnpnTry
  | [] => .otherEntries
  | n :: rest =>
    match sameVersion localIsV4 (dns n) with
    | some a => if registers a then .connect n a else trySnpns localIsV4 dns registers rest
    | none => trySnpns localIsV4 dns registers rest

/-- No record, no answer or all attempts failed: the UE may go to the other entries. -/
@[req "REQ-24502-7.2.6.2-020" "REQ-24502-7.2.6.2-014"]
theorem all_failed_other_entries (v : Bool) (dns) (reg : IpAddr → Bool) (l : List (List Char))
    (h : ∀ a, reg a = false) : trySnpns v dns reg l = .otherEntries := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [trySnpns]
    split
    · simp [h, ih]
    · exact ih

theorem connected_name_listed (v : Bool) (dns) (reg : IpAddr → Bool) (l : List (List Char))
    (n : List Char) (a : IpAddr) (h : trySnpns v dns reg l = .connect n a) :
    n ∈ l ∧ reg a = true ∧ a.isV4 = v := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    simp only [trySnpns] at h
    split at h
    · rename_i b hb
      split at h
      · rename_i hr
        cases h
        exact ⟨by simp, hr, (sameVersion_version hb).1⟩
      · have := ih h
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    · have := ih h
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-! ### Emergency with ePDG (7.2.6.3) -/

/-- Home country: the IMS procedure with the emergency ePDG FQDN instead of the home ePDG
identifier, and on a failed emergency registration the other kind of node. -/
@[req "REQ-24502-7.2.6.3-001" "REQ-24502-7.2.6.3-002" "REQ-24502-7.2.6.3-004"]
def emergencyHomeOrder (preferEpdg : Bool) : List NodeKind :=
  if preferEpdg then [.epdg, .n3iwf] else [.n3iwf, .epdg]

theorem emergencyHomeOrder_both (b : Bool) :
    .n3iwf ∈ emergencyHomeOrder b ∧ .epdg ∈ emergencyHomeOrder b := by
  cases b <;> decide

/-- The ePDG name of an emergency is the emergency ePDG FQDN of the HPLMN. -/
structure EmergencyEpdg where
  format : FqdnFormat
  plmn : PlmnId
  deriving DecidableEq, Repr

@[req "REQ-24502-7.2.6.3-003"]
def emergencyEpdgName (c : Config) (p : PlmnId) : EmergencyEpdg := ⟨formatOf c p, p⟩

/-- Visited country: the best PLMN of both DNS queries; with a selection entry the
preference decides between N3IWF and ePDG, otherwise the procedure of 7.2.6.2 followed by
an emergency ePDG with the Operator Identifier format. -/
@[req "REQ-24502-7.2.6.3-005" "REQ-24502-7.2.6.3-006" "REQ-24502-7.2.6.3-007"]
def emergencyVisitedWithEpdg (ue : Ue) (records tried : List PlmnId)
    (pick : List PlmnId → Option PlmnId) : Option (NodeKind × Fqdn) :=
  let left := records.filter fun p => !tried.contains p
  match ue.config.bind fun c => (highestPriority c ue.forbidden left).map (c, ·) with
  | some (c, p) =>
    if (entryFor c p).any (·.preferEpdg) then some (.epdg, .epdg (formatOf c p) p)
    else some (.n3iwf, n3iwfName (formatOf c p) p)
  | none => (pick left).map fun p => (.n3iwf, .n3iwfOperator p)

/-- After all attempted PLMNs failed the procedure is aborted. -/
@[req "REQ-24502-7.2.6.3-008"]
theorem emergencyVisitedWithEpdg_abort (ue : Ue) (records : List PlmnId) (pick)
    (hp : pick [] = none) : emergencyVisitedWithEpdg ue records records pick = none := by
  have h : (records.filter fun p => !records.contains p) = [] := by
    simp [List.filter_eq_nil_iff]
  have hb : (ue.config.bind fun c => (highestPriority c ue.forbidden []).map (c, ·)) = none := by
    cases ue.config with
    | none => rfl
    | some c =>
      cases hh : highestPriority c ue.forbidden [] with
      | none => simp [hh]
      | some p => exact absurd (highestPriority_allowed _ _ _ _ hh).1 (by simp)
  simp only [emergencyVisitedWithEpdg, h, hb, hp, Option.map_none]

/-! ## N3IWF identifier of a REGISTRATION REJECT (7.2.7) -/

/-- A UE supporting slice-based N3IWF selection that got the N3IWF identifier IE and retries
with the same requested NSSAI uses that identifier. -/
@[req "REQ-24502-7.2.7-001" "REQ-24502-7.2.7-002" "REQ-24502-7.2.7-003" "REQ-24502-7.2.7-004"]
def rejectChoice (supportsSliceSelection sameNssai : Bool) (ie : Option NodeId)
    (selected : Option PlmnId) : Option Choice :=
  if supportsSliceSelection && sameNssai then
    ie.map fun id => ⟨.n3iwf, targetOf id, selected, .homeIdentifier⟩
  else none

/-- With the address selected the IKE SA establishment starts; without a response the
selection is redone with the provisioned configuration. -/
@[req "REQ-24502-7.2.7-005" "REQ-24502-7.2.7-006"]
def afterRejectAttempt (responded : Bool) : Bool × Bool := (responded, !responded)

theorem reject_ip_used (a : IpAddr) (p : Option PlmnId) (ue : Ue) (dns) :
    (rejectChoice true true (some (.ip a)) p).bind (resolveChoice ue dns) =
      some (.connect .n3iwf a p) := rfl

/-! ## Onboarding (7.2.8) -/

/-- NAPTR answer of the Visited Country FQDN for onboarding: SNPN identities. -/
inductive OnboardingNaptr where
  | noResponse
  | records (snpns : List Nat)
  deriving DecidableEq, Repr

inductive OnboardingStep where
  /-- Use the pre-configured onboarding N3IWF FQDN. -/
  | preconfigured
  /-- Try the SNPNs of the answer, in an implementation specific order. -/
  | trySnpns (snpns : List Nat)
  | stop
  deriving DecidableEq, Repr

/-- In the home country the pre-configured FQDN; abroad the NAPTR answer decides: no
response stops, no record means no mandate (as at home). -/
@[req "REQ-24502-7.2.8-001" "REQ-24502-7.2.8-002" "REQ-24502-7.2.8-003" "REQ-24502-7.2.8-004"]
def onboarding (inHomeCountry : Bool) (dns : OnboardingNaptr) : OnboardingStep :=
  if inHomeCountry then .preconfigured
  else
    match dns with
    | .noResponse => .stop
    | .records [] => .preconfigured
    | .records l => .trySnpns l

/-- Each SNPN is tried once, the next on failure; when all failed the selection stops. -/
@[req "REQ-24502-7.2.8-005" "REQ-24502-7.2.8-006" "REQ-24502-7.2.8-007" "REQ-24502-7.2.8-008"]
def tryOnboarding (works : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | s :: rest => if works s then some s else tryOnboarding works rest

theorem onboarding_stops_when_all_fail (l : List Nat) :
    tryOnboarding (fun _ => false) l = none := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [tryOnboarding] using ih

theorem onboarding_no_response_stops : onboarding false .noResponse = .stop := rfl

end FiveGLean.TS24502.N3an
