/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 38.331 clause 5.3.13.4: end of RRCResume processing

What follows the configuration parts of `RRCResume`: cell reselection state,
measurements, barring timers, entering RRC_CONNECTED and the contents of
`RRCResumeComplete`.
-/

namespace FiveGLean.TS38331.ResumeContent

open FiveGLean.Spec

/-! ## Entering RRC_CONNECTED -/

structure Ue where
  t320 : Bool := false
  t390 : Bool := false
  t302 : Bool := false
  measConfig : Bool := false
  closestLocation : Option Bool := none
  remoteUe : Bool := false
  deriving Repr, DecidableEq

inductive Act where
  | stop (timer : String)
  | perform (clause : String)
  | resume (what : String)
  | configured (feature : String) (yes : Bool)
  | enterConnected
  | indicate (what : String)
  | setPCell
  deriving Repr, DecidableEq

def when_ (c : Bool) (l : List Act) : List Act := if c then l else []

@[req "REQ-38331-5.3.13.4-045" "REQ-38331-5.3.13.4-046" "REQ-38331-5.3.13.4-047"]
def measurements (u : Ue) : List Act :=
  when_ u.t320 [.stop "T320"] ++ when_ u.measConfig [.perform "5.5.2"]
    ++ [.resume "measurements"]

@[req "REQ-38331-5.3.13.4-048" "REQ-38331-5.3.13.4-049"]
def closestLocationReporting (u : Ue) : List Act :=
  u.closestLocation.elim [] fun setup => [.configured "closest reference location" setup]

/-- A running barring timer ends, and barring is re-evaluated. -/
@[req "REQ-38331-5.3.13.4-050" "REQ-38331-5.3.13.4-051" "REQ-38331-5.3.13.4-052"
  "REQ-38331-5.3.13.4-053"]
def barring (u : Ue) : List Act :=
  when_ u.t390 [.stop "T390", .perform "5.3.14.4"]
    ++ when_ u.t302 [.stop "T302", .perform "5.3.14.4"]

@[req "REQ-38331-5.3.13.4-054" "REQ-38331-5.3.13.4-055" "REQ-38331-5.3.13.4-056"
  "REQ-38331-5.3.13.4-057"]
def enter (u : Ue) : List Act :=
  [.enterConnected, .indicate "resumed", .stop "cell reselection"]
    ++ when_ u.remoteUe [.stop "relay reselection"]

@[req "REQ-38331-5.3.13.4-058"]
def complete (u : Ue) : List Act :=
  measurements u ++ closestLocationReporting u ++ barring u ++ enter u ++ [.setPCell]

theorem ends_connected (u : Ue) : .enterConnected ∈ complete u := by
  simp [complete, enter]

/-! ## Selected PLMN and uplink direct current -/

@[req "REQ-38331-5.3.13.4-059" "REQ-38331-5.3.13.4-060"]
def plmnList (cagCell : Bool) : String :=
  if cagCell then "npn-IdentityInfoList" else "plmn-IdentityInfoList"

structure DcReport where
  direct : Bool := false
  sul : Bool := false
  twoCarrier : Bool := false
  moreCarrier : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.4-061" "REQ-38331-5.3.13.4-062" "REQ-38331-5.3.13.4-063"
  "REQ-38331-5.3.13.4-064"]
def dcLists (r : DcReport) : List String :=
  (if r.direct then
      "uplinkTxDirectCurrentList" ::
        (if r.sul then ["uplinkDirectCurrentBWP-SUL"] else [])
    else [])
    ++ (if r.twoCarrier then ["uplinkTxDirectCurrentTwoCarrierList"] else [])
    ++ (if r.moreCarrier then ["uplinkTxDirectCurrentMoreCarrierList"] else [])

/-! ## Idle and reselection measurement results -/

structure IdleReport where
  available : Bool := false
  requested : Bool := false
  validated : Bool := false
  validity : Option Nat := none
  sib1Nr : Bool := false
  sib1Eutra : Bool := false
  eutraAvailable : Bool := false
  deriving Repr, DecidableEq

inductive IdleResult where
  /-- The results, with their validity status when validation was asked. -/
  | results (validity : Option Nat)
  | available
  | nothing
  deriving Repr, DecidableEq

/-- Requested results are sent and then discarded; otherwise the UE only says
it has some. -/
@[req "REQ-38331-5.3.13.4-065" "REQ-38331-5.3.13.4-066" "REQ-38331-5.3.13.4-069"
  "REQ-38331-5.3.13.4-070"]
def idleResults (r : IdleReport) : IdleResult :=
  if r.available && r.requested then .results (if r.validated then r.validity else none)
  else if r.available && r.sib1Nr || r.eutraAvailable && r.sib1Eutra then .available
  else .nothing

structure AfterDelivery where
  discardReport : Bool
  removeValidity : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.4-067" "REQ-38331-5.3.13.4-068" "REQ-38331-5.3.13.4-071"
  "REQ-38331-5.3.13.4-072"]
def afterDelivery (r : IdleReport) : AfterDelivery :=
  match idleResults r with
  | .results _ => ⟨true, true⟩
  | _ => ⟨false, false⟩

/-- Results that are held but not asked for are only announced. -/
@[req "REQ-38331-5.3.13.4-073"]
theorem unrequested_results_announced (r : IdleReport) (a : r.available = true)
    (q : r.requested = false) (s : r.sib1Nr = true) : idleResults r = .available := by
  simp [idleResults, a, q, s]

theorem indication_keeps_report (r : IdleReport) (h : idleResults r = .available) :
    afterDelivery r = ⟨false, false⟩ := by
  simp [afterDelivery, h]

structure Reselection where
  requested : Bool := false
  validated : Bool := false
  validity : Option Nat := none
  carriers : Option (List Nat) := none
  measured : List Nat := []
  validMeasured : List Nat := []
  sib1 : Bool := false
  deriving Repr, DecidableEq

def listed (carriers : Option (List Nat)) (fs : List Nat) : List Nat :=
  carriers.elim fs fun c => fs.filter c.contains

/-- With validation only valid results go, restricted to the configured
carriers when there are some. -/
@[req "REQ-38331-5.3.13.4-074" "REQ-38331-5.3.13.4-075" "REQ-38331-5.3.13.4-076"
  "REQ-38331-5.3.13.4-077"]
def reselectionResults (r : Reselection) : List Nat × Option Nat :=
  if !r.requested then ([], none)
  else if r.validated && r.validity.isSome then (listed r.carriers r.validMeasured, r.validity)
  else (listed r.carriers r.measured, none)

theorem results_are_measured (r : Reselection)
    (h : ∀ f ∈ r.validMeasured, f ∈ r.measured) :
    ∀ f ∈ (reselectionResults r).1, f ∈ r.measured := by
  intro f hf
  unfold reselectionResults listed at hf
  revert hf
  cases r.requested <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    ite_false, ite_true, List.not_mem_nil, false_implies]
  cases k : r.carriers <;> split <;> simp only [Option.elim_none, Option.elim_some,
    List.mem_filter]
  · exact h f
  · exact id
  · exact fun hf => h f hf.1
  · exact fun hf => hf.1

@[req "REQ-38331-5.3.13.4-078"]
def reselectionAvailable (r : Reselection) : Bool :=
  !r.requested && r.sib1 && !(listed r.carriers r.measured).isEmpty

/-! ## SCG responses and availability indications -/

@[req "REQ-38331-5.3.13.4-079" "REQ-38331-5.3.13.4-080"]
def scgResponse (eutraScg nrScg : Bool) : List String :=
  (if eutraScg then ["eutra-SCG-Response"] else [])
    ++ (if nrScg then ["nr-SCG-Response"] else [])

structure Logged where
  available : Bool := false
  networkListed : Bool := false
  bluetooth : Bool := false
  wlan : Bool := false
  signallingBased : Bool := false
  t330 : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.4-081" "REQ-38331-5.3.13.4-082" "REQ-38331-5.3.13.4-083"]
def logAvailability (l : Logged) : List String :=
  if l.available && l.networkListed then
    "logMeasAvailable" :: ((if l.bluetooth then ["logMeasAvailableBT"] else [])
      ++ (if l.wlan then ["logMeasAvailableWLAN"] else []))
  else []

@[req "REQ-38331-5.3.13.4-084" "REQ-38331-5.3.13.4-085"]
def sigLogConfigAvailable (l : Logged) : Option Bool :=
  if l.signallingBased then
    if l.t330 then some true else if l.available then some false else none
  else none

/-- A stored report and the networks it may be told to. -/
structure Report where
  indication : String
  present : Bool
  networks : List Nat
  deriving Repr, DecidableEq

/-- A report is announced only in a network it was recorded for. -/
@[req "REQ-38331-5.3.13.4-086" "REQ-38331-5.3.13.4-087" "REQ-38331-5.3.13.4-088"
  "REQ-38331-5.3.13.4-089"]
def announced (registered : Nat) (reports : List Report) : List String :=
  (reports.filter fun r => r.present && r.networks.contains registered).map (·.indication)

theorem announced_only_in_listed_network (n : Nat) (rs : List Report) (s : String)
    (h : s ∈ announced n rs) : ∃ r ∈ rs, r.indication = s ∧ n ∈ r.networks := by
  simp only [announced, List.mem_map, List.mem_filter, Bool.and_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨r, ⟨hm, _, hn⟩, rfl⟩ := h
  exact ⟨r, hm, rfl, hn⟩

structure Extras where
  mobilityHistory : Bool := false
  speedStatePars : Bool := false
  mobilityState : String := "normal"
  idleAppConfig : Bool := false
  flightPath : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.4-090" "REQ-38331-5.3.13.4-091" "REQ-38331-5.3.13.4-092"
  "REQ-38331-5.3.13.4-101"]
def extras (e : Extras) : List String :=
  (if e.mobilityHistory then ["mobilityHistoryAvail"] else [])
    ++ (if e.speedStatePars then [s!"mobilityState {e.mobilityState}"] else [])
    ++ (if e.idleAppConfig then ["measConfigReportAppLayerAvailable"] else [])
    ++ (if e.flightPath then ["flightPathInfoAvailable"] else [])

/-! ## Gap, interruption and NCSG requirement information -/

def requestedBands (filter : Option (List Nat)) (supported : List Nat) : List Nat :=
  filter.elim supported fun f => supported.filter f.contains

structure GapEntry where
  id : Nat
  noGap : Bool
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.4-093"]
def needForGaps (ids : List Nat) (noGap : Nat → Bool) : List GapEntry :=
  ids.map fun i => ⟨i, noGap i⟩

/-- The interruption list mirrors the gap list, with information only for the
entries that need no gap. -/
@[req "REQ-38331-5.3.13.4-094" "REQ-38331-5.3.13.4-095" "REQ-38331-5.3.13.4-096"
  "REQ-38331-5.3.13.4-097"]
def needForInterruption (gaps : List GapEntry) (interrupts : Nat → Bool) : List (Option Bool) :=
  gaps.map fun g => if g.noGap then some (interrupts g.id) else none

theorem interruption_list_same_length (g : List GapEntry) (f : Nat → Bool) :
    (needForInterruption g f).length = g.length := by
  simp [needForInterruption]

@[req "REQ-38331-5.3.13.4-098" "REQ-38331-5.3.13.4-099" "REQ-38331-5.3.13.4-100"]
def needForNcsg (servingCells : List Nat) (filterNr : Option (List Nat))
    (supportedNr : List Nat) (filterEutra : Option (List Nat)) (supportedEutra : List Nat) :
    List Nat × List Nat × List Nat :=
  (servingCells, requestedBands filterNr supportedNr, requestedBands filterEutra supportedEutra)

theorem requested_bands_are_supported (f : Option (List Nat)) (s : List Nat) :
    ∀ b ∈ requestedBands f s, b ∈ s := by
  intro b hb
  unfold requestedBands at hb
  cases f with
  | none => exact hb
  | some l => exact (List.mem_filter.mp hb).1

/-! ## Applicability report, reference locations and submission -/

structure Config where
  id : Nat
  applicable : Bool
  preferRelease : Bool := false
  deriving Repr, DecidableEq

@[req "REQ-38331-5.3.13.4-102" "REQ-38331-5.3.13.4-103" "REQ-38331-5.3.13.4-104"]
def applicabilityReport (cells : List (Nat × List Config)) : List (Nat × List (Nat × Bool)) :=
  (cells.filter fun c => !c.2.isEmpty).map fun c =>
    (c.1, c.2.map fun k => (k.id, k.applicable))

theorem report_covers_configured_cells (cells : List (Nat × List Config)) (c : Nat × List Config)
    (h : c ∈ cells) (k : c.2 ≠ []) : c.1 ∈ (applicabilityReport cells).map (·.1) := by
  simp only [applicabilityReport, List.map_map, List.mem_map, List.mem_filter]
  refine ⟨c, ⟨h, ?_⟩, rfl⟩
  cases e : c.2 with
  | nil => exact absurd e k
  | cons _ _ => rfl

@[req "REQ-38331-5.3.13.4-105"]
def closestLocations (configuredNow locationAvailable : Bool) (closest : List Nat) : List Nat :=
  if configuredNow && locationAvailable then closest else []

@[req "REQ-38331-5.3.13.4-106" "REQ-38331-5.3.13.4-107"]
def submit : List String := ["submit RRCResumeComplete", "procedure ends"]

/-! ## Examples -/

private def validatedRequest : IdleReport :=
  { available := true, requested := true, validated := true, validity := some 3 }

#guard idleResults validatedRequest = .results (some 3)
#guard reselectionResults { requested := true, carriers := some [1], measured := [1, 2] } =
  ([1], none)
#guard needForInterruption [⟨1, true⟩, ⟨2, false⟩] (fun _ => true) = [some true, none]
#guard sigLogConfigAvailable { signallingBased := true, available := true } = some false

end FiveGLean.TS38331.ResumeContent
