/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS26114.Speech

/-!
# TS 26.114 clause 6.2.2.2: the speech SDP offer

The parameter tables 6.1, 6.2, 6.2a and 6.2b are functions from a parameter name to a rule; an
offer is checked against them.
-/

namespace FiveGLean.TS26114

open FiveGLean.Spec

/-! ## Parameter rules -/

/-- What a table says about one payload format parameter. -/
inductive ParamRule where
  /-- Shall not be included. -/
  | absent
  /-- Shall be included with this value. -/
  | equals (v : Nat)
  /-- Shall be included and be at most this value. -/
  | atMost (v : Nat)
  /-- May be omitted; if present it has this value. -/
  | optionalEquals (v : Nat)
  /-- Left to another specification or to clause 7. -/
  | free
  deriving DecidableEq, Repr

/-- Integer-valued payload format parameters of one payload type. -/
abbrev Fmtp := List (String × Nat)

def Fmtp.get (f : Fmtp) (n : String) : Option Nat := (f.find? (·.1 == n)).map (·.2)

def ParamRule.holds (r : ParamRule) (v : Option Nat) : Bool :=
  match r with
  | .absent => v.isNone
  | .equals x => v == some x
  | .atMost x => v.any (· ≤ x)
  | .optionalEquals x => v.all (· == x)
  | .free => true

/-- A table: the rules of the parameters it constrains. -/
abbrev Table := List (String × ParamRule)

def Table.holds (t : Table) (f : Fmtp) : Bool := t.all fun r => r.2.holds (f.get r.1)

/-- Parameters of tables 6.1 and 6.2 that shall not be included. -/
def amrAbsent : Table :=
  ["mode-set", "mode-change-period", "mode-change-neighbor", "crc", "robust-sorting",
    "interleaving"].map (·, .absent)

/-- Table 6.1: AMR or AMR-WB, bandwidth-efficient payload format. -/
@[req "REQ-26114-6.2.2.2-010"]
def table61 : Table :=
  [("octet-align", .absent), ("mode-change-capability", .equals 2), ("maxptime", .equals 240),
    ("channels", .optionalEquals 1), ("max-red", .atMost 220)] ++ amrAbsent

/-- Table 6.2: AMR or AMR-WB, octet-aligned payload format. -/
@[req "REQ-26114-6.2.2.2-011"]
def table62 : Table :=
  [("octet-align", .equals 1), ("mode-change-capability", .equals 2), ("maxptime", .equals 240),
    ("channels", .optionalEquals 1), ("max-red", .atMost 220)] ++ amrAbsent

/-- Table 6.2a: EVS Primary and AMR-WB IO. -/
@[req "REQ-26114-6.2.2.2-012" "REQ-26114-6.2.2.2-013" "REQ-26114-6.2.2.2-014"
  "REQ-26114-6.2.2.2-015"]
def table62a : Table :=
  [("evs-mode-switch", .absent), ("dtx", .absent), ("dtx-recv", .absent),
    ("max-red", .atMost 220), ("maxptime", .equals 240), ("mode-set", .absent),
    ("mode-change-period", .absent), ("mode-change-neighbor", .absent)]

/-- Table 6.2b: IVAS, including the EVS modes. Most parameters follow table 6.2a. -/
@[req "REQ-26114-6.2.2.2-017" "REQ-26114-6.2.2.2-018"]
def table62b : Table :=
  [("hf-only", .optionalEquals 1), ("max-red", .atMost 220), ("maxptime", .equals 240),
    ("channels", .absent), ("ch-send", .absent), ("ch-recv", .absent), ("cf", .absent),
    ("dtx", .absent), ("dtx-recv", .absent), ("evs-mode-switch", .absent),
    ("mode-set", .absent), ("mode-change-period", .absent),
    ("mode-change-neighbor", .absent)]

/-! ## The offer -/

/-- One payload type of a speech offer. -/
structure SpeechPayload where
  codec : Codec
  bw : AudioBw
  fmtp : Fmtp
  deriving DecidableEq, Repr

/-- AMR payload types use table 6.1 or table 6.2. -/
def SpeechPayload.amrConfigured (p : SpeechPayload) : Bool :=
  table61.holds p.fmtp || table62.holds p.fmtp

/-- At least one AMR-NB payload type with the parameters of table 6.1. -/
@[req "REQ-26114-6.2.2.2-001" "REQ-26114-6.2.2.2-022"]
def hasAmrNb (o : List SpeechPayload) : Bool :=
  o.any fun p => p.codec == .amr && table61.holds p.fmtp

/-- Wideband speech adds at least one AMR-WB payload type. -/
@[req "REQ-26114-6.2.2.2-003" "REQ-26114-6.2.2.2-023"]
def hasAmrWbIfWideband (wideband : Bool) (o : List SpeechPayload) : Bool :=
  !wideband || o.any fun p => p.codec == .amrWb && table61.holds p.fmtp

/-- EVS payload types use table 6.2a, also for their AMR-WB IO mode (the ECN attributes are
outside the table). -/
@[req "REQ-26114-6.2.2.2-002" "REQ-26114-6.2.2.2-004" "REQ-26114-6.2.2.2-007"]
def evsConfigured (o : List SpeechPayload) : Bool :=
  o.all fun p => p.codec != .evs || table62a.holds p.fmtp

/-- Super-wideband or fullband speech needs an EVS payload type. -/
@[req "REQ-26114-6.2.2.2-005" "REQ-26114-6.2.2.2-006" "REQ-26114-6.2.2.2-024"]
def hasEvsIfSwb (superWideband : Bool) (o : List SpeechPayload) : Bool :=
  !superWideband || o.any fun p => p.codec == .evs && table62a.holds p.fmtp

@[req "REQ-26114-6.2.2.2-008"]
def ivasConfigured (o : List SpeechPayload) : Bool :=
  o.all fun p => p.codec != .ivas || table62b.holds p.fmtp

/-- The first SDP offer of the initial negotiation. -/
def initialOfferValid (wideband superWideband : Bool) (o : List SpeechPayload) : Bool :=
  hasAmrNb o && hasAmrWbIfWideband wideband o && hasEvsIfSwb superWideband o &&
    evsConfigured o && ivasConfigured o

/-- The payload types in the preference order of clause 5.2.1.6. -/
@[req "REQ-26114-6.2.2.2-009"]
def offerOrder (o : List SpeechPayload) : List SpeechPayload :=
  o.mergeSort fun a b => decide (10 * b.bw.rank + (if b.codec == .evs then 1 else 0) ≤
    10 * a.bw.rank + (if a.codec == .evs then 1 else 0))

theorem offerOrder_perm (o : List SpeechPayload) : (offerOrder o).Perm o :=
  List.mergeSort_perm _ _

/-! ## Bit-rate ranges -/

/-- The offered bit-rates (in kbit/s times 10) of a codec that supports `full`: the whole range
must be supported, any non-empty part may be offered, even a single rate. -/
@[req "REQ-26114-6.2.2.2-016" "REQ-26114-6.2.2.2-019"]
def brOfferValid (full supported offered : List Nat) : Bool :=
  full.all supported.contains && !offered.isEmpty && offered.all supported.contains

theorem single_rate_allowed (full : List Nat) (r : Nat) (h : r ∈ full) :
    brOfferValid full full [r] = true := by
  have h1 : full.all full.contains = true := by simp [List.all_eq_true]
  simp [brOfferValid, h1, h]

/-! ## Multi-phase offers and re-negotiation -/

/-- Offers split into phases: the first one holds the most preferable configurations, that is,
nothing left for later ranks above anything offered first. -/
@[req "REQ-26114-6.2.2.2-020" "REQ-26114-6.2.2.2-021"]
def phasedOfferValid {α : Type} (rank : α → Nat) : List (List α) → Bool
  | [] => true
  | first :: later => !first.isEmpty &&
      later.all fun ph => ph.all fun c => first.all fun f => decide (rank c ≤ rank f)

/-- A re-negotiation uses the earlier outcomes: configurations that failed before are not
offered again. -/
@[req "REQ-26114-6.2.2.2-025" "REQ-26114-6.2.2.2-026"]
def renegotiationOffer {α : Type} [BEq α] (candidates failed : List α) : List α :=
  candidates.filter fun c => !failed.contains c

theorem renegotiation_never_repeats {α : Type} [BEq α] [LawfulBEq α] (cs failed : List α)
    (c : α) (h : c ∈ failed) : c ∉ renegotiationOffer cs failed := by
  simp [renegotiationOffer, h]

/-! ## Checks on the tables -/

private def amrOk : Fmtp :=
  [("mode-change-capability", 2), ("maxptime", 240), ("max-red", 220)]

#guard table61.holds amrOk
#guard !table61.holds (("max-red", 221) :: amrOk)
#guard table62.holds (("octet-align", 1) :: amrOk)
#guard initialOfferValid false false [⟨.amr, .nb, amrOk⟩]
#guard !initialOfferValid true false [⟨.amr, .nb, amrOk⟩]
#guard initialOfferValid true true
  [⟨.evs, .swb, [("maxptime", 240), ("max-red", 220)]⟩, ⟨.amrWb, .wb, amrOk⟩,
    ⟨.amr, .nb, amrOk⟩]

end FiveGLean.TS26114
