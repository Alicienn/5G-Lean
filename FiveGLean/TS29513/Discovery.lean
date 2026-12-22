/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 29.513 clauses 8.1 to 8.4B and 8.6.1: PCF discovery and selection

The NRF result and the local configuration give the candidate PCF instances; operator policy
is a parameter.
-/

namespace FiveGLean.TS29513.Discovery

open FiveGLean.Spec

/-- What is known about a candidate PCF instance. -/
structure Pcf where
  instanceId : String
  setId : Option String := none
  groupId : Option String := none
  snssais : List String := []
  dnns : List String := []
  supiRanges : List (Nat × Nat) := []
  gpsiRanges : List (Nat × Nat) := []
  features : List String := []
  deriving DecidableEq, Repr

/-- The factors of clauses 8.2, 8.3 and 8.6.1. An absent factor does not restrict. -/
structure Factors where
  supi : Option Nat := none
  gpsi : Option Nat := none
  snssai : Option String := none
  dnn : Option String := none
  pcfSetId : Option String := none
  pcfGroupId : Option String := none
  requiredFeatures : List String := []
  deriving Repr

def inRanges (rs : List (Nat × Nat)) (x : Nat) : Bool :=
  rs.isEmpty || rs.any fun r => r.1 ≤ x && x ≤ r.2

def fits (f : Factors) (p : Pcf) : Bool :=
  (f.supi.all (inRanges p.supiRanges)) &&
  (f.gpsi.all (inRanges p.gpsiRanges)) &&
  (f.snssai.all fun s => p.snssais.isEmpty || p.snssais.contains s) &&
  (f.dnn.all fun d => p.dnns.isEmpty || p.dnns.contains d) &&
  (f.pcfSetId.all fun s => p.setId == some s) &&
  (f.pcfGroupId.all fun g => p.groupId == some g) &&
  f.requiredFeatures.all p.features.contains

/-- A PCF serving only specific DNs is only a candidate for them. -/
@[req "REQ-29513-8.1-001"]
theorem dn_restricted {f : Factors} {p : Pcf} {d : String} (h : fits f p = true)
    (hd : f.dnn = some d) (hp : p.dnns ≠ []) : p.dnns.contains d = true := by
  simp only [fits, Bool.and_eq_true] at h
  have := h.1.1.1.2
  simpa [hd, hp] using this

/-- Candidates from the NRF and from the local configuration. -/
@[req "REQ-29513-8.2-001" "REQ-29513-8.2-002" "REQ-29513-8.3-002" "REQ-29513-8.3-003"]
def candidates (nrf configured : List Pcf) : List Pcf := nrf ++ configured

/-- Selection: the operator policy ranks the candidates that fit the factors. -/
@[req "REQ-29513-8.2-003" "REQ-29513-8.2-004" "REQ-29513-8.2-005" "REQ-29513-8.2-006"]
def select (prefer : Pcf → Nat) (f : Factors) (cs : List Pcf) : Option Pcf :=
  (cs.filter (fits f)).foldl
    (fun best p => match best with
      | none => some p
      | some b => some (if prefer b < prefer p then p else b)) none

theorem select_go (prefer : Pcf → Nat) (l : List Pcf) (acc : Option Pcf) (p : Pcf)
    (h : l.foldl (fun best p => match best with
      | none => some p
      | some b => some (if prefer b < prefer p then p else b)) acc = some p) :
    acc = some p ∨ p ∈ l := by
  induction l generalizing acc with
  | nil => exact .inl h
  | cons x t ih =>
    rcases ih _ h with h | h
    · cases acc with
      | none => simp at h; simp [h]
      | some b =>
        simp only [Option.some.injEq] at h
        split at h
        · simp [h]
        · exact .inl (congrArg some h)
    · exact .inr (List.mem_cons_of_mem _ h)

/-- A selected PCF is a candidate that satisfies all the factors. -/
theorem select_sound {prefer f cs p} (h : select prefer f cs = some p) :
    p ∈ cs ∧ fits f p = true := by
  rcases select_go prefer _ none p h with h | h
  · simp at h
  · exact List.mem_filter.1 h

/-- The factors of the S-NSSAI: the V-PCF is selected with the S-NSSAI of the VPLMN and the
H-PCF with that of the HPLMN. -/
@[req "REQ-29513-8.2-007" "REQ-29513-8.2-008" "REQ-29513-8.2-009" "REQ-29513-8.3-004"]
def roamingFactors (common : Factors) (vplmnSnssai hplmnSnssai : String) : Factors × Factors :=
  ({ common with snssai := some vplmnSnssai }, { common with snssai := some hplmnSnssai })

/-- Delegated discovery: the factors go in the "3gpp-Sbi-Discovery-" request headers. -/
@[req "REQ-29513-8.2-010" "REQ-29513-8.3-005"]
def discoveryHeaders (f : Factors) : List (String × String) :=
  [("supi", f.supi.map toString), ("gpsi", f.gpsi.map toString), ("snssais", f.snssai),
   ("dnn", f.dnn), ("target-nf-set-id", f.pcfSetId), ("group-id-list", f.pcfGroupId)].filterMap
    fun (k, v) => v.map fun v => ("3gpp-Sbi-Discovery-" ++ k, v)

/-- The information about a selected PCF that can be forwarded to another consumer: the group
identifier only when there is no set identifier. -/
structure Forwarded where
  instanceId : String
  setId : Option String
  groupId : Option String
  deriving DecidableEq, Repr

@[req "REQ-29513-8.2-014" "REQ-29513-8.2-015" "REQ-29513-8.3-006"]
def forwarded (p : Pcf) : Forwarded :=
  { instanceId := p.instanceId, setId := p.setId,
    groupId := if p.setId.isSome then none else p.groupId }

theorem forwarded_group_only_without_set (p : Pcf) :
    (forwarded p).setId = none ∨ (forwarded p).groupId = none := by
  simp only [forwarded]
  cases p.setId <;> simp

/-- With roaming, the H-PCF is selected in addition to the V-PCF, when policy says so, and the
NRF result may be limited. -/
@[req "REQ-29513-8.2-012" "REQ-29513-8.2-017"]
def hPcfCandidates (selectHPcf : Bool) (maximum : Option Nat) (nrf : List Pcf) : List Pcf :=
  if selectHPcf then match maximum with
    | some n => nrf.take n
    | none => nrf
  else []

/-- After AMF relocation the target AMF reuses the old PCF, or selects a new one. -/
@[req "REQ-29513-8.2-011" "REQ-29513-8.2-013" "REQ-29513-8.2-016"]
def afterRelocation (reuse : Bool) (old : Option Forwarded) (selectNew : Option Forwarded) :
    Option Forwarded :=
  if reuse then old <|> selectNew else selectNew

/-! ### SMF selection, clause 8.3 -/

/-- What the SMF received from the AMF. -/
structure FromAmf where
  pcf : Option Forwarded := none
  samePcfIndication : Bool := false
  deriving Repr

/-- The AMF sends the Same PCF Selection Indication when the DNN and S-NSSAI of the session are
listed in the PCF Selection Assistance info of the UDM. -/
@[req "REQ-29513-8.3-008"]
def fromAmf (assistance : List (String × String)) (dnn snssai : String) (pcf : Forwarded) :
    FromAmf :=
  { pcf := some pcf, samePcfIndication := assistance.contains (dnn, snssai) }

/-- The SMF choice. With the indication it takes the AMF's PCF; otherwise operator policy
decides between that PCF and a new selection. -/
@[req "REQ-29513-8.3-001" "REQ-29513-8.3-007" "REQ-29513-8.3-009" "REQ-29513-8.3-010"]
def smfChoice (a : FromAmf) (keep : Bool) (fresh : Option Forwarded) : Option Forwarded :=
  match a.pcf with
  | some p => if a.samePcfIndication || keep then some p else fresh
  | none => fresh

/-- With the Same PCF Selection Indication the SMF selects the same PCF as the AMF. -/
theorem smfChoice_same (a : FromAmf) (p : Forwarded) (k : Bool) (f) (h : a.pcf = some p)
    (hi : a.samePcfIndication = true) : smfChoice a k f = some p := by
  simp [smfChoice, h, hi]

/-- Delegated discovery: the SMF passes the received identifiers in the discovery headers, and
the SCP uses them or selects another instance. -/
@[req "REQ-29513-8.3-011" "REQ-29513-8.3-012"]
def scpChoice (useIndicated : Bool) (indicated other : Forwarded) : Forwarded :=
  if useIndicated then indicated else other

/-! ### Redirection with "SamePcf", clause 8.3 -/

/-- How the SMF reaches the PCF. -/
inductive Communication where
  | direct | indirect
  deriving DecidableEq, Repr

/-- The SMF association creation. -/
inductive Creation where
  | pending (apiRoot : String)
  | terminated
  | established (apiRoot : String)
  deriving DecidableEq, Repr

/-- The events of the creation: a redirect answer received by the SMF, or success. -/
inductive Answer where
  | redirect (apiRoot : String)
  | created
  deriving DecidableEq, Repr

/-- What the SMF sends after a redirect. -/
structure Resend where
  apiRoot : String
  /-- The "3gpp-Sbi-Target-apiRoot" header, for indirect communication. -/
  targetApiRootHeader : Option String
  deriving DecidableEq, Repr

/-- On redirect the SMF terminates the current creation and reselects from the redirection
information; with indirect communication the SCP may absorb it (no event). -/
@[req "REQ-29513-8.3-013" "REQ-29513-8.3-014" "REQ-29513-8.3-015" "REQ-29513-8.3-016"]
def onAnswer (c : Communication) : Creation → Answer → Creation × Option Resend
  | .pending _, .redirect new =>
    (.pending new, some ⟨new, if c == .indirect then some new else none⟩)
  | .pending root, .created => (.established root, none)
  | s, _ => (s, none)

/-- Indirect communication: the SCP may send the request to the new PCF itself, and only a
redirect that reaches the SMF makes it terminate and reselect. -/
@[req "REQ-29513-8.3-017" "REQ-29513-8.3-018" "REQ-29513-8.3-019"]
def scpRedirect (scpFollows : Bool) (new : String) : Option Answer :=
  if scpFollows then none else some (.redirect new)

/-- After a redirect the association is established with the reselected PCF. -/
theorem redirected_establishes (c : Communication) (a b : String) :
    (onAnswer c (onAnswer c (.pending a) (.redirect b)).1 .created).1 = .established b := rfl

/-! ### PCF for a PDU session and PCF for a UE, clauses 8.4A and 8.4B -/

/-- The two alternatives for the PCF for a UE to find the PCF for a PDU session. -/
inductive PduPcfDiscovery where
  | bsfSubscription
  | pduSessionEvents (dnnSnssai : List (String × String))
  deriving Repr

/-- The path of the callback information from the PCF for a UE to the PCF for a PDU session. -/
inductive Hop where
  | pcfForUe | amf | smf | pcfForPduSession
  deriving DecidableEq, Repr

@[req "REQ-29513-8.4A-001" "REQ-29513-8.4A-002" "REQ-29513-8.4A-003"]
def callbackPath : List Hop := [.pcfForUe, .amf, .smf, .pcfForPduSession]

/-- The AMF forwards the callback information only for matching PDU sessions, and the SMF
passes it to the PCF for the PDU session. -/
@[req "REQ-29513-8.4A-004" "REQ-29513-8.4A-005"]
def deliver (matching : List (String × String)) (callback : String) (dnn snssai : String) :
    Option (Hop × String) :=
  if matching.contains (dnn, snssai) then some (.pcfForPduSession, callback) else none

theorem deliver_only_matching {m c d s x} (h : deliver m c d s = some x) :
    m.contains (d, s) = true := by
  unfold deliver at h
  split at h
  · assumption
  · simp at h

/-- At the move from 5GS to EPS the PCF for the PDU session queries the BSF for the PCF for the
UE. -/
@[req "REQ-29513-8.4B-001"]
def findPcfForUe (bsfQuery : String → Option String) (supi : String) (movesToEps : Bool) :
    Option String :=
  if movesToEps then bsfQuery supi else none

/-! ### MBS, clauses 8.6.1 and 8.6.2 -/

/-- The MB-SMF selects among NRF and configured PCFs with the operator policy, the supported
features and the PCF set identifier. -/
@[req "REQ-29513-8.6.1-001" "REQ-29513-8.6.1-002" "REQ-29513-8.6.1-003"]
def mbSmfSelect (prefer : Pcf → Nat) (features : List String) (setId : Option String)
    (nrf configured : List Pcf) : Option Pcf :=
  select prefer { requiredFeatures := features, pcfSetId := setId } (candidates nrf configured)

/-- The same for the AF, NEF and MBSF. -/
@[req "REQ-29513-8.6.2.1-001" "REQ-29513-8.6.2.1-002"]
def afSelect (prefer : Pcf → Nat) (nrf configured : List Pcf) : Option Pcf :=
  select prefer {} (candidates nrf configured)

#guard (select (fun _ => 0) { supi := some 5, snssai := some "1" }
  [⟨"a", none, none, ["2"], [], [], [], []⟩, ⟨"b", none, none, ["1"], [], [(0, 9)], [], []⟩]).map
  (·.instanceId) == some "b"

end FiveGLean.TS29513.Discovery
