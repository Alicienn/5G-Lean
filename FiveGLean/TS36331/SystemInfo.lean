/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS36331.UE

/-!
# TS 36.331 clause 5.2: E-UTRA system information

The UE side of system information, for a UE that is neither bandwidth reduced,
in coverage enhancement nor NB-IoT: which blocks are required (5.2.2.3), when
a stored block is still valid and when a change is acquired (5.2.1.3, 5.2.2.4),
what happens when a required block cannot be acquired (5.2.2.5), and what the
UE does on MIB, SIB1 and SIB2 (5.2.2.6, 5.2.2.7, 5.2.2.9). The latter carries
`upperLayerIndication`, which tells NAS that 5G (EN-DC) is available.

Times are in milliseconds; the modification period is counted in radio frames
of a frame counter `H-SFN * 1024 + SFN`.
-/

namespace FiveGLean.TS36331

open FiveGLean.Spec

/-- The system information blocks that the model distinguishes. `sib n` is
`SystemInformationBlockTypen`; `mib` is the `MasterInformationBlock`. -/
inductive SiBlock where
  | mib
  | sib (n : Nat)
  deriving Repr, DecidableEq

/-- What determines which system information a UE needs. -/
structure SiProfile where
  /-- Inter-RAT support: `SystemInformationBlockType6` to `8` and `24`. -/
  utra : Bool := false
  geran : Bool := false
  cdma2000 : Bool := false
  nr : Bool := false
  /-- RAN-assisted WLAN interworking, connected to EPC. -/
  wlanInterworking : Bool := false
  /-- The UE supports E-UTRA/5GC. -/
  eutra5gc : Bool := false
  v2x : Bool := false
  nrSidelink : Bool := false
  disasterRoaming : Bool := false
  /-- The UE is NTN capable and `SystemInformationBlockType31` is scheduled. -/
  ntnSib31 : Bool := false
  deriving Repr, DecidableEq

private def when_ (b : Bool) (x : List SiBlock) : List SiBlock := if b then x else []

/-- The required system information in `RRC_IDLE` (clause 5.2.2.3). -/
@[req "REQ-36331-5.2.2.3-001" "REQ-36331-5.2.2.3-003"]
def requiredIdle (p : SiProfile) : List SiBlock :=
  [.mib, .sib 1, .sib 2, .sib 3, .sib 4, .sib 5, .sib 21] ++
  when_ p.utra [.sib 6] ++ when_ p.geran [.sib 7] ++ when_ p.cdma2000 [.sib 8] ++
  when_ p.nr [.sib 24] ++ when_ p.wlanInterworking [.sib 17] ++ when_ p.eutra5gc [.sib 25] ++
  when_ p.v2x [.sib 26] ++ when_ p.nrSidelink [.sib 28] ++ when_ p.disasterRoaming [.sib 30]

/-- The required system information in `RRC_INACTIVE` (clause 5.2.2.3). -/
@[req "REQ-36331-5.2.2.3-005"]
def requiredInactive (p : SiProfile) : List SiBlock :=
  requiredIdle { p with wlanInterworking := false, eutra5gc := true }

/-- The required system information in `RRC_CONNECTED` (clause 5.2.2.3). The
block 31 of an NTN capable UE is required while T317 is not running. -/
@[req "REQ-36331-5.2.2.3-004" "REQ-36331-5.2.2.3-008" "REQ-36331-5.2.2.3-010"]
def requiredConnected (p : SiProfile) (t317Running : Bool) : List SiBlock :=
  [.mib, .sib 1, .sib 2] ++ when_ p.cdma2000 [.sib 8] ++
  when_ p.wlanInterworking [.sib 17] ++ when_ p.eutra5gc [.sib 25] ++
  when_ (p.ntnSib31 && !t317Running) [.sib 31]

/-- The required system information by RRC state. -/
def required (p : SiProfile) (t317Running : Bool) : RrcState → List SiBlock
  | .idle => requiredIdle p ++ when_ p.ntnSib31 [.sib 31]
  | .inactive => requiredInactive p
  | .connected => requiredConnected p t317Running

/-- Every state requires MIB, SIB1 and SIB2. -/
theorem required_core (p : SiProfile) (t : Bool) (s : RrcState) :
    .mib ∈ required p t s ∧ .sib 1 ∈ required p t s ∧ .sib 2 ∈ required p t s := by
  cases s <;> simp [required, requiredIdle, requiredInactive, requiredConnected]

/-! ## Validity and change -/

/-- A stored block: the `systemInfoValueTag` of the SIB1 under which it was
acquired, and the time at which it was last confirmed valid. -/
structure StoredSi where
  block : SiBlock
  valueTag : Nat
  confirmedAt : Nat
  deriving Repr, DecidableEq

/-- Blocks that a change of `systemInfoValueTag` does not invalidate. -/
def exemptFromValueTag : SiBlock → Bool
  | .sib n => [10, 11, 12, 14, 25, 31, 33].contains n
  | .mib => false

/-- The validity duration for a UE that is neither BL, in coverage enhancement
nor NB-IoT: 3 hours. -/
def siValidityMs : Nat := 3 * 60 * 60 * 1000

/-- A stored block is valid at time `now` in a cell broadcasting `tag`. -/
@[req "REQ-36331-5.2.2.3-011" "REQ-36331-5.2.2.3-012"]
def StoredSi.valid (s : StoredSi) (now tag : Nat) : Bool :=
  decide (now < s.confirmedAt + siValidityMs) && (exemptFromValueTag s.block || s.valueTag == tag)

/-- The stored blocks that survive: invalid ones are deleted. -/
def purge (now tag : Nat) (store : List StoredSi) : List StoredSi :=
  store.filter fun s => s.valid now tag

/-- The required blocks that the UE still has to acquire. -/
def toAcquire (now tag : Nat) (store : List StoredSi) (need : List SiBlock) : List SiBlock :=
  need.filter fun b => !((purge now tag store).any fun s => s.block == b)

/-- A block is not acquired again only if a valid stored copy exists. -/
theorem valid_of_not_toAcquire {now tag : Nat} {store : List StoredSi} {need : List SiBlock}
    {b : SiBlock} (hn : b ∈ need) (h : b ∉ toAcquire now tag store need) :
    ∃ s ∈ store, s.block = b ∧ s.valid now tag = true := by
  simp only [toAcquire, List.mem_filter, not_and, Bool.not_eq_true', Bool.not_eq_false,
    List.any_eq_true, beq_iff_eq] at h
  obtain ⟨s, hs, hb⟩ := h hn
  rw [purge, List.mem_filter] at hs
  exact ⟨s, hs.1, hb, hs.2⟩

/-- No block is valid three hours after it was confirmed. -/
theorem not_valid_after_3h (s : StoredSi) (now tag : Nat)
    (h : s.confirmedAt + siValidityMs ≤ now) : s.valid now tag = false := by
  have : ¬now < s.confirmedAt + siValidityMs := by omega
  simp [StoredSi.valid, this]

/-- The first modification period boundary after frame `now`, for a period of
`m` radio frames (boundaries are the frames with `SFN mod m = 0`). -/
def nextBoundary (m now : Nat) : Nat := (now / m + 1) * m

/-- The eDRX acquisition period: boundaries at `H-SFN mod 256 = 0`. -/
def eDrxAcquisitionFrames : Nat := 256 * 1024

/-- The frame at which the UE starts acquiring after a change notification
(clause 5.2.2.4): the next modification period boundary, or the next eDRX
acquisition period boundary when the idle DRX cycle is longer than the
modification period. Until then the stored information stays in use. -/
@[req "REQ-36331-5.2.2.4-003" "REQ-36331-5.2.2.4-004"]
def acquisitionStart (m now : Nat) (longEdrx : Bool) : Nat :=
  nextBoundary (if longEdrx then eDrxAcquisitionFrames else m) now

/-- The next boundary is a boundary, is later than `now`, and is at most one
period away. -/
theorem nextBoundary_spec (m now : Nat) (hm : 0 < m) :
    m ∣ nextBoundary m now ∧ now < nextBoundary m now ∧ nextBoundary m now ≤ now + m := by
  have h1 := Nat.div_add_mod now m
  have h2 := Nat.mod_lt now hm
  have h3 : nextBoundary m now = m * (now / m) + m := by
    rw [nextBoundary, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  exact ⟨Nat.dvd_mul_left _ _, by omega, by omega⟩

/-! ## Acquisition failure -/

/-- How a cell from which required system information cannot be acquired is
treated (TS 36.304 barring). -/
inductive Barring where
  /-- Barred, as if `intraFreqReselection` were `allowed` and `csg-Indication`
  `FALSE`. -/
  | barredIntraFreqAllowed
  /-- Treated as barred. -/
  | treatedAsBarred
  deriving Repr, DecidableEq

/-- The outcome when the UE (idle, inactive, or connected with T311 running)
fails to acquire some required blocks (clause 5.2.2.5). `sib25` and `sib31`
count only when the UE needs them, which is what `need` states. -/
@[req "REQ-36331-5.2.2.5-002" "REQ-36331-5.2.2.5-003" "REQ-36331-5.2.2.5-004"]
def onAcquisitionFailure (need missing : List SiBlock) : Option Barring :=
  if missing.contains .mib || missing.contains (.sib 1) then some .barredIntraFreqAllowed
  else if missing.any fun b => need.contains b && [SiBlock.sib 2, .sib 25, .sib 31].contains b then
    some .treatedAsBarred
  else none

/-- The UE neither starts establishment or resume nor requests
re-establishment until it has a valid MIB, SIB1 and SIB2 (clause 5.2.2.4). -/
def mayInitiate (now tag : Nat) (store : List StoredSi) : Bool :=
  (toAcquire now tag store [.mib, .sib 1, .sib 2]).isEmpty

/-- On the MIB, an idle UE (or a connected one with T311 running) without valid
system information for the cell uses the downlink bandwidth for the uplink
until SIB2 is received (clause 5.2.2.6). -/
@[req "REQ-36331-5.2.2.6-003"]
def ulBandwidthBeforeSib2 (dlBandwidth : Nat) (applies hasValidSi : Bool) : Option Nat :=
  if applies && !hasValidSi then some dlBandwidth else none

/-! ## SystemInformationBlockType1 and 2 -/

/-- The core network type selected by upper layers. -/
inductive CnType where
  | epc
  | fiveGc
  deriving Repr, DecidableEq

/-- Cell access information of one PLMN in `SystemInformationBlockType1`. -/
structure CellAccess where
  plmn : Nat
  trackingAreaCode : Nat
  cellIdentity : Nat
  deriving Repr, DecidableEq

/-- The fields of `SystemInformationBlockType1` that the model reads. -/
structure Sib1 where
  accessEpc : List CellAccess := []
  access5gc : List CellAccess := []
  /-- `freqBandIndicator` and `multiBandInfoList`. -/
  bands : List Nat := []
  deriving Repr, DecidableEq

/-- What SIB1 makes the UE do. -/
inductive Sib1Result where
  /-- Forward the cell identity and tracking area code to upper layers. -/
  | camp (access : CellAccess)
  /-- No access information for the selected PLMN. -/
  | plmnNotBroadcast
  /-- No supported frequency band: barred, `intraFreqReselection` taken as
  `notAllowed`. -/
  | barredNoBand
  deriving Repr, DecidableEq

/-- The access information used for the selected PLMN and core network type
(clause 5.2.2.7). -/
@[req "REQ-36331-5.2.2.7-002" "REQ-36331-5.2.2.7-003"]
def selectAccess (s : Sib1) (cn : CnType) (plmn : Nat) : Option CellAccess :=
  let l := match cn with
    | .fiveGc => s.access5gc
    | .epc => s.accessEpc
  l.find? fun a => a.plmn == plmn

/-- Handling of SIB1 in `RRC_IDLE`, or in `RRC_CONNECTED` while T311 is
running (clause 5.2.2.7). -/
@[req "REQ-36331-5.2.2.7-024" "REQ-36331-5.2.2.7-025" "REQ-36331-5.2.2.7-013"
  "REQ-36331-5.2.2.7-014"]
def onSib1 (s : Sib1) (cn : CnType) (plmn : Nat) (supported : List Nat) : Sib1Result :=
  if s.bands.any supported.contains then
    match selectAccess s cn plmn with
    | some a => .camp a
    | none => .plmnNotBroadcast
  else .barredNoBand

/-- A UE that camps does so on an entry of its own PLMN, on a supported
band. -/
theorem camp_own_plmn (s : Sib1) (cn : CnType) (plmn : Nat) (sup : List Nat) (a : CellAccess)
    (h : onSib1 s cn plmn sup = .camp a) :
    a.plmn = plmn ∧ s.bands.any sup.contains = true := by
  unfold onSib1 at h
  split at h
  · next hb =>
    split at h
    · next b hf =>
      cases h
      have := List.find?_some hf
      exact ⟨by simpa using this, hb⟩
    · cases h
  · cases h

/-- The fields of `SystemInformationBlockType2` that are forwarded to upper
layers: the PLMNs for which `upperLayerIndication` is present. -/
structure Sib2Info where
  upperLayerIndication : List Nat := []
  /-- `SystemInformationBlockType26a` is present, in which case it decides
  the indication instead. -/
  hasSib26a : Bool := false
  deriving Repr, DecidableEq

/-- What upper layers are told about 5G coverage on receiving SIB2: `none` if
SIB2 is not the source of the indication, otherwise whether
`upperLayerIndication` is present for the selected PLMN (clause 5.2.2.9). -/
@[req "REQ-36331-5.2.2.9-015"]
def upperLayerIndication (s : Sib2Info) (plmn : Nat) : Option Bool :=
  if s.hasSib26a then none else some (s.upperLayerIndication.contains plmn)

/-- Whether a connected UE configured with `rlf-TimersAndConstants` takes a
timer or constant from the `ue-TimersAndConstants` of SIB2: only T300
(clause 5.2.2.9). -/
@[req "REQ-36331-5.2.2.9-007"]
def sib2UpdatesTimer (rlfConfigured : Bool) (t : T) : Bool :=
  !rlfConfigured || t == .t300

end FiveGLean.TS36331
