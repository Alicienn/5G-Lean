/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec
import FiveGLean.TS36331.UE
import FiveGLean.TS36331.Sib1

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
  /-- A BL UE or a UE in CE. -/
  blOrCe : Bool := false
  /-- Such a UE supports resource reservation. -/
  resourceReservation : Bool := false
  nbIot : Bool := false
  deriving Repr, DecidableEq

private def when_ (b : Bool) (x : List SiBlock) : List SiBlock := if b then x else []

/-- The required system information in `RRC_IDLE` (clause 5.2.2.3). -/
@[req "REQ-36331-5.2.2.3-003"]
def requiredIdle (p : SiProfile) : List SiBlock :=
  if p.nbIot then [.mib, .sib 1, .sib 2, .sib 3, .sib 4, .sib 5, .sib 22]
  else
    [.mib, .sib 1, .sib 2, .sib 3, .sib 4, .sib 5, .sib 21] ++
    when_ p.utra [.sib 6] ++ when_ p.geran [.sib 7] ++ when_ p.cdma2000 [.sib 8] ++
    when_ p.nr [.sib 24] ++ when_ p.wlanInterworking [.sib 17] ++ when_ p.eutra5gc [.sib 25] ++
    when_ (p.blOrCe && p.resourceReservation) [.sib 29] ++
    when_ p.v2x [.sib 26] ++ when_ p.nrSidelink [.sib 28] ++ when_ p.disasterRoaming [.sib 30]

/-- An NTN capable UE in `RRC_IDLE` that is initiating a connection establishment
or resume also needs `SystemInformationBlockType31`, if scheduled. -/
@[req "REQ-36331-5.2.2.3-004"]
def requiredIdleInitiating (p : SiProfile) (initiating : Bool) : List SiBlock :=
  requiredIdle p ++ when_ (initiating && p.ntnSib31) [.sib 31]

/-- The required system information in `RRC_INACTIVE` (clause 5.2.2.3). -/
@[req "REQ-36331-5.2.2.3-005"]
def requiredInactive (p : SiProfile) : List SiBlock :=
  requiredIdle { p with wlanInterworking := false, eutra5gc := true, nbIot := false }

/-- What a UE that is not a BL UE, not in CE and not an NB-IoT UE needs when
connected. -/
@[req "REQ-36331-5.2.2.3-008"]
def requiredConnectedFull (p : SiProfile) : List SiBlock :=
  if p.blOrCe || p.nbIot then []
  else [.mib, .sib 1, .sib 2] ++ when_ p.cdma2000 [.sib 8] ++
    when_ p.wlanInterworking [.sib 17] ++ when_ p.eutra5gc [.sib 25]

/-- What a BL UE, a UE in CE or an NB-IoT UE needs when connected: nothing
here unless T311 runs. -/
def requiredConnectedReduced (p : SiProfile) (t311Running : Bool) : List SiBlock :=
  if !(p.blOrCe || p.nbIot) || !t311Running then []
  else [.mib, .sib 1, .sib 2] ++ when_ (p.blOrCe && p.eutra5gc) [.sib 25] ++
    when_ (p.blOrCe && p.resourceReservation) [.sib 29] ++
    when_ p.ntnSib31 [.sib 31] ++ when_ p.nbIot [.sib 22]

/-- The required system information in `RRC_CONNECTED` (clause 5.2.2.3). The
block 31 of an NTN capable UE is required while T317 is not running. -/
@[req "REQ-36331-5.2.2.3-010"]
def requiredConnected (p : SiProfile) (t317Running t311Running : Bool) : List SiBlock :=
  requiredConnectedFull p ++ requiredConnectedReduced p t311Running ++
    when_ (p.ntnSib31 && !t317Running) [.sib 31]

/-- The required system information by RRC state. -/
def required (p : SiProfile) (t317Running t311Running initiating : Bool) :
    RrcState → List SiBlock
  | .idle => requiredIdleInitiating p initiating
  | .inactive => requiredInactive p
  | .connected => requiredConnected p t317Running t311Running

/-- Every state requires MIB, SIB1 and SIB2. -/
theorem required_core (p : SiProfile) (t t' i : Bool) (s : RrcState) (h : p.blOrCe = false)
    (hn : p.nbIot = false) :
    .mib ∈ required p t t' i s ∧ .sib 1 ∈ required p t t' i s ∧
      .sib 2 ∈ required p t t' i s := by
  cases s <;>
    simp [required, requiredIdle, requiredIdleInitiating, requiredInactive, requiredConnected,
      requiredConnectedFull, h, hn]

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

/-- The UE categories that change how long system information stays valid. -/
structure SiUe where
  /-- Bandwidth reduced UE, or UE in coverage enhancement. -/
  blOrCe : Bool := false
  nbIot : Bool := false
  /-- `si-ValidityTime` is configured. -/
  siValidityTime : Bool := false
  deriving Repr, DecidableEq

/-- The validity duration (clause 5.2.1.3): 3 hours, or 24 hours for NB-IoT and
for BL or CE UEs without `si-ValidityTime`. -/
def siValidityMs (u : SiUe) : Nat :=
  if u.nbIot || (u.blOrCe && !u.siValidityTime) then 24 * 60 * 60 * 1000
  else 3 * 60 * 60 * 1000

/-- A stored block is valid at time `now` in a cell broadcasting `tag`.
`siTagBroadcast` says that `systemInfoValueTagSI` is broadcast, which BL, CE and
NB-IoT UEs then use instead of the common value tag. -/
@[req "REQ-36331-5.2.2.3-011" "REQ-36331-5.2.2.3-012"]
def StoredSi.valid (s : StoredSi) (now tag : Nat) (u : SiUe := {})
    (siTagBroadcast : Bool := false) : Bool :=
  decide (now < s.confirmedAt + siValidityMs u) &&
    (exemptFromValueTag s.block || s.valueTag == tag ||
      ((u.blOrCe || u.nbIot) && siTagBroadcast))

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

/-- No block stays valid beyond the validity duration. -/
theorem not_valid_after (s : StoredSi) (now tag : Nat) (u : SiUe) (b : Bool)
    (h : s.confirmedAt + siValidityMs u ≤ now) : s.valid now tag u b = false := by
  have : ¬now < s.confirmedAt + siValidityMs u := by omega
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

/-- What the UE failed to acquire. `sib1` stands for SIB1, SIB1-BR (also when
not scheduled) or SIB1-NB, according to the UE. -/
structure Unacquired where
  mib : Bool := false
  sib1 : Bool := false
  sib2 : Bool := false
  /-- NB-IoT: `SystemInformationBlockType22-NB` is scheduled but not acquired. -/
  sib22Nb : Bool := false
  sib25 : Bool := false
  sib31 : Bool := false
  deriving Repr, DecidableEq

/-- What the cell broadcasts and how the UE is attached. -/
structure CellContext where
  sib25Broadcast : Bool := false
  connected5gc : Bool := false
  ntnCapable : Bool := false
  sib31Broadcast : Bool := false
  deriving Repr, DecidableEq

/-- The outcome when required system information cannot be acquired by a UE in
`RRC_IDLE`, `RRC_INACTIVE`, or `RRC_CONNECTED` with T311 running
(clause 5.2.2.5). -/
@[req "REQ-36331-5.2.2.5-002" "REQ-36331-5.2.2.5-003" "REQ-36331-5.2.2.5-004"]
def onAcquisitionFailure (s : RrcState) (t311Running : Bool) (c : CellContext)
    (u : Unacquired) : Option Barring :=
  if s == .connected && !t311Running then none
  else if u.mib || u.sib1 then some .barredIntraFreqAllowed
  else if u.sib2 || u.sib22Nb || (c.sib25Broadcast && c.connected5gc && u.sib25) ||
      (c.ntnCapable && c.sib31Broadcast && u.sib31) then some .treatedAsBarred
  else none

/-- The UE neither starts establishment or resume nor requests
re-establishment until it has a valid MIB, SIB1 and SIB2 (clause 5.2.2.4). -/
def mayInitiate (now tag : Nat) (store : List StoredSi) : Bool :=
  (toAcquire now tag store [.mib, .sib 1, .sib 2]).isEmpty

/-- On the MIB, an idle UE (or a connected one with T311 running) without valid
system information for the cell uses the downlink bandwidth for the uplink
until SIB2 is received (clause 5.2.2.6). -/
@[req "REQ-36331-5.2.2.6-003"]
def ulBandwidthBeforeSib2 (dlBandwidth : Nat) (state : RrcState)
    (t311Running hasValidSi : Bool) : Option Nat :=
  if (state == .idle || (state == .connected && t311Running)) && !hasValidSi then
    some dlBandwidth
  else none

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
  freqBandIndicator : Nat := 0
  multiBandInfoList : List Nat := []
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
running (clause 5.2.2.7). `supported` and `dlOnly` describe the UE's bands. -/
@[req "REQ-36331-5.2.2.7-013" "REQ-36331-5.2.2.7-014"]
def onSib1 (s : Sib1) (cn : CnType) (plmn : Nat) (supported dlOnly : Nat → Bool)
    (multiBandUe : Bool) : Sib1Result :=
  if Sib1.bandSupported s.freqBandIndicator s.multiBandInfoList supported dlOnly
      multiBandUe then
    match selectAccess s cn plmn with
    | some a => .camp a
    | none => .plmnNotBroadcast
  else .barredNoBand

/-- A UE that camps does so on an entry of its own PLMN, on a supported
band. -/
theorem camp_own_plmn (s : Sib1) (cn : CnType) (plmn : Nat) (sup dl : Nat → Bool) (mb : Bool)
    (a : CellAccess) (h : onSib1 s cn plmn sup dl mb = .camp a) :
    a.plmn = plmn ∧
      Sib1.bandSupported s.freqBandIndicator s.multiBandInfoList sup dl mb = true := by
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

/-- Whether a UE takes a timer or constant from the `ue-TimersAndConstants` of
SIB2 (SIB2-NB): a connected UE configured with `rlf-TimersAndConstants` only
takes T300 (clause 5.2.2.9). -/
@[req "REQ-36331-5.2.2.9-007" "REQ-36331-5.2.2.9-021"]
def sib2UpdatesTimer (connected rlfConfigured : Bool) (t : T) : Bool :=
  !(connected && rlfConfigured) || t == .t300

end FiveGLean.TS36331
