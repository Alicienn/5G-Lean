/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.SmBase

/-!
# TS 24.501 clause 9.11.4.31: Received MBS container
-/

namespace FiveGLean.TS24501.IE.Sm

open FiveGLean.Core FiveGLean.Core.Bytes

/-! ## Source and destination IP address information -/

/-- Source and destination IP address information: IPv4 (4 octets each) or IPv6 (16 octets each),
the type being given by the IPAT bit. -/
inductive MbsIp where
  | v4 (src dst : Bytes)
  | v6 (src dst : Bytes)
  deriving Repr, DecidableEq

namespace MbsIp

def isV6 : MbsIp → Bool
  | v4 _ _ => false
  | v6 _ _ => true

def wf : MbsIp → Prop
  | v4 s d => s.length = 4 ∧ d.length = 4
  | v6 s d => s.length = 16 ∧ d.length = 16

def enc : MbsIp → Bytes
  | v4 s d => s ++ d
  | v6 s d => s ++ d

def dec (v6 : Bool) (bs : Bytes) : Option (MbsIp × Bytes) :=
  if v6 then
    match split? 16 bs with
    | none => none
    | some (s, r) =>
      match split? 16 r with
      | none => none
      | some (d, r') => some (.v6 s d, r')
  else
    match split? 4 bs with
    | none => none
    | some (s, r) =>
      match split? 4 r with
      | none => none
      | some (d, r') => some (.v4 s d, r')

theorem dec_enc (i : MbsIp) (rest : Bytes) (h : i.wf) : dec i.isV6 (enc i ++ rest) = some (i, rest) := by
  cases i with
  | v4 s d =>
    obtain ⟨h1, h2⟩ := h
    simp [isV6, enc, dec, split?_append' _ _ _ h1, split?_append' _ _ _ h2]
  | v6 s d =>
    obtain ⟨h1, h2⟩ := h
    simp [isV6, enc, dec, split?_append' _ _ _ h1, split?_append' _ _ _ h2]

end MbsIp

/-- Takes the IP address information if IPAE is set. -/
def optIp (ipae ipat : Bool) (bs : Bytes) : Option (Option MbsIp × Bytes) :=
  if ipae then
    match MbsIp.dec ipat bs with
    | none => none
    | some (i, r) => some (some i, r)
  else some (none, bs)

theorem optIp_enc (o : Option MbsIp) (rest : Bytes) (h : ∀ i, o = some i → i.wf) :
    optIp o.isSome ((o.map MbsIp.isV6).getD false) ((o.map MbsIp.enc).getD [] ++ rest) =
      some (o, rest) := by
  cases o with
  | none => simp [optIp]
  | some i => simp [optIp, MbsIp.dec_enc i rest (h i rfl)]

/-! ## MBS service area -/

/-- An NR CGI: 36-bit NR cell ID (octets k+2 to k+6, bits 1 to 4 of the last octet spare) and
the PLMN identity. -/
structure NrCgi where
  cell : Nat
  plmn : PlmnId
  deriving Repr, DecidableEq

namespace NrCgi

def wf (c : NrCgi) : Prop := c.cell < 2 ^ 36

def enc (c : NrCgi) : Bytes := beEncode 5 (c.cell * 16) ++ c.plmn.encode

def dec (bs : Bytes) : Option (NrCgi × Bytes) :=
  match split? 5 bs with
  | none => none
  | some (v, r) =>
    match split? 3 r with
    | none => none
    | some (p, r') =>
      match PlmnId.decode p with
      | none => none
      | some pl => some (⟨beDecode v / 16, pl⟩, r')

theorem dec_enc (c : NrCgi) (rest : Bytes) (h : c.wf) : dec (enc c ++ rest) = some (c, rest) := by
  obtain ⟨cell, pl⟩ := c
  simp only [wf] at h
  simp only [enc, dec, List.append_assoc]
  rw [split?_append' _ _ _ (by simp)]
  simp only []
  have hp : pl.encode.length = 3 := by simp [PlmnId.encode]
  rw [split?_append' _ _ _ hp]
  simp only []
  simp only [PlmnId.decode_encode, beDecode_beEncode]
  have : cell * 16 % 256 ^ 5 = cell * 16 := Nat.mod_eq_of_lt (by
    have : (256 : Nat) ^ 5 = 2 ^ 40 := by decide
    rw [this]
    have : (2 : Nat) ^ 40 = 2 ^ 36 * 16 := by decide
    omega)
  rw [this]
  simp

end NrCgi

/-- The MBS service area: absent, as MBS TAI list (a 5GS TAI list with its length octet, contents
opaque), as NR CGI list, or as both. The NR CGI list has a one-octet length of its contents. -/
inductive MbsArea where
  | absent
  | tai (l : Bytes)
  | nrCgi (l : List NrCgi)
  | both (tai : Bytes) (nr : List NrCgi)
  deriving Repr, DecidableEq

namespace MbsArea

/-- MBS service area indication (MSAI). -/
def bits : MbsArea → Nat
  | absent => 0 | tai _ => 1 | nrCgi _ => 2 | both _ _ => 3

theorem bits_lt (a : MbsArea) : a.bits < 4 := by cases a <;> simp [bits]

def nrBytes (l : List NrCgi) : Bytes := lp8 (encodeItems NrCgi.enc l)

def enc : MbsArea → Bytes
  | absent => []
  | tai l => lp8 l
  | nrCgi l => nrBytes l
  | both t l => lp8 t ++ nrBytes l

def wf : MbsArea → Prop
  | absent => True
  | tai l => l.length < 256
  | nrCgi l => (∀ c ∈ l, c.wf) ∧ (encodeItems NrCgi.enc l).length < 256
  | both t l => t.length < 256 ∧ (∀ c ∈ l, c.wf) ∧ (encodeItems NrCgi.enc l).length < 256

def decNr (bs : Bytes) : Option (List NrCgi × Bytes) :=
  match unlp8 bs with
  | Option.none => Option.none
  | some (c, r) =>
    match decodeAll NrCgi.dec c with
    | Option.none => Option.none
    | some l => some (l, r)

theorem decNr_enc (l : List NrCgi) (rest : Bytes) (h1 : ∀ c ∈ l, c.wf)
    (h2 : (encodeItems NrCgi.enc l).length < 256) : decNr (nrBytes l ++ rest) = some (l, rest) := by
  simp only [nrBytes, decNr]
  rw [unlp8_lp8 _ _ h2]
  simp only []
  rw [decodeAll_encodeItems NrCgi.enc NrCgi.dec NrCgi.wf
    (fun c _ => by simp [NrCgi.enc, PlmnId.encode]) NrCgi.dec_enc l h1]

def dec (msai : Nat) (bs : Bytes) : Option (MbsArea × Bytes) :=
  match msai with
  | 0 => some (absent, bs)
  | 1 => (unlp8 bs).map (fun (l, r) => (tai l, r))
  | 2 => (decNr bs).map (fun (l, r) => (nrCgi l, r))
  | _ =>
    match unlp8 bs with
    | Option.none => Option.none
    | some (t, r) => (decNr r).map (fun (l, r') => (both t l, r'))

theorem dec_enc (a : MbsArea) (rest : Bytes) (h : a.wf) : dec a.bits (enc a ++ rest) = some (a, rest) := by
  cases a with
  | absent => rfl
  | tai l => simp [bits, enc, dec, unlp8_lp8 l rest h]
  | nrCgi l =>
    obtain ⟨h1, h2⟩ := h
    simp [bits, enc, dec, decNr_enc l rest h1 h2]
  | both t l =>
    obtain ⟨h0, h1, h2⟩ := h
    simp [bits, enc, dec, List.append_assoc, unlp8_lp8 t _ h0, decNr_enc l rest h1 h2]

end MbsArea

/-! ## MBS timers and MBS security container -/

/-- MBS timers: none, the MBS start time (6 octets, TS 24.008 clause 10.5.3.9 from octet 2 to
octet 7) or the MBS back-off timer (one octet, octet 3 of clause 10.5.7.4a of TS 24.008). -/
inductive MbsTimers where
  | absent
  | startTime (t : Bytes)
  | backoff (b : UInt8)
  deriving Repr, DecidableEq

namespace MbsTimers

/-- MBS timer indication (MTI); the value 3 is interpreted as 00. -/
def bits : MbsTimers → Nat
  | absent => 0 | startTime _ => 1 | backoff _ => 2

theorem bits_lt (t : MbsTimers) : t.bits < 4 := by cases t <;> simp [bits]

def enc : MbsTimers → Bytes
  | absent => []
  | startTime t => t
  | backoff b => [b]

def wf : MbsTimers → Prop
  | startTime t => t.length = 6
  | _ => True

def dec (mti : Nat) (bs : Bytes) : Option (MbsTimers × Bytes) :=
  match mti with
  | 1 => (split? 6 bs).map (fun (t, r) => (startTime t, r))
  | 2 => (split? 1 bs).map (fun (b, r) => (backoff (b.headD 0), r))
  | _ => some (absent, bs)

theorem dec_enc (t : MbsTimers) (rest : Bytes) (h : t.wf) : dec t.bits (enc t ++ rest) = some (t, rest) := by
  cases t with
  | absent => rfl
  | startTime t => simp [bits, enc, dec, split?_append' _ _ _ h]
  | backoff b => simp [bits, enc, dec, split?_cons1]

end MbsTimers

/-- One MBS security keys set (figure 9.11.4.31.11): key domain ID (3 octets), MSK ID (4 octets),
MSK (16 octets) and, if the MTKI bit is set, the MTK ID (2 octets) and the encrypted MTK
(16 octets). "Bits 2 to 8 of octet i+2 are spare and shall be coded as zero." -/
structure MbsKeySet where
  keyDomain : Bytes
  mskId : Bytes
  msk : Bytes
  mtk : Option (Bytes × Bytes)
  deriving Repr, DecidableEq

namespace MbsKeySet

def wf (k : MbsKeySet) : Prop :=
  k.keyDomain.length = 3 ∧ k.mskId.length = 4 ∧ k.msk.length = 16 ∧
  (∀ m, k.mtk = some m → m.1.length = 2 ∧ m.2.length = 16)

@[req "REQ-24501-9.11.4.31-008"]
def enc (k : MbsKeySet) : Bytes :=
  octet (bn k.mtk.isSome) :: (k.keyDomain ++ (k.mskId ++ (k.msk ++
    ((k.mtk.map (fun m => m.1 ++ m.2)).getD []))))

def dec : Bytes → Option (MbsKeySet × Bytes)
  | [] => none
  | b :: rest =>
    match split? 3 rest with
    | none => none
    | some (kd, r1) =>
    match split? 4 r1 with
    | none => none
    | some (mi, r2) =>
    match split? 16 r2 with
    | none => none
    | some (m, r3) =>
      if flag b 0 then
        match split? 2 r3 with
        | none => none
        | some (ti, r4) =>
          match split? 16 r4 with
          | none => none
          | some (em, r5) => some (⟨kd, mi, m, some (ti, em)⟩, r5)
      else some (⟨kd, mi, m, none⟩, r3)

theorem dec_enc (k : MbsKeySet) (rest : Bytes) (h : k.wf) : dec (enc k ++ rest) = some (k, rest) := by
  obtain ⟨kd, mi, m, mtk⟩ := k
  obtain ⟨h1, h2, h3, h4⟩ := h
  dsimp only at h1 h2 h3 h4
  have f0 : flag (octet 0) 0 = false := by decide
  have f1 : flag (octet 1) 0 = true := by decide
  rcases mtk with _ | ⟨ti, em⟩
  · simp [enc, dec, bn, f0, split?_append' _ _ _ h1, split?_append' _ _ _ h2,
      split?_append' _ _ _ h3]
  · obtain ⟨h5, h6⟩ := h4 (ti, em) rfl
    simp only [] at h5 h6
    simp [enc, dec, bn, f1, split?_append' _ _ _ h1, split?_append' _ _ _ h2,
      split?_append' _ _ _ h3, split?_append' _ _ _ h5, split?_append' _ _ _ h6]

end MbsKeySet

/-- The MBS security container: number of key sets (one octet) and the key sets. -/
def encSecurity (l : List MbsKeySet) : Bytes := octet l.length :: encodeItems MbsKeySet.enc l

def decSecurity : Bytes → Option (List MbsKeySet × Bytes)
  | [] => none
  | n :: r => decodeN MbsKeySet.dec n.toNat r

theorem decSecurity_enc (l : List MbsKeySet) (rest : Bytes) (h1 : l.length < 256)
    (h2 : ∀ k ∈ l, k.wf) : decSecurity (encSecurity l ++ rest) = some (l, rest) := by
  simp only [encSecurity, decSecurity, List.cons_append, toNat_octet_mod, Nat.mod_eq_of_lt h1]
  exact decodeN_encodeItems MbsKeySet.enc MbsKeySet.dec MbsKeySet.wf MbsKeySet.dec_enc l rest h2

/-- Takes the MBS security container if MSCI is set. -/
def optSecurity (msci : Bool) (bs : Bytes) : Option (Option (List MbsKeySet) × Bytes) :=
  if msci then
    match decSecurity bs with
    | none => none
    | some (l, r) => some (some l, r)
  else some (none, bs)


/-! ## Received MBS information -/

/-- MBS decision (bits 3 to 1 of octet 4): "All other values are unused in this version of the
specification and interpreted as 000 if received", which is the constructor `unused`. -/
inductive MbsDecision where
  | unused
  | serviceAreaUpdate
  | joinAccepted
  | joinRejected
  | removeUe
  | securityUpdate
  deriving Repr, DecidableEq

namespace MbsDecision

def bits : MbsDecision → Nat
  | unused => 0 | serviceAreaUpdate => 1 | joinAccepted => 2 | joinRejected => 3
  | removeUe => 4 | securityUpdate => 5

def ofBits : Nat → MbsDecision
  | 1 => serviceAreaUpdate | 2 => joinAccepted | 3 => joinRejected | 4 => removeUe
  | 5 => securityUpdate | _ => unused

theorem ofBits_bits (d : MbsDecision) : ofBits d.bits = d := by cases d <;> rfl

theorem bits_lt (d : MbsDecision) : d.bits < 8 := by cases d <;> simp [bits]

/-- The decisions for which the rejection cause is meaningful. -/
def hasCause : MbsDecision → Bool
  | joinRejected | removeUe => true
  | _ => false

end MbsDecision

/-- One received MBS information (figure 9.11.4.31.2). `cause` is the rejection cause (bits 8 to
6 of octet 4; the unused value 111 is interpreted as 000 when received, and the field is coded
as zero unless MD is join-rejected or remove-UE), `tmgi` the contents of the TMGI
after its length octet (TS 24.008 clause 10.5.6.13 from octet 2). -/
structure ReceivedMbsInfo where
  decision : MbsDecision
  cause : Fin 8
  tmgi : Bytes
  ip : Option MbsIp
  area : MbsArea
  timers : MbsTimers
  security : Option (List MbsKeySet)
  deriving Repr, DecidableEq

namespace ReceivedMbsInfo

/-- "If MD is set to 'MBS join is rejected' or 'Remove UE from multicast MBS session', bits 6 to
8 of octet 4 shall contain the Rejection cause [...] otherwise bits 6 to 8 of octet 4 are spare
and shall be coded as zero." -/
@[req "REQ-24501-9.11.4.31-001"]
def causeOk (i : ReceivedMbsInfo) : Prop := i.decision.hasCause = false → i.cause = 0

def oct4 (i : ReceivedMbsInfo) : UInt8 :=
  octet (i.decision.bits + 8 * i.area.bits + 32 * (if i.decision.hasCause then i.cause.val else 0))

/-- Receiver interpretation of the rejection cause: values are only meaningful for MD join-rejected
or remove-UE, and the unused value 111 is interpreted as 000 ("All other values are unused in this
version of the specification and interpreted as 000 if received"). -/
@[req "REQ-24501-9.11.4.31-001"]
def causeOfBits (d : MbsDecision) (c : Fin 8) : Fin 8 :=
  if d.hasCause = true ∧ c.val ≠ 7 then c else 0

/-- Octet 5: IPAE (bit 1), MTI (bits 3 and 2), MSCI (bit 4), IPAT (bit 5); bits 8 to 6 are spare
and coded as zero. -/
@[req "REQ-24501-9.11.4.31-003"]
def oct5 (i : ReceivedMbsInfo) : UInt8 :=
  octet (bn i.ip.isSome + 2 * i.timers.bits + 8 * bn i.security.isSome +
    16 * bn ((i.ip.map MbsIp.isV6).getD false))

/-- "If IPAE is set to 'Source and destination IP address information included', Source IP
address information and Destination IP address information shall be included in the IE, otherwise
[...] shall not be included in the IE." -/
@[req "REQ-24501-9.11.4.31-002"]
def enc (i : ReceivedMbsInfo) : Bytes :=
  i.oct4 :: i.oct5 :: (lp8 i.tmgi ++ ((i.ip.map MbsIp.enc).getD [] ++ (i.area.enc ++
    (i.timers.enc ++ ((i.security.map encSecurity).getD [])))))

def dec : Bytes → Option (ReceivedMbsInfo × Bytes)
  | b4 :: b5 :: rest =>
    match unlp8 rest with
    | Option.none => Option.none
    | some (tmgi, r1) =>
    match optIp (flag b5 0) (flag b5 4) r1 with
    | Option.none => Option.none
    | some (ip, r2) =>
    match MbsArea.dec (fld b4 3 2) r2 with
    | Option.none => Option.none
    | some (area, r3) =>
    match MbsTimers.dec (fld b5 1 2) r3 with
    | Option.none => Option.none
    | some (timers, r4) =>
    match optSecurity (flag b5 3) r4 with
    | Option.none => Option.none
    | some (sec, r5) =>
      some (⟨MbsDecision.ofBits (fld b4 0 3),
        causeOfBits (MbsDecision.ofBits (fld b4 0 3)) (fin' b4 5 3), tmgi, ip, area, timers, sec⟩, r5)
  | _ => Option.none

/-- Field widths and ranges. -/
def wf (i : ReceivedMbsInfo) : Prop :=
  i.causeOk ∧ i.cause.val ≠ 7 ∧ i.tmgi.length < 256 ∧ (∀ x, i.ip = some x → x.wf) ∧ i.area.wf ∧ i.timers.wf ∧
  (∀ l, i.security = some l → l.length < 256 ∧ ∀ k ∈ l, k.wf)

theorem dec_enc (i : ReceivedMbsInfo) (rest : Bytes) (h : i.wf) : dec (enc i ++ rest) = some (i, rest) := by
  obtain ⟨d, c, t, ip, a, tm, sec⟩ := i
  obtain ⟨hc, hc7, h1, h2, h3, h4, h5⟩ := h
  dsimp only at hc hc7 h1 h2 h3 h4 h5
  have hb := bn_le ip.isSome; have hb2 := bn_le sec.isSome
  have hb3 := bn_le ((ip.map MbsIp.isV6).getD false)
  have := d.bits_lt; have := a.bits_lt; have := tm.bits_lt; have := c.isLt
  have e4a : fld (oct4 ⟨d, c, t, ip, a, tm, sec⟩) 0 3 = d.bits := by
    rw [oct4, fld_octet]; dsimp only; omega
  have e4b : fld (oct4 ⟨d, c, t, ip, a, tm, sec⟩) 3 2 = a.bits := by
    rw [oct4, fld_octet]; dsimp only; omega
  have e4c : causeOfBits d (fin' (oct4 ⟨d, c, t, ip, a, tm, sec⟩) 5 3) = c := by
    have hc' : c.val < 8 := c.isLt
    cases hd : d.hasCause
    · have hz : c = 0 := hc (by simpa using hd)
      subst hz
      apply Fin.ext
      simp [causeOfBits, hd]
    · apply Fin.ext
      have hf : (fin' (oct4 ⟨d, c, t, ip, a, tm, sec⟩) 5 3).val = c.val := by
        simp only [fin', oct4, fld_octet]
        have hd' : ({ decision := d, cause := c, tmgi := t, ip := ip, area := a, timers := tm, security := sec } : ReceivedMbsInfo).decision.hasCause = true := hd
        simp only [hd', ite_true]; omega
      simp [causeOfBits, hd, hf, hc7]
  have e5a : flag (oct5 ⟨d, c, t, ip, a, tm, sec⟩) 0 = ip.isSome := by
    rw [oct5, flag_octet_iff]; dsimp only; omega
  have e5b : fld (oct5 ⟨d, c, t, ip, a, tm, sec⟩) 1 2 = tm.bits := by
    rw [oct5, fld_octet]; dsimp only; omega
  have e5c : flag (oct5 ⟨d, c, t, ip, a, tm, sec⟩) 3 = sec.isSome := by
    rw [oct5, flag_octet_iff]; dsimp only; omega
  have e5d : flag (oct5 ⟨d, c, t, ip, a, tm, sec⟩) 4 = (ip.map MbsIp.isV6).getD false := by
    rw [oct5, flag_octet_iff]; dsimp only; omega
  simp only [enc, dec, List.cons_append, e4a, e4b, e4c, e5a, e5b, e5c, e5d, MbsDecision.ofBits_bits]
  simp only [List.append_assoc]
  rw [unlp8_lp8 _ _ h1]
  simp only []
  rw [optIp_enc ip _ h2]
  simp only []
  rw [MbsArea.dec_enc a _ h3]
  simp only []
  rw [MbsTimers.dec_enc tm _ h4]
  simp only []
  rcases sec with _ | l
  · simp [optSecurity]
  · obtain ⟨hl1, hl2⟩ := h5 l rfl
    simp [optSecurity, decSecurity_enc l rest hl1 hl2]

end ReceivedMbsInfo


/-- The Received MBS container: one or more received MBS informations. -/
structure ReceivedMbsContainer where
  infos : List ReceivedMbsInfo
  deriving Repr, DecidableEq

namespace ReceivedMbsContainer

def encode (c : ReceivedMbsContainer) : Bytes := encodeItems ReceivedMbsInfo.enc c.infos

def decode (b : Bytes) : Option ReceivedMbsContainer :=
  (decodeAll ReceivedMbsInfo.dec b).map (⟨·⟩)

def wf (c : ReceivedMbsContainer) : Prop :=
  c.infos ≠ [] ∧ (∀ i ∈ c.infos, i.wf) ∧ c.encode.length < 65536

theorem decode_encode (c : ReceivedMbsContainer) (h : c.wf) : decode (encode c) = some c := by
  obtain ⟨is⟩ := c
  obtain ⟨_, h2, _⟩ := h
  have := decodeAll_encodeItems ReceivedMbsInfo.enc ReceivedMbsInfo.dec ReceivedMbsInfo.wf
    (fun i _ => by simp [ReceivedMbsInfo.enc]) ReceivedMbsInfo.dec_enc is h2
  simp [decode, encode, this]

end ReceivedMbsContainer

-- "MBS join is accepted" (MD = 010) for the multicast session with a six-octet TMGI, no IP
-- addresses, no service area, no timers, no security container: octet 4 = 0000 0010,
-- octet 5 = 0, TMGI length 6.
#guard ReceivedMbsInfo.enc
    ⟨.joinAccepted, 0, [1, 2, 3, 4, 5, 6], none, .absent, .absent, none⟩ =
  [0x02, 0x00, 0x06, 1, 2, 3, 4, 5, 6]
-- "MBS join is rejected" (MD = 011) with rejection cause 001 (insufficient resources):
-- octet 4 = 001 00 011.
#guard ReceivedMbsInfo.enc
    ⟨.joinRejected, 1, [1, 2, 3], none, .absent, .absent, none⟩ = [0x23, 0x00, 0x03, 1, 2, 3]
-- Service area update with an NR CGI list: MSAI = 10 (bits 5 and 4), octet 4 = 0001 0001, one
-- NR CGI (cell 0x123456789, PLMN 001/01), list length 8.
#guard ReceivedMbsInfo.enc
    ⟨.serviceAreaUpdate, 0, [1, 2, 3], none,
      .nrCgi [⟨0x123456789, ⟨0, 0, 1, 0, 1, none⟩⟩], .absent, none⟩ =
  [0x11, 0x00, 0x03, 1, 2, 3, 0x08, 0x12, 0x34, 0x56, 0x78, 0x90, 0x00, 0xF1, 0x10]
#guard ReceivedMbsContainer.decode [0x02, 0x00, 0x06, 1, 2, 3, 4, 5, 6] =
  some ⟨[⟨.joinAccepted, 0, [1, 2, 3, 4, 5, 6], none, .absent, .absent, none⟩]⟩

end FiveGLean.TS24501.IE.Sm

-- waived: REQ-24501-9.11.4.31-004 spare bits are always encoded as zero by the encoder; no separate declaration
