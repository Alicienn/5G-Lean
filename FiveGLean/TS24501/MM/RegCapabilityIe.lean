/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.IE.Mm1A
import FiveGLean.TS24501.MM.RegRequest

/-!
# TS 24.501: the 5GMM capability of the REGISTRATION REQUEST in its information element

The builders of the REGISTRATION REQUEST (`Reg.Request.capabilityOf`,
`Upd.Request.capabilityUpd`) give the capabilities of the UE as named flags
(`Reg.Request.Capability`). This module places each flag on its bit of the 5GMM
capability information element of clause 9.11.3.1 (`IE.Mm1.Capability`), and proves
that a bit of the element is set exactly when the flag of the builder is set.
-/

namespace FiveGLean.TS24501.MM.Reg.Request

open FiveGLean.Core
open FiveGLean.TS24501.IE.Mm1 (Cap)

/-- The flag of the builder that a bit of the 5GMM capability IE carries. The builder
has no flag for the N3 data, IP header compression, user plane CIoT and Ethernet header
compression bits. -/
def Capability.flag (s : Capability) : Cap → Bool
  | .sgc => s.sgc
  | .iphcCpCiot => false
  | .n3Data => false
  | .cpCiot => s.cpCiot5gs
  | .restrictEc => s.restrictEc
  | .lpp => s.lpp
  | .hoAttach => s.hoAttach
  | .s1Mode => s.s1mode
  | .racs => s.racs
  | .nssaa => s.nssaa
  | .lcs5g => s.lcs5g
  | .v2xcnpc5 => s.v2xcnpc5
  | .v2xcepc5 => s.v2xcepc5
  | .v2xUu => s.v2xUu
  | .upCiot => false
  | .srvcc5g => s.srvccNgranUtran
  | .proseL2Relay => s.proseL2relay
  | .proseDc => s.proseDc
  | .proseDd => s.proseDd
  | .erNssai => s.erNssai
  | .ehcCpCiot => false
  | .multipleUp => s.multipleUserPlane
  | .wusa => s.wusa
  | .cag => s.cag
  | .pr => s.pagingRestriction
  | .rpr => s.rejectPagingRequest
  | .piv => s.pagingIndicationVoice
  | .ncr => s.n1NasSignallingRelease
  | .nrPssi => s.nrPssi
  | .proseL3Rmt => s.proseL3rmt
  | .proseL2Rmt => s.proseL2rmt
  | .proseL3Relay => s.proseL3relay
  | .mpsiu => s.mpsiu
  | .uas => s.uas
  | .nsag => s.nsag
  | .exCag => s.exCag
  | .ssnpnsi => s.ssnpnsi
  | .eventNotification => s.eventNotification
  | .mint => s.mint
  | .nssrg => s.nssrg
  | .sbts => s.sbts
  | .nsr => s.nsr
  | .ladnDs => s.ladnDs
  | .ranTiming => s.ranTiming
  | .eci => s.eci
  | .esi => s.esi
  | .rcman => s.rcman
  | .rcmap => s.rcmp
  | .proseL2End => s.proseL2end
  | .proseL3U2URelay => s.proseL3u2uRelay
  | .proseL2U2URelay => s.proseL2u2uRelay
  | .rslps => s.rslps
  | .sbns => s.sbns
  | .unPer => s.unPer
  | .a2xnpc5 => s.a2xnpc5
  | .a2xepc5 => s.a2xepc5
  | .a2xUu => s.a2xUu
  | .slvi => s.slvi
  | .tempNs => s.tempNs
  | .supl => s.supl
  | .lcsUpp => s.lcsUpp
  | .pns => s.pns
  | .rslp => s.rslp
  | .proseL3End => s.proseL3end
  | .lpWuspsaiSi => s.lpWuspsaiSi
  | .atuc => s.atuc
  | .rslppu => s.rslppu
  | .rslpvu => s.rslpvu
  | .nsuc => s.nsuc
  | .rslpl => s.rslpl
  | .nvlSatnr => s.nvlSatnr
  | .mcsiu => s.mcsiu
  | .lwd => s.lwd
  | .ef5l => s.ef5l
  | .mintEps => s.mintEps
  | .proseL2ImRelay => s.proseL2imRelay
  | .proseL3ImRelay => s.proseL3imRelay
  | .mlcsup => s.mlcsup
  | .proseMci => s.proseMci
  | .ophpae => s.ophpae
  | .lcscdl => s.lcscdl
  | .nonSatlsp => s.nonSatlsp

/-- Octet `i` of the value part (index 0 is octet 3) with the bits of the given
capabilities. -/
private def octetOf (fs : List Cap) (i : Nat) : UInt8 :=
  fs.foldl (fun acc f => if f.index = i then acc ||| UInt8.ofNat (2 ^ (f.pos.2 - 1)) else acc) 0

/-- The 5GMM capability IE of the flags: octets 3 to 13. -/
def Capability.toIe (s : Capability) : IE.Mm1.Capability :=
  ⟨(List.range 11).map (octetOf (Cap.all.filter s.flag))⟩

private theorem mem_all (c : Cap) : c ∈ Cap.all := by cases c <;> decide

private theorem index_lt (c : Cap) : c.index < 11 := by cases c <;> decide

private theorem bit_pos (c : Cap) : 1 ≤ c.pos.2 ∧ c.pos.2 ≤ 8 := by cases c <;> decide

/-- Every capability is the only one at its position. -/
private theorem find_pos (c : Cap) : Cap.all.find? (fun x => x.pos == c.pos) = some c := by
  cases c <;> rfl

private theorem eq_of_place {a b : Cap} (hi : a.index = b.index) (hb : a.pos.2 - 1 = b.pos.2 - 1) :
    a = b := by
  have h1 : 3 ≤ a.pos.1 := by cases a <;> decide
  have h2 : 3 ≤ b.pos.1 := by cases b <;> decide
  have h3 := (bit_pos a).1
  have h4 := (bit_pos b).1
  have hp : a.pos = b.pos := by
    unfold IE.Mm1.Cap.index at hi
    exact Prod.ext (by omega) (by omega)
  have ha := find_pos a
  rw [hp, find_pos b] at ha
  exact (Option.some.inj ha).symm

private theorem toNat_bit (c : Cap) :
    (UInt8.ofNat (2 ^ (c.pos.2 - 1))).toNat = 2 ^ (c.pos.2 - 1) := by
  have h := bit_pos c
  have : 2 ^ (c.pos.2 - 1) < 2 ^ 8 := Nat.pow_lt_pow_right (by decide) (by omega)
  simpa using Nat.mod_eq_of_lt this

private theorem testBit_fold (fs : List Cap) (i n : Nat) (acc : UInt8) :
    (fs.foldl (fun acc f => if f.index = i then acc ||| UInt8.ofNat (2 ^ (f.pos.2 - 1)) else acc)
        acc).toNat.testBit n
      = (acc.toNat.testBit n || fs.any fun f => f.index == i && f.pos.2 - 1 == n) := by
  induction fs generalizing acc with
  | nil => simp
  | cons f fs ih =>
    rw [List.foldl_cons, ih, List.any_cons]
    by_cases h : f.index = i
    · rw [ite_eq_left h, UInt8.toNat_or, Nat.testBit_or, toNat_bit, Nat.testBit_two_pow]
      simp [h, Bool.or_assoc]
      rfl
    · rw [ite_eq_right h]
      simp [beq_eq_false_iff_ne.mpr h]

private theorem testBit_octetOf (fs : List Cap) (i n : Nat) :
    (octetOf fs i).toNat.testBit n = fs.any fun f => f.index == i && f.pos.2 - 1 == n := by
  unfold octetOf
  rw [testBit_fold]
  simp

/-- A bit of the information element is set exactly when the flag of the builder is. -/
theorem Capability.isSet_toIe (s : Capability) (c : Cap) : s.toIe.isSet c = s.flag c := by
  have hget : s.toIe.octets[c.index]? = some (octetOf (Cap.all.filter s.flag) c.index) := by
    simp [Capability.toIe, index_lt c]
  have hbit : ∀ (o : UInt8), Bytes.bit o c.pos.2 = o.toNat.testBit (c.pos.2 - 1) := by
    intro o
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp [Bytes.bit, Bytes.field]
    rfl
  unfold IE.Mm1.Capability.isSet
  rw [hget]
  simp only
  rw [hbit, testBit_octetOf, Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨f, hf, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [← eq_of_place h.1 h.2]
    exact (List.mem_filter.mp hf).2
  · intro h
    exact ⟨c, List.mem_filter.mpr ⟨mem_all c, h⟩, by simp⟩

/-- The spare bits are zero, so the element is well formed. -/
theorem Capability.toIe_wf (s : Capability) : s.toIe.wf := by
  have h13 : octetOf (Cap.all.filter s.flag) 10 &&& 0xF6 = 0 := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and]
    refine Nat.eq_of_testBit_eq fun n => ?_
    rw [Nat.testBit_and, testBit_octetOf, UInt8.toNat_zero, Nat.zero_testBit,
      Bool.and_eq_false_imp, List.any_eq_true]
    rintro ⟨f, -, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hf : ∀ g : Cap, g.index = 10 → g.pos.2 - 1 = 0 ∨ g.pos.2 - 1 = 3 := by
      intro g
      cases g <;> decide
    rcases hf f h.1 with h' | h' <;> rw [← h.2, h'] <;> decide
  refine ⟨by simp [Capability.toIe], by simp [Capability.toIe], ?_⟩
  simp [Capability.toIe, List.range_succ, IE.Mm1.spareOk, IE.Mm1.spareMask, h13]

end FiveGLean.TS24501.MM.Reg.Request
