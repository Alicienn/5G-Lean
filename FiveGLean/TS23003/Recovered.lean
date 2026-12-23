/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23003.Legacy14to18
import FiveGLean.TS23003.Misc5g
import FiveGLean.TS23003.Subscriber

/-!
# TS 23.003: list items of identifier structures

The single items of clauses 2.2 (IMSI), 16.2 (BSF address from an IMPI), 29.2 (UE
radio capability ID), 31.2 (AIoT Device Permanent Identifier) and 31.7 (AIoT
Identification Information).

Status: formalized. Level target: N3 + N4.
-/

namespace FiveGLean.TS23003

open FiveGLean.Spec
open FiveGLean.TS23003.Subscriber (Imsi)
open FiveGLean.TS23003.Legacy (bsfFromImpiLabels bsfFromImpiLabels_3gpp)

/-! ## Clause 2.2: the MSIN -/

/-- The MSIN identifies the subscription within a PLMN or SNPN: an assignment of IMSIs
to subscriptions gives different MSINs to different subscriptions of the same network,
a network being a PLMN and, for an SNPN, its NID. -/
@[req "REQ-23003-2.2-004"]
def MsinAllocationOk {S : Type} (net : S → FiveGLean.TS23003.PlmnId × Option FiveGLean.TS23003.Nid)
    (imsi : S → Imsi) : Prop :=
  ∀ a b, net a = net b → (imsi a).msin = (imsi b).msin → a = b

/-- Within one PLMN, the MSIN identifies the subscription: two IMSIs of the same
PLMN with the same MSIN are the same IMSI. -/
theorem msin_identifies (a b : Imsi) (hc : a.mcc = b.mcc) (hn : a.mnc = b.mnc)
    (hm : a.msin = b.msin) : a = b := by
  cases a; cases b
  simp_all

/-! ## Clause 16.2: BSF address from an IMPI in the 3gppnetwork.org domain -/

/-- Item a: the first label is `bsf`. -/
@[req "REQ-23003-16.2-010"]
theorem bsfFromImpi_first (ls : List (List Char)) :
    (bsfFromImpiLabels ls).head? = some "bsf".toList := by
  unfold bsfFromImpiLabels
  split <;> rfl

/-- Items b and c: the labels of the IMPI domain without the last two, then
`pub.3gppnetwork.org`. -/
@[req "REQ-23003-16.2-011" "REQ-23003-16.2-012"]
theorem bsfFromImpi_rest (base : List (List Char)) :
    bsfFromImpiLabels (base ++ ["3gppnetwork".toList, "org".toList]) =
      "bsf".toList :: (base ++ ["pub".toList, "3gppnetwork".toList, "org".toList]) :=
  bsfFromImpiLabels_3gpp base

/-! ## Clause 29.2: elements of the UE radio capability ID -/

namespace Misc5g

open Aiot

/-- The Version ID is the one configured in the UCMF (the argument of the
network-assigned form), present only for a Type Field of 1, written on two
hexadecimal digits. -/
@[req "REQ-23003-29.2-011"]
theorem versionId_element (v : Fin (2 ^ 8)) (r : Fin (2 ^ 44)) (x : UeRadioCapId) :
    (UeRadioCapId.network v r).versionId? = some v ∧
      (x.versionId?.isSome = true → x.typeField = .network) ∧
      (hexFixed 2 v.val).length = 2 :=
  ⟨rfl, (UeRadioCapId.versionId?_isSome_iff x).mp, hexFixed_length _ _⟩

/-- The Radio Configuration Identifier identifies the radio configuration and is
written on eleven hexadecimal digits. -/
theorem rci_element (v : Fin (2 ^ 8)) (r : Fin (2 ^ 44)) :
    (UeRadioCapId.network v r).rci = r ∧ (hexFixed 11 r.val).length = 11 :=
  ⟨rfl, hexFixed_length _ _⟩

/-! ## Clause 31.2: the Domain Information of an AIoT Device Permanent Identifier -/

/-- The NID is optional and takes 44 bits: the assignment mode digit in bits 43
to 40 and the NID value in bits 39 to 0. -/
@[req "REQ-23003-31.2-030"]
theorem nid_bits (n : Nid) : (encodeNid n).length = 44 ∧
    (encodeNid n) = natBits 44 (n.mode.val * 2 ^ 40 + n.value.val) := by
  simp [encodeNid, natBits]

/-- The Third Party Identifier is optional and takes 24 bits when present. -/
@[req "REQ-23003-31.2-031"]
theorem thirdParty_bits (x : AiotPermId) :
    (encodeOpt x.thirdParty (encodeFin 24)).length = if x.thirdParty.isSome then 24 else 0 := by
  cases h : x.thirdParty <;> simp [encodeOpt, encodeFin, natBits]

/-! ## Clause 31.7: the type of the AIoT Identification Information -/

/-- The two type bits: `00` Filtering Information, `01` Permanent Identifier, `10`
Temporary Identifier Information. -/
@[req "REQ-23003-31.7-004" "REQ-23003-31.7-005" "REQ-23003-31.7-006"]
theorem identInfo_type_bits (f : FilterInfo) (d : AiotPermId) (t : AiotTempIdInfo) :
    (AiotIdentInfo.filtering f).encode.take 2 = [false, false] ∧
      (AiotIdentInfo.permanent d).encode.take 2 = [false, true] ∧
      (AiotIdentInfo.temporary t).encode.take 2 = [true, false] := ⟨rfl, rfl, rfl⟩

/-- `11` is reserved: it is not read. -/
@[req "REQ-23003-31.7-007"]
theorem identInfo_reserved (r : List Bool) : AiotIdentInfo.decode? (true :: true :: r) = none :=
  AiotIdentInfo.decode?_reserved r

/-- The component after the type bits is the Filtering Information, the Permanent
Identifier or the Temporary Identifier Information itself. -/
@[req "REQ-23003-31.7-008" "REQ-23003-31.7-009" "REQ-23003-31.7-010"]
theorem identInfo_component (f : FilterInfo) (d : AiotPermId) (t : AiotTempIdInfo) :
    (AiotIdentInfo.filtering f).encode.drop 2 = f.encode ∧
      (AiotIdentInfo.permanent d).encode.drop 2 = d.encode ∧
      (AiotIdentInfo.temporary t).encode.drop 2 = t.encode := ⟨rfl, rfl, rfl⟩

end Misc5g

end FiveGLean.TS23003
