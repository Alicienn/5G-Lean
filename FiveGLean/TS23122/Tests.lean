/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23122.SelectionProofs

/-!
# Scenarios for TS 23.122 automatic PLMN selection

A French subscriber (HPLMN 208-01) travels abroad. The scenarios run the
selection of `FiveGLean.TS23122.Selection` on concrete scan results.

The last section is the machine checked witness of finding
[F23122-01](../../docs/findings/F23122-01-sense-bullet-iv.md): signal level
enhanced network selection does not filter bullet iv.

Status: verified. Level target: N4.
-/

namespace FiveGLean.TS23122.Tests

open FiveGLean.TS23122
open FiveGLean.TS23003 (PlmnId Mcc Mnc)

def fr : PlmnId := ⟨⟨2, 0, 8⟩, .two 0 1⟩
def ch1 : PlmnId := ⟨⟨2, 2, 8⟩, .two 0 1⟩
def ch2 : PlmnId := ⟨⟨2, 2, 8⟩, .two 0 2⟩
def ch3 : PlmnId := ⟨⟨2, 2, 8⟩, .two 0 3⟩

def sim : Sim :=
  { imsiHplmn := fr, userSel := [⟨ch2, [.ngRan]⟩], opSel := [⟨ch1, []⟩] }

def cfg : MsConfig := { supported := [.eutranWb, .ngRan] }

def cell (p : PlmnId) (t : AccessTech) (q : Int := -90) : Detection :=
  { combo := ⟨p, t⟩, quality := q }

def abroad : SelContext :=
  { sim, cfg, scan := [cell ch1 .ngRan, cell ch2 .ngRan, cell ch3 .ngRan (-60)] }

-- Bullet ii before bullet iii: the user's preference wins.
#guard abroad.select == some ⟨ch2, .ngRan⟩

/-- A visited PLMN is selected when the home PLMN is not available. -/
@[req "REQ-23122-3.1-001"]
theorem visited_selected : abroad.select = some ⟨ch2, .ngRan⟩ ∧ sim.isVisited ch2 = true := by
  refine ⟨?_, by decide⟩
  have hc : (⟨ch2, .ngRan⟩ : Combo) ∈ abroad.listed {} := by decide
  rw [abroad.select_listed {} hc (by decide)]
  decide

-- Home first.
#guard ({ abroad with scan := cell fr .eutranWb :: abroad.scan } : SelContext).select
  == some ⟨fr, .eutranWb⟩

-- A forbidden PLMN is skipped; the operator list follows.
#guard ({ abroad with lists := { forbidden := [ch2] } } : SelContext).select == some ⟨ch1, .ngRan⟩

-- Utilization control restricting NG-RAN on ch2 has the same effect.
#guard ({ abroad with lists := { restrictions := [{ plmn := ch2, restricted := [.ngRan] }] } } :
  SelContext).select == some ⟨ch1, .ngRan⟩

-- "Voice service not possible in N1 mode" is only avoided while another PLMN is available.
#guard ({ abroad with lists := { soft := [(.voiceNotN1, ch2)] } } : SelContext).select
  == some ⟨ch1, .ngRan⟩
#guard ({ sim, cfg, lists := { soft := [(.voiceNotN1, ch2)] }, scan := [cell ch2 .ngRan] } :
  SelContext).select == some ⟨ch2, .ngRan⟩

-- Access technologies the ME does not support are not considered.
#guard ({ sim, cfg, scan := [cell ch2 .utran] } : SelContext).select == none

-- At switch on the MS returns to the registered PLMN, unless it prefers the home PLMN.
#guard abroad.switchOn {} .automatic { rplmn := some ch3 } {} == some ⟨ch3, .ngRan⟩
#guard ({ abroad with scan := cell fr .ngRan :: abroad.scan } : SelContext).switchOn {}
  .automatic { rplmn := some ch3 } { preferHome := true, operatorPermitsHome := true }
  == some ⟨fr, .ngRan⟩
#guard abroad.switchOn {} .manual {} {} == none

/-! ## Witness of F23122-01 -/

/-- Signal level enhanced network selection with a threshold of -100 dBm. -/
def senseThreshold : AccessTech → Int := fun _ => -100

/-- `ch1` is received below the threshold but "with high quality" (for EC-GSM-IoT
every cell is), `ch3` above the threshold but not with high quality. Neither is in
a selector list. -/
def sense : SelContext :=
  { sim := { imsiHplmn := fr }, cfg := { supported := [.ecGsmIot], voiceCapable := false },
    threshold := some senseThreshold,
    scan := [{ combo := ⟨ch1, .ecGsmIot⟩, quality := -110, highQuality := true },
             { combo := ⟨ch3, .ecGsmIot⟩, quality := -80 }] }

/-- The combination below the threshold is selected, although another candidate
reaches it: bullet iv is not in the list of bullet v of clause 4.4.3.1.1. -/
theorem sense_selects_below_threshold (ch : Choices) :
    sense.select ch = some ⟨ch1, .ecGsmIot⟩ ∧ sense.strong ⟨ch1, .ecGsmIot⟩ = false ∧
      sense.strong ⟨ch3, .ecGsmIot⟩ = true := by
  have h1 : sense.strong ⟨ch1, .ecGsmIot⟩ = false := by decide
  have h3 : sense.strong ⟨ch3, .ecGsmIot⟩ = true := by decide
  refine ⟨?_, h1, h3⟩
  have hI : sense.catI ch = [] := by
    have : sense.homeAvailable = none := by decide
    simp [SelContext.catI, this]
  have hII : sense.catII = [] := by decide
  have hIII : sense.catIII = [] := by decide
  have hIV : sense.catIV ch = [⟨ch1, .ecGsmIot⟩] := by
    have : sense.others.filter sense.highQ = [⟨ch1, .ecGsmIot⟩] := by decide
    unfold SelContext.catIV
    rw [this]
    exact List.perm_singleton.mp (ch.random_perm _)
  have hnone : sense.noneStrong ch = false := by
    unfold SelContext.noneStrong
    rw [List.all_eq_false]
    refine ⟨⟨ch3, .ecGsmIot⟩, SelContext.mem_base_of_usable _ ch (by decide) (by decide), ?_⟩
    simp [h3]
  have ha : ∀ c, sense.avoided c = false := by
    intro c; simp [SelContext.avoided, sense]
  have hp : sense.preferred ch = sense.base ch := by
    have : ((sense.base ch).filter fun c => !sense.avoided c) = sense.base ch := by
      simp [ha]
    simp [SelContext.preferred, this]
  unfold SelContext.select SelContext.order
  rw [hnone, Bool.and_false]
  simp only [Bool.false_eq_true, ite_false]
  rw [hp]
  simp [SelContext.base, hI, hII, hIII, hIV]

end FiveGLean.TS23122.Tests
