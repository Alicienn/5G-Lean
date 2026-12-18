/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS24501.MM.Gen2Ciot

/-!
# Properties of clauses 5.3.21, 5.3.22 and 5.3.23

* `cpOnly_nef`: a NEF PDU session for unstructured data gets the control plane only
  indication when both sides support control plane optimization and N3 data transfer.
* `cpOnly_nb_no_n3`: in NB-N1 mode without N3 data transfer the indication is always set.
* `mayInitiatePdu_full`: at the limit with user plane preferred and accepted, no new
  PDU session in NB-N1 mode.
* `rrc_n3_implies_userPlane`: N3 data transfer in NB-N1 mode always indicates the user
  plane optimization.
* `qos_nb_single`: a PDU session in NB-N1 mode with two rules is invalid.
* `bar_until_lifted`: after #77 the device may not access until a lifting event.
-/

namespace FiveGLean.TS24501.MM.Gen2.Ciot

open FiveGLean.Core FiveGLean.TS24501.MM

theorem cpOnly_nef (nb : Bool) (ue net : Caps) (r : PduReq) (p : Bool)
    (h1 : ue.controlPlane = true) (h2 : net.controlPlane = true) (h3 : ue.n3Data = true)
    (h4 : net.n3Data = true) (h5 : r.nefUnstructured = true) : cpOnly nb ue net r p = true := by
  simp [cpOnly, h1, h2, h3, h4, h5]

theorem cpOnly_nb_no_n3 (ue net : Caps) (r : PduReq) (p : Bool) (h : ue.n3Data = false) :
    cpOnly true ue net r p = true := by
  simp [cpOnly, h]

theorem mayInitiatePdu_full (max : Nat) :
    mayInitiatePdu true (some .userPlane) true max max = false := by
  simp [mayInitiatePdu]

theorem mayInitiatePdu_wb (pref : Option Pref) (a : Bool) (m c : Nat) :
    mayInitiatePdu false pref a m c = true := by
  simp [mayInitiatePdu]

theorem rrc_n3_implies_userPlane (r : RrcRequest) (h : r.n3Data = true) :
    Opt.userPlane ∈ rrcIndication true r := by
  simp [rrcIndication, h]

theorem qos_nb_single : qosRulesValid true [true, false] = false := rfl

theorem qos_nb_default : qosRulesValid true [true] = true := rfl

theorem bar_until_lifted (b : Bar) (d : Dev) (e : Ev) (h : lifts d e = false) :
    ((onReject77 b).step d e).mayAccess = false := by
  simp [onReject77, Bar.step, h, Bar.mayAccess]

theorem bar_lifted (b : Bar) (d : Dev) (e : Ev) (h : lifts d e = true) :
    (b.step d e).mayAccess = true := by
  simp [Bar.step, h, Bar.mayAccess]

theorem amfCause_77 : amfCause true true = some 77 := rfl

theorem maxUserPlane_le_two (m : Bool) : maxUserPlane m ≤ 2 := by
  cases m <;> simp [maxUserPlane]

theorem edrx_only_when_both (c a : Nat) : edrxAllowsPaging false true c a = true := by
  simp [edrxAllowsPaging]

end FiveGLean.TS24501.MM.Gen2.Ciot
