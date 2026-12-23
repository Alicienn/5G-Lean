/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.Core.Spec

/-!
# TS 36.331 clause 5.3.3.12: extended access barring

The check of `SystemInformationBlockType14`: the RSRP based restriction per
coverage enhancement level, then the access class bitmap.
-/

namespace FiveGLean.TS36331.Eab

/-- `eab-PerRSRP`. -/
inductive PerRsrp
  | thresh0
  | thresh1
  | thresh2
  | thresh3
  deriving Repr, DecidableEq

/-- What the RSRP part decides. -/
inductive Coverage
  /-- Barred, at once or only in enhanced coverage. -/
  | barred
  | barredInEnhanced
  /-- Only the resources of the first `n` coverage levels are configured. -/
  | levels (n : Nat)
  | unrestricted
  deriving Repr, DecidableEq

/-- The `eab-Config` of a PLMN or the common one. -/
structure Config where
  /-- The UE belongs to the category of `eab-Category`. -/
  inCategory : Bool
  /-- One bit per Access Class 0 to 9, `true` barred. -/
  bitmap : List Bool
  deriving Repr, DecidableEq

/-- `eab-Param`. -/
inductive Param
  | common (c : Config)
  | perPlmn (entries : List (Nat × Option Config))
  deriving Repr, DecidableEq

/-- `SystemInformationBlockType14`. -/
structure Sib14 where
  perRsrp : Option PerRsrp := none
  param : Option Param := none
  deriving Repr, DecidableEq

/-- What the UE knows when checking. -/
structure Attempt where
  emergency : Bool
  /-- A valid Access Class 11 to 15. -/
  specialClass : Bool
  accessClass : Nat
  plmn : Nat
  rsrp : Int
  /-- `rsrp-ThresholdsPrachInfoList`, first to third entry. -/
  thresholds : List Int
  deriving Repr, DecidableEq

/-- Below the `i`-th threshold barred, otherwise only the first `i` levels. -/
@[req "REQ-36331-5.3.3.12-006" "REQ-36331-5.3.3.12-007" "REQ-36331-5.3.3.12-008"]
def threshold (a : Attempt) (i : Nat) : Coverage :=
  match a.thresholds[i - 1]? with
  | some t => if a.rsrp < t then .barred else .levels i
  | none => .unrestricted

/-- The `eab-PerRSRP` part applies only to non emergency calls of UEs without a
special class. -/
@[req "REQ-36331-5.3.3.12-002" "REQ-36331-5.3.3.12-003" "REQ-36331-5.3.3.12-004"
  "REQ-36331-5.3.3.12-005"]
def rsrpCheck (p : PerRsrp) (a : Attempt) : Coverage :=
  if a.emergency || a.specialClass then .unrestricted
  else match p with
    | .thresh0 => .barredInEnhanced
    | .thresh1 => threshold a 1
    | .thresh2 => threshold a 2
    | .thresh3 => threshold a 3

/-- Emergency calls are never restricted by RSRP. -/
theorem emergency_unrestricted (p : PerRsrp) (a : Attempt) (h : a.emergency = true) :
    rsrpCheck p a = .unrestricted := by
  simp [rsrpCheck, h]

/-- Is the Access Class barred by one configuration? -/
@[req "REQ-36331-5.3.3.12-009" "REQ-36331-5.3.3.12-010" "REQ-36331-5.3.3.12-012"
  "REQ-36331-5.3.3.12-013"]
def classBarred (c : Config) (accessClass : Nat) : Bool :=
  c.inCategory && accessClass < 10 && c.bitmap.getD accessClass false

/-- The configuration that applies to the selected PLMN. -/
@[req "REQ-36331-5.3.3.12-011"]
def applicable (p : Param) (plmn : Nat) : Option Config :=
  match p with
  | .common c => some c
  | .perPlmn l => (l.lookup plmn).join

/-- The bitmap part: barred only if a configuration applies and bars the class. -/
@[req "REQ-36331-5.3.3.12-014"]
def bitmapBarred (p : Option Param) (plmn accessClass : Nat) : Bool :=
  match p.bind (applicable · plmn) with
  | some c => classBarred c accessClass
  | none => false

/-- Without SIB14 nothing is barred due to EAB. -/
@[req "REQ-36331-5.3.3.12-015"]
def check (sib : Option Sib14) (a : Attempt) : Coverage × Bool :=
  match sib with
  | none => (.unrestricted, false)
  | some s =>
    let cov := match s.perRsrp with
      | some p => rsrpCheck p a
      | none => .unrestricted
    (cov, cov == .barred || bitmapBarred s.param a.plmn a.accessClass)

theorem no_sib14 (a : Attempt) : (check none a).2 = false := rfl

end FiveGLean.TS36331.Eab
