import FiveGLean.TS38331.Reception
import FiveGLean.TS38331.Sib1Use

/-!
# TS 38.331 clause 5.3.5.3: procedures run on the contents of an RRCReconfiguration

The reception model (`Reception`) only records that dedicated system information
was delivered. These definitions run the procedures that the contents call.
-/

namespace FiveGLean.TS38331.ReconfigSteps

open FiveGLean.Spec

/-- `dedicatedSIB1-Delivery`: when the message carries it, the UE, in
RRC_CONNECTED with T311 not running, performs the actions on reception of that
SIB1. -/
@[req "REQ-38331-5.3.5.3-026"]
def dedicatedSib1 (u : Sib1Use.Ue) (i : Sib1Use.Inactive) (needed neededPos : List Sib1Use.Needed)
    (delivery : Option Sib1Use.Sib1) : Option (Option Sib1Use.Sib1 × Sib1Use.Outcome) :=
  delivery.map fun s => Sib1Use.receiveSib1 (.connected false) u s i needed neededPos

end FiveGLean.TS38331.ReconfigSteps
