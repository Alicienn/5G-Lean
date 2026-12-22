/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS36331.UE
import FiveGLean.TS36423.EnDc.MeNB

/-!
# MeNB, en-gNB and UE together (TS 36.423 clause 8.7 with TS 36.331)

The MeNB and the en-gNB exchange X2AP messages over two FIFO queues. When the MeNB
reconfigures the UE, the LTE RRC machine of TS 36.331 receives an
`RRCConnectionReconfiguration` with the NR secondary cell group, and its
`RRCConnectionReconfigurationComplete` makes the MeNB send
`SGNB RECONFIGURATION COMPLETE`.
-/

namespace FiveGLean.TS36423.EnDc

open FiveGLean.Core FiveGLean.TS36331

/-- The LTE RRC configuration used for the UE. -/
def ueConfig : Config :=
  { tc := { t300 := 7, t301 := 7, t310 := 5, n310 := 0, t311 := 0, n311 := 0 } }

/-- The UE's RRC machine. -/
def ueMachine := (machine ueConfig).toMachine ExpiryOrder.canonical

/-- The UE's state and outputs after a list of inputs from power-on. -/
def ueRun (is : List (TInput Input)) := ueMachine.run ueMachine.init is

/-- A downlink RRC message that the UE can comply with. -/
def downlink (m : DlMsg) : TInput Input := .input (.dl m true)

/-- Connection establishment, security activation and the first reconfiguration. -/
def attachedUe : List (TInput Input) :=
  [.input (.upper .establish), downlink .connectionSetup, downlink .securityModeCommand,
   downlink (.reconfiguration { srb2Add := true, drbToAdd := [0] })]

/-- The reconfiguration that the MeNB sends: with the SgNB added, the NR secondary cell group;
otherwise its release. -/
def reconfigurationFor (mn : MnUe) : Reconfig :=
  if mn.added then
    { nrConfig := some .setup, nrScg := some { withSync := true }, skCounter := some 0,
      nrRadioBearerConfig1 := some { drbToAdd := [1] } }
  else { nrConfig := some .release }

/-- The state of the three entities and of the two queues. -/
structure Net where
  mn : MnUe := {}
  sn : SnUe := {}
  /-- The inputs the UE's RRC has received. -/
  ue : List (TInput Input) := attachedUe
  toSn : List MnToSn := []
  toMn : List SnToMn := []
  /-- The MeNB has to reconfigure the UE. -/
  reconfigurePending : Bool := false
  mnLog : List MnOutput := []
  snLog : List SnOutput := []

/-- The policies of both nodes. -/
structure NetPolicy where
  mn : MnPolicy := {}
  sn : SnPolicy := {}

/-- The messages among the outputs of the MeNB. -/
def mnSent (os : List MnOutput) : List MnToSn :=
  os.filterMap fun o => match o with | .send m => some m | _ => none

/-- The messages among the outputs of the en-gNB. -/
def snSent (os : List SnOutput) : List SnToMn :=
  os.filterMap fun o => match o with | .send m => some m | _ => none

/-- A step of the MeNB inside the network. -/
def Net.mnStep (p : NetPolicy) (n : Net) (e : MnEvent) : Net :=
  let r := n.mn.step p.mn e
  { n with
    mn := r.1
    toSn := n.toSn ++ mnSent r.2
    reconfigurePending := n.reconfigurePending || r.2.contains .reconfigureUe
    mnLog := n.mnLog ++ r.2 }

/-- A step of the en-gNB inside the network. -/
def Net.snStep (p : NetPolicy) (n : Net) (e : SnEvent) : Net :=
  let r := n.sn.step p.sn e
  { n with sn := r.1, toMn := n.toMn ++ snSent r.2, snLog := n.snLog ++ r.2 }

/-- Whether the UE answered its last reconfiguration with a complete message. -/
def ueCompleted (inputs : List (TInput Input)) : Bool :=
  (ueRun inputs).2.any fun o => o == .ul (.reconfigurationComplete true) ||
    o == .ul (.reconfigurationComplete false)

/-- The UE receives the reconfiguration and answers it. -/
def Net.reconfigure (p : NetPolicy) (n : Net) : Net :=
  let m := downlink (.reconfiguration (reconfigurationFor n.mn))
  let inputs := n.ue ++ [m]
  let completed := ((ueMachine.run (ueRun n.ue).1 [m]).2.any fun o =>
    o == .ul (.reconfigurationComplete true) || o == .ul (.reconfigurationComplete false))
  Net.mnStep p { n with ue := inputs, reconfigurePending := false }
    (.reconfigurationResult (if completed then none else some .unspecified))

/-- One delivery: the pending UE reconfiguration first, then the oldest message to the en-gNB,
then the oldest message to the MeNB. -/
def Net.deliver (p : NetPolicy) (n : Net) : Net :=
  if n.reconfigurePending then n.reconfigure p
  else match n.toSn, n.toMn with
    | m :: rest, _ => Net.snStep p { n with toSn := rest } (.rx m)
    | [], m :: rest => Net.mnStep p { n with toMn := rest } (.rx m)
    | [], [] => n

/-- Up to `fuel` deliveries. -/
def Net.settle (p : NetPolicy) : Nat → Net → Net
  | 0, n => n
  | k + 1, n => Net.settle p k (n.deliver p)

/-- What can happen to the network. -/
inductive NetEvent where
  | mn (e : MnEvent)
  | sn (e : SnEvent)
  | deliver

/-- One event of the network. -/
def Net.step (p : NetPolicy) (n : Net) : NetEvent → Net
  | .mn e => n.mnStep p e
  | .sn e => n.snStep p e
  | .deliver => n.deliver p

/-- A run of the network. -/
def Net.run (p : NetPolicy) (n : Net) (es : List NetEvent) : Net := es.foldl (Net.step p) n

theorem Net.mnStep_sn (p : NetPolicy) (n : Net) (e : MnEvent) : (n.mnStep p e).sn = n.sn := rfl

theorem Net.snStep_inv (p : NetPolicy) (n : Net) (e : SnEvent) (h : n.sn.Inv) :
    (n.snStep p e).sn.Inv := SnUe.step_inv p.sn n.sn e h

theorem Net.deliver_inv (p : NetPolicy) (n : Net) (h : n.sn.Inv) : (n.deliver p).sn.Inv := by
  unfold deliver
  split
  · exact h
  · split
    · exact snStep_inv p _ _ h
    · exact h
    · exact h

/-- Whatever the order of events and messages, `TDCoverall` runs only while the en-gNB has a
UE context. -/
theorem Net.run_inv (p : NetPolicy) (es : List NetEvent) (n : Net) (h : n.sn.Inv) :
    (n.run p es).sn.Inv := by
  unfold run
  induction es generalizing n with
  | nil => exact h
  | cons e es ih =>
    refine ih _ ?_
    cases e with
    | mn e => exact h
    | sn e => exact snStep_inv p n e h
    | deliver => exact deliver_inv p n h

end FiveGLean.TS36423.EnDc
