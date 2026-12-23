/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import InteropHarness.Ngap
import FiveGLean.TS24501.MM.SvcRequest

/-!
# Paging on the messages of a capture

One UE is followed from its first NG connection:

* PAGING is sent only while no NG-RAN node holds a context of the UE (`ngap.paging-idle`), and its
  TAI list holds the tracking area where the UE was last seen (`ngap.paging-tai`).
* A paging ends with a connection of the UE (`ngap.paging-answered`), or with the failure
  notification of the AMF to the SMF, cause UE_NOT_RESPONDING (`sbi.paging-failed`, TS 23.502
  clause 4.2.3.3).
* The service type of a SERVICE REQUEST is "mobile terminated services" exactly when a paging
  waits for an answer (`nas.service-type`, TS 24.501 clause 5.6.1.2.1), the value that the model
  UE (`Svc.Request.serviceTypeOf`) takes in case a.
-/

namespace InteropCheck.Paging

open FiveGLean.ASN1 FiveGLean.Interop
open FiveGLean.TS24501.MM

structure State where
  /-- The NG connections of the UE: node and RAN UE NGAP ID. -/
  connections : List (String × Nat) := []
  /-- The TAI of the last user location. -/
  tai : Option Val := none
  /-- A paging waits for an answer. -/
  pending : Bool := false

/-- The service type that the model UE puts in the SERVICE REQUEST that answers a paging. -/
def pagedServiceType : Fin 16 := (Svc.Request.serviceTypeOf { kind := .a }).toNibble

/-- A SERVICE REQUEST of the UE: its service type. -/
def serviceRequest (st : State) (packet : Nat) (serviceType : Option (Fin 16)) : List Check :=
  [⟨"nas.service-type", packet, (serviceType == some pagedServiceType) == st.pending,
    if (serviceType == some pagedServiceType) == st.pending then ""
    else if st.pending then "answers a paging without \"mobile terminated services\""
    else "\"mobile terminated services\" without a paging"⟩]

private def check (rule : String) (packet : Nat) (ok : Bool) (detail : String) : Check :=
  ⟨rule, packet, ok, if ok then "" else detail⟩

/-- A NGAP message between the AMF and the NG-RAN node `node`. -/
def ngap (st : State) (node : String) (packet : Nat) (name : String) (ie : Nat → Option Val) :
    State × List Check :=
  let ranId := ie 85 >>= natOf
  -- User Location Information: the NR alternative holds the CGI, then the TAI
  let tai := match ie 121 with
    | some (.choice _ v) => (field v 1).orElse fun _ => st.tai
    | _ => st.tai
  let connect (cs : List (String × Nat)) := match ranId with
    | some i => (node, i) :: cs
    | none => cs
  if name == "InitialUEMessage" then
    ({ st with connections := connect st.connections, tai, pending := false },
      if st.pending then [check "ngap.paging-answered" packet true ""] else [])
  else if name == "HandoverRequestAcknowledge" then
    ({ st with connections := connect st.connections, tai }, [])
  else if name == "PathSwitchRequest" then
    -- the source node has released its context over Xn
    ({ st with connections := connect [], tai }, [])
  else if name == "UEContextReleaseComplete" then
    ({ st with connections := st.connections.filter (some · != ranId.map (node, ·)), tai }, [])
  else if name == "Paging" then
    let listed := ((ie 103).map items |>.getD []).filterMap (field · 0)
    ({ st with tai, pending := true },
      [check "ngap.paging-idle" packet st.connections.isEmpty "the UE has an NG connection",
        check "ngap.paging-tai" packet (st.tai.any (listed.contains ·))
          "the tracking area of the UE is not listed"])
  else ({ st with tai }, [])

/-- The N1N2 message transfer failure notification of the AMF. -/
def notPaged (st : State) (packet : Nat) (cause : String) : State × List Check :=
  if cause == "UE_NOT_RESPONDING" then
    ({ st with pending := false },
      [check "sbi.paging-failed" packet st.pending "no paging waits for an answer"])
  else (st, [])

/-- At the end of a capture no paging is left without outcome. -/
def finish (st : State) : List Check :=
  if st.pending then [check "ngap.paging-answered" 0 false "the capture ends without an outcome"]
  else []

end InteropCheck.Paging
