/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.Qos
import FiveGLean.TS23501.QosTests
import FiveGLean.TS23501.RmCm
import FiveGLean.TS23501.RmCmConnection
import FiveGLean.TS23501.RmCmExtTests
import FiveGLean.TS23501.RmCmRegistration
import FiveGLean.TS23501.RmCmTests
import FiveGLean.TS23501.Session
import FiveGLean.TS23501.SessionMisc
import FiveGLean.TS23501.SessionTests
import FiveGLean.TS23501.LadnSecAuth
import FiveGLean.TS23501.LadnSecAuthTests
import FiveGLean.TS23501.SessionOverview
import FiveGLean.TS23501.SessionOverviewTests
import FiveGLean.TS23501.SmfAmf
import FiveGLean.TS23501.SmfAmfTests
import FiveGLean.TS23501.SessionMiscTests
import FiveGLean.TS23501.QosChar
import FiveGLean.TS23501.QosCharTests
import FiveGLean.TS23501.Slicing.Nssai
import FiveGLean.TS23501.Slicing.Selection
import FiveGLean.TS23501.Slicing.Nssaa
import FiveGLean.TS23501.Slicing.Nsac
import FiveGLean.TS23501.Slicing.Features
import FiveGLean.TS23501.Slicing.Tests
import FiveGLean.TS23501.Mobility.Restrictions
import FiveGLean.TS23501.Mobility.Reachability
import FiveGLean.TS23501.Mobility.Radio
import FiveGLean.TS23501.Mobility.Satellite
import FiveGLean.TS23501.UserPlane.Forwarding
import FiveGLean.TS23501.UserPlane.Addressing
import FiveGLean.TS23501.UserPlane.Reporting
import FiveGLean.TS23501.UserPlane.Rules
import FiveGLean.TS23501.UserPlane.Tests
import FiveGLean.TS23501.Atsss.Session
import FiveGLean.TS23501.Atsss.Measurement
import FiveGLean.TS23501.Atsss.Steering
import FiveGLean.TS23501.Atsss.Tests
import FiveGLean.TS23501.Tsc.TimeSync
import FiveGLean.TS23501.Tsc.Assistance
import FiveGLean.TS23501.Tsc.Tsn
import FiveGLean.TS23501.Npn.Snpn
import FiveGLean.TS23501.Npn.Onboarding
import FiveGLean.TS23501.Npn.Cag
import FiveGLean.TS23501.Npn.VnGroup
import FiveGLean.TS23501.Npn.Tests
import FiveGLean.TS23501.CIoT.Behaviour
import FiveGLean.TS23501.CIoT.PowerSaving
import FiveGLean.TS23501.CIoT.RateControl
import FiveGLean.TS23501.CIoT.Tests
import FiveGLean.TS23501.Services.Ims
import FiveGLean.TS23501.Services.Emergency
import FiveGLean.TS23501.Interworking.Epc
import FiveGLean.TS23501.Operations.Sharing
import FiveGLean.TS23501.Operations.Congestion
import FiveGLean.TS23501.Operations.Exposure
import FiveGLean.TS23501.Operations.Reliability
import FiveGLean.TS23501.Operations.Urllc
import FiveGLean.TS23501.Operations.Media
import FiveGLean.TS23501.Operations.MultiUsim
import FiveGLean.TS23501.Operations.Disaster
import FiveGLean.TS23501.Operations.Pin
import FiveGLean.TS23501.Operations.Mwab
import FiveGLean.TS23501.Operations.Architecture
import FiveGLean.TS23501.Operations.AfInfluence
import FiveGLean.TS23501.Operations.SecurityIds
import FiveGLean.TS23501.Operations.Services
import FiveGLean.TS23501.Operations.TsnAnnexes
import FiveGLean.TS23501.Operations.Functions
import FiveGLean.TS23501.Operations.Discovery
import FiveGLean.TS23501.Operations.NonThreeGpp
import FiveGLean.TS23501.Operations.Selection
import FiveGLean.TS23501.Operations.Tests

/-!
# TS 23.501: 5G system architecture

Umbrella of the models of TS 23.501:

* registration and connection management (clauses 5.3.2 and 5.3.3):
  `FiveGLean/TS23501/RmCm.lean`, completed by
  `FiveGLean/TS23501/RmCmRegistration.lean` (5.3.2) and
  `FiveGLean/TS23501/RmCmConnection.lean` (5.3.3), waivers in `FiveGLean/TS23501/WaiversRmCm.md`;
* session part (clauses 5.6.9, 5.6.10, 5.6.13): `FiveGLean/TS23501/Session.lean`,
  waivers in `FiveGLean/TS23501/WaiversSession.md`;
* QoS model and parameters (clauses 5.7.1, 5.7.2): `FiveGLean/TS23501/Qos.lean`,
  tests in `FiveGLean/TS23501/QosTests.lean`, waivers in `FiveGLean/TS23501/WaiversQos.md`.
* LADN and secondary DN authentication (clauses 5.6.5 and 5.6.6):
  `FiveGLean/TS23501/LadnSecAuth.lean`, with tests in
  `FiveGLean/TS23501/LadnSecAuthTests.lean`.
* QoS characteristics and reflective QoS (clauses 5.7.3 and 5.7.5):
  `FiveGLean/TS23501/QosChar.lean`, with executable checks in
  `FiveGLean/TS23501/QosCharTests.lean`.
* network slicing (clause 5.15): `FiveGLean/TS23501/Slicing/Nssai.lean`
  (instances, subscription, UE storage of NSSAIs), `Selection.lean` (Requested and Allowed
  NSSAI, AMF re-allocation, PDU sessions), `Nssaa.lean` (roaming, EPC interworking, access
  stratum NSSAI, slice-specific authentication), `Nsac.lean` (admission control) and
  `Features.lean` (simultaneous registration groups, NSAGs, temporary and partially supported
  slices, area of service, replacement). Operator policies and choices the specification
  leaves open are parameters.
* mobility and access (clauses 5.3.4, 5.3.5 and 5.4): `FiveGLean/TS23501/Mobility/`
  (restrictions and steering, reachability and paging, radio capabilities, satellite access).
* user plane management (clause 5.8): `FiveGLean/TS23501/UserPlane/` (forwarding, IP address
  management, reporting and monitoring, PCC and N4 rules).
* Multi-Access PDU Sessions and ATSSS (clause 5.32): `FiveGLean/TS23501/Atsss/`
  (establishment, GBR flows, EPS interworking, measurements, steering functionalities and
  modes).
* time sensitive communication and deterministic networking (clauses 5.27 and 5.28):
  `FiveGLean/TS23501/Tsc/`.
* virtual networks and non-public networks (clauses 5.29 and 5.30): `FiveGLean/TS23501/Npn/`.
* Cellular IoT (clause 5.31): `FiveGLean/TS23501/CIoT/`.
* IMS and emergency services (clause 5.16): `FiveGLean/TS23501/Services/`.
* interworking with EPC (clause 5.17): `FiveGLean/TS23501/Interworking/`.
* the rest of the architecture (clauses 4, 5.2, 5.5, 5.6.7, 5.9 to 5.13, 5.18 to 5.26, 5.33 to
  5.52), network functions and discovery and selection (clauses 6, 7 and 8) and the TSN
  annexes: `FiveGLean/TS23501/Operations/`, with executable checks in `Operations/Tests.lean`.
-/
