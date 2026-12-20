/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS23501.RmCm
import FiveGLean.TS23501.RmCmConnection
import FiveGLean.TS23501.RmCmExtTests
import FiveGLean.TS23501.RmCmRegistration
import FiveGLean.TS23501.RmCmTests
import FiveGLean.TS23501.Session
import FiveGLean.TS23501.SessionTests
import FiveGLean.TS23501.LadnSecAuth
import FiveGLean.TS23501.LadnSecAuthTests

/-!
# TS 23.501: 5G system architecture

Umbrella of the models of TS 23.501:

* registration and connection management (clauses 5.3.2 and 5.3.3):
  `FiveGLean/TS23501/RmCm.lean`, completed by
  `FiveGLean/TS23501/RmCmRegistration.lean` (5.3.2) and
  `FiveGLean/TS23501/RmCmConnection.lean` (5.3.3), waivers in `FiveGLean/TS23501/WaiversRmCm.md`;
* session part (clauses 5.6.9, 5.6.10, 5.6.13): `FiveGLean/TS23501/Session.lean`,
  waivers in `FiveGLean/TS23501/WaiversSession.md`.
* LADN and secondary DN authentication (clauses 5.6.5 and 5.6.6):
  `FiveGLean/TS23501/LadnSecAuth.lean`, with tests in
  `FiveGLean/TS23501/LadnSecAuthTests.lean`.
-/
