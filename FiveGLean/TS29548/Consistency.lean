/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS29548.Apis.Transmission
import FiveGLean.TS29548.Apis.DataStorage
import FiveGLean.TS29548.Apis.Ddc
import FiveGLean.TS29548.Apis.Tqm
import FiveGLean.TS29548.Apis.PolicyConfiguration
import FiveGLean.TS29548.Apis.Bdt
import FiveGLean.TS29548.Procedures.Transmission
import FiveGLean.TS29548.Procedures.DataStorage
import FiveGLean.TS29548.Procedures.DdContext
import FiveGLean.TS29548.Procedures.Tqm
import FiveGLean.TS29548.Procedures.PolicyConfiguration
import FiveGLean.TS29548.Procedures.Bdt

/-!
# TS 29.548: the procedures use the resource URIs of the API definitions

The collections of clause 5 are written by hand and the resources of clause 6 are generated from
the tables; these theorems keep them equal.
-/

namespace FiveGLean.TS29548

open FiveGLean.TS29548.Procs

/-- The resource URI of a collection, in the form of the API definitions. -/
def collectionUri (c : Collection) : String := "{apiRoot}/" ++ c.api ++ "/<apiVersion>/" ++ c.path

theorem connStatus_uri :
    collectionUri Transmission.connStatus = Apis.c6_1_3_2_2_resource.uri := by decide

theorem dataStorages_uri :
    collectionUri DataStorage.dataStorages = Apis.c6_2_3_2_2_resource.uri := by decide

theorem deliverySubscriptions_uri :
    collectionUri DataStorage.deliverySubscriptions = Apis.c6_2_3_4_2_resource.uri := by decide

theorem ddContexts_uri :
    collectionUri DdContext.ddContexts = Apis.c6_3_3_2_2_resource.uri := by decide

theorem measurementSubscriptions_uri :
    collectionUri Tqm.measurementSubscriptions = Apis.c6_4_3_2_2_resource.uri := by decide

theorem policyConfigurations_uri :
    collectionUri PolicyConfiguration.policyConfigurations = Apis.c6_5_3_2_2_resource.uri := by decide

theorem bdtSubscriptions_uri :
    collectionUri Bdt.bdtSubscriptions = Apis.c6_6_3_2_2_resource.uri := by decide

theorem historyRequest_uri :
    (Tqm.historyRequest []).uri = "sdd-tqm/v1/reports" ∧
      Apis.c6_4_3_4_2_resource.uri = "{apiRoot}/sdd-tqm/<apiVersion>/reports" := by decide

end FiveGLean.TS29548
