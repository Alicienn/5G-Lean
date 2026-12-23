/-
Copyright (c) 2026 5G-Lean contributors. All rights reserved.
-/
import FiveGLean.TS38133.AnnexA.CriteriaA10
import FiveGLean.TS38133.AnnexA.CriteriaA11
import FiveGLean.TS38133.AnnexA.CriteriaA12
import FiveGLean.TS38133.AnnexA.CriteriaA13
import FiveGLean.TS38133.AnnexA.CriteriaA14
import FiveGLean.TS38133.AnnexA.CriteriaA15
import FiveGLean.TS38133.AnnexA.CriteriaA16
import FiveGLean.TS38133.AnnexA.CriteriaA17
import FiveGLean.TS38133.AnnexA.CriteriaA18
import FiveGLean.TS38133.AnnexA.CriteriaA19
import FiveGLean.TS38133.AnnexA.CriteriaA20
import FiveGLean.TS38133.AnnexA.CriteriaA21
import FiveGLean.TS38133.AnnexA.CriteriaA4
import FiveGLean.TS38133.AnnexA.CriteriaA4A
import FiveGLean.TS38133.AnnexA.CriteriaA5
import FiveGLean.TS38133.AnnexA.CriteriaA6
import FiveGLean.TS38133.AnnexA.CriteriaA7
import FiveGLean.TS38133.AnnexA.CriteriaA8
import FiveGLean.TS38133.AnnexA.CriteriaA9
import FiveGLean.TS38133.AnnexA.PassCriteria
import FiveGLean.TS38133.IdleMdtCaDc
import FiveGLean.TS38133.LpWus
import FiveGLean.TS38133.IdlePositioning
import FiveGLean.TS38133.RadioLinkMonitoring
import FiveGLean.TS38133.RadioLinkVariants
import FiveGLean.TS38133.InactivePositioning
import FiveGLean.TS38133.InactiveReselection
import FiveGLean.TS38133.InterruptionTables
import FiveGLean.TS38133.Interruptions
import FiveGLean.TS38133.SCellActivation
import FiveGLean.TS38133.SCellVariants
import FiveGLean.TS38133.BeamFailure
import FiveGLean.TS38133.BeamFailureVariants
import FiveGLean.TS38133.BwpSwitching
import FiveGLean.TS38133.TciSwitching
import FiveGLean.TS38133.PSCellChange
import FiveGLean.TS38133.UplinkTci
import FiveGLean.TS38133.MultiTrpAndPreMg
import FiveGLean.TS38133.MeasurementCapability
import FiveGLean.TS38133.GapConfiguration
import FiveGLean.TS38133.GapVariants
import FiveGLean.TS38133.IntraFrequency
import FiveGLean.TS38133.IntraFrequencyVariants
import FiveGLean.TS38133.InterFrequency
import FiveGLean.TS38133.InterFrequencyVariants
import FiveGLean.TS38133.InterRat
import FiveGLean.TS38133.InterRatRedCap
import FiveGLean.TS38133.L1Rsrp
import FiveGLean.TS38133.L1RsrpVariants
import FiveGLean.TS38133.SftdCli
import FiveGLean.TS38133.L1Sinr
import FiveGLean.TS38133.PositioningMeasurements
import FiveGLean.TS38133.PositioningRequests
import FiveGLean.TS38133.PositioningVariants
import FiveGLean.TS38133.InterCellL1Rsrp
import FiveGLean.TS38133.CjtCalibration
import FiveGLean.TS38133.L1Cli
import FiveGLean.TS38133.MeasurementAccuracy
import FiveGLean.TS38133.MeasurementContinuity
import FiveGLean.TS38133.MeasurementRestrictions
import FiveGLean.TS38133.SideConditions
import FiveGLean.TS38133.DelayProperties
import FiveGLean.TS38133.NetworkRequirements
import FiveGLean.TS38133.SidelinkPositioning
import FiveGLean.TS38133.Sidelink
import FiveGLean.TS38133.SidelinkPositioningAccuracy
import FiveGLean.TS38133.InterRatAccuracy
import FiveGLean.TS38133.OdSsbMeasurements
import FiveGLean.TS38133.NeighbourCellL1Rsrp
import FiveGLean.TS38133.CgiAndRxTx
import FiveGLean.TS38133.CsiRsMobility
import FiveGLean.TS38133.TxTiming
import FiveGLean.TS38133.TxAdjust
import FiveGLean.TS38133.TimerTa
import FiveGLean.TS38133.TimingDiff
import FiveGLean.TS38133.Handover
import FiveGLean.TS38133.Reestablishment
import FiveGLean.TS38133.Redirection
import FiveGLean.TS38133.ReportingRules
import FiveGLean.TS38133.RandomAccess
import FiveGLean.TS38133.ConditionalHandover
import FiveGLean.TS38133.HandoverNtn
import FiveGLean.TS38133.MobilityVariants
import FiveGLean.TS38133.CellReselection
import FiveGLean.TS38133.CellReselectionCca
import FiveGLean.TS38133.CellReselectionAtg
import FiveGLean.TS38133.CellReselectionNtnRedCap
import FiveGLean.TS38133.CellReselectionNtn
import FiveGLean.TS38133.CellReselectionRedCap

/-!
# TS 38.133: requirements for support of radio resource management

Every module of TS 38.133 is imported here; `FiveGLean.lean` imports only this file.
-/
