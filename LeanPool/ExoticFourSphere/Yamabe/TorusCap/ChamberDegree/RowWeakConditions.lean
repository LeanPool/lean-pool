/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.TraceSplittingRepresentation
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.RelativeDegree
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.ActionOperations
import LeanPool.ExoticFourSphere.Analysis.Fredholm.IndexAlgebra
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Chamber Degree: Row Weak Conditions
-/

namespace ExoticFourSphere


public section
noncomputable section

open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap
variable (t : TorusAngles)

namespace ChamberDegree

/-- Abbreviation for `WeakBoundaryTarget t traceMap := weakIncl t`. -/
abbrev incoming : IncomingSpace traceAction where
  Space := WeakBoundaryTarget t
  traceMap := weakIncl t

/-- The weak-condition target of the boundary row for the parallel subgroup. -/
abbrev weakBoundaryTarget : BoundaryTarget (parallelSubgroup t) where
  Target := WeakBoundaryTarget t
  representation := (TangentialTrace.negRep t).prod ((TangentialTrace.longitudinalRep t).prod
    (LowModes.axialRepresentation t))

theorem weakLin_equiv (g : CentralizerGroup t.roots) (u : TangentialTrace) :
    weakLin t (traceGaugeAction.lin (parallelInclusion t g) u) = (weakBoundaryTarget
      t).representation.lin g (weakLin t u) := by
  rw [weakLin_apply, TangentialTrace.n_equiv, TangentialTrace.l_equiv,
    TangentialTrace.axialProjection_equiv, weakLin_apply]
  rfl

theorem valid_weak : (weakBoundaryTarget t).Valid (weakRow t) where
  contDiff := (weakLin t).contDiff.comp (contDiff_id.sub contDiff_const)
  equiv g u := by
    change weakLin t (traceGaugeAction.act (parallelInclusion t g) u - referenceTrace t) = _
    exact (congrArg (weakLin t) (parallelInclusion_act_sub t g u)).trans (weakLin_equiv ..)

theorem fderiv_weakRow (u : TangentialTrace) : fderiv ℝ (weakRow t) u = weakLin t := by
  unfold weakRow
  simp only [map_sub]
  rw [fderiv_sub_const, (weakLin t).fderiv]

theorem adm_weak : (incoming t).Admissible (weakRow t) := by
  intro u
  change ((fderiv ℝ (weakRow t) u) ∘L weakIncl t).IsFredholm
  rw [fderiv_weakRow,
      show weakLin t ∘L weakIncl t = .id ℝ (WeakBoundaryTarget t)
      from ContinuousLinearMap.ext (weakLin_weakIncl t)]
  exact ContinuousLinearMap.isFredholm_id

end ChamberDegree

namespace Boundary.DegreeComparison

/-- The weak boundary target for the parallel subgroup. -/
abbrev bBoundaryTarget : BoundaryTarget (parallelSubgroup t) where
  Target := TangentialTrace.longitudinal t
  representation := TangentialTrace.longitudinalRep t

/-- B row defined by `TangentialTrace.longitudinalProjection t (u - referenceTrace t)`. -/
@[expose] def bRow (u : TangentialTrace) : TangentialTrace.longitudinal t :=
  TangentialTrace.longitudinalProjection t (u - referenceTrace t)

theorem bRow_valid : (bBoundaryTarget t).Valid (bRow t) where
  contDiff := (TangentialTrace.longitudinalProjection t).contDiff.comp (contDiff_id.sub
    contDiff_const)
  equiv g u := by
    change TangentialTrace.longitudinalProjection t (traceGaugeAction.act (parallelInclusion t
      g) u - referenceTrace t) = _
    exact (congrArg (TangentialTrace.longitudinalProjection t) (parallelInclusion_act_sub t g
      u)).trans (TangentialTrace.l_equiv ..)

theorem fderiv_bRow (u : TangentialTrace) : fderiv ℝ
    (bRow t) u = TangentialTrace.longitudinalProjection t := by
  unfold bRow
  simp only [map_sub]
  rw [fderiv_sub_const, (TangentialTrace.longitudinalProjection t).fderiv]

end Boundary.DegreeComparison
end Yamabe.TorusCap

end

end

end ExoticFourSphere
