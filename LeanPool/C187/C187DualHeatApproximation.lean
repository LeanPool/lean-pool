/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Positive-time heat on form-dual forces agrees with ordinary heat on L² forces. -/

@[expose] public section

open Filter InnerProductSpace
open scoped InnerProductSpace Topology

namespace C187.PassB

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bounded graph-dual lift extends the same symmetric ambient heat
when an ambient L² vector is restricted to the form graph. -/
theorem graphDualHeat_apply_toDual_comp (J : F →L[ℝ] H) (lift : H →L[ℝ] F)
    (heat : H →L[ℝ] H) (dual : StrongDual ℝ F →L[ℝ] H)
    (hLift : J.comp lift = heat) (hSym : heat.IsSymmetric)
    (hDual : ∀ f v, ⟪dual f, v⟫_ℝ = f (lift v)) (u : H) :
    dual (((toDual ℝ H) u).comp J) = heat u := by
  apply ext_inner_right ℝ
  intro v
  have hv : J (lift v) = heat v :=
    congrArg (fun A : H →L[ℝ] H => A v) hLift
  calc
    _ = (((toDual ℝ H) u).comp J) (lift v) := hDual _ _
    _ = ⟪u, J (lift v)⟫_ℝ := toDual_apply_apply
    _ = ⟪u, heat v⟫_ℝ := congrArg (fun z : H => ⟪u, z⟫_ℝ) hv
    _ = _ := (hSym u v).symm

/-- Norm convergence of the L² cutoff forces in the form dual gives norm
convergence of their ordinary heat images to the bounded dual-heat value. -/
theorem tendsto_heat_of_graphDual_cutoffs (J : F →L[ℝ] H) (lift : H →L[ℝ] F)
    (heat : H →L[ℝ] H) (dual : StrongDual ℝ F →L[ℝ] H)
    (hLift : J.comp lift = heat) (hSym : heat.IsSymmetric)
    (hDual : ∀ f v, ⟪dual f, v⟫_ℝ = f (lift v))
    {ι : Type*} {l : Filter ι} (u : ι → H) {f : StrongDual ℝ F}
    (hCut : Tendsto (fun i => ((toDual ℝ H) (u i)).comp J) l (𝓝 f)) :
    Tendsto (fun i => heat (u i)) l (𝓝 (dual f)) := by
  have hLimit := (dual.continuous.tendsto f).comp hCut
  change Tendsto (fun i => dual (((toDual ℝ H) (u i)).comp J)) l (𝓝 (dual f)) at hLimit
  have hEq (i : ι) : dual (((toDual ℝ H) (u i)).comp J) = heat (u i) :=
    graphDualHeat_apply_toDual_comp J lift heat dual hLift hSym hDual (u i)
  simpa only [hEq] using hLimit

/-- The adjoint of a graph lift realizes its real form-dual pairing. -/
theorem exists_dual_of_heat_graph_lift {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (lift : H →L[ℝ] W) : ∃ D : StrongDual ℝ W →L[ℝ] H, ∀ f v, ⟪D f, v⟫_ℝ = f (lift v) := by
  let inv : StrongDual ℝ W →L[ℝ] W := (toDual ℝ W).symm.toLinearIsometry.toContinuousLinearMap
  exact ⟨lift.adjoint.comp inv, fun f v =>
    (lift.adjoint_inner_left v (inv f)).trans (toDual_symm_apply (𝕜 := ℝ))⟩

end C187.PassB
