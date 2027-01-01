/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.BracketWord

/-! # Full bracket rank is open in smooth coordinates and stable under dilation -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
namespace VectorForm
variable {v : Field I X} [Fintype ι] {V : ι → Field I X}
  {f g : X → ℝ} {x : X}
variable [FiniteDimensional ℝ E]
open VectorField

/-- A list of iterated brackets of full tangent dimension at the point. -/
def BracketRank (V : ι → Field I X) (x : X) :=
  ∃ w : Fin (Module.finrank ℝ E) → Word ι,
    LinearIndependent ℝ (fun i => ((w i).eval V).val x)

omit [Fintype ι] in
theorem BracketRank.open_at {ψ : X ≃ₜ E} (h : BracketRank V x)
    (c : ContMDiff I 𝓘(ℝ, E) ∞ ψ) (d : ContMDiff 𝓘(ℝ, E) I ∞ ψ.symm) :
    ∀ᶠ y in 𝓝 x, BracketRank V y := by
  obtain ⟨w,j⟩ := h
  let G : Diffeomorph I 𝓘(ℝ,E) X E ∞ := ⟨ψ.toEquiv,c,d⟩
  let L (y : X) : TangentSpace I y →L[ℝ] E := mvfderiv I ψ y
  let g (y : X) := fun i => L y (((w i).eval V).val y)
  have a : Continuous g := continuous_pi fun i =>
    (c.mvfderiv ((w i).eval V).property (by simp : ∞ + 1 ≤ ∞)).continuous
  have b : (mfderiv I 𝓘(ℝ,E) ψ x).IsInvertible := G.isInvertible_mfderiv (by simp)
  have r : LinearIndependent ℝ (g x) :=
    j.map' (L x).toLinearMap (LinearMap.ker_eq_bot.mpr b.injective)
  filter_upwards [(a.tendsto x).eventually (isOpen_setOfPred_linearIndependent.mem_nhds r)]
    with y hy
  exact ⟨w,LinearIndependent.of_comp (L y).toLinearMap hy⟩

omit [Fintype ι] in
theorem BracketRank.transfer {F : X ≃ₜ X} {a : ℝ} (j : BracketRank V x)
    (h : Scales V F a) (p : 0 < a) (s : ContMDiff I I ∞ F.symm) : BracketRank V (F x) := by
  obtain ⟨w,r⟩ := j
  let b : Fin (Module.finrank ℝ E) → ℝˣ := fun i =>
    Units.mk0 ((a⁻¹)^(w i).length) (by positivity)
  have z := r.units_smul b
  refine ⟨w,LinearIndependent.of_comp (mfderiv I I F x).inverse.toLinearMap ?_⟩
  convert z using 1
  funext i
  exact congrFun (h.word p s (w i)) x

end VectorForm
end
end LiYau
