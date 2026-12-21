/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Combination
public import LeanPool.LiYau.Vector.Clamp

/-! # Constant controls on the closed vector field graph -/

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
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
variable {α : ι → ℝ} {A χ : X → ℝ} {ψ : ℝ → ℝ} {M : ℝ}


/-- The field obtained from a fixed linear combination of horizontal fields. -/
def along (V : ι → Field I X) (α : ι → ℝ) :=
  combine V (fun i _ => α i) (fun _ => contMDiff_const)

/-- The derivative along a fixed combination as a map from the graph to L². -/
def direction (μ : Measure X) (V : ι → Field I X) (α : ι → ℝ) :
    Space μ V →L[ℝ] Lp ℝ 2 μ :=
  ∑ i, α i • read μ V (some i)

variable [IsFiniteMeasureOnCompacts μ]

theorem along_adjoint (D : HasAdjoints μ V) (α : ι → ℝ) :
    ∃ A, Adjoint μ (along V α) A := by
  choose B b using D
  exact ⟨_,adjoint_combine b (fun _ => contMDiff_const)⟩

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem direction_ae (α : ι → ℝ) (a : Space μ V) :
    ⇑(direction μ V α a) =ᵐ[μ] fun x => ∑ i, α i * read μ V (some i) a x := by
  rw [show direction μ V α a = ∑ i, α i • read μ V (some i) a by simp [direction]]
  apply (Lp.coeFn_finsetSum _ _).trans
  filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul (α i) (read μ V (some i) a))]
    with x hx
  simp only [Finset.sum_apply,hx,Pi.smul_apply,smul_eq_mul]

omit [BorelSpace X] [IsFiniteMeasureOnCompacts μ] in
theorem direction_core (α : ι → ℝ) {a : Space μ V}
    (j : ∀ i, ⇑(read μ V i a) =ᵐ[μ] component V f i) :
    ⇑(direction μ V α a) =ᵐ[μ] horizontal (along V α) f := by
  filter_upwards [direction_ae α a,ae_all_iff.mpr j] with x hx hy
  rw [hx,along,combine_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (α i * ·) (hy (some i))

theorem scalar_integral (D : Adjoint μ v A) (c : CMDiff ∞ χ)
    (b : CMDiff ∞ f) (s : ContDiff ℝ ∞ ψ) (l : HasCompactSupport f) (z : ψ 0 = 0) :
    (∫ x, χ x * deriv ψ (f x) * horizontal v f x ∂μ) =
      ∫ x, (A x * χ x - horizontal v χ x) * ψ (f x) ∂μ := by
  have t : CMDiff ∞ (ψ ∘ f) := s.contMDiff.comp b
  have u : HasCompactSupport (ψ ∘ f) :=
    HasCompactSupport.of_support_subset_isCompact l.isCompact fun x hx =>
      by_contra fun h => hx (by simp [image_eq_zero_of_notMem_tsupport h,z])
  refine Eq.trans ?_ (D.product c t u)
  apply integral_congr_ae
  filter_upwards with x
  change _ = χ x * horizontal v (ψ ∘ f) x
  rw [chain v b s]
  ring

end VectorForm
end
end LiYau
