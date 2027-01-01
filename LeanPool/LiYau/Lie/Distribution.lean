/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Core
public import LeanPool.LiYau.Lie.Divergence

/-! # Weak derivatives on the closed graph, including the modular correction -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [Group X] [LieGroup I ∞ X]
  {v : GroupLieAlgebra I X} [Fintype ι] {V : ι → GroupLieAlgebra I X}
  {f g : X → ℝ} {x : X}
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Horizontal

omit [MetricSpace X] [Group X] [BorelSpace X] in
theorem pairing {u w : Lp ℝ 2 μ} (r : ⇑w =ᵐ[μ] g) :
    inner ℝ u w = ∫ x, g x * u x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [r] with x hx
  change w x * u x = _
  rw [hx]

variable [IsFiniteMeasureOnCompacts μ]

theorem distribution (a : Space μ V) (i : ι) (d : CMDiff ∞ g) (l : HasCompactSupport g)
    {A : ℝ} (div : ∀ f : X → ℝ, CMDiff ∞ f → HasCompactSupport f →
      (∫ x, horizontal (V i) f x ∂μ) = A * ∫ x, f x ∂μ) :
    (∫ x, g x * read μ V (some i) a x ∂μ) +
      (∫ x, horizontal (V i) g x * read μ V none a x ∂μ) =
    A * ∫ x, g x * read μ V none a x ∂μ := by
  obtain ⟨b,r⟩ := smooth_mem μ V d l
  have q : ⇑(read μ V none b) =ᵐ[μ] g := r none
  have s : ⇑(read μ V (some i) b) =ᵐ[μ] horizontal (V i) g := r (some i)
  obtain ⟨u,e,t⟩ := seq a
  rw [← pairing q,← pairing s,← pairing q]
  have T (j : Option ι) := ((read μ V j).continuous.tendsto a).comp t
  apply tendsto_nhds_unique_of_eventuallyEq
    (((T (some i)).inner (𝕜:=ℝ) tendsto_const_nhds).add
      ((T none).inner (𝕜:=ℝ) tendsto_const_nhds))
    (((T none).inner (𝕜:=ℝ) tendsto_const_nhds).const_mul A)
  filter_upwards with n
  obtain ⟨f,c,k,h⟩ := e n
  have p : ⇑(read μ V none (u n)) =ᵐ[μ] f := h none
  have z : ⇑(read μ V (some i) (u n)) =ᵐ[μ] horizontal (V i) f := h (some i)
  simp only [Function.comp_apply]
  rw [pairing q,pairing s,pairing q,← integral_add]
  · convert div (g*f) (d.mul c) l.mul_right using 1
    · apply integral_congr_ae
      filter_upwards [p,z] with x hx hy
      rw [hx,hy,horizontal_mul _ d c,mul_comm (horizontal _ _ x)]
    · congr 1
      apply integral_congr_ae
      filter_upwards [p] with x hx
      rw [hx,Pi.mul_apply]
  · exact (d.continuous.memLp_of_hasCompactSupport (p:=2) l).integrable_mul
      (Lp.memLp _)
  · exact ((horizontal_continuous _ d).memLp_of_hasCompactSupport (p:=2)
      (compact _ l)).integrable_mul (Lp.memLp _)

end Horizontal
end
end LiYau
