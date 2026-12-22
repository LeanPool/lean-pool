/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.Closable
public import LeanPool.LiYau.Lie.Form

/-! # Density of the horizontal form domain and identification on smooth functions -/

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
variable [I.Boundaryless] [IsTopologicalGroup X] [FiniteDimensional ℝ E]
  [LocallyCompactSpace X] [SecondCountableTopology X] [μ.IsHaarMeasure]

omit [I.Boundaryless] [IsTopologicalGroup X] in
theorem dense (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X) :
    DenseRange (form μ V).j := by
  change Dense (↑(LinearMap.range (form μ V).j.toLinearMap) : Set (Lp ℝ 2 μ))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro u hu
  rw [Submodule.mem_orthogonal] at hu
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm
  apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
    ((Lp.memLp u).locallyIntegrable (by norm_num))
  intro g d l
  obtain ⟨b,r⟩ := smooth_mem μ V d l
  have q : ⇑((form μ V).j b) =ᵐ[μ] g := r none
  simp only [smul_eq_mul]
  rw [← pairing q,real_inner_comm]
  exact hu ((form μ V).j b) ⟨b,rfl⟩

theorem identify (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X) :
    FormData.IsDirichlet.HorizontalForm (form μ V) V := by
  constructor
  · intro f c k
    obtain ⟨a,r⟩ := smooth_mem μ V c k
    exact ⟨a,r none⟩
  · intro a
    obtain ⟨u,m,t⟩ := seq a
    apply mem_closure_of_tendsto t
    filter_upwards with n
    obtain ⟨f,c,k,e⟩ := m n
    exact ⟨f,c,k,e none⟩
  · intro f g a b c k d l p q
    obtain ⟨a',s⟩ := smooth_mem μ V c k
    obtain ⟨b',r⟩ := smooth_mem μ V d l
    have u : a = a' := injective μ V (Lp.ext (p.trans (s none).symm))
    have v : b = b' := injective μ V (Lp.ext (q.trans (r none).symm))
    subst a b
    unfold horizontalPair
    rw [energy,integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      have h : ⇑(read μ V (some i) a') =ᵐ[μ] horizontal (V i) f := s _
      have y : ⇑(read μ V (some i) b') =ᵐ[μ] horizontal (V i) g := r _
      rw [real_inner_comm,pairing h]
      apply integral_congr_ae
      filter_upwards [y] with x hx
      rw [hx]
    · intro i _
      exact ((horizontal_continuous _ c).mul
        (horizontal_continuous _ d)).integrable_of_hasCompactSupport (compact _ k).mul_right

end Horizontal
end
end LiYau
