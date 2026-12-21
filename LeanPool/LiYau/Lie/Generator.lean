/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Lie.ClosedForm
public import LeanPool.LiYau.Lie.SmoothHorizontal
public import LeanPool.LiYau.Form.GeneratorLocal

/-! # The horizontal generator on smooth compact data, with the left Haar correction -/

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

/-- The divergence coefficient of a left-invariant field for Haar measure. -/
def haarDiv (μ : Measure X) [μ.IsHaarMeasure] (v : GroupLieAlgebra I X) : ℝ :=
  -(divergence μ v).choose

theorem haarDiv_spec (μ : Measure X) [μ.IsHaarMeasure] (v : GroupLieAlgebra I X)
    (c : CMDiff ∞ f) (k : HasCompactSupport f) :
    (∫ x, horizontal v f x ∂μ) = -(haarDiv μ v) * ∫ x, f x ∂μ := by
  rw [haarDiv,neg_neg]
  exact (divergence μ v).choose_spec _ c k

/-- The horizontal sum of squares with its Haar divergence correction. -/
def laplace (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X) (f : X → ℝ)
    (x : X) : ℝ :=
  ∑ i, (horizontal (V i) (horizontal (V i) f) x + haarDiv μ (V i) * horizontal (V i) f x)

theorem laplace_congr (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (e : f =ᶠ[𝓝 x] g) : laplace μ V f x = laplace μ V g x := by
  apply Finset.sum_congr rfl
  intro i _
  rw [horizontal_congr (V i) (e.eventuallyEq_nhds.mono
    (fun _ h => horizontal_congr (V i) h)),horizontal_congr _ e]

theorem laplace_mem (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (c : CMDiff ∞ f) (k : HasCompactSupport f) : MemLp (laplace μ V f) 2 μ := by
  have p : Continuous (laplace μ V f) := continuous_finsetSum _ fun i _ =>
    (horizontal_continuous _ (smooth _ c)).add (continuous_const.mul (horizontal_continuous _ c))
  apply p.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro x hx
  by_contra h
  apply hx
  rw [laplace_congr μ V (notMem_tsupport_iff_eventuallyEq.mp h)]
  have y (v : GroupLieAlgebra I X) : horizontal v (0 : X → ℝ) = 0 := by
    ext; simp [horizontal,mvfderiv_zero]
  simp [laplace,y]

theorem by_parts (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (c : CMDiff ∞ f) (k : HasCompactSupport f) {a : Space μ V}
    (e : ⇑((form μ V).j a) =ᵐ[μ] f) (b : Space μ V) :
    (form μ V).energy a b = -(∫ x, laplace μ V f x * (form μ V).j b x ∂μ) := by
  obtain ⟨u,r⟩ := smooth_mem μ V c k
  have h : a = u := injective μ V (Lp.ext (e.trans (r none).symm))
  subst a
  have m (i : ι) : MemLp (horizontal (V i) f) 2 μ :=
    (horizontal_continuous _ c).memLp_of_hasCompactSupport (compact _ k)
  have n (i : ι) : MemLp (horizontal (V i) (horizontal (V i) f)) 2 μ :=
    (horizontal_continuous _ (smooth _ c)).memLp_of_hasCompactSupport (compact _ (compact _ k))
  simp only [energy,laplace,Finset.sum_mul]
  rw [integral_finsetSum,← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro i _
    have j : ⇑(read μ V (some i) u) =ᵐ[μ] horizontal (V i) f := r _
    rw [real_inner_comm,pairing j]
    simp only [add_mul,mul_assoc]
    rw [integral_add,integral_const_mul]
    rotate_left
    · exact (n i).integrable_mul (Lp.memLp _)
    · exact ((m i).integrable_mul (Lp.memLp ((form μ V).j b))).const_mul _
    have y := distribution b i (smooth (V i) c) (compact (V i) k) (A:= -haarDiv μ (V i))
      (fun _ d l => haarDiv_spec μ _ d l)
    change _ = -(_ + _ * ∫ x, horizontal (V i) f x * read μ V none b x ∂μ)
    rw [neg_mul] at y
    change (∫ x, horizontal (V i) f x * read μ V (some i) b x ∂μ) =
      -((∫ x, horizontal (V i) (horizontal (V i) f) x * read μ V none b x ∂μ) + _)
    linarith
  · intro i _
    exact ((n i).add ((m i).const_mul _)).integrable_mul (Lp.memLp _)

theorem generator (μ : Measure X) [μ.IsHaarMeasure] (V : ι → GroupLieAlgebra I X)
    (c : CMDiff ∞ f) (k : HasCompactSupport f) : (form μ V).Laplacian f (laplace μ V f) := by
  obtain ⟨a,e⟩ := (identify μ V).mem _ c k
  have m := laplace_mem μ V c k
  refine ⟨a,m.toLp _,e,m.coeFn_toLp,a,rfl,fun b => ?_⟩
  rw [by_parts μ V c k e,inner_neg_left,real_inner_comm,pairing m.coeFn_toLp]

end Horizontal
end
end LiYau
