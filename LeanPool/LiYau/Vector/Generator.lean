/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.ClosedForm
public import LeanPool.LiYau.Form.GeneratorLocal

/-! # The divergence form generator on compactly supported smooth functions -/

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

omit [MeasurableSpace X] [BorelSpace X] in
theorem smooth (v : Field I X) (c : CMDiff ∞ f) : CMDiff ∞ (horizontal v f) :=
  c.mvfderiv v.property (by simp)

/-- The horizontal sum of squares with the given first-order drift removed. -/
def laplace (V : ι → Field I X) (A : ι → X → ℝ) (f : X → ℝ)
    (x : X) : ℝ :=
  ∑ i, (horizontal (V i) (horizontal (V i) f) x - A i x * horizontal (V i) f x)

omit [MeasurableSpace X] [BorelSpace X] in
theorem laplace_congr (V : ι → Field I X) (A : ι → X → ℝ)
    (e : f =ᶠ[𝓝 x] g) : laplace V A f x = laplace V A g x := by
  apply Finset.sum_congr rfl
  intro i _
  rw [horizontal_congr (V i) (e.eventuallyEq_nhds.mono
    (fun _ h => horizontal_congr (V i) h)),horizontal_congr _ e]

variable [IsLocallyFiniteMeasure μ]

theorem laplace_mem (V : ι → Field I X) (A : ι → X → ℝ)
    (D : ∀ i, Adjoint μ (V i) (A i))
    (c : CMDiff ∞ f) (k : HasCompactSupport f) : MemLp (laplace V A f) 2 μ := by
  have p : Continuous (laplace V A f) := continuous_finsetSum _ fun i _ =>
    (horizontal_continuous _ (smooth _ c)).sub ((D i).1.mul (horizontal_continuous _ c))
  apply p.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact k.isCompact
  intro x hx
  by_contra h
  apply hx
  rw [laplace_congr V A (notMem_tsupport_iff_eventuallyEq.mp h)]
  have y (v : Field I X) : horizontal v (0 : X → ℝ) = 0 := by
    ext; simp [horizontal,mvfderiv_zero]
  simp [laplace,y]

variable [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem by_parts (V : ι → Field I X) (A : ι → X → ℝ)
    (D : ∀ i, Adjoint μ (V i) (A i))
    (c : CMDiff ∞ f) (k : HasCompactSupport f) {a : Space μ V}
    (e : ⇑((form μ V).j a) =ᵐ[μ] f) (b : Space μ V) :
    (form μ V).energy a b = -(∫ x, laplace V A f x * (form μ V).j b x ∂μ) := by
  obtain ⟨u,r⟩ := smooth_mem μ V c k
  have h : a = u := injective μ V (fun i => ⟨_,D i⟩) (Lp.ext (e.trans (r none).symm))
  subst a
  have n (i : ι) : MemLp (horizontal (V i) (horizontal (V i) f)) 2 μ :=
    (horizontal_continuous _ (smooth _ c)).memLp_of_hasCompactSupport (compact _ (compact _ k))
  have w (i : ι) : MemLp (fun x => A i x * horizontal (V i) f x) 2 μ :=
    ((D i).1.mul (horizontal_continuous _ c)).memLp_of_hasCompactSupport (compact _ k).mul_left
  simp only [energy,laplace,Finset.sum_mul]
  rw [integral_finsetSum,← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro i _
    have j : ⇑(read μ V (some i) u) =ᵐ[μ] horizontal (V i) f := r _
    rw [real_inner_comm,pairing j]
    simp only [sub_mul]
    rw [integral_sub]
    · have y := distribution b i (smooth (V i) c) (compact (V i) k) (D i)
      change (∫ x, horizontal (V i) f x * read μ V (some i) b x ∂μ) =
        -((∫ x, horizontal (V i) (horizontal (V i) f) x * read μ V none b x ∂μ) -
          ∫ x, A i x * horizontal (V i) f x * read μ V none b x ∂μ)
      linarith
    · exact (n i).integrable_mul (Lp.memLp _)
    · exact (w i).integrable_mul (Lp.memLp _)
  · intro i _
    exact ((n i).sub (w i)).integrable_mul (Lp.memLp _)

theorem generator (V : ι → Field I X) (A : ι → X → ℝ)
    (D : ∀ i, Adjoint μ (V i) (A i))
    (c : CMDiff ∞ f) (k : HasCompactSupport f) : (form μ V).Laplacian f (laplace V A f) := by
  obtain ⟨a,r⟩ := smooth_mem μ V c k
  have e : ⇑((form μ V).j a) =ᵐ[μ] f := r none
  have m := laplace_mem V A D c k
  refine ⟨a,m.toLp _,e,m.coeFn_toLp,a,rfl,fun b => ?_⟩
  rw [by_parts V A D c k e,inner_neg_left,real_inner_comm,pairing m.coeFn_toLp]
end VectorForm
end
end LiYau
