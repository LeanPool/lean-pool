/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import LeanPool.LiYau.Vector.Distribution

/-! # Formal adjoints for arbitrary smooth linear combinations -/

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
/-- A smooth linear combination of the given fields with spatially varying coefficients. -/
def combine (V : ι → Field I X) (b : ι → X → ℝ) (c : ∀ i, CMDiff ∞ (b i)) : Field I X :=
  ⟨fun x => ∑ i, b i x • (V i).val x,
    ContMDiff.sum_section (t := fun i x => b i x • (V i).val x)
      fun i _ => (c i).smul_section (V i).property⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem combine_apply (V : ι → Field I X) (b : ι → X → ℝ) (c : ∀ i, CMDiff ∞ (b i))
    (f : X → ℝ) (x : X) :
    horizontal (combine V b c) f x = ∑ i, b i x * horizontal (V i) f x := by
  simp [horizontal,combine,map_sum,smul_eq_mul]

variable [IsFiniteMeasureOnCompacts μ]

theorem Adjoint.product {A : X → ℝ} (D : Adjoint μ v A) (c : CMDiff ∞ g)
    (d : CMDiff ∞ f) (k : HasCompactSupport f) :
    (∫ x, g x * horizontal v f x ∂μ) =
      ∫ x, (A x * g x - horizontal v g x) * f x ∂μ := by
  have p := D.2 (g*f) (c.mul d) k.mul_left
  simp only [horizontal_mul v c d,Pi.mul_apply,← mul_assoc] at p
  have i : Integrable (fun x => g x * horizontal v f x) μ :=
    (c.continuous.mul (horizontal_continuous v d)).integrable_of_hasCompactSupport
      (compact v k).mul_left
  have j : Integrable (fun x => horizontal v g x * f x) μ :=
    ((horizontal_continuous v c).mul d.continuous).integrable_of_hasCompactSupport k.mul_left
  simp only [sub_mul]
  rw [integral_sub]
  · simp_rw [mul_comm (f _) (horizontal _ _ _)] at p
    rw [integral_add i j] at p
    exact eq_sub_of_add_eq p
  · exact ((D.1.mul c.continuous).mul d.continuous).integrable_of_hasCompactSupport k.mul_left
  · exact j

theorem adjoint_combine {A : ι → X → ℝ} (D : ∀ i, Adjoint μ (V i) (A i))
    {b : ι → X → ℝ} (c : ∀ i, CMDiff ∞ (b i)) :
    Adjoint μ (combine V b c) (fun x => ∑ i, (A i x * b i x - horizontal (V i) (b i) x)) := by
  refine ⟨continuous_finsetSum _ fun i _ => ((D i).1.mul (c i).continuous).sub
    (horizontal_continuous _ (c i)),?_⟩
  intro f d k
  simp only [combine_apply,Finset.sum_mul]
  rw [integral_finsetSum,integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => (D i).product (c i) d k
  · exact fun i _ => ((((D i).1.mul (c i).continuous).sub
      (horizontal_continuous _ (c i))).mul d.continuous).integrable_of_hasCompactSupport k.mul_left
  · exact fun i _ =>
      ((c i).continuous.mul (horizontal_continuous _ d)).integrable_of_hasCompactSupport
      (compact _ k).mul_left

end VectorForm
end
end LiYau
