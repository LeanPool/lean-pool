/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Vector.Eigen

/-! # Nonvanishing of the gradient of an eigenfunction and comparison of exponents -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped Manifold ContDiff
namespace LiYau.VectorForm
noncomputable section
variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  [Fintype ι] {V : ι → Field I X} {A : ι → X → ℝ}
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [FiniteDimensional ℝ E] [LocallyCompactSpace X] [SecondCountableTopology X]
  [μ.Regular] [μ.IsOpenPosMeasure] [CompactSpace X]
  {f : X → ℝ} {r : ℝ}
open FormData.IsDirichlet

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]
    [LocallyCompactSpace X] [SecondCountableTopology X] [CompactSpace X] in
theorem eigen_nonflat (h : 0 < r) (n : f ≠ 0) (j : ∀ x, laplace V A f x = -r * f x) :
    ∃ x, 0 < horizontalNorm V f x := by
  by_contra! a
  have b (i : ι) : horizontal (V i) f = 0 := by
    funext x
    have d : horizontalPair V f f x ≤ 0 := le_of_not_gt fun t => (a x).not_gt (Real.sqrt_pos.mpr t)
    have t := (Finset.single_le_sum (f := fun i => horizontal (V i) f x * horizontal (V i) f x)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)).trans d
    exact mul_self_eq_zero.mp (le_antisymm t (mul_self_nonneg _))
  apply n
  funext x
  have d := j x
  have g (i : ι) : horizontal (V i) (0 : X → ℝ) x = 0 := by simp [horizontal]
  simp only [laplace,b,g,Pi.zero_apply,mul_zero,sub_zero,Finset.sum_const_zero] at d
  exact (mul_eq_zero.mp d.symm).resolve_left (neg_ne_zero.mpr h.ne')

theorem compare_eventual {r s C : ℝ} (a : ∀ᶠ t in atTop, exp (-r * t) ≤ C * exp (-(s * t))) :
    s ≤ r := by
  by_contra! h
  obtain ⟨t,b,q⟩ := (a.and
    (eventually_gt_atTop (C / (s-r)))).exists
  rw [← div_le_iff₀ (Real.exp_pos _),← Real.exp_sub] at b
  have := Real.add_one_le_exp (-r*t - -(s*t))
  rw [div_lt_iff₀ (by linarith : 0 < s-r)] at q
  nlinarith


theorem compare_exponents {r s C : ℝ} (a : ∀ t > 0, exp (-r * t) ≤ C * exp (-(s * t))) :
    s ≤ r :=
  compare_eventual ((eventually_gt_atTop (0:ℝ)).mono a)

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ E]
    [LocallyCompactSpace X] [SecondCountableTopology X] [CompactSpace X] in
theorem scaled_norm (c : CMDiff ∞ f) {a : ℝ} (p : 0 ≤ a) (x : X) :
    horizontalNorm V (fun y => a * f y) x = a * horizontalNorm V f x := by
  have b (i : ι) : horizontal (V i) (fun y => a * f y) x = a * horizontal (V i) f x := by
    rw [show (fun y => a * f y) = (fun _ => a) * f from rfl,
      horizontal_mul _ contMDiff_const c]
    simp [horizontal,mvfderiv_const]
  unfold horizontalNorm horizontalPair
  rw [← Real.sqrt_sq p,← Real.sqrt_mul (sq_nonneg _),Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sqrt_sq p,b]
  ring

end
end LiYau.VectorForm
