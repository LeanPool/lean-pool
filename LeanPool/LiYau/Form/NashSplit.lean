/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.NashWeight

/-! # Splitting the weighted norm at a multiple of the diffusion radius -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {l : ℝ} {φ : X → ℝ} {v : Lp ℝ 2 μ}
namespace Kernel
variable (K : h.Kernel p)
include m

omit [CompleteSpace X] in
theorem weighted_split (v : Lp ℝ 2 μ) (a : LipschitzWith 1 φ) (b : ∀ x, φ x ≤ M)
    (p : 0 ≤ l) (hr : 0 < r) (n : ℕ)
    (i : ∀ x ∈ ball o (n * r), φ x ≤ n * r)
    (j : ∀ x ∉ ball o (n * r), ((n : ℝ) - 1) * r ≤ φ x) :
    weightedMass h v r l φ ≤
      exp (2*l*n) * (∫ x in ball o (n * r), (h.heat (r^2) v x)^2 ∂μ) +
      exp (8*l^2 - 2*l*((n : ℝ) - 1)) * weightedMass h v (r/2) l φ := by
  let A := ball o (n * r)
  let w := fun x => daviesWeight (l/r) φ x * (h.heat (r^2) v x)^2
  have I : Integrable w μ := weighted_integrable h d m v a b p hr
  have J := weighted_integrable h d m v a b (show 0 ≤ 2*l by positivity) hr
  have H := weighted_double h d m v a b p hr
  have S : MeasurableSet A := measurableSet_ball
  rw [show weightedMass h v r l φ = _ from (integral_add_compl S I).symm]
  apply add_le_add
  · rw [← integral_const_mul]
    apply setIntegral_mono_on I.integrableOn
      (((sq_L2 (h.heat (r^2) v) EventuallyEq.rfl).1.const_mul _).integrableOn) S
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (i x hx) (by positivity : 0 ≤ 2*(l/r))).trans_eq
      (by field_simp)
  rw [exp_sub,div_eq_mul_inv,mul_comm (exp _),mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H (by positivity))
  unfold weightedMass
  rw [← integral_const_mul,← integral_indicator S.compl]
  apply integral_mono (I.indicator S.compl) (J.const_mul _)
  intro x
  by_cases hx : x ∈ A
  · rw [indicator_of_notMem (notMem_compl_iff.mpr hx)]
    exact mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (sq_nonneg _))
  rw [indicator_of_mem (mem_compl hx)]
  unfold w daviesWeight
  dsimp only
  rw [← mul_assoc,← exp_neg,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply exp_le_exp.mpr
  have L := mul_le_mul_of_nonneg_left (j x hx) (by positivity : 0 ≤ 2*l)
  field_simp
  linarith

end Kernel
end
end LiYau.FormData.IsDirichlet
