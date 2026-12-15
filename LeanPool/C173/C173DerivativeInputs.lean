/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173MomentAlgebra
public import LeanPool.C173.C173WeightedDerivative
public import LeanPool.C173.C173WeightedMomentInputs

/-! Moment conversions for the exact weighted Langevin derivative. -/

@[expose] public section

open MeasureTheory MvPolynomial

namespace C173

variable {Ω ι S E : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

theorem memLp_nat_of_norm_power [NormedAddCommGroup E] {F : Ω → E}
    {q : ℕ} (hq : q ≠ 0) (hF : AEStronglyMeasurable F μ)
    (hi : Integrable (fun w ↦ ‖F w‖ ^ q) μ) : MemLp F q μ := by
  apply (integrable_norm_rpow_iff hF (by exact_mod_cast hq) (by simp)).mp
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast] using hi

theorem memLp_two_norm_cubed [NormedAddCommGroup E] {F : Ω → E}
    (hF : AEStronglyMeasurable F μ)
    (hi : Integrable (fun w ↦ ‖F w‖ ^ (6 : ℕ)) μ) :
    MemLp (fun w ↦ ‖F w‖ ^ (3 : ℕ)) 2 μ := by
  apply memLp_nat_of_norm_power (q := 2) (by decide)
    ((continuous_pow 3).comp_aestronglyMeasurable hF.norm)
  simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), ← pow_mul] using hi

theorem sqrt_sqrt_pow_four {x : ℝ} (hx : 0 ≤ x) : (√(√x)) ^ (4 : ℕ) = x := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx]

/-- Uniform supremum-norm moments yield the squared-radius moments used by the weight bounds. -/
theorem uniformRadiusMoments_of_normMoments {Y : S → Ω → ι → ℝ}
    (hY : ∀ t, AEStronglyMeasurable (Y t) μ)
    (hNorm : ∀ q : ℝ, 1 ≤ q → ∃ M : ℝ, 0 ≤ M ∧ ∀ t,
      Integrable (fun w ↦ ‖Y t w‖ ^ q) μ ∧ (∫ w, ‖Y t w‖ ^ q ∂μ) ≤ M) :
    UniformRadiusMoments μ Y := by
  intro p hp
  have hp0 := zero_le_one.trans hp
  obtain ⟨M, hM, hm⟩ := hNorm (2 * p) (by linarith)
  let c := (Fintype.card ι : ℝ) ^ p
  have hc : 0 ≤ c := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨c * M, mul_nonneg hc hM, fun t ↦ ?_⟩
  let r (w : Ω) : ℝ := ∑ i, Y t w i ^ 2
  have hr0 (w : Ω) : 0 ≤ r w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrMeas : AEStronglyMeasurable r μ := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact (continuous_pow 2).comp_aestronglyMeasurable
      ((continuous_apply i).comp_aestronglyMeasurable (hY t))
  have hPoint (w : Ω) : r w ^ p ≤ c * ‖Y t w‖ ^ (2 * p) := by
    have hBound : r w ≤ (Fintype.card ι : ℝ) * ‖Y t w‖ ^ (2 : ℕ) := by
      calc
        _ ≤ ∑ _i : ι, ‖Y t w‖ ^ (2 : ℕ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [← sq_abs (Y t w i)]
          have ha : |Y t w i| ≤ ‖Y t w‖ := by
            simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (Y t w) i)
          exact pow_le_pow_left₀ (abs_nonneg _) ha 2
        _ = _ := by simp
    refine (Real.rpow_le_rpow (hr0 w) hBound hp0).trans_eq ?_
    rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _)]
    unfold c
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hi := (hm t).1.const_mul c
  have hri : Integrable (fun w ↦ r w ^ p) μ := by
    refine hi.mono' ((Real.continuous_rpow_const hp0).comp_aestronglyMeasurable hrMeas) ?_
    exact Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hr0 w) _)]
      exact hPoint w
  refine ⟨hri, (integral_mono hri hi hPoint).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hm t).2 hc

/-- The linear Taylor weight has a finite second moment for polynomial state and past weights. -/
theorem linearTaylorWeight_memLp_two [IsFiniteMeasure μ] {A : Ω → ℝ} (hA : HasAllMoments μ A)
    {X : Ω → ι → ℝ} (hX : ∀ i, HasAllMoments μ (fun w ↦ X w i))
    (p : MvPolynomial ι ℝ) : MemLp (fun w ↦ |A w| * linearTaylorWeight p (X w)) 2 μ := by
  have hp : HasAllMoments μ (fun w ↦ linearTaylorWeight p (X w)) := by
    apply HasAllMoments.finsetSum Finset.univ
    intro i _
    exact (allMoments_polynomial_eval hX (pderiv i p)).abs
  have hi := hA.abs.mul hp
  exact memLp_nat_of_norm_power (q := 2) (by decide) hi.1 (hi.2 2)

end C173
