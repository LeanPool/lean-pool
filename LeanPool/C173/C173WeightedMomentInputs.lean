/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173ForceMoment
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Uniform polynomial weight moments for C173's weighted derivative. -/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped ENNReal

namespace C173

variable {Ω ι τ : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- All finite squared Euclidean radius moments are bounded uniformly over the state family. -/
def UniformRadiusMoments (μ : Measure Ω) (X : τ → Ω → ι → ℝ) : Prop :=
  ∀ p : ℝ, 1 ≤ p → ∃ M : ℝ, 0 ≤ M ∧ ∀ t,
    Integrable (fun w => (∑ i, X t w i ^ 2) ^ p) μ ∧
      (∫ w, (∑ i, X t w i ^ 2) ^ p ∂μ) ≤ M

private theorem stateIncrementWeight_fourth {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X D : τ → Ω → ι → ℝ}
    (hX : ∀ t, AEStronglyMeasurable (X t) μ) (hD : ∀ t, AEStronglyMeasurable (D t) μ)
    (hXm : UniformRadiusMoments μ X) (hDm : UniformRadiusMoments μ D) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t,
      Integrable (fun w => ((1 + ‖X t w‖ + ‖D t w‖) ^ k) ^ (2 * (2 : ℝ))) μ ∧
      (∫ w, ((1 + ‖X t w‖ + ‖D t w‖) ^ k) ^ (2 * (2 : ℝ)) ∂μ) ≤ M := by
  let p : ℝ := ((k * 4 + 1 : ℕ) : ℝ)
  have hp : 1 ≤ p := by
    dsimp [p]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k * 4))
  have hkp : ((k * 4 : ℕ) : ℝ) ≤ p := by
    simp [p, Nat.cast_add]
  obtain ⟨MX, hMX, hXb⟩ := hXm p hp
  obtain ⟨MD, hMD, hDb⟩ := hDm p hp
  let M := (3 : ℝ) ^ p * ((2 : ℝ) ^ p * (3 : ℝ) ^ (p - 1) * (1 + MX + MD))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨M, hM, fun t => ?_⟩
  let f (w : Ω) := 1 + ‖X t w‖ + ‖D t w‖
  let g (w : Ω) := 1 + ‖X t w‖ ^ 2 + ‖D t w‖ ^ 2
  have hf1 (w : Ω) : 1 ≤ f w := by dsimp [f]; linarith [norm_nonneg (X t w), norm_nonneg (D t w)]
  have hg (w : Ω) : 0 ≤ g w := by dsimp [g]; positivity
  have hfg (w : Ω) : f w ≤ 3 * g w := by
    dsimp [f, g]
    nlinarith [sq_nonneg (‖X t w‖ - 1), sq_nonneg (‖D t w‖ - 1),
      sq_nonneg ‖X t w‖, sq_nonneg ‖D t w‖]
  have hle (w : Ω) : (f w ^ k) ^ (2 * (2 : ℝ)) ≤ (3 : ℝ) ^ p * g w ^ p := by
    rw [show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul,
      ← Real.rpow_natCast]
    exact ((Real.rpow_le_rpow_of_exponent_le (hf1 w) hkp).trans
      (Real.rpow_le_rpow (zero_le_one.trans (hf1 w)) (hfg w) (zero_le_one.trans hp))).trans_eq
        (Real.mul_rpow (by norm_num) (hg w))
  obtain ⟨hgi, hgb⟩ := statePairWeight_rpow_moment hp (hX t) (hD t)
    (hXb t).1 (hDb t).1 (hXb t).2 (hDb t).2
  have hgi' : Integrable (fun w => g w ^ p) μ := hgi
  have hfmeas : AEStronglyMeasurable f μ :=
    (aestronglyMeasurable_const.add (hX t).norm).add (hD t).norm
  have hbound := hgi'.const_mul ((3 : ℝ) ^ p)
  have hi : Integrable (fun w => (f w ^ k) ^ (2 * (2 : ℝ))) μ := by
    have hpow : Continuous (fun x : ℝ => (x ^ k) ^ (2 * (2 : ℝ))) :=
      (Real.continuous_rpow_const (by norm_num)).comp (continuous_pow k)
    refine hbound.mono' (hpow.comp_aestronglyMeasurable hfmeas)
      (Filter.Eventually.of_forall (fun w => ?_))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (pow_nonneg (zero_le_one.trans (hf1 w)) _) _)]
    exact hle w
  refine ⟨hi, (integral_mono hi hbound hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hgb (by positivity)

/-- A fixed multiplier with finite fourth moment times any finite polynomial state and
increment weight is uniformly square integrable. -/
theorem weightedStateIncrement_memLp_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X D : τ → Ω → ι → ℝ} {A : Ω → ℝ}
    (hA : AEStronglyMeasurable A μ) (hA4 : Integrable (fun w => |A w| ^ (2 * (2 : ℝ))) μ)
    (hX : ∀ t, AEStronglyMeasurable (X t) μ) (hD : ∀ t, AEStronglyMeasurable (D t) μ)
    (hXm : UniformRadiusMoments μ X) (hDm : UniformRadiusMoments μ D) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t,
      MemLp (fun w => |A w| * (1 + ‖X t w‖ + ‖D t w‖) ^ k) 2 μ ∧
      Integrable (fun w => |A w| * (1 + ‖X t w‖ + ‖D t w‖) ^ k) μ ∧
      (∫ w, (|A w| * (1 + ‖X t w‖ + ‖D t w‖) ^ k) ^ 2 ∂μ) ≤ M := by
  obtain ⟨B, hB, hbase⟩ := stateIncrementWeight_fourth hX hD hXm hDm k
  let MA : ℝ := ∫ w, |A w| ^ (2 * (2 : ℝ)) ∂μ
  have hMA : 0 ≤ MA := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  refine ⟨MA ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ), by positivity, fun t => ?_⟩
  let v (w : Ω) := (1 + ‖X t w‖ + ‖D t w‖) ^ k
  have hvm : AEStronglyMeasurable v μ :=
    (continuous_pow k).comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.add (hX t).norm).add (hD t).norm)
  have hv0 (w : Ω) : 0 ≤ v w := by dsimp [v]; positivity
  have hAbs : AEStronglyMeasurable (fun w => |A w|) μ := by
    simpa only [Real.norm_eq_abs] using hA.norm
  have hwm : AEStronglyMeasurable (fun w => |A w| * v w) μ := hAbs.mul hvm
  obtain ⟨hwi, hwb⟩ := rpow_moment_of_product_envelope (q := 2) (C := 1) (δ := 1)
    (by norm_num) (by norm_num) hMA hB (by norm_num) hAbs hvm hwm (fun _ => abs_nonneg _)
    hv0 (fun w => mul_nonneg (abs_nonneg _) (hv0 w))
    (Filter.Eventually.of_forall (fun w => by rw [one_mul])) hA4 (hbase t).1
    (le_refl MA) (by simpa only [Real.one_rpow, mul_one] using (hbase t).2)
  have hw2 : MemLp (fun w => |A w| * v w) (2 : ℝ≥0∞) μ := by
    apply (integrable_norm_rpow_iff hwm (by norm_num) (by norm_num)).mp
    simpa only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hv0 _))]
      using hwi
  refine ⟨hw2, hw2.integrable (by norm_num), ?_⟩
  simpa only [Real.rpow_two, one_pow, Real.one_rpow, one_mul, mul_one] using hwb

/-- The weight without an increment satisfies the same uniform square-integrability bound. -/
theorem weightedState_memLp_two {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : τ → Ω → ι → ℝ} {A : Ω → ℝ}
    (hA : AEStronglyMeasurable A μ) (hA4 : Integrable (fun w => |A w| ^ (2 * (2 : ℝ))) μ)
    (hX : ∀ t, AEStronglyMeasurable (X t) μ) (hXm : UniformRadiusMoments μ X) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t,
      MemLp (fun w => |A w| * (1 + ‖X t w‖) ^ k) 2 μ ∧
      Integrable (fun w => |A w| * (1 + ‖X t w‖) ^ k) μ ∧
      (∫ w, (|A w| * (1 + ‖X t w‖) ^ k) ^ 2 ∂μ) ≤ M := by
  let D : τ → Ω → ι → ℝ := fun _ _ => 0
  have hD : ∀ t, AEStronglyMeasurable (D t) μ := fun _ => aestronglyMeasurable_const
  have hDm : UniformRadiusMoments μ D := by
    intro p hp
    refine ⟨0, le_rfl, fun _ => ?_⟩
    have hp0 := (lt_of_lt_of_le zero_lt_one hp).ne'
    simp [D, Real.zero_rpow hp0]
  simpa only [D, norm_zero, add_zero] using weightedStateIncrement_memLp_two hA hA4 hX hD hXm hDm k

/-- A fixed multiplier with finite fourth moment may multiply any polynomial evaluation
of a state with finite squared-radius moments. -/
theorem integrable_weighted_polynomial_eval {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : τ → Ω → ι → ℝ} {A : Ω → ℝ}
    (hA : AEStronglyMeasurable A μ) (hA4 : Integrable (fun w => |A w| ^ (2 * (2 : ℝ))) μ)
    (hX : ∀ t, AEStronglyMeasurable (X t) μ) (hXm : UniformRadiusMoments μ X)
    (P : MvPolynomial ι ℝ) (t : τ) :
    Integrable (fun w => A w * eval (X t w) P) μ := by
  obtain ⟨C, hC, k, hpoly⟩ := polynomial_eval_sub_bound P
  obtain ⟨_, _, hW⟩ := weightedState_memLp_two hA hA4 hX hXm (k + 1)
  let K := |eval (0 : ι → ℝ) P| + C
  have hcont : Continuous (fun x => eval x P) := by
    simp_rw [MvPolynomial.eval_eq']
    fun_prop
  have hpow (x : ι → ℝ) : 1 ≤ (1 + ‖x‖) ^ (k + 1) := one_le_pow₀ (by linarith [norm_nonneg x])
  have hgrowth (x : ι → ℝ) : |eval x P| ≤ K * (1 + ‖x‖) ^ (k + 1) := by
    have hlip := hpoly x 0
    simp only [norm_zero, add_zero, sub_zero] at hlip
    have hx1 : ‖x‖ ≤ 1 + ‖x‖ := by linarith
    calc
      |eval x P| ≤ |eval x P - eval (0 : ι → ℝ) P| + |eval (0 : ι → ℝ) P| := by
        calc
          |eval x P| = |(eval x P - eval (0 : ι → ℝ) P) + eval (0 : ι → ℝ) P| :=
            congrArg abs (sub_add_cancel _ _).symm
          _ ≤ _ := abs_add_le _ _
      _ ≤ C * (1 + ‖x‖) ^ k * ‖x‖ + |eval (0 : ι → ℝ) P| := add_le_add_left hlip _
      _ ≤ C * (1 + ‖x‖) ^ (k + 1) + |eval (0 : ι → ℝ) P| * (1 + ‖x‖) ^ (k + 1) := by
        apply add_le_add
        · rw [pow_succ, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left hx1 (by positivity)
        · exact le_mul_of_one_le_right (abs_nonneg _) (hpow x)
      _ = _ := by rw [add_comm, ← add_mul]
  have hI := (hW t).2.1.const_mul K
  refine hI.mono' (hA.mul (hcont.comp_aestronglyMeasurable (hX t)))
    (Filter.Eventually.of_forall (fun w => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hgrowth (X t w)) (abs_nonneg (A w))

end C173
