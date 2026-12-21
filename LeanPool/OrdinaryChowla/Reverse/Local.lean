/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Basic
public import LeanPool.OrdinaryChowla.Reverse.Gowers
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Ordinary Chowla implies local Gowers uniformity

For each fixed length only finitely many cubes occur. On cubes with distinct
vertices the start average tends to zero by Chowla. The proportion of the other
cubes tends to zero with length. Jensen's inequality removes the Gowers power.
-/

@[expose] public section

/-! ## Dyadic averages for the local uniformity criterion -/

section

open Filter
open scoped Topology
namespace Chowla.Reverse

/-- Average over the integer starts X ≤ n < 2X. -/
noncomputable def dyadic (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico X (2 * X), f n) / X

private theorem card_interval (X : ℕ) : (Finset.Ico X (2 * X)).card = X := by
  rw [Nat.card_Ico]
  omega

theorem dyadic_le_one {X : ℕ} (hX : 0 < X) {f : ℕ → ℝ}
    (hf : ∀ n ∈ Finset.Ico X (2 * X), f n ≤ 1) : dyadic X f ≤ 1 := by
  rw [dyadic, div_le_iff₀ (by positivity : (0 : ℝ) < X)]
  simpa only [Finset.sum_const, card_interval, nsmul_eq_mul, mul_one, one_mul] using
    Finset.sum_le_sum hf

theorem dyadic_pow_le {X : ℕ} (hX : 0 < X) {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (k : ℕ) :
    dyadic X f ^ k ≤ dyadic X (fun n => f n ^ k) := by
  have hw : ∑ _n ∈ Finset.Ico X (2 * X), (X : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, card_interval, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have h := Real.pow_arith_mean_le_arith_mean_pow (Finset.Ico X (2 * X))
    (fun _ => (X : ℝ)⁻¹) f (fun _ _ => by positivity) hw (fun n _ => hf n) k
  simpa only [dyadic, ← Finset.mul_sum, div_eq_inv_mul] using h

theorem dyadic_sum {ι : Type} [Fintype ι] (X : ℕ) (f : ι → ℕ → ℝ) :
    dyadic X (fun n => ∑ p, f p n) = ∑ p, dyadic X (f p) := by
  unfold dyadic
  rw [Finset.sum_comm, Finset.sum_div]

theorem dyadic_div (X : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    dyadic X (fun n => f n / a) = dyadic X f / a := by
  unfold dyadic
  rw [← Finset.sum_div, div_right_comm]

private theorem sum_range_eq_mean (f : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    ∑ n ∈ Finset.range k, f n = f 0 + ((k - 1 : ℕ) : ℝ) * mean (k - 1) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Finset.sum_range_succ', Nat.succ_sub_one, add_comm]
  rcases Nat.eq_zero_or_pos k with rfl | hk'
  · simp
  · rw [mean, mul_div_cancel₀ _ (by positivity)]

/-- The endpoint at X is included and the endpoint at 2X is excluded. -/
theorem eventually_dyadic_le {f : ℕ → ℝ}
    (hf : Tendsto (fun N => mean N f) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, dyadic X f ≤ δ := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hf (δ / 4) (by positivity))
  simp only [Real.dist_eq, sub_zero, abs_lt] at hK
  refine eventually_atTop.2 ⟨K + 2, fun X hX => ?_⟩
  have hpos : 0 < X := by omega
  rw [dyadic, div_le_iff₀ (by positivity : (0 : ℝ) < X), Finset.sum_Ico_eq_sub _ (by omega),
    sum_range_eq_mean f (by omega : 0 < 2 * X), sum_range_eq_mean f hpos]
  have h₂ : (((2 * X - 1 : ℕ) : ℝ) * mean (2 * X - 1) f) ≤ (2 * X : ℝ) * (δ / 4) :=
    (mul_le_mul_of_nonneg_left (hK (2 * X - 1) (by omega)).2.le
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.sub_le (2 * X) 1)) (by positivity))
  have h₁ : ((X - 1 : ℕ) : ℝ) * (-mean (X - 1) f) ≤ (X : ℝ) * (δ / 4) :=
    (mul_le_mul_of_nonneg_left (neg_le.mp (hK (X - 1) (by omega)).1.le)
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.sub_le X 1)) (by positivity))
  nlinarith [show (0 : ℝ) < X by positivity]

end Chowla.Reverse

end

open Filter
open scoped Topology
namespace Chowla
namespace Reverse

/-- Upper bound for a dyadic average with explicit error from repeated vertices. -/
theorem eventually_power_le (hc : ShiftChowla) {j H : ℕ} (hj : 0 < j) (hH : 0 < H)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, dyadic X (blockNorm j H) ^ (2 ^ j) ≤
      δ + ((diagonals j H).card : ℝ) / Nat.card (Cube j H) := by
  have ht : ∀ᶠ X : ℕ in atTop, ∀ p : Cube j H, dyadic X (term p) ≤
      δ + (if ¬ Function.Injective (vertex p) then (1 : ℝ) else 0) := by
    refine eventually_all.mpr fun p => ?_
    by_cases hp : Function.Injective (vertex p)
    · simp only [hp, not_true_eq_false, ↓reduceIte, add_zero]
      exact eventually_dyadic_le (term_limit hc hp) hδ
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
      rw [ite_eq_left hp]
      exact (dyadic_le_one hX (fun n _ => term_le_one p n)).trans (le_add_of_nonneg_left hδ.le)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht] with X hX hx
  refine (dyadic_pow_le hX (blockNorm_nonneg hj H) (2 ^ j)).trans ?_
  simp_rw [blockNorm_pow hj]
  rw [dyadic_div, dyadic_sum]
  have hn := card_cube_pos j hH
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p _ => hx p)) hn.le).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Finset.sum_boole, add_div, mul_div_cancel_left₀ _ hn.ne']
  rfl

end Reverse

open Reverse in
/-- The forward implication of the local criterion for arbitrary fixed order. -/
theorem ShiftChowla.localUniformity (hc : ShiftChowla) : LocalUniformity := by
  intro j hj ε hε
  let δ := ε ^ (2 ^ j) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_diagonals_lt j hδ] with H hH hsmall
  filter_upwards [eventually_power_le hc (show 0 < j by omega) hH hδ] with X hx
  change dyadic X (blockNorm j H) < ε
  by_contra! h
  have hpow := pow_le_pow_left₀ hε.le h (2 ^ j)
  unfold δ at hsmall hx
  linarith

end Chowla
