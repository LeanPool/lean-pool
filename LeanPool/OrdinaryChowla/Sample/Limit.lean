/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Initial
public import LeanPool.OrdinaryChowla.Divisors.Period
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Vanishing discarded mass and exact ordinary normalization -/

@[expose] public section
open Filter Real Finset Chowla.Divisors Chowla.Law
open scoped Topology
noncomputable section
namespace Chowla.Sample

/-- A vanishing sequence of tolerances for all sufficiently large Q,
keeping one fixed exponent in the logarithmic bound. -/
theorem vanishing {u : Cut} {b : ℕ} {ε c : ℝ}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ Q : ℕ in atTop, Initial u b ε c η Q) :
    ∃ η : ℕ → ℝ, (∀ Q, 0 < η Q) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Initial u b ε c (η Q) Q := by
  classical
  let tol := fun j : ℕ => 1 / ((j : ℝ) + 1)
  let P := fun Q j : ℕ => Initial u b ε c (tol j) Q
  let r := fun Q => Nat.findGreatest (P Q) Q
  have he (j : ℕ) : ∀ᶠ Q in atTop, P Q j := h (tol j) (by unfold tol; positivity)
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j, he j] with Q hj hh
    exact Nat.le_findGreatest (P := P Q) hj hh
  refine ⟨fun Q => tol (r Q), fun _ => by unfold tol; positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hr, ?_⟩
  filter_upwards [he 0] with Q hh
  exact Nat.findGreatest_spec (P := P Q) (Nat.zero_le _) hh

/-- A version of the initial dictionary assertion with a single o(1) term. -/
theorem vanishing_of_supply (hs : Supply) (u : Cut) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℕ → ℝ, (∀ Q, 0 < η Q) ∧ Tendsto η atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, Initial u b ε c (η Q) Q := by
  obtain ⟨c, hc, h⟩ := initial_of_supply hs u b hε
  exact ⟨c, hc, vanishing h⟩

variable {A : Finset ℕ} {Q : ℕ} {U V η : ℝ}

theorem I_weight (u : Cut) (b : ℕ) (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) (hm : 0 < mass A)
    (he : I u b (fun _ n => w A n / mass A - W A U V n) ≤ η * b) :
    (1 - η) * b ≤ I u b (fun _ n => W A U V n) ∧
      I u b (fun _ n => W A U V n) ≤ b := by
  have hw : Bdd fun _ n : ℕ => w A n := bdd_w A Nat.cast
  have heq : I u b (fun _ n => w A n * (mass A)⁻¹) = b := by
    rw [I_mul_const u b hw, I_w u b A (fun d hd => hQ.trans_le (ha d hd).1),
      mul_inv_cancel_right₀ hm.ne']
  simp only [div_eq_mul_inv] at he
  rw [I_sub _ _ (hw.mul (bdd_const _)) (bdd_W ..), heq] at he
  refine ⟨by linarith only [he], ?_⟩
  exact (I_mono _ _ (bdd_W ..) (hw.mul (bdd_const (mass A)⁻¹)) (fun X n => by
    simpa only [div_eq_mul_inv] using W_le A U V n)).trans_eq heq

theorem weight_period_mean (u : Cut) (hQ : 0 < Q)
    (ha : ∀ d ∈ A, Q ≤ d ∧ d < 2 * Q) (hm : 0 < mass A)
    (he : I u 1 (fun _ n => w A n / mass A - W A U V n) ≤ η * 1) :
    (1 - η) * (2 * Q).factorial ≤ ∑ n ∈ range (2 * Q).factorial, W A U V n ∧
      (∑ n ∈ range (2 * Q).factorial, W A U V n) ≤ (2 * Q).factorial := by
  obtain ⟨hl, hr⟩ := I_weight u 1 hQ ha hm (η := η) (by simpa using he)
  have hp : ∀ x : ℕ, W A U V (x + (2 * Q).factorial : ℕ) = W A U V x :=
    fun x => W_modEq hQ ha _ _ (by change _ % _ = _ % _; simp)
  have eq := I_period_mul u 1 _ (bdd_W A U V) hp
  rw [Nat.cast_one, one_mul] at eq
  rw [Nat.cast_one, mul_one] at hl
  rw [Nat.cast_one] at hr
  rw [← eq, mul_comm (1 - η)]
  exact ⟨mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _),
    mul_le_of_le_one_right (Nat.cast_nonneg _) hr⟩

end Chowla.Sample
