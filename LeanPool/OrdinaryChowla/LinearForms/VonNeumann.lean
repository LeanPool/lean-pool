/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.BooleanCubeProduct

/-! # Generalized von Neumann inequality by invariant directions

An unbounded distinguished function is tested against a product of bounded
functions on a finite abelian group. Each test function is invariant under
a family of translations giving arbitrary increments of the distinguished
argument. The other test functions need not be independent of one another.
-/

@[expose] public section

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

variable {V G : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup G] [Fintype G]

/-- Jensen's inequality for powers of two, by repeated Cauchy–Schwarz. -/
private theorem mean_pow_two {X : Type*} [Fintype X] [Nonempty X]
    (n : ℕ) (F : X → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (𝔼 x, F x) ^ (2 ^ n) ≤ 𝔼 x, F x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg (Finset.expect_nonneg fun x _ => hF x) _) ih 2).trans
      (expect_square_le _)

/-- Bound the average of the lower Gowers norms of the derivatives. -/
theorem mean_derivative (n : ℕ) (f : G → ℂ) :
    (𝔼 h, gowersNorm (n + 1) (multiplicativeDerivative f h)) ≤
      gowersNorm (n + 2) f ^ 2 := by
  apply le_of_pow_le_pow_left₀ (pow_ne_zero (n + 1) (by decide : (2 : ℕ) ≠ 0))
    (sq_nonneg _)
  rw [← pow_mul, ← pow_succ', gowersNorm_derivative]
  exact mean_pow_two _ _ (fun _ => gowersNorm_nonneg _ _)

/-- Insert the translation average while keeping an invariant factor fixed. -/
theorem average_invariant (T : G →+ V) (B F : V → ℂ)
    (hi : ∀ x h, B (x + T h) = B x) :
    (𝔼 x, B x * F x) = 𝔼 x, B x * (𝔼 h, F (x + T h)) := by
  simp_rw [Finset.mul_expect]
  rw [Finset.expect_comm]
  conv_lhs => rw [← Fintype.expect_const (ι := G) (𝔼 x, B x * F x)]
  apply Finset.expect_congr rfl
  intro h _
  symm
  apply Fintype.expect_equiv (Equiv.addRight (T h))
  intro x
  simp only [Equiv.coe_addRight, hi]

/-- Eliminate one invariant factor and leave a uniform difference step. -/
theorem cauchy_invariant (T : G →+ V) (B F : V → ℂ)
    (hB : ∀ x, ‖B x‖ ≤ 1) (hi : ∀ x h, B (x + T h) = B x) :
    ‖𝔼 x, B x * F x‖ ^ 2 ≤ 𝔼 h, ‖𝔼 x, multiplicativeDerivative F (T h) x‖ := by
  rw [average_invariant T B F hi]
  have hcs := finite_family_cauchy_schwarz B (fun h x => F (x + T h)) hB
  rw [one_pow, one_mul] at hcs
  refine hcs.trans_eq ?_
  conv_rhs => rw [← Fintype.expect_const (ι := G) (𝔼 h, ‖𝔼 x, multiplicativeDerivative F (T h) x‖)]
  apply Finset.expect_congr rfl
  intro h _
  apply Fintype.expect_equiv (Equiv.subRight h)
  intro k
  congr 1
  apply Fintype.expect_equiv (Equiv.addRight (T h))
  intro x
  simp only [Equiv.coe_addRight, Equiv.subRight_apply, multiplicativeDerivative, map_sub]
  rw [show x + T h + (T k - T h) = x + T k by abel]

/-- A product tested against one invariant factor is bounded by the
    absolute mean of the distinguished function. -/
theorem norm_one (T : G →+ V) (L : V → G) (f : G → ℂ) (B : V → ℂ)
    (hL : ∀ x h, L (x + T h) = L x + h)
    (hB : ∀ x, ‖B x‖ ≤ 1) (hi : ∀ x h, B (x + T h) = B x) :
    ‖𝔼 x, B x * f (L x)‖ ≤ gowersNorm 1 f := by
  rw [average_invariant T B (fun x => f (L x)) hi, gowersNorm_one]
  simp_rw [hL, expect_translate]
  rw [← Finset.expect_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Finset.univ_nonempty (fun x _ => hB x))

omit [Fintype V] [Fintype G] in
/-- Differencing keeps the product structure and preserves all invariances
    of the remaining bounded factors. -/
theorem derivative_product {k : ℕ} (T : G →+ V) (L : V → G) (f : G → ℂ)
    (B : Fin k → V → ℂ) (hL : ∀ x h, L (x + T h) = L x + h) (h : G) (x : V) :
    multiplicativeDerivative (fun y => f (L y) * ∏ i, B i y) (T h) x =
      multiplicativeDerivative f h (L x) * ∏ i, multiplicativeDerivative (B i) (T h) x := by
  simp only [multiplicativeDerivative, hL, star_mul, Finset.prod_mul_distrib]
  rw [← starRingEnd_apply, map_prod]
  simp only [starRingEnd_apply]
  ring

/-- Generalized von Neumann bound over finite abelian groups.
    The factor indexed by i is invariant under its own translations.
    Each translation adds its parameter to the distinguished argument.
    The function f has no pointwise bound hypothesis. -/
theorem invariant_bound {k : ℕ} (hk : 0 < k) (L : V → G) (f : G → ℂ)
    (T : Fin k → G →+ V) (B : Fin k → V → ℂ)
    (hL : ∀ i x h, L (x + T i h) = L x + h)
    (hB : ∀ i x, ‖B i x‖ ≤ 1)
    (hi : ∀ i x h, B i (x + T i h) = B i x) :
    ‖𝔼 x, f (L x) * ∏ i, B i x‖ ≤ gowersNorm k f := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ n =>
    clear hk
    induction n generalizing f with
    | zero =>
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, mul_comm (f _)]
      exact norm_one (T 0) L f (B 0) (hL 0) (hB 0) (hi 0)
    | succ n ih =>
      let C : Fin (n + 1) → V → ℂ := fun i => B i.succ
      let F : V → ℂ := fun x => f (L x) * ∏ i, C i x
      have he (x : V) : f (L x) * (∏ i, B i x) = B 0 x * F x := by
        rw [Fin.prod_univ_succ]
        exact mul_left_comm _ _ _
      simp only [he]
      apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (gowersNorm_nonneg _ _)
      refine (cauchy_invariant (T 0) (B 0) F (hB 0) (hi 0)).trans ?_
      refine le_trans ?_ (mean_derivative n f)
      apply Finset.expect_le_expect
      intro h _
      have hder := derivative_product (T 0) L f C (hL 0) h
      simp only [F, hder]
      apply ih (multiplicativeDerivative f h) (fun i => T i.succ)
        (fun i => multiplicativeDerivative (C i) (T 0 h)) (fun i => hL i.succ)
      · exact fun i => multiplicativeDerivative_norm_le_one (C i) (hB i.succ) (T 0 h)
      · intro i x t
        simp only [multiplicativeDerivative, C, hi,
          add_right_comm x (T i.succ t)]

/-- The special case of additive forms. It suffices that the distinguished
    map split along a subgroup of the kernel of each other form. -/
theorem additive_bound {k : ℕ} (hk : 0 < k) (L : V →+ G) (M : Fin k → V →+ G)
    (T : Fin k → G →+ V) (hL : ∀ i h, L (T i h) = h)
    (hM : ∀ i h, M i (T i h) = 0)
    (f : G → ℂ) (g : Fin k → G → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 x, f (L x) * ∏ i, g i (M i x)‖ ≤ gowersNorm k f := by
  apply invariant_bound hk L f T (fun i x => g i (M i x))
  · intro i x h
    rw [map_add, hL]
  · exact fun i x => hg i _
  · intro i x h
    rw [map_add, hM, add_zero]

/-- The Gowers bounds may be weakened to any higher order. -/
theorem gowersNorm_mono {k s : ℕ} (hk : 0 < k) (hks : k ≤ s) (f : G → ℂ) :
    gowersNorm k f ≤ gowersNorm s f := by
  induction s, hks using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    cases s with
    | zero => exact absurd hs (Nat.not_le_of_gt hk)
    | succ s => exact ih.trans (gowersNorm_le_succ s f)

end Chowla.LinearForms
