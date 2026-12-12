/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

public import LeanPool.YuHalfStability.YuHalf.Spec
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# `YuHalf.SpecSanity`: Non-Vacuity, Normalization Equivalence, and Boundary Sanity Checks

This file proves equivalence with the `{0, 1}` formulation of Javanmard, Mirrokni and Woodruff
(Section 4.1 and Appendix B of [arXiv:2612.11578v1](https://arxiv.org/abs/2612.11578v1)). It treats
`N = 0`, `ρ = 0`, `|ρ| = 1`, and reflection to `ρ < 0`. It also gives counterexamples showing the
roles of balance and boundedness.
-/

@[expose] public section

namespace YuHalf.SpecSanity

open YuHalf.Spec

/-! ## Algebraic Identities and Bounds for `D` -/

/-- On `[-1, 1]`, `D(t) = √((1 + t)/2) + √((1 - t)/2)`. -/
theorem D_eq_add_sqrt {t : ℝ} (ht : |t| ≤ 1) :
    D t = Real.sqrt ((1 + t) / 2) + Real.sqrt ((1 - t) / 2) := by
  have ht' := abs_le.mp ht
  have h1 : 0 ≤ (1 + t) / 2 := by linarith
  have h2 : 0 ≤ (1 - t) / 2 := by linarith
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  unfold D
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  congr 1
  rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_assoc, ← Real.sqrt_mul h1]
  have hmul : (1 + t) / 2 * ((1 - t) / 2) = (1 - t ^ 2) / 4 := by ring
  have hsq4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hmul, Real.sqrt_div h1t2, hsq4]
  ring

/-- On `[-1, 1]`, `D(|ρ|) = √((1 - ρ)/2) + √((1 + ρ)/2)`. -/
theorem D_abs_eq_add_sqrt {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    D |ρ| = Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2) := by
  have hDabs : D |ρ| = D ρ := by unfold D; rw [sq_abs]
  rw [hDabs, D_eq_add_sqrt hρ, add_comm]

/-- `D(-t) = D(t)` for all `t`. -/
theorem D_neg (t : ℝ) : D (-t) = D t := by
  unfold D; rw [neg_sq]

/-- `D(t) ≥ 1` for all `t`. -/
theorem one_le_D (t : ℝ) : 1 ≤ D t := by
  unfold D
  calc (1 : ℝ) = Real.sqrt 1 := by norm_num
    _ ≤ Real.sqrt (1 + Real.sqrt (1 - t ^ 2)) :=
        Real.sqrt_le_sqrt (by linarith [Real.sqrt_nonneg (1 - t ^ 2)])

/-- `D(t) > 1` strictly for `|t| < 1`. -/
theorem D_gt_one {t : ℝ} (ht : |t| < 1) : 1 < D t := by
  have ht' := abs_lt.mp ht
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have hsq : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hpos
  unfold D
  rw [Real.lt_sqrt (by norm_num)]
  linarith

/-- For `|t| ≤ 1`, `D(t) = 1` if and only if `t = 1` or `t = -1`. -/
theorem D_eq_one_iff {t : ℝ} (ht : |t| ≤ 1) : D t = 1 ↔ (t = 1 ∨ t = -1) := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    have hlt : |t| < 1 := lt_of_le_of_ne ht (fun habs => by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | h2
      · exact hne.1 h1
      · exact hne.2 h2)
    exact (D_gt_one hlt).ne' h
  · rintro (rfl | rfl) <;> norm_num [D]

/-- `D(t) ≤ √2` for all `t`, with strict inequality `D(t) < √2` whenever `0 < |t| ≤ 1`. -/
theorem D_le_sqrt_two (t : ℝ) : D t ≤ Real.sqrt 2 := by
  unfold D
  apply Real.sqrt_le_sqrt
  have : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith [sq_nonneg t]
  linarith

theorem D_lt_sqrt_two {t : ℝ} (ht0 : 0 < |t|) (ht1 : |t| ≤ 1) : D t < Real.sqrt 2 := by
  have ht1' := abs_le.mp ht1
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hsq_pos : 0 < t ^ 2 := sq_pos_iff.mpr (abs_pos.mp ht0)
  have hlt1 : Real.sqrt (1 - t ^ 2) < 1 := by
    calc Real.sqrt (1 - t ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt h1t2 (by linarith)
      _ = 1 := by norm_num
  unfold D
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

/-! ## Basic Properties of `noiseKernel` and `noiseOp` -/

/-- For every `x`, `∑_y noiseKernel ρ x y = 1`. -/
theorem sum_noiseKernel {N : ℕ} (ρ : ℝ) (x : Fin N → Bool) :
    ∑ y, noiseKernel ρ x y = 1 := by
  unfold noiseKernel
  rw [← Fintype.prod_sum (fun i b => if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2)]
  apply Finset.prod_eq_one
  intro i _
  have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  cases x i <;> simp <;> ring

/-- `noiseOp ρ` fixes constants. -/
theorem noiseOp_const {N : ℕ} (ρ c : ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun _ => c) x = c := by
  unfold noiseOp
  simp_rw [mul_comm _ c, ← Finset.mul_sum, sum_noiseKernel, mul_one]

/-- `noiseOp ρ` is linear. -/
theorem noiseOp_affine {N : ℕ} (ρ a b : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp ρ (fun y => a + b * f y) x = a + b * noiseOp ρ f x := by
  unfold noiseOp
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ b, mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_noiseKernel, one_mul]

/-- For `|ρ| ≤ 1` and `IsBounded f`, `|noiseOp ρ f x| ≤ 1`. -/
theorem abs_noiseOp_le_one {N : ℕ} {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (Fin N → Bool) → ℝ}
    (hf : IsBounded f) (x : Fin N → Bool) : |noiseOp ρ f x| ≤ 1 := by
  have hρ' := abs_le.mp hρ
  have hk_nn : ∀ y, 0 ≤ noiseKernel ρ x y := by
    intro y
    apply Finset.prod_nonneg
    intro i _
    split_ifs <;> linarith
  unfold noiseOp
  calc |∑ y, noiseKernel ρ x y * f y|
      ≤ ∑ y, |noiseKernel ρ x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, noiseKernel ρ x y * |f y| := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (hk_nn y)]
    _ ≤ ∑ y, noiseKernel ρ x y * 1 := by
        refine Finset.sum_le_sum fun y _ => ?_
        exact mul_le_mul_of_nonneg_left (hf y) (hk_nn y)
    _ = 1 := by simp [sum_noiseKernel]

/-! ## Exact equivalence with the paper’s `{0, 1}` formulation -/

/-- Affine bijection `g = (1 + f)/2`: exact equivalence of `IsBalanced`, `IsBoolean`, `IsBounded`,
and `E[D(T_ρ f)] = E[√(T_ρ g) + √(1 - T_ρ g)]`. -/
theorem g_form_equivalence {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    let g : (Fin N → Bool) → ℝ := fun y => (1 + f y) / 2
    (IsBalanced f ↔ expect g = 1 / 2) ∧
    (IsBoolean f ↔ ∀ x, g x = 1 ∨ g x = 0) ∧
    (IsBounded f ↔ ∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
    (∀ ρ : ℝ, |ρ| ≤ 1 → IsBounded f →
      deficit ρ f =
        expect (fun x => Real.sqrt (noiseOp ρ g x) + Real.sqrt (1 - noiseOp ρ g x)) -
          (Real.sqrt ((1 - ρ) / 2) + Real.sqrt ((1 + ρ) / 2))) := by
  intro g
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsBalanced expect
    have hsum : ∑ x, g x = (2 ^ N + ∑ x, f x) / 2 := by
      have hg_lin : ∀ y, g y = (1 / 2 : ℝ) + (1 / 2) * f y := fun y => by dsimp [g]; ring
      simp_rw [hg_lin, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hconst : ∑ _x : Fin N → Bool, (1 / 2 : ℝ) = 2 ^ N / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      rw [hconst]
      ring
    rw [hsum]
    have h2N : (0 : ℝ) < 2 ^ N := by positivity
    constructor
    · intro hf; rw [hf, add_zero]; field_simp
    · intro hg
      have : (2 ^ N + ∑ x, f x) / 2 = 2 ^ N / 2 := by
        have hmul := congrArg (· * 2 ^ N) hg
        simp only [div_mul_cancel₀ _ h2N.ne'] at hmul
        linarith
      linarith
  · unfold IsBoolean
    refine ⟨fun h x => ?_, fun h x => ?_⟩
    · rcases h x with hx | hx <;> [left; right] <;> simp [g, hx]
    · rcases h x with hx | hx <;> [left; right] <;> (dsimp [g] at hx; linarith)
  · unfold IsBounded
    refine ⟨fun h x => ?_, fun h x => ?_⟩
    · have hx := abs_le.mp (h x); dsimp [g]; constructor <;> linarith
    · obtain ⟨h0, h1⟩ := h x; dsimp [g] at h0 h1; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro ρ hρ hbd
    unfold deficit
    rw [D_abs_eq_add_sqrt hρ]
    congr 1
    unfold expect
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only
    have hTg : noiseOp ρ g x = (1 + noiseOp ρ f x) / 2 := by
      have hg_eq : g = fun y => (1 : ℝ) / 2 + (1 / 2) * f y := by funext y; dsimp [g]; ring
      rw [hg_eq, noiseOp_affine]; ring
    rw [hTg, D_eq_add_sqrt (abs_noiseOp_le_one hρ hbd x)]
    congr 2
    ring

/-! ## Sharpness & Necessity of Hypotheses -/

/-- Action of `noiseOp ρ` on a single coordinate `x_i`. -/
theorem noiseOp_coord {N : ℕ} (ρ : ℝ) (i : Fin N) (x : Fin N → Bool) :
    noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x = ρ * (if x i then 1 else -1) := by
  unfold noiseOp noiseKernel
  have hprod : ∀ y : Fin N → Bool,
      (∏ j, if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y i then 1 else -1) =
        ∏ j, ((if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) *
          if j = i then (if y j then 1 else -1) else 1) := by
    intro y
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have h1 : ∏ j ∈ Finset.univ.erase i,
        (if j = i then (if y j then (1 : ℝ) else -1) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      simp [Finset.ne_of_mem_erase hj]
    rw [h1, mul_one]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j b =>
    (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
      if j = i then (if b then 1 else -1) else 1)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : (∑ b : Bool, (if x i = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
      if i = i then (if b then 1 else -1) else 1) = ρ * (if x i then 1 else -1) := by
    have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    cases x i <;> simp <;> ring
  have hrest : ∏ j ∈ Finset.univ.erase i,
      (∑ b : Bool, (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) *
        if j = i then (if b then 1 else -1) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    cases x j <;> simp [hne] <;> ring
  rw [hi, hrest, mul_one]

/-- Every dictator attains `deficit ρ f = 0` for all `|ρ| ≤ 1`. -/
theorem deficit_dictator {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : IsDictator f)
    {ρ : ℝ} (_hρ : |ρ| ≤ 1) : deficit ρ f = 0 := by
  obtain ⟨i, hi | hi⟩ := hf
  · have hfeq : f = fun y => if y i then (1 : ℝ) else -1 := funext hi
    rw [hfeq]
    unfold deficit expect
    have hpt : ∀ x : Fin N → Bool, D (noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x) = D |ρ|
      := by
      intro x
      rw [noiseOp_coord]
      unfold D
      rw [sq_abs]
      cases x i <;> simp
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    rw [mul_comm, mul_div_cancel_right₀ _ h2N, sub_self]
  · have hfeq : f = fun y => (0 : ℝ) + (-1) * (if y i then (1 : ℝ) else -1) := by
      funext y; rw [hi y]; split_ifs <;> ring
    rw [hfeq]
    unfold deficit expect
    have hpt : ∀ x : Fin N → Bool,
        D (noiseOp ρ (fun y => (0 : ℝ) + (-1) * (if y i then (1 : ℝ) else -1)) x) = D |ρ| := by
      intro x
      rw [noiseOp_affine, noiseOp_coord]
      unfold D
      rw [sq_abs]
      cases x i <;> simp
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    rw [mul_comm, mul_div_cancel_right₀ _ h2N, sub_self]

/-- Without `IsBalanced`, the inequality fails: `f ≡ 1` is bounded and has `deficit ρ f < 0` for
`|ρ| < 1`. -/
theorem deficit_const_one_neg (N : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) :
    IsBounded (fun _ : Fin N → Bool => (1 : ℝ)) ∧
    deficit ρ (fun _ : Fin N → Bool => (1 : ℝ)) < 0 := by
  refine ⟨fun _ => by norm_num, ?_⟩
  unfold deficit expect
  simp_rw [noiseOp_const, show D 1 = (1 : ℝ) by norm_num [D], Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  rw [div_self h2N]
  have := D_gt_one (t := |ρ|) (by rwa [abs_abs])
  linarith

/-- Without `IsBounded`, the inequality fails even in the high-correlation regime `[9/10, 1)`:
`f = (10/9) x_0` on `N = 1` is balanced and has `deficit (9/10) f < 0`. -/
theorem deficit_unbounded_neg_high_rho :
    let f : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 10 / 9 else -10 / 9
    IsBalanced f ∧ deficit (9 / 10) f < 0 := by
  intro f
  have hfeq : f = fun y => (0 : ℝ) + (10 / 9) * (if y 0 then (1 : ℝ) else -1) := by
    funext y; dsimp [f]; split_ifs <;> ring
  refine ⟨?_, ?_⟩
  · have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => true, fun _ => false} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases hx : x 0 = true
      · left; funext i; fin_cases i; exact hx
      · right; funext i; fin_cases i; exact Bool.eq_false_iff.mpr hx
    rw [IsBalanced, huniv, Finset.sum_pair]
    · simp [f]; ring
    · intro h; have := congrFun h 0; simp at this
  · rw [hfeq]
    unfold deficit expect
    have hpt : ∀ x : Fin 1 → Bool,
        D (noiseOp (9 / 10) (fun y => (0 : ℝ) + (10 / 9) * (if y 0 then (1 : ℝ) else -1)) x) = 1 :=
          by
      intro x
      rw [noiseOp_affine, noiseOp_coord]
      cases x 0 <;> norm_num [D]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one]
    norm_num
    exact D_gt_one (by norm_num)

/-- At `ρ = 0`, every balanced function has `deficit 0 f = 0` (so `0 < |ρ|` is necessary for
uniqueness). -/
theorem deficit_zero_rho {N : ℕ} (f : (Fin N → Bool) → ℝ) (hf : IsBalanced f) :
    deficit 0 f = 0 := by
  have hT0 : ∀ x, noiseOp 0 f x = 0 := by
    intro x
    unfold noiseOp noiseKernel
    have hk : ∀ y : Fin N → Bool,
        (∏ i : Fin N, if x i = y i then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) = (1 / 2) ^ N := by
      intro y
      have : ∀ i : Fin N, (if x i = y i then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) = 1 / 2 := by
        intro i; split_ifs <;> norm_num
      simp_rw [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [IsBalanced] at hf
    simp_rw [hk, ← Finset.mul_sum, hf, mul_zero]
  unfold deficit expect
  simp_rw [hT0, abs_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  rw [mul_comm, mul_div_cancel_right₀ _ h2N, sub_self]

/-- Complete verification of all `N = 0` claims across `|ρ| ≤ 1`. -/
theorem dim_zero_all_cases (f : (Fin 0 → Bool) → ℝ) (hf : IsBalanced f) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    0 ≤ deficit ρ f ∧
    (deficit ρ f = 0 ↔ ρ = 0) ∧
    (0 < |ρ| → (deficit ρ f = 0 ↔ IsDictator f)) ∧
    (|ρ| = 1 → (deficit ρ f = 0 ↔ IsBoolean f)) := by
  have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
    intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact
      i.elim0
  have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
    intro x
    have h := hf
    rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
  have hdef : deficit ρ f = Real.sqrt 2 - D |ρ| := by
    unfold deficit expect
    rw [huniv Fin.elim0, Finset.sum_singleton]
    norm_num [noiseOp, h0, D]
  rw [hdef]
  have hle : D |ρ| ≤ Real.sqrt 2 := D_le_sqrt_two |ρ|
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · constructor
    · intro heq
      by_contra hne
      have hlt := D_lt_sqrt_two (t := |ρ|) (by rw [abs_abs]; exact abs_pos.mpr hne) (by rwa
        [abs_abs])
      linarith
    · rintro rfl; norm_num [D]
  · intro hpos
    have hlt := D_lt_sqrt_two (t := |ρ|) (by rwa [abs_abs]) (by rwa [abs_abs])
    exact ⟨fun heq => absurd heq (by linarith), fun ⟨i, _⟩ => i.elim0⟩
  · intro habs1
    have hlt := D_lt_sqrt_two (t := |ρ|) (by rw [abs_abs, habs1]; norm_num) (by rw [abs_abs, habs1])
    refine ⟨fun heq => absurd heq (by linarith), fun hB => ?_⟩
    rcases hB Fin.elim0 with h | h <;> rw [h0] at h <;> norm_num at h

/-! ## Sign Reflection, Arbitrary-Dimension Endpoint `|ρ| = 1`, and `N = 2` Parity Non-Dictator -/

/-- Antipodal map `-x` on the Boolean cube (`fun i => !x i`). -/
def flipCube {N : ℕ} (x : Fin N → Bool) : Fin N → Bool := fun i => !x i

theorem flipCube_involutive {N : ℕ} : Function.Involutive (@flipCube N) := by
  intro x; funext i; simp [flipCube]

/-- `(T_{-ρ} f)(x) = (T_ρ f)(-x)` for every `f`, `ρ`, and `x`. -/
theorem noiseOp_neg_rho {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) :
    noiseOp (-ρ) f x = noiseOp ρ f (flipCube x) := by
  unfold noiseOp noiseKernel flipCube
  congr 1; ext y; congr 1; congr 1; ext i
  cases x i <;> cases y i <;> simp <;> ring

/-- Sign symmetry `deficit (-ρ) f = deficit ρ f` for arbitrary `f` and `ρ`. -/
theorem deficit_neg_rho {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    deficit (-ρ) f = deficit ρ f := by
  unfold deficit expect
  rw [abs_neg]
  congr 1; congr 1
  simp_rw [noiseOp_neg_rho]
  exact Fintype.sum_bijective flipCube flipCube_involutive.bijective _ _ (fun _ => rfl)

/-- Standalone proof of `YuHalfEndpointOne` across all dimensions `N : ℕ`. -/
theorem endpoint_one_all_dims : YuHalfEndpointOne := by
  intro N f ρ _hbal hbd habs1
  have hT1 : ∀ x, noiseOp 1 f x = f x := by
    intro x
    unfold noiseOp
    rw [Finset.sum_eq_single x]
    · have hk1 : noiseKernel 1 x x = 1 := by
        unfold noiseKernel; apply Finset.prod_eq_one; intro i _; simp
      rw [hk1, one_mul]
    · intro y _ hyx
      have hne : ∃ i, x i ≠ y i := by
        by_contra hall
        exact hyx (funext fun i => Classical.not_not.mp fun (hni : y i ≠ x i) => hall ⟨i, hni.symm⟩)
      obtain ⟨i, hi⟩ := hne
      have hk0 : noiseKernel 1 x y = 0 := by
        unfold noiseKernel
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      rw [hk0, zero_mul]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hsum_eq : ∑ x, D (noiseOp ρ f x) = ∑ x, D (f x) := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs1 with rfl | rfl
    · simp_rw [hT1]
    · simp_rw [noiseOp_neg_rho (1 : ℝ), hT1]
      exact Fintype.sum_bijective flipCube flipCube_involutive.bijective _ _ (fun _ => rfl)
  have hdef_eq : deficit ρ f = (∑ x, (D (f x) - 1)) / 2 ^ N := by
    unfold deficit expect
    rw [habs1, hsum_eq, show D 1 = (1 : ℝ) by norm_num [D]]
    have hconst : ∑ _x : Fin N → Bool, (1 : ℝ) = 2 ^ N := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.sum_sub_distrib, hconst]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    field_simp
  rw [hdef_eq]
  have hterm_nn : ∀ x, 0 ≤ D (f x) - 1 := fun x => sub_nonneg.mpr (one_le_D (f x))
  have h2N_pos : (0 : ℝ) < 2 ^ N := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => hterm_nn x) h2N_pos.le, ?_⟩
  rw [div_eq_zero_iff, or_iff_left h2N_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hterm_nn x)]
  simp only [Finset.mem_univ, forall_true_left, sub_eq_zero]
  exact ⟨fun h x => (D_eq_one_iff (hbd x)).mp (h x),
    fun h x => (D_eq_one_iff (hbd x)).mpr (h x)⟩

/-- Explicit `N = 2` balanced Boolean non-dictator witness `f(x) = x_0 x_1` (parity on 2 bits). -/
def parity2 (x : Fin 2 → Bool) : ℝ := if x 0 = x 1 then 1 else -1

/-- `parity2` is balanced, Boolean, NOT a dictator, and satisfies `deficit ρ parity2 = D(ρ^2) -
D(|ρ|)`,
which is strictly positive on `0 < |ρ| < 1` and zero at `ρ = 0` and `|ρ| = 1`. -/
theorem deficit_parity2 :
    IsBalanced parity2 ∧
    IsBoolean parity2 ∧
    ¬ IsDictator parity2 ∧
    (∀ ρ : ℝ, deficit ρ parity2 = D (ρ ^ 2) - D |ρ|) ∧
    (∀ ρ : ℝ, 0 < |ρ| → |ρ| < 1 → 0 < deficit ρ parity2) ∧
    deficit 0 parity2 = 0 ∧
    deficit 1 parity2 = 0 ∧
    deficit (-1) parity2 = 0 := by
  have huniv2 : (Finset.univ : Finset (Fin 2 → Bool)) =
      {fun _ => true, fun _ => false, fun i => if i = 0 then true else false,
       fun i => if i = 0 then false else true} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases hx0 : x 0 <;> rcases hx1 : x 1
    · right; left; funext i; fin_cases i <;> assumption
    · right; right; right; funext i; fin_cases i <;> simp [hx0, hx1]
    · right; right; left; funext i; fin_cases i <;> simp [hx0, hx1]
    · left; funext i; fin_cases i <;> assumption
  have hne01 : (fun _ : Fin 2 => true) ≠ (fun _ => false) := fun h => by have := congrFun h 0; simp
    at this
  have hne02 : (fun _ : Fin 2 => true) ≠ (fun i => if i = 0 then true else false) :=
    fun h => by have := congrFun h 1; simp at this
  have hne03 : (fun _ : Fin 2 => true) ≠ (fun i => if i = 0 then false else true) :=
    fun h => by have := congrFun h 0; simp at this
  have hne12 : (fun _ : Fin 2 => false) ≠ (fun i => if i = 0 then true else false) :=
    fun h => by have := congrFun h 0; simp at this
  have hne13 : (fun _ : Fin 2 => false) ≠ (fun i => if i = 0 then false else true) :=
    fun h => by have := congrFun h 1; simp at this
  have hne23 : (fun i : Fin 2 => if i = 0 then true else false) ≠ (fun i => if i = 0 then false
    else true) :=
    fun h => by have := congrFun h 0; simp at this
  have hsum4 : ∀ g : (Fin 2 → Bool) → ℝ,
      ∑ x, g x = g (fun _ => true) + g (fun _ => false) +
        g (fun i => if i = 0 then true else false) + g (fun i => if i = 0 then false else true) :=
          by
    intro g
    rw [huniv2,
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
        ⟨hne01, hne02, hne03⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact
        ⟨hne12, hne13⟩),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hne23),
      Finset.sum_singleton]
    ring
  have hprod2 : ∀ h : Fin 2 → ℝ, ∏ i, h i = h 0 * h 1 := by
    intro h
    have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [hu, Finset.prod_pair (by decide)]
  have hT_par : ∀ (ρ : ℝ) (x : Fin 2 → Bool), noiseOp ρ parity2 x = ρ ^ 2 * parity2 x := by
    intro ρ x
    unfold noiseOp noiseKernel
    rw [hsum4]
    simp only [hprod2, parity2]
    rcases x 0 <;> rcases x 1 <;> simp <;> ring
  have hdef_par : ∀ ρ : ℝ, deficit ρ parity2 = D (ρ ^ 2) - D |ρ| := by
    intro ρ
    unfold deficit expect
    have hpt : ∀ x, D (noiseOp ρ parity2 x) = D (ρ ^ 2) := by
      intro x
      rw [hT_par]
      unfold parity2 D
      split_ifs <;> simp
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    norm_num
  refine ⟨?_, ?_, ?_, hdef_par, ?_, ?_, ?_, ?_⟩
  · rw [IsBalanced, hsum4]; norm_num [parity2]
  · intro x; unfold parity2; split_ifs <;> [left; right] <;> rfl
  · rintro ⟨i, hi | hi⟩
    · fin_cases i
      · have h1 := hi (fun _ => false); norm_num [parity2] at h1
      · have h1 := hi (fun _ => false); norm_num [parity2] at h1
    · fin_cases i
      · have h1 := hi (fun _ => true); norm_num [parity2] at h1
      · have h1 := hi (fun _ => true); norm_num [parity2] at h1
  · intro ρ hpos hlt1
    rw [hdef_par]
    have hsq_lt : ρ ^ 2 < |ρ| := by
      rw [← sq_abs]
      nlinarith [abs_pos.mp hpos]
    have hsq_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    have h1_r2 : 0 ≤ 1 - |ρ| ^ 2 := by rw [sq_abs]; nlinarith [abs_lt.mp hlt1]
    have h1_r4 : 1 - |ρ| ^ 2 < 1 - (ρ ^ 2) ^ 2 := by
      rw [sq_abs]
      have : (ρ ^ 2) ^ 2 < ρ ^ 2 := by nlinarith [sq_abs ρ]
      linarith
    have hD_lt : D |ρ| < D (ρ ^ 2) := by
      unfold D
      apply Real.sqrt_lt_sqrt
      · positivity
      · linarith [Real.sqrt_lt_sqrt h1_r2 h1_r4]
    linarith
  · rw [hdef_par]; norm_num [D]
  · rw [hdef_par]; norm_num [D]
  · rw [hdef_par]; norm_num [D]

end YuHalf.SpecSanity
