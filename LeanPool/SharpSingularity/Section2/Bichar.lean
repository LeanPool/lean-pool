/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Tactic

/-!
# Symmetric nondegenerate bicharacters and finite Fourier analysis

`W : Γ → Γ → ℂ` on a finite abelian group is a symmetric nondegenerate bicharacter of modulus
one. Then `k ↦ W(·,k)` identifies `Γ` with its dual, and we use the transform
`f̂(k) = ∑_x f(x) W(x,k)`. We record orthogonality, Parseval, the autocorrelation identity
and orthogonality of characters on a subgroup.
-/

@[expose] public section


namespace SharpSingularity

open Finset Complex

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- A symmetric nondegenerate bicharacter of modulus one. -/
structure IsBichar (W : Γ → Γ → ℂ) : Prop where
  norm_eq : ∀ a b, ‖W a b‖ = 1
  symm : ∀ a b, W a b = W b a
  add_left : ∀ a a' b, W (a + a') b = W a b * W a' b
  nondeg : ∀ a, (∀ b, W a b = 1) → a = 0

/-- The Fourier transform `f̂(k) = ∑_x f(x) W(x,k)`. -/
noncomputable def ft (W : Γ → Γ → ℂ) (f : Γ → ℂ) (k : Γ) : ℂ := ∑ x, f x * W x k

theorem bichar_sq_norm_ofReal (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

namespace IsBichar

variable {W : Γ → Γ → ℂ} (hW : IsBichar W)
include hW

omit [DecidableEq Γ] [Fintype Γ] in
theorem add_right (a b b' : Γ) : W a (b + b') = W a b * W a b' := by
  rw [hW.symm, hW.add_left, hW.symm b, hW.symm b']

omit [DecidableEq Γ] [Fintype Γ] in
theorem zero_left (b : Γ) : W 0 b = 1 := by
  have h0 : W 0 b ≠ 0 := by
    intro h
    have := hW.norm_eq 0 b
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have : W 0 b * W 0 b = W 0 b * 1 := by rw [mul_one, ← hW.add_left, add_zero]
  exact mul_left_cancel₀ h0 this

omit [DecidableEq Γ] [Fintype Γ] in
theorem zero_right (a : Γ) : W a 0 = 1 := by
  rw [hW.symm, hW.zero_left]

omit [DecidableEq Γ] [Fintype Γ] in
theorem mul_star_self (a b : Γ) : W a b * star (W a b) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hW.norm_eq]
  simp

omit [DecidableEq Γ] [Fintype Γ] in
theorem neg_left (a b : Γ) : W (-a) b = star (W a b) := by
  have h1 : W (-a) b * W a b = 1 := by rw [← hW.add_left, neg_add_cancel, hW.zero_left]
  calc W (-a) b = W (-a) b * (W a b * star (W a b)) := by rw [hW.mul_star_self, mul_one]
    _ = star (W a b) := by rw [← mul_assoc, h1, one_mul]

omit [DecidableEq Γ] [Fintype Γ] in
theorem neg_right (a b : Γ) : W a (-b) = star (W a b) := by
  rw [hW.symm, hW.neg_left, hW.symm]

omit [DecidableEq Γ] [Fintype Γ] in
theorem sub_left (a a' b : Γ) : W (a - a') b = W a b * star (W a' b) := by
  rw [sub_eq_add_neg, hW.add_left, hW.neg_left]

omit [DecidableEq Γ] [Fintype Γ] in
theorem sub_right (a b b' : Γ) : W a (b - b') = W a b * star (W a b') := by
  rw [hW.symm, hW.sub_left, hW.symm b, hW.symm b']

theorem sum_right (a : Γ) : ∑ b, W a b = if a = 0 then (Fintype.card Γ : ℂ) else 0 := by
  split_ifs with ha
  · subst ha
    simp [hW.zero_left]
  · obtain ⟨b0, hb0⟩ : ∃ b0, W a b0 ≠ 1 := by
      by_contra h
      push Not at h
      exact ha (hW.nondeg a h)
    set T := ∑ b, W a b with hTdef
    have hT : T = W a b0 * T := by
      have : ∑ b, W a (b + b0) = T :=
        Fintype.sum_equiv (Equiv.addRight b0) _ _ (fun b => rfl)
      conv_lhs => rw [← this]
      rw [mul_sum]
      exact sum_congr rfl fun b _ => by rw [hW.add_right, mul_comm]
    have h2 : T * (1 - W a b0) = 0 := by linear_combination hT
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h).symm hb0

theorem orth (a a' : Γ) :
    ∑ b, W a b * star (W a' b) = if a = a' then (Fintype.card Γ : ℂ) else 0 := by
  simp_rw [← hW.sub_left]
  rw [hW.sum_right]
  simp only [sub_eq_zero]

omit [DecidableEq Γ] [Fintype Γ] in
theorem norm_le_one (a b : Γ) : ‖W a b‖ ≤ 1 := (hW.norm_eq a b).le

omit [DecidableEq Γ] in
/-- The autocorrelation of `f̂` is the transform of `|f|²`. -/
theorem sum_star_ft_mul_ft_add (f : Γ → ℂ) (h : Γ) :
    ∑ b, star (ft W f b) * ft W f (b + h) =
      Fintype.card Γ * ∑ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) * W x h := by
  classical
  unfold ft
  calc ∑ b, star (∑ x, f x * W x b) * ∑ y, f y * W y (b + h)
      = ∑ x, ∑ y, star (f x) * f y * W y h * ∑ b, W y b * star (W x b) := by
        simp_rw [star_sum, star_mul', sum_mul, mul_sum, hW.add_right]
        conv_lhs => rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        conv_lhs => rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_congr rfl fun b _ => by ring
    _ = ∑ x, ∑ y, star (f x) * f y * W y h *
          (if y = x then (Fintype.card Γ : ℂ) else 0) := by
        simp_rw [hW.orth]
    _ = ∑ x, star (f x) * f x * W x h * (Fintype.card Γ : ℂ) := by
        refine sum_congr rfl fun x _ => ?_
        simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [bichar_sq_norm_ofReal]
        ring

omit [DecidableEq Γ] in
/-- Parseval. -/
theorem parseval (f : Γ → ℂ) :
    ∑ k, ‖ft W f k‖ ^ 2 = Fintype.card Γ * ∑ x, ‖f x‖ ^ 2 := by
  have h := hW.sum_star_ft_mul_ft_add f 0
  simp only [add_zero, hW.zero_right, mul_one, ← bichar_sq_norm_ofReal] at h
  exact_mod_cast h

omit [DecidableEq Γ] in
/-- The autocorrelation of `f` in terms of `|f̂|²`. -/
theorem sum_mul_star_shift (f : Γ → ℂ) (h : Γ) :
    ∑ x, f x * star (f (x + h)) =
      (Fintype.card Γ : ℂ)⁻¹ * ∑ k, ((‖ft W f k‖ ^ 2 : ℝ) : ℂ) * W h k := by
  classical
  have hM : (Fintype.card Γ : ℂ) ≠ 0 := by
    have : 0 < Fintype.card Γ := Fintype.card_pos
    exact_mod_cast this.ne'
  have key : ∑ k, ((‖ft W f k‖ ^ 2 : ℝ) : ℂ) * W h k =
      (Fintype.card Γ : ℂ) * ∑ x, f x * star (f (x + h)) := by
    unfold ft
    calc ∑ k, ((‖∑ x, f x * W x k‖ ^ 2 : ℝ) : ℂ) * W h k
        = ∑ k, (∑ x, f x * W x k) * star (∑ y, f y * W y k) * W h k := by
          refine sum_congr rfl fun k _ => ?_
          rw [bichar_sq_norm_ofReal, mul_comm (star _)]
      _ = ∑ x, ∑ y, f x * star (f y) * ∑ k, W (x + h) k * star (W y k) := by
          simp only [star_sum, star_mul', sum_mul, mul_sum, hW.add_left]
          conv_lhs => rw [sum_comm]
          conv_lhs => enter [2, x]; rw [sum_comm]
          conv_lhs => rw [sum_comm]
          exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun k _ => by
            ring
      _ = ∑ x, ∑ y, f x * star (f y) *
            (if x + h = y then (Fintype.card Γ : ℂ) else 0) := by
          simp_rw [hW.orth]
      _ = _ := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
          ring
  rw [key, ← mul_assoc, inv_mul_cancel₀ hM, one_mul]

omit [DecidableEq Γ] in
/-- Orthogonality of characters on a subgroup. -/
theorem sum_subgroup (S : AddSubgroup Γ) [DecidablePred (· ∈ S)] (x : Γ) :
    ∑ k ∈ univ.filter (· ∈ S), W x k =
      if ∀ k ∈ S, W x k = 1 then ((univ.filter (· ∈ S)).card : ℂ) else 0 := by
  split_ifs with h
  · rw [sum_congr rfl fun k hk => h k (mem_filter.mp hk).2]
    simp
  · push Not at h
    obtain ⟨k0, hk0, hne⟩ := h
    set T := ∑ k ∈ univ.filter (· ∈ S), W x k with hTdef
    have hT : T = W x k0 * T := by
      have : ∑ k ∈ univ.filter (· ∈ S), W x (k + k0) = T := by
        refine Finset.sum_nbij' (· + k0) (· - k0) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk ⊢
          exact S.add_mem hk hk0
        · intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk ⊢
          exact S.sub_mem hk hk0
        · intro k _
          simp
        · intro k _
          simp
        · intro k _
          rfl
      conv_lhs => rw [← this]
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by rw [hW.add_right, mul_comm]
    have h2 : T * (1 - W x k0) = 0 := by linear_combination hT
    rcases mul_eq_zero.mp h2 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h).symm hne

end IsBichar

end SharpSingularity
