/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Cutoff
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.BigOperators.Group.Finset.Interval

/-!
# Formal multiplication and localization (PROOF.md, 6.1 and 6.2)

Rajchman's theorem: if `∑ |n| |φ̂(n)| < ∞`, the `N`-th partial sum of `φ • S` minus `φ` times that
of `S` tends to `0` at every point (6.1). With a cut-off it follows that the partial sums of a
pseudofunction tend to `0` at every point outside a closed set in which it is supported (6.2). This
links supports with the convergence of trigonometric series.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- Shifting a symmetric interval by one changes two terms of the sum. -/
theorem rajchman_shift_aux (G : ℤ → ℂ) (N : ℕ) (k : ℤ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, G (n - (k + 1)) =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, G (n - k) + (G (-N - 1 - k) - G (N - k)) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    rw [show (0 : ℤ) - (k + 1) = 0 - 1 - k by ring]; ring
  | succ N ih =>
    rw [Nat.cast_add, Nat.cast_one, Finset.sum_Icc_succ_eq_add_endpoints,
      Finset.sum_Icc_succ_eq_add_endpoints, ih, show (N : ℤ) + 1 - (k + 1) = N - k by ring,
      show -((N : ℤ) + 1) - (k + 1) = -(N + 1) - 1 - k by ring,
      show -((N : ℤ) + 1) - k = -N - 1 - k by ring]
    ring

/-- A shift by `k` changes at most `2 |k|` terms of a symmetric partial sum, so it changes the sum
by at most `2 |k| B` if all terms are at most `B`. -/
theorem rajchman_bound_aux (G : ℤ → ℂ) (B : ℝ) (hG : ∀ m, ‖G m‖ ≤ B) (N : ℕ) (k : ℤ) :
    ‖∑ n ∈ Finset.Icc (-(N : ℤ)) N, G (n - k) - ∑ n ∈ Finset.Icc (-(N : ℤ)) N, G n‖ ≤
      2 * |(k : ℝ)| * B := by
  have hd (a b : ℤ) : ‖G a - G b‖ ≤ 2 * B :=
    (norm_sub_le _ _).trans (by linarith [hG a, hG b])
  have hi (i : ℕ) : |(((i : ℤ) + 1 : ℤ) : ℝ)| = |((i : ℤ) : ℝ)| + 1 := by
    rw [Int.cast_add, Int.cast_one, Int.cast_natCast, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
  induction k with
  | zero => simp
  | succ i ih =>
    rw [rajchman_shift_aux, add_sub_right_comm, hi]
    exact (norm_add_le _ _).trans ((add_le_add ih (hd _ _)).trans_eq (by ring))
  | pred i ih =>
    have h := rajchman_shift_aux G N (-i - 1)
    rw [sub_add_cancel] at h
    rw [← sub_eq_of_eq_add h, sub_right_comm, ← neg_add' (i : ℤ) 1, Int.cast_neg, abs_neg, hi]
    rw [Int.cast_neg, abs_neg] at ih
    exact (norm_sub_le _ _).trans ((add_le_add ih (hd _ _)).trans_eq (by ring))

/-- If the terms tend to `0`, so does the change of symmetric partial sums under a fixed shift. -/
theorem rajchman_tendsto_aux (G : ℤ → ℂ) (hG : Tendsto G cofinite (𝓝 0)) (k : ℤ) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, G (n - k) -
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, G n) atTop (𝓝 0) := by
  have hd (l : ℤ) : Tendsto (fun N : ℕ => G (-N - 1 - l) - G (N - l)) atTop (𝓝 0) := by
    have h1 : Function.Injective fun N : ℕ => (-N - 1 - l : ℤ) := fun a b h => by grind
    have h2 : Function.Injective fun N : ℕ => (N - l : ℤ) := fun a b h => by grind
    rw [← Nat.cofinite_eq_atTop]
    simpa only [sub_zero, Function.comp_def] using
      (hG.comp h1.tendsto_cofinite).sub (hG.comp h2.tendsto_cofinite)
  induction k with
  | zero => simp
  | succ i ih =>
    have h0 := ih.add (hd i)
    rw [add_zero] at h0
    refine h0.congr fun N => ?_
    rw [rajchman_shift_aux]; ring
  | pred i ih =>
    have h0 := ih.sub (hd (-i - 1))
    rw [sub_zero] at h0
    refine h0.congr fun N => ?_
    have h := rajchman_shift_aux G N (-i - 1)
    rw [sub_add_cancel] at h
    rw [h]; ring

/-- The difference in (6.1) is a series over the frequencies of `φ`. -/
theorem rajchman_hasSum_aux (φ : Wiener) (S : PF) (x : 𝕋) (N : ℕ) :
    HasSum (fun k : ℤ => coeff φ k * AddCircle.fourier k x *
        (∑ n ∈ Finset.Icc (-(N : ℤ)) N, S (n - k) * AddCircle.fourier (n - k) x -
          ∑ n ∈ Finset.Icc (-(N : ℤ)) N, S n * AddCircle.fourier n x))
      (partialSum (φ • S : PF) N x - ev φ x * partialSum S N x) := by
  have h1 : HasSum (fun k : ℤ => ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
      coeff φ k * S (n - k) * AddCircle.fourier n x) (partialSum (φ • S : PF) N x) := by
    rw [partialSum_apply]
    exact hasSum_sum fun n _ => (hasSum_smul_apply φ S n).mul_right _
  convert h1.sub ((hasSum_ev φ x).mul_right (partialSum S N x)) using 1
  funext k
  rw [partialSum_apply, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have e : (AddCircle.fourier n x : ℂ) = AddCircle.fourier k x * AddCircle.fourier (n - k) x := by
    rw [← AddCircle.fourier_add, add_sub_cancel]
  rw [e]; ring

/-- (6.1) Rajchman's theorem on formal multiplication: if `∑ |n| |φ̂(n)| < ∞`, the partial sums of
`φ • S` minus `φ(x)` times the partial sums of `S` tend to `0` at every point `x`. -/
theorem rajchman (φ : Wiener) (hφ : Summable fun n : ℤ => |(n : ℝ)| * ‖coeff φ n‖) (S : PF)
    (x : 𝕋) :
    Tendsto (fun N : ℕ => partialSum (φ • S : PF) N x - ev φ x * partialSum S N x) atTop (𝓝 0) := by
  have hn (m : ℤ) : ‖S m * AddCircle.fourier m x‖ = ‖S m‖ := by
    rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
  have hS : Tendsto (fun m : ℤ => S m * AddCircle.fourier m x) cofinite (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [hn, norm_zero] using (tendsto_cofinite S).norm
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (N : ℕ) (k : ℤ) => coeff φ k * AddCircle.fourier k x *
      (∑ n ∈ Finset.Icc (-(N : ℤ)) N, S (n - k) * AddCircle.fourier (n - k) x -
        ∑ n ∈ Finset.Icc (-(N : ℤ)) N, S n * AddCircle.fourier n x)) (g := fun _ => 0)
    (hφ.mul_left (2 * ‖S‖)) (fun k => ?_) (Eventually.of_forall fun N k => ?_)
  · rw [tsum_zero] at h
    exact h.congr fun N => (rajchman_hasSum_aux φ S x N).tsum_eq
  · simpa only [mul_zero] using (rajchman_tendsto_aux _ hS k).const_mul
      (coeff φ k * AddCircle.fourier k x)
  · rw [norm_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
    calc _ ≤ ‖coeff φ k‖ * (2 * |(k : ℝ)| * ‖S‖) :=
          mul_le_mul_of_nonneg_left (rajchman_bound_aux (fun m => S m * AddCircle.fourier m x) ‖S‖
            (fun m => (hn m).trans_le (norm_apply_le S m)) N k) (norm_nonneg _)
      _ = _ := by ring

/-- (6.2) Localization: if `T` is supported in the closed set `F`, its partial sums tend to `0` at
every point outside `F`. -/
theorem tendsto_partialSum_of_suppIn (T : PF) (F : Set 𝕋) (hF : IsClosed F) (hT : SuppIn T F)
    (x : 𝕋) (hx : x ∉ F) : Tendsto (fun N : ℕ => partialSum T N x) atTop (𝓝 0) := by
  obtain ⟨φ, h1, h2, h3, -⟩ := exists_cutoff F {x}ᶜ hF isOpen_compl_singleton
    (subset_compl_singleton_iff.mpr hx)
  have h := rajchman φ h1 T x
  rw [hT.smul_eq_self φ h2, h3 x (by simp)] at h
  simpa only [zero_mul, sub_zero] using h

end Uniq
