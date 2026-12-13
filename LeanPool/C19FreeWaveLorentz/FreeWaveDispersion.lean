/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
d57b98dc2b62998b4b7b140c95c5940babd85f2a.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.C19FreeWaveLorentz.PacketBand
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Direction-independent fourth order and a uniform C19 angular bound -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open BigOperators

/-- For phases in the small band, the sixth-order cosine remainder has
a sign as well as a magnitude bound. -/
theorem centered_bond_quartic_bounds (x : ℝ) (hx : |x| ≤ 1) :
    x ^ 2 - x ^ 4 / 12 ≤ 2 * (1 - Real.cos x) ∧
      2 * (1 - Real.cos x) ≤ x ^ 2 - x ^ 4 / 12 + x ^ 6 / 360 := by
  by_cases hzero : x = 0
  · simp [hzero]
  have hne : (0 : ℝ) ≠ x := fun h => hzero h.symm
  have hdiff (i : ℕ) : iteratedDerivWithin i Real.cos (Set.uIcc 0 x) 0 =
      iteratedDeriv i Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      Real.contDiff_cos.contDiffAt Set.left_mem_uIcc
  have h₁ : iteratedDeriv 1 Real.cos 0 = 0 := by
    exact (by simp : iteratedDeriv 1 Real.cos 0 = 0)
  have h₂ : iteratedDeriv 2 Real.cos 0 = -1 := by
    simp
  have h₃ : iteratedDeriv 3 Real.cos 0 = 0 := by
    simp [show 3 = 2 * 1 + 1 by decide]
  have h₄ : iteratedDeriv 4 Real.cos 0 = 1 := by
    simp [show 4 = 2 * 2 by decide]
  have h₅ : iteratedDeriv 5 Real.cos 0 = 0 := by
    simp [show 5 = 2 * 2 + 1 by decide]
  have hpoly : taylorWithinEval Real.cos 5 (Set.uIcc 0 x) 0 x =
      1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    rw [taylor_within_apply]
    simp_rw [hdiff]
    norm_num [Finset.sum_range_succ, h₁, h₂, h₃, h₄, h₅]
    ring
  obtain ⟨y, hy, hrest⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 5) hne Real.contDiff_cos.contDiffOn
  have hylo : -1 ≤ y := (le_min (by norm_num) (abs_le.mp hx).1).trans hy.1.le
  have hyhi : y ≤ 1 := hy.2.le.trans (max_le (by norm_num) (abs_le.mp hx).2)
  have hcos : 0 ≤ Real.cos y :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have h₆ : iteratedDeriv 6 Real.cos y = -Real.cos y := by
    rw [show 6 = 2 * 3 by decide, Real.iteratedDeriv_even_cos]
    norm_num
  rw [hpoly, show 5 + 1 = 6 by decide, h₆] at hrest
  norm_num [Nat.factorial] at hrest
  constructor <;> nlinarith [mul_nonneg hcos (pow_nonneg (sq_nonneg x) 3),
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one y)) (pow_nonneg (sq_nonneg x) 3)]

private theorem c19_bond_square_le (k : LeanDirac.LatticeMomentum)
    (n : LeanDirac.C19Neighbor) :
    LeanDirac.c19PhaseAngle k n ^ 2 ≤ 2 * momentumNormSq k := by
  have hInt : (∑ j : Fin 3, LeanDirac.c19Coord j n ^ 2) ≤ (2 : ℤ) := by
    fin_cases n <;> decide
  have hReal : (∑ j : Fin 3, ((LeanDirac.c19Coord j n : ℤ) : ℝ) ^ 2) ≤ 2 := by
    exact_mod_cast hInt
  have hs : ∑ j : Fin 3, k j ^ 2 = momentumNormSq k := by
    simp [Fin.sum_univ_three, momentumNormSq]
  unfold LeanDirac.c19PhaseAngle
  calc
    _ ≤ (∑ j : Fin 3, ((LeanDirac.c19Coord j n : ℤ) : ℝ) ^ 2) *
        (∑ j : Fin 3, k j ^ 2) := by
      simpa only [mul_comm] using (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin 3 => k j) (fun j => (LeanDirac.c19Coord j n : ℝ)))
    _ ≤ _ := by
      rw [hs]
      exact mul_le_mul_of_nonneg_right hReal (by unfold momentumNormSq; positivity)

theorem transport_le_quadratic (k : LeanDirac.LatticeMomentum) :
    LeanDirac.c19TransportSymbol k ≤ 12 * momentumNormSq k := by
  change LeanDirac.c19TransportSymbol k ≤ LeanDirac.c19QuadraticSymbol k
  rw [LeanDirac.c19_quadratic_symbol_is_phase_square_sum]
  unfold LeanDirac.c19TransportSymbol
  simp_rw [LeanDirac.c19Character, LeanDirac.normSq_one_sub_exp_I]
  exact Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
    (by linarith [Real.one_sub_sq_div_two_le_cos (x := LeanDirac.c19PhaseAngle k n)])
    (LeanDirac.c19_weight_positive n).le

/-- The direction-dependent part begins at sixth order, uniformly over the
whole admissible cube. The two common leading terms are isotropic. -/
theorem transport_quartic_bounds (k : LeanDirac.LatticeMomentum)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ j, |k j| ≤ r) (hsmall : 2 * r ≤ 1) :
    12 * momentumNormSq k - momentumNormSq k ^ 2 ≤ LeanDirac.c19TransportSymbol k ∧
      LeanDirac.c19TransportSymbol k ≤
        12 * momentumNormSq k - momentumNormSq k ^ 2 + momentumNormSq k ^ 3 / 15 := by
  let p := LeanDirac.c19PhaseAngle k
  let w := LeanDirac.c19Weight
  let q := momentumNormSq k
  have hquad : (∑ n, w n * p n ^ 2) = 12 * q :=
    (LeanDirac.c19_quadratic_symbol_is_phase_square_sum k).symm
  have hquart : (∑ n, w n * p n ^ 4) = 12 * q ^ 2 := c19_fourth_moment k
  have hpoly : (∑ n, w n * (p n ^ 2 - p n ^ 4 / 12)) = 12 * q - q ^ 2 := by
    simp_rw [mul_sub, ← mul_div_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hquad, hquart]
    ring
  have hrest : (∑ n, w n * (p n ^ 6 / 360)) ≤ q ^ 3 / 15 := by
    calc
      _ ≤ ∑ n, w n * (p n ^ 4 * (2 * q / 360)) := by
        apply Finset.sum_le_sum
        intro n _
        apply mul_le_mul_of_nonneg_left _ (LeanDirac.c19_weight_positive n).le
        have h := mul_le_mul_of_nonneg_left (c19_bond_square_le k n)
          (pow_nonneg (sq_nonneg (p n)) 2)
        nlinarith only [h]
      _ = _ := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, hquart]
        ring
  have hbond (n : LeanDirac.C19Neighbor) :=
    centered_bond_quartic_bounds (p n)
      ((LeanDirac.c19_phase_angle_abs_le_two_mul k r hr hk n).trans hsmall)
  have hs : LeanDirac.c19TransportSymbol k = ∑ n, w n * (2 * (1 - Real.cos (p n))) := by
    simp [LeanDirac.c19TransportSymbol, LeanDirac.c19Character,
      LeanDirac.normSq_one_sub_exp_I, w, p]
  rw [hs]
  constructor
  · rw [← hpoly]
    exact Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left (hbond n).1 (LeanDirac.c19_weight_positive n).le
  · calc
      _ ≤ ∑ n, w n * ((p n ^ 2 - p n ^ 4 / 12) + p n ^ 6 / 360) :=
        Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_left (hbond n).2 (LeanDirac.c19_weight_positive n).le
      _ ≤ _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, hpoly]
        exact add_le_add le_rfl hrest

theorem transport_equal_wavelength_bound (k k' : LeanDirac.LatticeMomentum)
    (r : ℝ) (hr : 0 ≤ r) (hk : ∀ j, |k j| ≤ r) (hk' : ∀ j, |k' j| ≤ r)
    (hsmall : 2 * r ≤ 1) (hequal : momentumNormSq k = momentumNormSq k') :
    |LeanDirac.c19TransportSymbol k - LeanDirac.c19TransportSymbol k'| ≤
      momentumNormSq k ^ 3 / 15 := by
  have h := transport_quartic_bounds k r hr hk hsmall
  have h' := transport_quartic_bounds k' r hr hk' hsmall
  rw [← hequal] at h'
  exact abs_le.mpr ⟨by linarith [h.1, h'.2], by linarith [h.2, h'.1]⟩

private theorem low_phase_square_difference (x y : ℝ)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    (25 / 36 : ℝ) * |x ^ 2 - y ^ 2| ≤ |2 * (Real.cos y - Real.cos x)| := by
  wlog h : y ≤ x generalizing x y
  · simpa only [abs_sub_comm (y ^ 2) (x ^ 2),
      show 2 * (Real.cos x - Real.cos y) = -(2 * (Real.cos y - Real.cos x)) by ring, abs_neg]
      using this y x hy hx (le_of_not_ge h)
  let a := (x + y) / 2
  let b := (x - y) / 2
  have hlo (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) : 5 * u / 6 ≤ Real.sin u := by
    have hp := pow_le_pow_left₀ hu hu' 2
    have hh := mul_le_mul_of_nonneg_left hp hu
    nlinarith only [Real.sin_ge_sub_cube hu, hh]
  have ha : 0 ≤ a := by dsimp [a]; linarith [hx.1,hy.1]
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hsa := hlo a ha (by dsimp [a]; linarith [hx.2,hy.2])
  have hsb := hlo b hb (by dsimp [b]; linarith [hx.2,hy.1])
  have hprod := mul_le_mul hsa hsb (by positivity : 0 ≤ 5 * b / 6)
    (hsa.trans' (by positivity))
  have hcos : 2 * (Real.cos y - Real.cos x) = 4 * Real.sin a * Real.sin b := by
    conv_lhs =>
      rw [show y = a - b by dsimp [a,b]; ring, show x = a + b by dsimp [a,b]; ring]
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hs : 0 ≤ x ^ 2 - y ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hy.1 h 2)
  rw [abs_of_nonneg hs, hcos, abs_of_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) ((by positivity : 0 ≤ 5 * a / 6).trans hsa))
      ((by positivity : 0 ≤ 5 * b / 6).trans hsb))]
  dsimp [a,b] at hprod
  nlinarith only [hprod]

/-- The all-direction sixth-order bound holds for squared centered frequencies of two
equal-wavelength modes on the same branch. Both phases lie in `[0, 1]` and satisfy
the centered dispersion law at a common positive time step. -/
theorem centered_equal_wavelength_bound (branch : PropagatingBranch)
    (k k' : LeanDirac.LatticeMomentum) (r dt θ θ' : ℝ)
    (hr : 0 ≤ r) (hk : ∀ j, |k j| ≤ r) (hk' : ∀ j, |k' j| ≤ r)
    (hsmall : 2 * r ≤ 1) (hequal : momentumNormSq k = momentumNormSq k')
    (hdt : 0 < dt) (hθ : θ ∈ Set.Icc 0 1) (hθ' : θ' ∈ Set.Icc 0 1)
    (hlaw : 2 * (1 - Real.cos θ) = dt ^ 2 * branchNativeSq branch k)
    (hlaw' : 2 * (1 - Real.cos θ') = dt ^ 2 * branchNativeSq branch k') :
    |(θ / dt) ^ 2 - (θ' / dt) ^ 2| ≤ (12 / 125 : ℝ) * momentumNormSq k ^ 3 := by
  have hd : 0 < dt ^ 2 := sq_pos_of_pos hdt
  have he : 2 * (Real.cos θ' - Real.cos θ) =
      dt ^ 2 * (LeanDirac.c19TransportSymbol k - LeanDirac.c19TransportSymbol k') := by
    unfold branchNativeSq at hlaw hlaw'
    linear_combination hlaw - hlaw'
  have h := low_phase_square_difference θ θ' hθ hθ'
  rw [he, abs_mul, abs_of_nonneg hd.le] at h
  have hle := transport_equal_wavelength_bound k k' r hr hk hk' hsmall hequal
  have hmult := mul_le_mul_of_nonneg_left hle hd.le
  rw [div_pow, div_pow, ← sub_div, abs_div, abs_of_nonneg hd.le]
  apply (div_le_iff₀ hd).2
  linarith only [h,hmult]

end
end LeanLorentz
