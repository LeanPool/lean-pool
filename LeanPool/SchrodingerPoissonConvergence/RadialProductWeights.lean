/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.RadialWeightedLines

/-! # Product and Laplacian bounds for stationary Cartesian profiles -/

@[expose] public section

namespace C19SchrodingerPoisson

open Finset Set C19Core.CoarseGraining
open scoped ContDiff
noncomputable section

namespace RadialWeight

theorem weaker {F : ℝ → ℝ} {p q : ℕ} {C : ℝ}
    (h : RadialWeight F p C) (hpq : q ≤ p) : RadialWeight F q C := by
  intro s hs
  have hPow := pow_le_pow_right₀ (le_add_of_nonneg_right (Real.sqrt_nonneg s) : 1 ≤ 1 + Real.sqrt
    s) hpq
  exact (mul_le_mul_of_nonneg_left hPow (abs_nonneg _)).trans (h s hs)

theorem larger {F : ℝ → ℝ} {p : ℕ} {C D : ℝ}
    (h : RadialWeight F p C) (hCD : C ≤ D) : RadialWeight F p D :=
  fun s hs => (h s hs).trans hCD

theorem timesConst {F : ℝ → ℝ} {p : ℕ} {C : ℝ}
    (h : RadialWeight F p C) (c : ℝ) : RadialWeight (fun s => c * F s) p (|c| * C) := by
  intro s hs
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h s hs) (abs_nonneg _)

end RadialWeight

theorem scalar_jet_continuous (F : ℝ → ℝ) (hF : ∀ s ≥ 0, ContDiffAt ℝ ∞ F s)
    (j : ℕ) : ContinuousOn (iteratedDeriv j F) (Ici 0) := by
  induction j generalizing F with
  | zero =>
    rw [iteratedDeriv_zero]
    exact fun s hs => (hF s hs).continuousAt.continuousWithinAt
  | succ j ih =>
    rw [iteratedDeriv_succ']
    exact ih (deriv F) (fun s hs => (hF s hs).derivWithin (by simp))

theorem product_radial_jets (F G : ℝ → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ s ≥ 0, ContDiffAt ℝ ∞ F s) (hG : ∀ s ≥ 0, ContDiffAt ℝ ∞ G s)
    (hFa : ∀ j ≤ 4, RadialWeight (iteratedDeriv j F) 0 A)
    (hGb : ∀ j ≤ 4, RadialWeight (iteratedDeriv j G) 7 B) :
    ∀ j ≤ 4, RadialWeight (iteratedDeriv j (fun s => F s * G s)) 7 (16 * A * B) := by
  intro j hj s hs
  let w := (1 + Real.sqrt s) ^ 7
  have hw : 0 ≤ w := by positivity
  change |iteratedDeriv j (F * G) s| * w ≤ _
  rw [iteratedDeriv_mul ((hF s hs).of_le (by simp)) ((hG s hs).of_le (by simp))]
  calc
    _ ≤ (∑ i ∈ range (j + 1),
        |(j.choose i : ℝ) * iteratedDeriv i F s * iteratedDeriv (j - i) G s|) * w :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hw
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (A * B) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hiF := hFa i (hij.trans hj) s hs
      have hiG := hGb (j - i) ((Nat.sub_le j i).trans hj) s hs
      rw [pow_zero, mul_one] at hiF
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hProd := mul_le_mul hiF hiG (mul_nonneg (abs_nonneg _) hw) hA
      have h := mul_le_mul_of_nonneg_left hProd (show 0 ≤ (j.choose i : ℝ) from Nat.cast_nonneg _)
      convert h using 1
      ring
    _ = (2 : ℝ) ^ j * (A * B) := by rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
      Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj) (mul_nonneg hA hB)
      nlinarith only [h]

private theorem coord_le_sqrt_radius (x : MacroPoint) (j : Fin 3) :
    |x j| ≤ Real.sqrt (radiusSq x) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun k => (x k) ^ 2) (fun k _ => sq_nonneg (x k)) (mem_univ j)

/-- A weighted squared-radius jet yields the same physical decay on the
    Cartesian amplitude without any exceptional positive-radius cell. -/
theorem radial_cartesian_weighted_value (U : ℝ → ℝ) (p : ℕ) (C : ℝ)
    (_hC : 0 ≤ C) (h : RadialWeight U p C) (x : MacroPoint) :
    |radialCartesian U x| ≤ (4 ^ p * C) / (1 + macroTaxicab x) ^ p := by
  let s := radiusSq x
  let R := 1 + Real.sqrt s
  let X := 1 + macroTaxicab x
  have hs := radius_sq_nonnegative x
  have hX : 0 < X := add_pos_of_pos_of_nonneg (by norm_num)
    (sum_nonneg (fun j _ => abs_nonneg (x j)))
  have hSum := sum_le_sum (s := (univ : Finset (Fin 3))) (fun j _ => coord_le_sqrt_radius x j)
  norm_num [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  have hXR : X ≤ 4 * R := by
    dsimp only [X, macroTaxicab, R, s]
    linarith only [hSum, Real.sqrt_nonneg (radiusSq x)]
  apply (le_div_iff₀ (pow_pos hX _)).2
  change |U s| * X ^ p ≤ _
  calc
    _ ≤ |U s| * (4 * R) ^ p := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hX.le hXR _) (abs_nonneg _)
    _ = 4 ^ p * (|U s| * R ^ p) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h _ hs) (by positivity)

theorem radial_cartesian_weighted_laplacian (U : ℝ → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hU : ∀ s ≥ 0, ContDiffAt ℝ ∞ U s)
    (h₁ : RadialWeight (deriv U) 3 C)
    (h₂ : RadialWeight (deriv (deriv U)) 5 C) (x : MacroPoint) :
    |continuumLap (radialCartesian U) x| ≤ (640 * C) / (1 + macroTaxicab x) ^ 3 := by
  let s := radiusSq x
  let R := 1 + Real.sqrt s
  have hs := radius_sq_nonnegative x
  have hR : 0 ≤ R := by positivity
  have hsR : s ≤ R ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg s) (show Real.sqrt s ≤ R by dsimp [R]; linarith) 2
    rwa [Real.sq_sqrt hs] at h
  let G := fun s : ℝ => 4 * s * deriv (deriv U) s + 6 * deriv U s
  have hG : RadialWeight G 3 (10 * C) := by
    intro t ht
    let r := 1 + Real.sqrt t
    have hr : 0 ≤ r := by positivity
    have htR : t ≤ r ^ 2 := by
      have hRoot : Real.sqrt t ≤ r := by
        dsimp only [r]
        linarith
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg t) hRoot 2
      rwa [Real.sq_sqrt ht] at h
    change |4 * t * deriv (deriv U) t + 6 * deriv U t| * r ^ 3 ≤ _
    have h := mul_le_mul_of_nonneg_right (abs_add_le (4 * t * deriv (deriv U) t) (6 * deriv U t))
      (pow_nonneg hr 3)
    calc
      _ ≤ (|4 * t * deriv (deriv U) t| + |6 * deriv U t|) * r ^ 3 := h
      _ ≤ 4 * (|deriv (deriv U) t| * r ^ 5) + 6 * (|deriv U t| * r ^ 3) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg ht]
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htR
          (abs_nonneg (deriv (deriv U) t))) (pow_nonneg hr 3)]
      _ ≤ 10 * C := by linarith only [h₁ t ht, h₂ t ht]
  rw [radial_cartesian_laplacian U hU x]
  change |radialCartesian G x| ≤ _
  have h := radial_cartesian_weighted_value G 3 (10 * C) (by positivity) hG x
  convert h using 1
  ring

end
end C19SchrodingerPoisson
