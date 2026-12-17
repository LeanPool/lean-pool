/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.ShortReturn

/-! # Disjoint core-splicing estimate for actual open-register pulses -/

@[expose] public section

namespace C200.Entropy.Pulse
open Polynomial

private theorem phase_sub (p q : Polynomial ℤ) (n : ℕ) :
    phase (p - q).coeff n = phase p.coeff n - phase q.coeff n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [phase]
  | one => simp [phase, sub_div]
  | more k h₀ h₁ =>
    change (((p - q).coeff (k + 1) : ℝ) + phase (p - q).coeff (k + 1) - 2 * phase (p - q).coeff k)
      / 2 =
      ((p.coeff (k + 1) : ℝ) + phase p.coeff (k + 1) - 2 * phase p.coeff k) / 2 -
      ((q.coeff (k + 1) : ℝ) + phase q.coeff (k + 1) - 2 * phase q.coeff k) / 2
    rw [coeff_sub, Int.cast_sub, h₀, h₁]
    ring

private theorem shift_once (p : Polynomial ℤ) (j : ℕ) :
    phase (X * p).coeff (j + 1) = phase p.coeff j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [phase]
  | one => simp [phase, coeff_X_mul]
  | more k h₀ h₁ =>
    simp only [phase.eq_3 (X * p).coeff (k + 1), phase.eq_3 p.coeff k,
      coeff_X_mul p (k + 1), h₀, h₁]

/-- Delaying the forcing by r gives a zero-padded shift of the exact real response. -/
theorem shift_phase (p : Polynomial ℤ) (r j : ℕ) :
    phase (X ^ r * p).coeff j = phase p.coeff (j - r) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    have h : X ^ (r + 1) * p = X * (X ^ r * p) := by rw [pow_succ]; ring
    rw [h]
    cases j with
    | zero => simp [phase]
    | succ j => rw [shift_once, ih, Nat.succ_sub_succ]

/-- The cancellation polynomial produces the actual difference of the original pulse
and its delayed copy. The index j-r truncates at zero, which is precisely the open boundary. -/
theorem improved_phase (p : Polynomial ℤ) (r j : ℕ) :
    phase (improve r p).coeff j = phase p.coeff j - phase p.coeff (j - r) := by
  rw [improve, sub_mul, one_mul, phase_sub, shift_phase]

/-- Distance of a real phase to the nearest integer. -/
noncomputable def torDist (x : ℝ) : ℝ := |x - round x|

private theorem torDist_le_abs (x : ℝ) : torDist x ≤ |x| := by
  simpa [torDist] using (round_le x (0 : ℤ))

private theorem disturbed (x y : ℝ) : torDist (x - y) ^ 2 ≤ torDist y ^ 2 + |x| := by
  have ha : 0 ≤ torDist (x - y) := abs_nonneg _
  have hb : 0 ≤ torDist y := abs_nonneg _
  have ha' : torDist (x - y) ≤ 1 / 2 := abs_sub_round _
  have hb' : torDist y ≤ 1 / 2 := abs_sub_round _
  have h : torDist (x - y) ≤ |x| + torDist y := by
    calc
      torDist (x - y) ≤ |(x - y) - (-(round y) : ℤ)| := round_le _ _
      _ = |x - (y - (round y : ℝ))| := by push_cast; congr 1; ring
      _ ≤ _ := abs_sub _ _
  by_cases hd : torDist (x - y) ≤ torDist y
  · nlinarith [sq_le_sq' (by linarith : -(torDist y) ≤ torDist (x - y)) hd, abs_nonneg x]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ torDist (x - y) - torDist y)
        (by linarith : 0 ≤ 1 - torDist (x - y) - torDist y)]

/-- Core energy of the first L sites (not the squared size of the forcing coefficients). -/
noncomputable def coreEnergy (p : Polynomial ℤ) (L : ℕ) : ℝ :=
  ∑ j ∈ Finset.range L, torDist (phase p.coeff (j + 1)) ^ 2

/-- The initial energy is at most one quarter per site. -/
theorem energy_cap (p : Polynomial ℤ) (L : ℕ) : coreEnergy p L ≤ (L : ℝ) / 4 := by
  unfold coreEnergy
  calc
    _ ≤ ∑ _j ∈ Finset.range L, (1 / 4 : ℝ) := by
      apply Finset.sum_le_sum; intro j _
      have h := abs_sub_round (phase p.coeff (j + 1))
      have h' : 0 ≤ torDist (phase p.coeff (j + 1)) := abs_nonneg _
      change torDist (phase p.coeff (j + 1)) ≤ 1 / 2 at h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 / 2 + torDist (phase p.coeff (j + 1))
        by linarith)]
    _ = _ := by simp; ring

/-- Full core-splicing estimate, including the gap and perturbation from the
nonzero old tail. The hypotheses can use the explicit polynomial-tail bound. -/
theorem splice_budget (p : Polynomial ℤ) (L gap : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (tail : ∀ j ≥ L, |phase p.coeff (j + 1)| ≤ B) :
    coreEnergy (improve (L + gap) p) ((L + gap) + L) ≤
      2 * coreEnergy p L + (gap : ℝ) * B ^ 2 + (L : ℝ) * B := by
  let r := L + gap
  let s := fun j => torDist (phase p.coeff (j + 1)) ^ 2
  let a := fun j => torDist (phase (improve r p).coeff (j + 1)) ^ 2
  have before : ∀ j < r, a j = s j := by
    intro j hj; dsimp [a, s]; rw [improved_phase, Nat.sub_eq_zero_of_le (by omega)]; simp [phase]
  have middle (j : ℕ) : s (L + j) ≤ B ^ 2 := by
    have h := (torDist_le_abs _).trans (tail (L + j) (by omega))
    exact sq_le_sq' ((neg_nonpos.mpr hB).trans (abs_nonneg _)) h
  have second (j : ℕ) : a (r + j) ≤ s j + B := by
    dsimp [a, s]; rw [improved_phase, show r + j + 1 - r = j + 1 by omega]
    exact (disturbed _ _).trans (add_le_add_right (tail (r + j) (by dsimp [r]; omega)) _)
  have firstSum : ∑ j ∈ Finset.range r, a j = ∑ j ∈ Finset.range r, s j :=
    Finset.sum_congr rfl (fun j hj => before j (Finset.mem_range.mp hj))
  have midSum := Finset.sum_le_sum (s := Finset.range gap) (fun j _ => middle j)
  have secSum := Finset.sum_le_sum (s := Finset.range L) (fun j _ => second j)
  change (∑ j ∈ Finset.range (r + L), a j) ≤ 2 * (∑ j ∈ Finset.range L, s j) + _ + _
  rw [Finset.sum_range_add, firstSum]
  rw [show r = L + gap by rfl, Finset.sum_range_add]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_add_distrib] at midSum secSum
  dsimp [r] at secSum
  linarith

end C200.Entropy.Pulse
