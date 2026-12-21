/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.GaussianLaw

/-! # Pairing the two dominant sites of a discrete Gaussian, uniformly even near the half gate -/

@[expose] public section

namespace C200.Entropy.Pulse
noncomputable section
open Real Complex

/-- Unnormalized Fourier contribution of the integer k to the true shifted Gaussian. -/
def gTerm (a u t : ℝ) (k : ℤ) : ℂ :=
  (gWeight a u k : ℂ) * circlePhase (t * (k : ℝ))
/-- Laurent sum before multiplication by the positive partition normalization. -/
def gSum (a u t : ℝ) : ℂ :=
  ∑' k : ℤ, gTerm a u t k
/-- Ratio of the first two tilted Fourier coefficients. -/
def tilt (a u t : ℝ) : ℂ :=
  (Real.exp (-a * (1 - 2 * u)) : ℂ) * circlePhase t

theorem gTerm_norm (a u t : ℝ) (k : ℤ) : ‖gTerm a u t k‖ = gWeight a u k := by
  simp [gTerm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < gWeight a u k from Real.exp_pos _)]

theorem gSum_has {a : ℝ} (pa : 0 < a) (u t : ℝ) : HasSum (gTerm a u t) (gSum a u t) :=
  by
  apply Summable.hasSum; apply Summable.of_norm_bounded (gaussian_weight_sum pa u)
  intro k; exact (gTerm_norm ..).le

/-- Pair j and −j−1 after reflection so that j=0 contains the two dominant sites. -/
def gPair (a u t : ℝ) (j : ℕ) : ℂ :=
  gTerm a u t (-j) + gTerm a u t (j + 1)

theorem gPair_has {a : ℝ} (pa : 0 < a) (u t : ℝ) : HasSum (gPair a u t) (gSum a u t) :=
  by
  have h := (Equiv.neg ℤ).hasSum_iff.mpr (gSum_has pa u t)
  unfold gPair; simpa [Function.comp_def] using h.nat_add_neg_add_one

private theorem circle_nat (t : ℝ) (k : ℕ) : circlePhase (t * (k : ℝ)) = circlePhase t ^ k :=
  by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, mul_add, mul_one, circle_add, ih, pow_succ]

/-- Exact two-site factor; the nearly cancelling boundary factor is shared by every pair,
rather than lost in a triangle inequality at t=1/2. -/
theorem gPair_factor (a u t : ℝ) (j : ℕ) :
    gPair a u t j = gTerm a u t (-j) * (1 + tilt a u t ^ (2 * j + 1)) :=
  by
  have hw :
    gWeight a u ((j : ℤ) + 1) =
      gWeight a u (-(j : ℤ)) * Real.exp (-a * (1 - 2 * u)) ^ (2 * j + 1) :=
    by unfold gWeight; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have ph :
    circlePhase (t * ((j : ℤ) + 1 : ℤ)) =
      circlePhase (t * ((-(j : ℤ) : ℤ) : ℝ)) * circlePhase t ^ (2 * j + 1) :=
    by rw [← circle_nat, ← circle_add]; congr 1; push_cast; ring
  unfold gPair
  rw [mul_add, mul_one]; congr 1
  unfold gTerm tilt
  rw [hw, ph, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow]; ring

private theorem one_sub_pow (b : ℂ) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖1 - b ^ n‖ ≤ (n : ℝ) * ‖1 - b‖ := by
  induction n with
  | zero => simp
  | succ n
    ih =>
    have I : 1 - b ^ (n + 1) = (1 - b ^ n) + b ^ n * (1 - b) := by rw [pow_succ]; ring
    rw [I, Nat.cast_succ, add_mul, one_mul]
    apply (norm_add_le ..).trans (add_le_add ih ?_)
    rw [norm_mul, norm_pow]
    simpa using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg b) hb (n := n))
        (norm_nonneg (1 - b))

theorem odd_factor_norm (z : ℂ) (hz : ‖z‖ ≤ 1) (j : ℕ) :
    ‖1 + z ^ (2 * j + 1)‖ ≤ (2 * j + 1 : ℕ) * ‖1 + z‖ :=
  by
  have h := one_sub_pow (-z) (by simpa) (2 * j + 1)
  simpa [pow_add, pow_mul, sub_neg_eq_add] using h

theorem weight_decay {a u : ℝ} (pa : 3 ≤ a) (hu : 0 ≤ u) (j : ℕ) :
    gWeight a u (-j) ≤ gWeight a u 0 * ((1 / 8 : ℝ) ^ j) :=
  by
  have bound : Real.exp (-3) ≤ 1 / 8 :=
    by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
    have e : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) e 3
    have ht : Real.exp (3 : ℝ) = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [ht]; norm_num at h ⊢; exact h
  have p : ∀ j : ℕ, (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    intro j
    exact_mod_cast
      (show j ≤ j ^ 2 by
        nlinarith [Nat.mul_self_le_mul_self (Nat.zero_le j), Nat.le_mul_self j])
  calc
    _ ≤ gWeight a u 0 * (Real.exp (-3)) ^ j :=
      by
      unfold gWeight; rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast; ring_nf
      nlinarith [mul_nonneg (by linarith : 0 ≤ a)
          (mul_nonneg hu (Nat.cast_nonneg (α := ℝ) j)),
        mul_nonneg (sub_nonneg.mpr pa) (sq_nonneg (j : ℝ)), p j]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le bound j)
        (Real.exp_pos _).le

/-- Each tail pair costs a geometrically decreasing fraction of the leading pair norm. -/
theorem pair_decay {a u : ℝ} (pa : 3 ≤ a) (hu : 0 ≤ u) (gu : u ≤ 1 / 2) (t : ℝ) (j : ℕ) :
    ‖gPair a u t j‖ ≤ (gWeight a u 0 * ‖1 + tilt a u t‖) * (3 / 8 : ℝ) ^ j :=
  by
  have hz : ‖tilt a u t‖ ≤ 1 :=
    by
    simp only [tilt, norm_mul, circle_unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr;
    nlinarith [mul_nonneg (by linarith : 0 ≤ a) (show 0 ≤ 1 - 2 * u by linarith)]
  have c (l : ℕ) : 2 * (l : ℝ) + 1 ≤ (3 : ℝ) ^ l := by
    induction l with
    | zero => norm_num
    | succ l ih => rw [pow_succ, Nat.cast_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) l]
  rw [gPair_factor, norm_mul, gTerm_norm]
  have pg : 0 ≤ gWeight a u 0 * (1 / 8 : ℝ) ^ j :=
    mul_nonneg (Real.exp_pos _).le (by positivity)
  have L := mul_le_mul (weight_decay pa hu j) (odd_factor_norm _ hz j) (norm_nonneg _) pg
  apply L.trans
  push_cast
  calc
    _ ≤ gWeight a u 0 * (1 / 8 : ℝ) ^ j * (3 ^ j * ‖1 + tilt a u t‖) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (c j) (norm_nonneg _)) pg
    _ = _ := by rw [show (3 / 8 : ℝ) = 3 * (1 / 8) by ring, mul_pow]; ring

/-- A uniform obstruction to cancellation: if the first pair does not cancel, the entire
cold-side one-site characteristic cannot vanish. Includes exactly the half-period endpoints.
-/
theorem cold_pairs_nozero {a u : ℝ} (pa : 3 ≤ a) (hu : 0 ≤ u) (gu : u ≤ 1 / 2) (t : ℝ)
    (first : 1 + tilt a u t ≠ 0) : gSum a u t ≠ 0 :=
  by
  let B := gWeight a u 0 * ‖1 + tilt a u t‖
  have pB : 0 < B := mul_pos (Real.exp_pos _) (norm_pos_iff.mpr first)
  have h := gPair_has (by linarith : 0 < a) u t
  intro z
  have series := h.summable.sum_add_tsum_nat_add 1
  have tail : ‖∑' j : ℕ, gPair a u t (j + 1)‖ ≤ B * (3 / 5) :=
    by
    have geom :=
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 8)
            (by norm_num : (3 / 8 : ℝ) < 1)).mul_left
        (B * (3 / 8))
    apply tsum_of_norm_bounded (g := fun j : ℕ => B * (3 / 8 : ℝ) ^ (j + 1))
    · convert geom using 1
      · ext j; rw [pow_succ]; ring
      · ring
    · intro j; exact pair_decay pa hu gu t _
  have head : ‖gPair a u t 0‖ = B := by rw [gPair_factor, norm_mul, gTerm_norm]; simp [B]
  simp only [Finset.sum_range_one, h.tsum_eq, z] at series
  have nr := congrArg norm (eq_neg_of_add_eq_zero_left series)
  rw [head, norm_neg] at nr
  linarith
end
end C200.Entropy.Pulse
