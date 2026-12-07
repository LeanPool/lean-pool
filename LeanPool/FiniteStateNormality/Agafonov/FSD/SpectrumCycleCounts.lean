/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumStageLimits
public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumRowBits

/-!
# Sliding word counts in a complete spectrum cycle

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 6.2 and 6.3.
A lane wholly inside the data interval sees all binary windows equally
often. A lane wholly inside the padding interval sees only zeros. Only
lanes at the end of these intervals require an error bound.
-/

@[expose] public section



namespace Agafonov.FSD

open scoped BigOperators

/-- Indicator of the word at start `s` in the encoded spectrum. -/
noncomputable def spectrumHit {k : ℕ} (r : ℚ) (w : Fin k → Fin 2) (s : ℕ) : ℝ :=
  if (fun j : Fin k => encodeBit (rationalSpectrumSequence r (s + j.val))) = w then 1 else 0

theorem spectrumHit_nonneg {k : ℕ} (r : ℚ) (w : Fin k → Fin 2) (s : ℕ) :
    0 ≤ spectrumHit r w s := by unfold spectrumHit; split <;> norm_num

theorem spectrumHit_le_one {k : ℕ} (r : ℚ) (w : Fin k → Fin 2) (s : ℕ) :
    spectrumHit r w s ≤ 1 := by unfold spectrumHit; split <;> norm_num

private theorem spectrum_cycle_bit (r : ℚ) (m t : ℕ)
    (q : Fin (2 ^ spectrumDataWidth r m)) (i : ℕ)
    (hit : i < spectrumWidth m)
    (hfit : (t + 1) * spectrumCycleLength r m ≤ 2 ^ m) :
    rationalSpectrumSequence r (spectrumStageStart m +
      (t * spectrumCycleLength r m + (i + spectrumWidth m * q.val))) =
      if i < spectrumDataWidth r m then q.val.testBit i else false := by
  let B := spectrumWidth m
  let A := spectrumDataWidth r m
  let R := (2 : ℕ) ^ A
  have hB : 0 < B := spectrumWidth_pos m
  have hq : q.val + 1 ≤ R := q.isLt
  have hlt : i + B * q.val < B * R := by
    have hmul := Nat.mul_le_mul_left B hq
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hoff : t * (B * R) + (i + B * q.val) < 2 ^ m := by
    change (t + 1) * (B * R) ≤ 2 ^ m at hfit
    rw [Nat.add_mul, Nat.one_mul] at hfit
    omega
  have hoff' : t * spectrumCycleLength r m + (i + spectrumWidth m * q.val) < 2 ^ m := hoff
  rw [rationalSpectrumSequence_stage _ _ _ hoff']
  have hidx : t * (B * R) + (i + B * q.val) = i + B * (R * t + q.val) := by ring
  change (if (t * (B * R) + (i + B * q.val)) % B < A then
      ((t * (B * R) + (i + B * q.val)) / B).testBit
        ((t * (B * R) + (i + B * q.val)) % B) else false) = _
  rw [hidx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hit,
    Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hit, zero_add]
  split_ifs with hi
  · exact (Nat.testBit_two_pow_mul_add t q.isLt i).trans (ite_eq_left hi)
  · rfl

private theorem lane_data_sum {k : ℕ} (r : ℚ) (m t i : ℕ) (w : Fin k → Fin 2)
    (ha : spectrumDataWidth r m ≤ spectrumWidth m) (hi : i + k ≤ spectrumDataWidth r m)
    (hfit : (t + 1) * spectrumCycleLength r m ≤ 2 ^ m) :
    (∑ q : Fin (2 ^ spectrumDataWidth r m), spectrumHit r w
      (spectrumStageStart m + (t * spectrumCycleLength r m +
        (i + spectrumWidth m * q.val)))) =
      (2 : ℝ) ^ spectrumDataWidth r m * ((2 : ℝ) ^ k)⁻¹ := by
  classical
  rw [← spectrum_row_window_sum _ i k hi w]
  apply Finset.sum_congr rfl
  intro q _
  have hfun : (fun j : Fin k => encodeBit (rationalSpectrumSequence r
      (spectrumStageStart m + (t * spectrumCycleLength r m +
        (i + spectrumWidth m * q.val)) + j.val))) =
      fun j : Fin k => encodeBit (q.val.testBit (i + j.val)) := by
    funext j
    have hj : i + j.val < spectrumDataWidth r m := by omega
    have hB : i + j.val < spectrumWidth m := hj.trans_le ha
    have hbit := spectrum_cycle_bit r m t q (i + j.val) hB hfit
    rw [ite_eq_left hj] at hbit
    have he : spectrumStageStart m + (t * spectrumCycleLength r m +
        (i + spectrumWidth m * q.val)) + j.val =
        spectrumStageStart m + (t * spectrumCycleLength r m +
          (i + j.val + spectrumWidth m * q.val)) := by omega
    rw [he, hbit]
  simp only [spectrumHit, hfun]

private theorem lane_padding_sum {k : ℕ} (r : ℚ) (m t i : ℕ) (w : Fin k → Fin 2)
    (ha : spectrumDataWidth r m ≤ i) (hi : i + k ≤ spectrumWidth m)
    (hfit : (t + 1) * spectrumCycleLength r m ≤ 2 ^ m) :
    (∑ q : Fin (2 ^ spectrumDataWidth r m), spectrumHit r w
      (spectrumStageStart m + (t * spectrumCycleLength r m +
        (i + spectrumWidth m * q.val)))) =
      (2 : ℝ) ^ spectrumDataWidth r m * (if w = (fun _ => 0) then 1 else 0) := by
  classical
  have hconst (q : Fin (2 ^ spectrumDataWidth r m)) :
      spectrumHit r w (spectrumStageStart m + (t * spectrumCycleLength r m +
        (i + spectrumWidth m * q.val))) = if w = (fun _ => 0) then 1 else 0 := by
    have hf : (fun j : Fin k => encodeBit (rationalSpectrumSequence r
        (spectrumStageStart m + (t * spectrumCycleLength r m +
          (i + spectrumWidth m * q.val)) + j.val))) = fun _ => 0 := by
      funext j
      have hj : i + j.val < spectrumWidth m := by omega
      have hn : ¬ i + j.val < spectrumDataWidth r m := by omega
      have he : spectrumStageStart m + (t * spectrumCycleLength r m +
          (i + spectrumWidth m * q.val)) + j.val =
          spectrumStageStart m + (t * spectrumCycleLength r m +
            (i + j.val + spectrumWidth m * q.val)) := by omega
      rw [he, spectrum_cycle_bit r m t q (i + j.val) hj hfit, ite_eq_right hn]
      rfl
    unfold spectrumHit
    simp only [hf, eq_comm (a := fun _ : Fin k => (0 : Fin 2))]
  simp_rw [hconst]
  simp [nsmul_eq_mul]

private theorem lane_sum_error (f : ℕ → ℝ) (N H : ℕ) (C p : ℝ)
    (hH : H ≤ N) (hp : 0 ≤ p ∧ p ≤ C) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ C)
    (hh : ∀ i < H, f i = p) :
    |(∑ i ∈ Finset.range N, f i) - N * p| ≤ (N - H : ℕ) * C := by
  have he : N = H + (N - H) := by omega
  have hsum : (∑ i ∈ Finset.range N, (f i - p)) =
      ∑ i ∈ Finset.range (N - H), (f (H + i) - p) := by
    conv_lhs => rw [he, Finset.sum_range_add]
    rw [show (∑ i ∈ Finset.range H, (f i - p)) = 0 by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hh i (Finset.mem_range.mp hi), sub_self], zero_add]
  have hsplit : (∑ i ∈ Finset.range N, f i) - N * p =
      ∑ i ∈ Finset.range N, (f i - p) := by
    rw [Finset.sum_sub_distrib]
    simp [nsmul_eq_mul]
  rw [hsplit, hsum]
  calc
    _ ≤ ∑ i ∈ Finset.range (N - H), |f (H + i) - p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range (N - H), C := Finset.sum_le_sum (fun i _ => by
      rw [abs_le]
      have hi := hf (H + i)
      constructor <;> linarith)
    _ = _ := by simp [nsmul_eq_mul]

/-- The complete cycle differs from the mixture count by at most
`2*k+1` lane weights, including rounding the data width. -/
theorem spectrum_cycle_error {k : ℕ} (r : ℚ) (hr : 0 ≤ r) (h₁ : r ≤ 1)
    (m t : ℕ) (w : Fin k → Fin 2)
    (hfit : (t + 1) * spectrumCycleLength r m ≤ 2 ^ m) :
    |(∑ j ∈ Finset.range (spectrumCycleLength r m), spectrumHit r w
        (spectrumStageStart m + (t * spectrumCycleLength r m + j))) -
      (spectrumCycleLength r m : ℝ) *
        ((r : ℝ) * ((2 : ℝ) ^ k)⁻¹ + (1 - (r : ℝ)) * (if w = (fun _ => 0) then 1 else 0))| ≤
      (2 * (k : ℝ) + 1) * (2 : ℝ) ^ spectrumDataWidth r m := by
  classical
  let B := spectrumWidth m
  let A := spectrumDataWidth r m
  let R := (2 : ℝ) ^ A
  let p := ((2 : ℝ) ^ k)⁻¹
  let z : ℝ := if w = (fun _ => 0) then 1 else 0
  let f (i : ℕ) : ℝ := ∑ q : Fin (2 ^ A), spectrumHit r w
    (spectrumStageStart m + (t * spectrumCycleLength r m + (i + B * q.val)))
  have hA : A ≤ B := spectrumDataWidth_le r hr h₁ m
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hp : 0 ≤ p ∧ p ≤ 1 := by
    dsimp [p]
    refine ⟨by positivity, inv_le_one_of_one_le₀ ?_⟩
    exact one_le_pow₀ (by norm_num)
  have hz : 0 ≤ z ∧ z ≤ 1 := by dsimp [z]; split <;> norm_num
  have hf (i : ℕ) : 0 ≤ f i ∧ f i ≤ R := by
    constructor
    · exact Finset.sum_nonneg (fun _ _ => spectrumHit_nonneg ..)
    · calc
        _ ≤ ∑ _ : Fin (2 ^ A), (1 : ℝ) :=
          Finset.sum_le_sum (fun _ _ => spectrumHit_le_one ..)
        _ = R := by simp [R]
  have hd : |(∑ i ∈ Finset.range A, f i) - A * (R * p)| ≤ (k : ℝ) * R := by
    have h := lane_sum_error f A (A - k) R (R * p) (Nat.sub_le _ _)
      ⟨mul_nonneg hR hp.1, by nlinarith [mul_le_mul_of_nonneg_left hp.2 hR]⟩ hf
      (fun i hi => lane_data_sum r m t i w hA (by omega) hfit)
    exact h.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show A - (A - k) ≤ k by omega)) hR)
  have hz' : |(∑ i ∈ Finset.range (B - A), f (A + i)) - ((B - A : ℕ) : ℝ) * (R * z)| ≤
      (k : ℝ) * R := by
    have h := lane_sum_error (fun i => f (A + i)) (B - A) (B - A - k) R (R * z)
      (Nat.sub_le _ _)
      ⟨mul_nonneg hR hz.1, by nlinarith [mul_le_mul_of_nonneg_left hz.2 hR]⟩
      (fun i => hf (A + i))
      (fun i hi => lane_padding_sum r m t (A + i) w (by omega) (by omega) hfit)
    exact h.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show (B - A) - (B - A - k) ≤ k by omega)) hR)
  have hfull : (∑ j ∈ Finset.range (spectrumCycleLength r m), spectrumHit r w
      (spectrumStageStart m + (t * spectrumCycleLength r m + j))) =
      ∑ i ∈ Finset.range B, f i := by
    let C := spectrumCycleLength r m
    have hC : (2 : ℕ) ^ A * B = C := Nat.mul_comm _ _
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    let e : Fin (2 ^ A) × Fin B ≃ Fin C := finProdFinEquiv.trans (finCongr hC)
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hfull]
  change |(∑ i ∈ Finset.range B, f i) -
    (spectrumCycleLength r m : ℝ) * ((r : ℝ) * p + (1 - (r : ℝ)) * z)| ≤ _
  have herr : |(∑ i ∈ Finset.range B, f i) -
      ((A : ℝ) * (R * p) + ((B : ℝ) - A) * (R * z))| ≤ 2 * (k : ℝ) * R := by
    have hB : A + (B - A) = B := Nat.add_sub_of_le hA
    have hsplit : (∑ i ∈ Finset.range B, f i) =
        (∑ i ∈ Finset.range A, f i) + ∑ i ∈ Finset.range (B - A), f (A + i) := by
      conv_lhs => rw [← hB, Finset.sum_range_add]
    rw [hsplit]
    rw [Nat.cast_sub hA] at hz'
    rw [show (∑ i ∈ Finset.range A, f i) + (∑ i ∈ Finset.range (B - A), f (A + i)) -
        (A * (R * p) + ((B : ℝ) - A) * (R * z)) =
      ((∑ i ∈ Finset.range A, f i) - A * (R * p)) +
        ((∑ i ∈ Finset.range (B - A), f (A + i)) - ((B : ℝ) - A) * (R * z)) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hd, hz'])
  have hround := spectrumDataWidth_rounding r hr m
  change 0 ≤ (r : ℝ) * B - A ∧ (r : ℝ) * B - A < 1 at hround
  have hdiff : |p - z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hp.1, hp.2, hz.1, hz.2]
  have hmass : |((A : ℝ) * (R * p) + ((B : ℝ) - A) * (R * z)) -
      (spectrumCycleLength r m : ℝ) * ((r : ℝ) * p + (1 - (r : ℝ)) * z)| ≤ R := by
    have hc : (spectrumCycleLength r m : ℝ) = B * R := by
      simp [spectrumCycleLength, A, B, R]
    rw [hc, show (A : ℝ) * (R * p) + ((B : ℝ) - A) * (R * z) -
      B * R * ((r : ℝ) * p + (1 - (r : ℝ)) * z) =
        R * (((r : ℝ) * B - A) * (z - p)) by ring,
      abs_mul, abs_mul, abs_of_nonneg hR, abs_of_nonneg hround.1, abs_sub_comm z p]
    exact (mul_le_mul_of_nonneg_left
      (show ((r : ℝ) * B - A) * |p - z| ≤ 1 from
        (mul_le_mul hround.2.le hdiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) hR).trans_eq
      (mul_one _)
  exact (abs_sub_le _ ((A : ℝ) * (R * p) + ((B : ℝ) - A) * (R * z)) _).trans
    (by nlinarith only [herr, hmass])

end Agafonov.FSD
