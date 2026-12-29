/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.Centered

/-! # Exact equality and integer-tick commensurability -/

@[expose] public section

namespace C19SpeedLimit

open C19Core.CoarseGraining Complex

noncomputable section

/-- Both orthogonal modes carry half of the matter intensity. -/
def equalWeight (_ : Fin 2) : ℝ := 1 / 2

/-- The mode-indexed pair of squared phase rates. -/
def twoRates (A B : ℝ) : Fin 2 → ℝ := ![A, B]

/-- The equal real amplitudes that give each mode half of the total weight. -/
def twoAmplitudes (_ : Fin 2) : ℂ := (Real.sqrt (1 / 2) : ℝ)

theorem twoAmplitudes_weight (j : Fin 2) : normSq (twoAmplitudes j) = equalWeight j := by
  simp [twoAmplitudes, equalWeight, Complex.normSq_ofReal, ← sq, Real.sq_sqrt]

theorem twoMode_stddev {A B : ℝ} (hab : A ≤ B) :
    Real.sqrt (variance equalWeight (twoRates A B)) = (B - A) / 2 := by
  have he : variance equalWeight (twoRates A B) = ((B - A) / 2) ^ 2 := by
    simp [variance, mean, Fin.sum_univ_two, equalWeight, twoRates]
    ring
  rw [he, Real.sqrt_sq (by linarith)]

theorem twoMode_overlap_zero_iff (A B t : ℝ) :
    overlap equalWeight (twoRates A B) t = 0 ↔
      Complex.exp (((t * (B - A) : ℝ) : ℂ) * I) = -1 := by
  let z := Complex.exp (((t * A : ℝ) : ℂ) * I)
  let w := Complex.exp (((t * (B - A) : ℝ) : ℂ) * I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hh : overlap equalWeight (twoRates A B) t = (z / 2) * (1 + w) := by
    simp only [overlap, Fin.sum_univ_two, twoRates, Matrix.cons_val_zero, Matrix.cons_val_one,
      equalWeight, ofReal_div, ofReal_one]
    have he : Complex.exp ((((t * B : ℝ) : ℂ)) * I) = z * w := by
      dsimp [z, w]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
    change (1 / 2 : ℂ) * z + (1 / 2) * (z * w) = z / 2 * (1 + w)
    ring
  rw [hh, mul_eq_zero]
  have hz' : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  rw [or_iff_right hz']
  change 1 + w = 0 ↔ w = -1
  exact ⟨fun e => by linear_combination e, fun e => by rw [e]; ring⟩

/-- The centered phase gap is continuous in the step on the stable interval,
and even the cosine gap suffices to bracket a desired interior phase gap. -/
theorem exists_step_for_gap {A B H gap : ℝ}
    (hA : 0 ≤ A) (hAB : A < B) (hH : 0 < H) (hStable : H ^ 2 * B < 4)
    (hgap : 0 < gap) (hmargin : gap < H ^ 2 * (B - A) / 2) :
    ∃ h ∈ Set.Ioo 0 H, tickAngle h B - tickAngle h A = gap := by
  let delta : ℝ → ℝ := fun h => tickAngle h B - tickAngle h A
  have hcont (K : ℝ) : Continuous (fun h : ℝ => tickAngle h K) :=
    Real.continuous_arccos.comp (continuous_const.sub
      (((continuous_id.pow 2).mul_const K).div_const 2))
  have hzero : delta 0 = 0 := by simp [delta, tickAngle]
  have hstabA : H ^ 2 * A ≤ 4 := by
    nlinarith [mul_nonneg (sq_nonneg H) (sub_nonneg.mpr hAB.le)]
  have hd : 0 ≤ delta H := by
    unfold delta tickAngle
    exact sub_nonneg.mpr (Real.arccos_le_arccos (by
      nlinarith [mul_nonneg (sq_nonneg H) (sub_nonneg.mpr hAB.le)]))
  have hb := Real.abs_cos_sub_cos_le (tickAngle H A) (tickAngle H B)
  rw [tickAngle_cos hA hstabA, tickAngle_cos (hA.trans hAB.le) hStable.le] at hb
  have hl : 1 - H ^ 2 * A / 2 - (1 - H ^ 2 * B / 2) = H ^ 2 * (B - A) / 2 := by ring
  rw [hl, abs_of_nonneg (by positivity), abs_sub_comm, abs_of_nonneg hd] at hb
  have hfinal : gap < delta H := hmargin.trans_le hb
  have hmem : gap ∈ Set.Icc (delta 0) (delta H) := ⟨by simpa [hzero] using hgap.le, hfinal.le⟩
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc hH.le ((hcont B).sub (hcont A)).continuousOn hmem
  change delta h = gap at he
  refine ⟨h, ⟨?_, ?_⟩, he⟩
  · rcases hh.1.eq_or_lt with hz | hpos
    · subst h
      linarith
    · exact hpos
  · rcases hh.2.eq_or_lt with heq | hlt
    · subst h
      linarith
    · exact hlt

/-- An exact half-turn at tick n attains the bound and excludes all earlier zeros. -/
theorem twoMode_tick_saturation {h A B : ℝ} {n : ℕ} (hh : 0 < h)
    (hA : 0 ≤ A) (hAB : A ≤ B) (hs : h ^ 2 * B ≤ 4)
    (hhalf : (n : ℝ) * (tickAngle h B - tickAngle h A) = Real.pi) :
    let K := twoRates A B
    let σ := Real.sqrt (variance equalWeight (fun j => frequency h (K j)))
    tickOverlap h K twoAmplitudes n = 0 ∧
      ((n : ℝ) * h) * σ = Real.pi / 2 ∧
      ∀ m : ℕ, m < n → tickOverlap h K twoAmplitudes m ≠ 0 := by
  dsimp only
  have hK : ∀ j, 0 ≤ twoRates A B j := by
    intro j
    fin_cases j <;> simp [twoRates, hA, hA.trans hAB]
  have hS : ∀ j, h ^ 2 * twoRates A B j ≤ 4 := by
    intro j
    fin_cases j
    · change h ^ 2 * A ≤ 4
      exact (mul_le_mul_of_nonneg_left hAB (sq_nonneg h)).trans hs
    · exact hs
  have hw : ∑ j, normSq (twoAmplitudes j) = 1 := by
    norm_num [twoAmplitudes_weight, equalWeight]
  have hfreq : frequency h A ≤ frequency h B := by
    apply div_le_div_of_nonneg_right _ hh.le
    exact Real.arccos_le_arccos (by nlinarith [mul_le_mul_of_nonneg_left hAB (sq_nonneg h)])
  have htwo : (fun j => frequency h (twoRates A B j)) =
      twoRates (frequency h A) (frequency h B) := by
    funext j
    fin_cases j <;> rfl
  have ht (m : ℕ) : ((m : ℝ) * h) * (frequency h B - frequency h A) =
      m * (tickAngle h B - tickAngle h A) := by
    unfold frequency
    field_simp
  have heq : ((n : ℝ) * h) *
      Real.sqrt (variance equalWeight (fun j => frequency h (twoRates A B j))) = Real.pi / 2 := by
    rw [htwo, twoMode_stddev hfreq, ← mul_div_assoc, ht, hhalf]
  refine ⟨?_, heq, ?_⟩
  · rw [tick_overlap_eq _ _ _ _ hh hK hS]
    simp_rw [twoAmplitudes_weight]
    rw [htwo, twoMode_overlap_zero_iff, ht, hhalf, Complex.exp_pi_mul_I]
  · intro m hmn hz
    have hl := centered_mandelstam_tamm _ _ _ _ hh hK hS hw hz
    simp_rw [twoAmplitudes_weight] at hl
    rw [htwo, twoMode_stddev hfreq, ← mul_div_assoc, ht] at hl
    have hd : 0 < tickAngle h B - tickAngle h A := by
      have hn : 0 ≤ (n : ℝ) := by positivity
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos hn h, Real.pi_pos]
    have hc : (m : ℝ) < n := by exact_mod_cast hmn
    linarith [mul_lt_mul_of_pos_right hc hd]

end

end C19SpeedLimit
