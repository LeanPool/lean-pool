/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ApRecord.Defs

/-!
# Deterministic aperture sizes

The two terms of the aperture scale separately control the two terms in the
width. They also control the change in scale when the slope increases by the
width divided by the length.
-/

public section

namespace FPPLattice

private theorem aperture_size_sqrt_le {n z Q p : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hp : p = n ^ ((1 : ℝ) / 3) * z) (hpQ : p ≤ Q) :
    Real.sqrt (n * Q) ≤ Q ^ 2 / z ^ ((3 : ℝ) / 2) := by
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hQ : 0 ≤ Q := hp0.trans hpQ
  have hp3 : p ^ 3 = n * z ^ 3 := by
    rw [hp, mul_pow, ← Real.rpow_natCast (n ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hn.le]
    norm_num
  have hz3 : (z ^ ((3 : ℝ) / 2)) ^ 2 = z ^ 3 := by
    rw [← Real.rpow_natCast (z ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hz.le,
      ← Real.rpow_natCast z 3]
    congr 1
    norm_num
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [div_pow, hz3, le_div_iff₀ (by positivity)]
  calc
    n * Q * z ^ 3 = p ^ 3 * Q := by rw [hp3]; ring
    _ ≤ Q ^ 3 * Q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp0 hpQ 3) hQ
    _ = _ := by ring

private theorem aperture_size_slope_le {n z D Q p d : ℝ} (hn : 0 < n) (hz : 0 < z) (hD : 0 ≤ D)
    (hp : p = n ^ ((1 : ℝ) / 3) * z)
    (hd : d = n ^ ((8 : ℝ) / 15) * D ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10))
    (hpQ : p ≤ Q) (hdQ : d ≤ Q) :
    n * D ≤ Q ^ 2 / z ^ ((3 : ℝ) / 2) := by
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hQ := hp0.trans hpQ
  rw [le_div_iff₀ (by positivity)]
  calc
    n * D * z ^ ((3 : ℝ) / 2) = p ^ ((1 : ℝ) / 3) * d ^ ((5 : ℝ) / 3) := by
      rw [hp, hd]
      simp only [Real.mul_rpow (Real.rpow_nonneg hn.le _) hz.le,
        Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hD _))
          (Real.rpow_nonneg hz.le _),
        Real.mul_rpow (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hD _),
        ← Real.rpow_mul hn.le, ← Real.rpow_mul hD, ← Real.rpow_mul hz.le]
      symm
      calc
        _ = n ^ ((1 : ℝ) / 3 * (1 / 3)) * n ^ ((8 : ℝ) / 15 * (5 / 3)) *
            D ^ ((3 : ℝ) / 5 * (5 / 3)) *
            (z ^ ((1 : ℝ) / 3) * z ^ ((7 : ℝ) / 10 * (5 / 3))) := by ring
        _ = _ := by
          rw [← Real.rpow_add hn, ← Real.rpow_add hz]
          norm_num
    _ ≤ Q ^ ((1 : ℝ) / 3) * Q ^ ((5 : ℝ) / 3) :=
      mul_le_mul (Real.rpow_le_rpow hp0 hpQ (by norm_num))
        (Real.rpow_le_rpow hd0 hdQ (by norm_num)) (Real.rpow_nonneg hd0 _)
        (Real.rpow_nonneg hQ _)
    _ = Q ^ 2 := by
      rw [← Real.rpow_add_of_nonneg hQ (by norm_num) (by norm_num), ← Real.rpow_natCast Q 2]
      congr 1
      norm_num

private theorem aperture_size_fluctuation_term_le {n z Q p : ℝ} (hn : 0 < n) (hz : 0 < z)
    (hp : p = n ^ ((1 : ℝ) / 3) * z) (hpQ : p ≤ Q) :
    n ^ ((8 : ℝ) / 15) * Real.sqrt (Q / n) ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10) ≤ Q := by
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hQ := hp0.trans hpQ
  calc
    _ = p ^ ((7 : ℝ) / 10) * Q ^ ((3 : ℝ) / 10) := by
      rw [hp, Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hQ hn.le),
        Real.div_rpow hQ hn.le, Real.mul_rpow (Real.rpow_nonneg hn.le _) hz.le,
        ← Real.rpow_mul hn.le]
      calc
        _ = (n ^ ((8 : ℝ) / 15) / n ^ ((1 : ℝ) / 2 * (3 / 5))) *
            (z ^ ((7 : ℝ) / 10) * Q ^ ((1 : ℝ) / 2 * (3 / 5))) := by ring
        _ = _ := by
          rw [← Real.rpow_sub hn]
          norm_num
          ring
    _ ≤ Q ^ ((7 : ℝ) / 10) * Q ^ ((3 : ℝ) / 10) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp0 hpQ (by norm_num))
        (Real.rpow_nonneg hQ _)
    _ = Q := by
      rw [← Real.rpow_add_of_nonneg hQ (by norm_num) (by norm_num)]
      norm_num

/-- **Lemma `sizes`**, deterministic part (aperture.tex eq. `size` l.339–355), with
`Q = q(n, t, z)`, `W = max(√(nQ), nD)`, `D = |t − t₀|`. -/
theorem apertureQ_size (t₀ : ℝ) {n z : ℝ} (hn : 0 < n) (hz : 0 < z) (t : ℝ) :
    max (Real.sqrt (n * apertureQ t₀ n t z)) (n * |t - t₀|) ≤
        apertureQ t₀ n t z ^ 2 / z ^ ((3 : ℝ) / 2) ∧
      n ^ ((8 : ℝ) / 15) * (|t - t₀| +
          max (Real.sqrt (n * apertureQ t₀ n t z)) (n * |t - t₀|) / n) ^ ((3 : ℝ) / 5) *
          z ^ ((7 : ℝ) / 10) ≤ 2 * apertureQ t₀ n t z := by
  let D := |t - t₀|
  let Q := apertureQ t₀ n t z
  let W := max (Real.sqrt (n * Q)) (n * D)
  let p := n ^ ((1 : ℝ) / 3) * z
  let d := n ^ ((8 : ℝ) / 15) * D ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10)
  have hD : 0 ≤ D := abs_nonneg _
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hpQ : p ≤ Q := le_add_of_nonneg_right hd0
  have hdQ : d ≤ Q := le_add_of_nonneg_left hp0
  have hQ := hp0.trans hpQ
  change W ≤ Q ^ 2 / z ^ ((3 : ℝ) / 2) ∧
    n ^ ((8 : ℝ) / 15) * (D + W / n) ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10) ≤ 2 * Q
  refine ⟨max_le (aperture_size_sqrt_le hn hz rfl hpQ)
      (aperture_size_slope_le hn hz hD rfl rfl hpQ hdQ), ?_⟩
  let M := max (Real.sqrt (Q / n)) D
  have hM : 0 ≤ M := hD.trans (le_max_right _ _)
  have hW : W / n = M := by
    have hroot : Real.sqrt (n * Q) / n = Real.sqrt (Q / n) := by
      calc
        _ = Real.sqrt (n * Q) / Real.sqrt (n ^ 2) := by rw [Real.sqrt_sq hn.le]
        _ = Real.sqrt (n * Q / n ^ 2) := (Real.sqrt_div (mul_nonneg hn.le hQ) _).symm
        _ = _ := congrArg Real.sqrt
          ((div_eq_div_iff (pow_ne_zero _ hn.ne') hn.ne').2 (by ring))
    dsimp [W, M]
    rw [← max_div_div_right hn.le (Real.sqrt (n * Q)) (n * D), hroot,
      mul_div_cancel_left₀ D hn.ne']
  have hDWM : D + W / n ≤ 2 * M := by
    rw [hW, two_mul]
    have hDM : D ≤ M := le_max_right (Real.sqrt (Q / n)) D
    exact add_le_add hDM le_rfl
  have hterm : n ^ ((8 : ℝ) / 15) * M ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10) ≤ Q := by
    rcases le_total (Real.sqrt (Q / n)) D with h | h
    · rw [show M = D from max_eq_right h]
      exact hdQ
    · rw [show M = Real.sqrt (Q / n) from max_eq_left h]
      exact aperture_size_fluctuation_term_le hn hz rfl hpQ
  have htwo : (2 : ℝ) ^ ((3 : ℝ) / 5) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one 2
  calc
    _ ≤ n ^ ((8 : ℝ) / 15) * (2 * M) ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10) := by
      have hsum : 0 ≤ D + W / n :=
        add_nonneg hD (div_nonneg ((Real.sqrt_nonneg _).trans (le_max_left _ _)) hn.le)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsum hDWM (by norm_num)) (by positivity))
        (by positivity)
    _ = (2 : ℝ) ^ ((3 : ℝ) / 5) *
        (n ^ ((8 : ℝ) / 15) * M ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10)) := by
      rw [Real.mul_rpow (by norm_num) hM]
      ring
    _ ≤ 2 * Q := mul_le_mul htwo hterm (by positivity) (by norm_num)

end FPPLattice
