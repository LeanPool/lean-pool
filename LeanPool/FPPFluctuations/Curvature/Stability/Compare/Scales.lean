/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scale ratios and the probability estimates for the band comparison. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem compare_length_ratio {s m : ℕ} (hm : 0 < m) (hs : 2 * m ≤ s) :
    2 ≤ s / m ∧ 1 ≤ ((s / m : ℕ) : ℝ) ∧ ((s / m : ℕ) : ℝ) ≤ s ∧
      (m : ℝ) ≤ s / ((s / m : ℕ) : ℝ) ∧ s / ((s / m : ℕ) : ℝ) ≤ 2 * m := by
  let l := s / m
  have hl : 2 ≤ l := (Nat.le_div_iff_mul_le hm).2 hs
  have hl₀ : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hl₁ : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hdiv : l * m ≤ s := Nat.div_mul_le_self ..
  have hhigh : s < m * (l + 1) := by
    simpa only [mul_comm m] using (Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self l)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : (s : ℝ) < (m : ℝ) * ((l : ℝ) + 1) := by exact_mod_cast hhigh
  refine ⟨hl, hl₁, by exact_mod_cast Nat.div_le_self s m, ?_, ?_⟩
  · apply (le_div_iff₀ hl₀).2
    rw [mul_comm]
    exact_mod_cast hdiv
  · apply (div_le_iff₀ hl₀).2
    nlinarith only [ht, mul_nonneg hmR.le (sub_nonneg.mpr hl₁)]

theorem compare_grid_scale_bounds (μ : PtNorm 1) (t : ℝ) {s m : ℕ}
    (hm : 0 < m) (hs : 2 * m ≤ s) {c C η R L d : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hη : 0 < η) (hη' : η < 1 / 2)
    (hR : 1 ≤ R) (hd : 0 < d)
    (hsize : |L| + 1 ≤ c ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 5))
    (hbelow : c * (s / ((s / m : ℕ) : ℝ)) ^ (1 / 10 : ℝ) * scaleR μ (s / m : ℕ) t ≤
      scaleR μ s t)
    (habove : scaleR μ s t ≤ Real.sqrt (s / ((s / m : ℕ) : ℝ)) * scaleR μ (s / m : ℕ) t)
    (hratio : scaleW μ s t ≤ C * (s / ((s / m : ℕ) : ℝ)) ^ (1 - η) * scaleW μ (s / m : ℕ) t)
    (hsmall : d ≤ scaleR μ s t / (20 * Real.sqrt m)) :
    0 < scaleW μ (s / m : ℕ) t ∧ 0 ≤ scaleR μ s t ∧
    (L + 1) * scaleW μ (s / m : ℕ) t ≤ R * scaleW μ s t ∧
    5 * m * (R * scaleW μ s t / scaleW μ (s / m : ℕ) t) ≤
      10 * C * R * (m : ℝ) ^ (2 - η) ∧ 3 * d < scaleR μ (s / m : ℕ) t := by
  obtain ⟨_, hl, hls, hlower, hupper⟩ := compare_length_ratio hm hs
  let q := scaleR μ (s / m : ℕ) t
  let W := scaleW μ (s / m : ℕ) t
  have hq : 0 < q := (Provider.scaleR_spec μ (zero_lt_one.trans_le hl) t).1
  have hW : 0 < W := by unfold W scaleW; exact sq_pos_of_pos hq
  have hQ : 0 ≤ scaleR μ s t := (Provider.scaleR_spec μ (zero_lt_one.trans_le (hl.trans hls))
    t).1.le
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hR₀ := zero_lt_one.trans_le hR
  have hWs : 0 ≤ scaleW μ s t := sq_nonneg _
  refine ⟨hW, hQ, ?_, ?_, ?_⟩
  · have hb : c * (m : ℝ) ^ (1 / 10 : ℝ) * q ≤ scaleR μ s t :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hmR.le hlower (by norm_num)) hc.le) hq.le).trans hbelow
    have hcW : c ^ 2 * (m : ℝ) ^ (1 / 5 : ℝ) * W ≤ scaleW μ s t := by
      have hh := pow_le_pow_left₀ (show 0 ≤ c * (m : ℝ) ^ (1 / 10 : ℝ) * q by positivity) hb 2
      rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hmR.le] at hh
      norm_num at hh
      exact hh
    exact (mul_le_mul_of_nonneg_right ((add_le_add_left (le_abs_self L) 1).trans hsize) hW.le).trans
      (hcW.trans (le_mul_of_one_le_left hWs hR))
  · have hbase : 0 ≤ (s : ℝ) / ((s / m : ℕ) : ℝ) := hmR.le.trans hlower
    have hpow : ((s : ℝ) / ((s / m : ℕ) : ℝ)) ^ (1 - η) ≤ 2 * (m : ℝ) ^ (1 - η) := by
      calc
        _ ≤ (2 * (m : ℝ)) ^ (1 - η) :=
          Real.rpow_le_rpow hbase hupper (by linarith only [hη'])
        _ = (2 : ℝ) ^ (1 - η) * (m : ℝ) ^ (1 - η) :=
          Real.mul_rpow (by norm_num) hmR.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hη])) (by
            positivity)
    have hdiv : scaleW μ s t / W ≤ C * (2 * (m : ℝ) ^ (1 - η)) :=
      ((div_le_iff₀ hW).2 hratio).trans (mul_le_mul_of_nonneg_left hpow hC.le)
    rw [mul_div_assoc]
    calc
      _ ≤ 5 * (m : ℝ) * (R * (C * (2 * (m : ℝ) ^ (1 - η)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv hR₀.le) (by positivity)
      _ = 10 * C * R * ((m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (1 - η)) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by rw [← Real.rpow_add hmR]; ring_nf
  · have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmR
    have hsr : Real.sqrt ((s : ℝ) / ((s / m : ℕ) : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) := by
      refine (Real.sqrt_le_sqrt hupper).trans ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_right (by
        simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
          Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)) hsqrt.le
    have hle : d * (20 * Real.sqrt (m : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) * q :=
      ((le_div_iff₀ (by positivity)).1 hsmall).trans
        (habove.trans (mul_le_mul_of_nonneg_right hsr hq.le))
    have hscaled : (10 * d) * Real.sqrt (m : ℝ) ≤ q * Real.sqrt (m : ℝ) := by
      nlinarith only [hle]
    have hten := le_of_mul_le_mul_right hscaled hsqrt
    linarith only [hten, hd]

theorem compare_sqrt_count_decay {m N D C R η γ p q : ℝ}
    (hm : 1 ≤ m) (hD : 0 ≤ D) (hC : 0 < C) (hR : R ≤ m ^ γ) (hp : 0 < p)
    (hγ : 3 * γ ≤ η)
    (hN : N ≤ 10 * C * R * m ^ (2 - η))
    (hcount : (m / 2) * q ≤ D * Real.sqrt (N / p)) :
    q ≤ (2 * D * Real.sqrt (10 * C / p)) * m ^ (-γ) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hpow : N / p ≤ (10 * C / p) * m ^ (2 - η + γ) := by
    refine (div_le_div_of_nonneg_right hN hp.le).trans ?_
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hR (show 0 ≤ m ^ (2 - η) by positivity))
      (show 0 ≤ 10 * C by positivity)
    have hh := div_le_div_of_nonneg_right hmul hp.le
    rw [mul_comm (m ^ γ), ← Real.rpow_add hm₀] at hh
    calc
      _ = 10 * C * (R * m ^ (2 - η)) / p := by ring
      _ ≤ _ := hh
      _ = _ := by ring
  have hrate : m ^ (2 - η + γ) ≤ (m * m ^ (-γ)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast hm₀.le, ← Real.rpow_natCast,
      ← Real.rpow_add hm₀]
    exact Real.rpow_le_rpow_of_exponent_le hm (by push_cast; linarith only [hγ])
  have hroot : Real.sqrt (N / p) ≤ Real.sqrt (10 * C / p) * (m * m ^ (-γ)) := by
    refine (Real.sqrt_le_sqrt (hpow.trans (mul_le_mul_of_nonneg_left hrate (by
      positivity)))).trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 10 * C / p), Real.sqrt_sq (by positivity)]
  have hh := hcount.trans (mul_le_mul_of_nonneg_left hroot hD)
  apply le_of_mul_le_mul_left _ hm₀
  nlinarith only [hh]

theorem compare_exp_decay {m c γ : ℝ} (hm : 1 ≤ m) (hc : 0 < c) (hγ : γ ≤ 1) :
    Real.exp (-(c * m)) ≤ c⁻¹ * m ^ (-γ) := by
  have hm₀ := zero_lt_one.trans_le hm
  have hcm : 0 < c * m := mul_pos hc hm₀
  rw [Real.exp_neg, Real.rpow_neg hm₀.le]
  refine (inv_anti₀ hcm ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))).trans
    ?_
  rw [mul_inv_rev, mul_comm c⁻¹]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.rpow_pos_of_pos hm₀ _)
    (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm hγ)) (by positivity)

end FPPCurvature
