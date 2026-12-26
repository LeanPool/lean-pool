/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerChoice

/-! Explicit estimates for C = log(d)/10000. -/

@[expose] public section

noncomputable section
namespace Twist.Lower

variable {d : ℕ} {C ε t R : ℝ}

private theorem growth (hd : 0 < d) (hc : C = Real.log d / 10000) :
    Real.exp (10000 * C) = d := by
  rw [show 10000 * C = Real.log d by linarith]
  exact Real.exp_log (by positivity)

theorem epsilon_le (hd : 0 < d) (hc : C = Real.log d / 10000) (hε : ε = C / d) :
    ε ≤ 1 / 10000 := by
  rw [hε, div_le_iff₀ (by positivity)]
  have h := Real.add_one_le_exp (10000 * C)
  rw [growth hd hc] at h
  linarith

theorem scaled_failure_bound (hd : 0 < d) (hc : C = Real.log d / 10000)
    (hC : 2 ≤ C) (hR : R = 10240 * C ^ 2 / d) :
    1664 * R * Real.exp (2 * (4100 * C)) ≤ 1 / 4 := by
  have hc0 : 0 ≤ 1800 * C := by linarith
  have hl := Real.pow_div_factorial_le_exp (1800 * C) hc0 3
  norm_num [Nat.factorial] at hl
  calc
    _ = 1664 * (10240 * C ^ 2) * (Real.exp (8200 * C) / Real.exp (10000 * C)) := by
      rw [hR, growth hd hc, show 2 * (4100 * C) = 8200 * C by ring]
      ring
    _ = 1664 * (10240 * C ^ 2) / Real.exp (1800 * C) := by
      rw [← Real.exp_sub, show 8200 * C - 10000 * C = -(1800 * C) by ring, Real.exp_neg,
        div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hl, mul_le_mul_of_nonneg_right hC (sq_nonneg C), sq_nonneg C]

private theorem log_estimate (hε : 0 ≤ ε) (hu : ε ≤ 1 / 10000) :
    15 / 4 * ε ≤ Real.log (1 + 4 * ε) := by
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
  rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ (by positivity)]
  nlinarith only [hε, mul_le_mul_of_nonneg_right hu hε]

theorem mass_estimate {N : ℝ} (hC : 2 ≤ C) (hε : 0 ≤ ε)
    (hu : ε ≤ 1 / 10000) (h : ε * d = C) (ht : t = 1 / 4 + ε)
    (hP : 4 ^ d * Real.exp (-3 * C) ≤ N) : 3 ≤ N * t ^ d := by
  have hlog : 3 / 2 ≤ -3 * C + (d : ℝ) * Real.log (1 + 4 * ε) := by
    linarith only [h, hC, mul_le_mul_of_nonneg_left (log_estimate hε hu) (Nat.cast_nonneg d)]
  calc
    _ ≤ Real.exp (3 / 2) := by
      linarith only [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    _ ≤ _ := Real.exp_le_exp.mpr hlog
    _ = 4 ^ d * Real.exp (-3 * C) * t ^ d := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by positivity),
        show 1 + 4 * ε = 4 * t by linarith only [ht], mul_pow, mul_comm (Real.exp _), mul_assoc]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP (pow_nonneg (by linarith) _)

variable {n : ℕ} [NeZero n] {P ι K : Type*} [AddCommGroup P] [Fintype P]

/-- Sample simultaneously above every budget threshold, away from zero, with
few near - boundary coordinates. No faithfulness assumption on φ is needed. -/
theorem exists_good (φ : ι → P →+ ZMod n) {s : Finset ι} {A : Finset K}
    {J : K → Finset ι} {w : K → ι → ℝ} {low : K → Prop} [DecidablePred low]
    (data : ModeData s A J w low) (hd : 0 < s.card) (hc : C = Real.log s.card / 10000)
    (hC : 2 ≤ C) (hε : ε = C / s.card) (ht : t = 1 / 4 + ε)
    (hR : R = 10240 * C ^ 2 / s.card)
    (hP : 4 ^ s.card * Real.exp (-3 * C) ≤ (Fintype.card P : ℝ)) :
    ∃ p : P, p ≠ 0 ∧ 0 < weight φ t s p ∧ (smallCount φ t (40 * ε) s p : ℝ) ≤ 640 * C ∧
        ∀ k ∈ A, R < budget φ t s (w k) p := by
  have hd' : (0 : ℝ) < s.card := by exact_mod_cast hd
  have hc' : 0 < C := by linarith
  have he' : 0 ≤ ε := hε.symm ▸ div_nonneg hc'.le hd'.le
  have hr' : 0 ≤ R := hR.symm ▸ div_nonneg (by positivity) hd'.le
  have hu := epsilon_le hd hc hε
  have hmul : ε * s.card = C := by rw [hε, div_mul_cancel₀ _ hd'.ne']
  have hX : 400 * R ≤ 4100 * C := by
    rw [show R = 10240 * C * ε by rw [hR, hε]; ring]
    linarith only [hc', mul_le_mul_of_nonneg_left hu hc'.le]
  have hD : 1600 * R * s.card ≤ (4100 * C) ^ 2 := by
    rw [mul_assoc, hR, div_mul_cancel₀ _ hd'.ne']
    linarith only [sq_nonneg C]
  exact exists_good_of_estimates φ data (by linarith) (by linarith) hr' hX hD
    (scaled_failure_bound hd hc hC hR) he' hc' hmul
    (mass_estimate hC he' hu hmul ht hP)

end Twist.Lower
