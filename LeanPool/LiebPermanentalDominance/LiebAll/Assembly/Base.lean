/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Covariance
public import LeanPool.LiebPermanentalDominance.LiebAll.Assembly.Envelope

/-! # The permanent bound without a row loss -/

public section
namespace Lieb.AllOrders
open Real Finset Matrix Lieb.Frame Response Phase
open scoped ComplexOrder

variable {n : ℕ} {V X : Mat n} {q : Fin n → ℝ}

theorem ratio_ge {z : ℝ} (hz : 0 < z) (hu : z ≤ 1) : 1 ≤ ratio z ^ 2 := by
  have h : 1 ≤ ratio z := by
    rw [ratio, le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

theorem square_budget (h : Shift.Setup V q) :
    α * frobSq (V * Vᴴ) q ≤ α*mass (V * Vᴴ) q +
      ∑ i, α * (ratio (q i)^2-1) * q i * (15/4-q i) := by
  have hp : 0 < α := by norm_num [α,κ,θ,D]
  have hl := frobSq_le_rows (posSemidef_self_mul_conjTranspose V).isHermitian
    (fun i => (h.pos i).le)
  refine (mul_le_mul_of_nonneg_left hl hp.le).trans ?_
  rw [mass,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h₁ := mul_le_mul_of_nonneg_left (h.row i)
    (mul_nonneg hp.le (sub_nonneg.mpr (ratio_ge (h.pos i) (h.le i))))
  linarith only [h₁]

theorem blend (h : Shift.Setup V q) (hc : Shift.Calibrated) (hX : X.PosSemidef) :
    α * mass (V * Vᴴ) q - b*(15/4)*X.trace.re +
      (∑ i, ((1-θ) * (ψ 0 (a*row V X i) - D*L (q i)*Δ (q i) (a*row V X i)) +
        θ*ψ (L (q i)) (p*row V X i))) ≤ log (V * Vᴴ).permanent.re := by
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h₁ := h.averaged_first hc hX
  have h₂ := h.averaged_second hc hX
  unfold α b
  have ht : 0 < θ := by norm_num [θ]
  have ht' : 0 < 1-θ := by norm_num [θ]
  linear_combination (1-θ) * h₁ + θ * h₂

theorem base_bound (hc : Shift.Calibrated) (hr : Condition) :
    BaseBound (15/4) (14/100) (59/100) (279849/5000000) := by
  intro n V X q hd hX hq hcap htr
  have h : Shift.Setup V q :=
    ⟨hd,fun i => by rw [hq]; exact response_pos _ _ (by norm_num),
        fun i => by rw [hq]; exact response_le _ _ (by norm_num),hcap⟩
  have hi (i : Fin n) := hr (row V X i) (q i) (row_nonneg V hX i) (h.pos i) (h.le i)
    (by rw [hq]; exact response_cases _ _ (by norm_num))
  have hs := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_add_distrib,sum_add_distrib] at hs
  have he : (∑ i, b * row V X i * q i) = b*(15/4)*X.trace.re := by
    rw [mul_assoc b (15/4),htr,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [he] at hs
  have hround := mul_le_mul_of_nonneg_right
    (show (279849:ℝ)/5000000 ≤ α by norm_num [α,κ,θ,D]) (frobSq_nonneg (V * Vᴴ) h.pos)
  rw [← le_log_iff_exp_le (one_pos.trans_le (one_le_permanent_of_corr
    (posSemidef_self_mul_conjTranspose V) hd)),cost]
  linarith only [hround,hs,blend h hc hX,square_budget h]

end Lieb.AllOrders
