/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Shift.Subset
public import LeanPool.LiebPermanentalDominance.LiebAll.Permanent.Quadratic
public import LeanPool.LiebPermanentalDominance.LiebAll.Response.Monotone

/-! # Retention of the quadratic estimate after the first shift -/

public section
namespace Lieb.Shift
open Real Finset Matrix Lieb.Frame Lieb.Response
open scoped ComplexOrder

variable {n : ℕ} {V : Mat n} {q : Fin n → ℝ}

/-- The unit diagonal and positivity assumptions for the shifted frame estimate. -/
structure Setup (V : Mat n) (q : Fin n → ℝ) : Prop where
  diag : ∀ i, (V * Vᴴ) i i = 1
  pos : ∀ i, 0 < q i
  le : ∀ i, q i ≤ 1
  cap : Capped V q (15/4)

namespace Setup

theorem row (h : Setup V q) (i : Fin n) :
    rowSq (V * Vᴴ) q i ≤ q i * (15/4 - q i) := by
  rw [rowSq_eq (posSemidef_self_mul_conjTranspose V).isHermitian h.diag]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h.cap.load_le h.diag i) le_rfl) (h.pos i).le

theorem bound (h : Setup V q) {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i)
    (hu : ∀ i, t i ≤ q i) (i : Fin n) :
    rowSq (V * Vᴴ) t i ≤ 11/4 := by
  have hm : rowSq (V * Vᴴ) t i ≤ rowSq (V * Vᴴ) q i := by
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul (hu i) (hu j) (ht j) (h.pos i).le) (off_nonneg _ _ _)
  exact (hm.trans (h.row i)).trans (by nlinarith [h.le i, mul_self_nonneg (1-q i)])

theorem retain (h : Setup V q) (t : Fin n → ℝ) {d : ℝ}
    (ht : ∀ i, 0 ≤ t i) (hu : ∀ i, t i ≤ d) (hd : d ≤ 1) :
    κ*d^2 * mass (V * Vᴴ) q - ∑ i, d*L (q i)*(d-t i) ≤
      log (thin (V * Vᴴ) (fun i => q i*t i)).permanent.re := by
  have ha := (posSemidef_self_mul_conjTranspose V).isHermitian
  have hk : 0 < κ := by norm_num [κ]
  have hp (i) := mul_nonneg (h.pos i).le (ht i)
  have hle (i) := mul_le_of_le_one_right (h.pos i).le ((hu i).trans hd)
  refine le_trans ?_ (quadratic_thin h.diag hp (fun i => (hle i).trans (h.le i)) (h.bound hp hle))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_thin ha (fun i => (h.pos i).le) t hu) hk.le)
  rw [mul_sub κ, ← mul_assoc κ, ← mul_assoc κ (2*d), mul_sum]
  refine sub_le_sub le_rfl (sum_le_sum fun i _ => ?_)
  have hd₀ := (ht i).trans (hu i)
  have hi := mul_le_mul_of_nonneg_left (h.row i)
    (show 0 ≤ 2*κ*d*(d-t i) from mul_nonneg (by positivity) (sub_nonneg.mpr (hu i)))
  unfold L
  linarith only [hi]

theorem first_shift (h : Setup V q) (hc : Calibrated) (w : Fin n → ℂ) :
    κ*D^2 * mass (V * Vᴴ) q - Phase.energy w +
      (∑ i, (max (f (‖(V *ᵥ w) i‖^2) - 0) 0 -
        D*L (q i)*max (D - g (‖(V *ᵥ w) i‖^2)/q i) 0)) ≤ log (V * Vᴴ).permanent.re := by
  let u := fun i => ‖(V *ᵥ w) i‖^2
  choose p hp hg using fun i => hc (u i) (sq_nonneg _)
  let t := fun i => min D (g (u i)/q i)
  have ht (i) : 0 ≤ t i :=
    le_min (by norm_num [D]) (div_nonneg (g_pos _) (h.pos i).le)
  have hu (i) : t i ≤ D := min_le_left _ _
  have hle (i) : q i*t i ≤ (p i).prob := by
    rw [mul_comm]
    exact ((le_div_iff₀ (h.pos i)).mp (min_le_right D _)).trans (hg i)
  have hr := h.retain t ht hu (by norm_num [D])
  have hdet := deterministic (w := w) h.diag p
    (fun i => mul_nonneg (h.pos i).le (ht i)) hle (fun i => f (u i)) hp
  have he (i) : max (D-g (u i)/q i) 0 = D-t i := by
    unfold t
    rcases le_total D (g (u i)/q i) with he|he
    · rw [min_eq_left he,max_eq_right (sub_nonpos.mpr he),sub_self]
    · rw [min_eq_right he,max_eq_left (sub_nonneg.mpr he)]
  have hf (i) : max (f (u i)-0) 0 = f (u i) := by
    have hi := f_mono (u := 0) le_rfl (show 0 ≤ u i from sq_nonneg _)
    rw [show f 0 = 0 by norm_num [f]] at hi
    rw [sub_zero, max_eq_left hi]
  change _ + (∑ i, (max (f (u i)-0) 0 - D*L (q i)*max (D-g (u i)/q i) 0)) ≤ _
  simp only [hf,he,sum_sub_distrib]
  linarith only [hr,hdet]

end Setup
end Lieb.Shift
