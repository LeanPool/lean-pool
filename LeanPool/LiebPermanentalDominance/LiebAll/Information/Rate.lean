/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Information.Average

/-! # A family of linear lower bounds for the logarithmic derivative

Both the moment Y and the derivative S are unnormalized. This also
covers a diagonal matrix, where the total squared mass W vanishes.
-/

public section
namespace Lieb.Information
open Matrix Finset Lieb.Frame Gaussian
open scoped ComplexOrder

variable {n : ℕ} {l t h R m v : ℝ} {A : Mat (n + 2)}

/-- The bounds on the scaled mass and trace quantities required by the information inequality. -/
structure Rate (l h R W Y S : ℝ) : Prop where
  nonneg : 0 ≤ Y
  le : Y ≤ W
  direct : Y ≤ R*h*S
  bound (m v : ℝ) (hm : 0 ≤ m) (hv : 0 ≤ v)
    (hg : ∀ t : ℝ, l ≤ t → t ≤ h → Radial (test t m v)) (a : ℝ) :
    R * (l*(1-h)) * (m*W + v*Y - (m+v)*penalty h*Y) +
      (2*a*Y - a^2*h*(h*W+(1-l)*Y)) ≤ R*S

theorem blend {P u d : ℝ} (ht : 0 < t) (hl : l ≤ t) (hh : t ≤ h) (hu : h < 1)
    (hd : 0 ≤ d) (hw : 0 ≤ u) (hr : u ≤ R)
    (hb : ∀ a : ℝ, P + (2*a*d - a^2*t*(t+(1-t)*d)) ≤ d/t) (a : ℝ) :
    R * P + (2*a*(u*d) - a^2*h*(h*u+(1-l)*(u*d))) ≤ R*(d/t) := by
  have h₁ : P ≤ d/t := by simpa using hb 0
  have h₂ : t*(t+(1-t)*d) ≤ h*(h+(1-l)*d) := by
    have := (hh.trans hu.le)
    have := ht.trans_le hh
    gcongr
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr)
  have h₅ := mul_le_mul_of_nonneg_left (hb a) hw
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_left h₃ hw]

theorem information_sum (ha : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (hdels : Deletion A) (hr : ∀ i, rowSq A 1 i ≤ R)
    (hl : 0 < l) (hlt : l ≤ t) (hth : t ≤ h) (hu : h < 1)
    (hm : 0 ≤ m) (hv : 0 ≤ v) (hg : Radial (test t m v)) (a : ℝ) :
    let W := mass A 1
    let Y := moment A (deficit A t)
    R * (l*(1-h)) * (m*W + v*Y - (m+v)*penalty h*Y) +
      (2*a*Y - a^2*h*(h*W+(1-l)*Y)) ≤ R*(∑ i, deficit A t i / t) := by
  have ht := hl.trans_le hlt
  have hu' := hth.trans_lt hu
  have hθ := mul_nonneg hl.le (sub_nonneg.mpr hu.le)
  have hs : l*(1-h) ≤ t*(1-t) := by gcongr
  have hw (i) := rowSq_nonneg A (q := 1) (fun _ => zero_le_one) i
  have h (i : Fin (n+2)) := blend ht hlt hth hu (deficit_nonneg ha hd ht hu' i)
    (hw i) (hr i) (P := l*(1-h) * ∑ j, off A i j *
      price m v h (deficit A t i) (deficit A t j))
    (fun b => le_trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (pair_lower ha hd ht hth hu hdels hm hv i) hθ) _)
      (row ha hd ht hu' hg hθ hs i b)) a
  dsimp only
  rw [← pairSum_eq ha.isHermitian]
  simpa only [pairSum, moment, mass, mul_sum, mul_assoc, sum_add_distrib, sum_sub_distrib,
    mul_add] using
    (sum_le_sum (s := univ) fun i _ => h i)

theorem rate (ha : A.PosSemidef) (hd : ∀ i, A i i = 1)
    (hdels : Deletion A) (hR : 0 < R) (hr : ∀ i, rowSq A 1 i ≤ R)
    (hl : 0 < l) (hlt : l ≤ t) (hth : t ≤ h) (hu : h < 1) :
    Rate l h R (mass A 1) (moment A (deficit A t)) (deriv (pathLogPer A) t) := by
  have ht := hl.trans_le hlt
  have hu' := hth.trans_lt hu
  have hw (i) := rowSq_nonneg A (q := 1) (fun _ => zero_le_one) i
  have hd' := deficit_nonneg ha hd ht hu'
  have he : deriv (pathLogPer A) t = ∑ i, deficit A t i / t := by
    rw [(hasDerivAt_pathLogPer ha hd ht hu'.le).deriv, ← sum_div, div_eq_inv_mul]
    rfl
  rw [he]
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (hw i) (hd' i)
  · refine sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) ?_
    have ha' := posSemidef_pathMat ha ht.le hu'.le
    have h₁ : 0 < (pathMat A t).permanent.re :=
      one_pos.trans_le (one_le_permanent_pathMat ha hd ht.le hu'.le)
    have h₂ : 0 ≤ (delMat i (pathMat A t)).permanent.re := by
      apply zero_le_one.trans
      exact one_le_permanent_of_corr (ha'.submatrix i.succAbove)
        (fun j => pathMat_apply_self hd t (i.succAbove j))
    exact sub_le_self _ (div_nonneg h₂ h₁.le)
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    calc
      _ ≤ R * (deficit A t i) := mul_le_mul_of_nonneg_right (hr i) (hd' i)
      _ = R*t*(deficit A t i/t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hth hR.le)
        (div_nonneg (hd' i) ht.le)
  · exact fun _ _ hm hv hg => information_sum ha hd hdels hr hl hlt hth hu hm hv (hg t hlt hth)

end Lieb.Information
