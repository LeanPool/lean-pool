/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.CutInner

/-! # Gaining one inverse power by integration from a fixed positive time -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X : Type*} {U : Set X} {r a b B : ℝ} {k : ℕ}

private theorem power_deriv (hk : 0 < k) (p : 0 < a) :
    HasDerivAt (fun t => B/t^k) (-(k:ℝ)*B/a^(k+1)) a := by
  convert (hasDerivAt_const a B).div ((hasDerivAt_id' a).pow k) (by positivity : a^k ≠ 0) using 1
  rw [show k+1 = (k-1)+2 by omega,pow_add]
  have z : a^k = a^(k-1)*a := by rw [← pow_succ,Nat.sub_add_cancel hk]
  simp only [Pi.pow_apply,z,zero_mul,zero_sub,mul_one]
  field_simp

theorem power_gain {g : ℝ → ℝ} (hk : 0 < k) (p : 0 < a) (j : a ≤ b) (hB : 0 ≤ B)
    (q : ∀ t ∈ Icc a b, ∃ d, HasDerivAt g d t ∧ |d| ≤ B / t ^ (k + 1)) :
    |g a| ≤ |g b| + B/a^k := by
  rcases j.eq_or_lt with rfl|j
  · exact le_add_of_nonneg_right (by positivity)
  have f (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ d, HasDerivAt g d t ∧ |d| ≤ (k:ℝ)*B/t^(k+1) := by
    obtain ⟨d,h,l⟩ := q t ht
    have u := p.trans_le ht.1
    exact ⟨d,h,l.trans (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left hB (by exact_mod_cast hk)) (by positivity))⟩
  have i := one_sided_mvt (g:=fun t => B/t^k-g t) j 0 (by
    intro t ht
    obtain ⟨d,h,l⟩ := f t ht
    exact ⟨_,(power_deriv hk (p.trans_le ht.1)).sub h,by
      rw [neg_mul,neg_div];linarith [(abs_le.mp l).1]⟩)
  have l := one_sided_mvt (g:=fun t => B/t^k+g t) j 0 (by
    intro t ht
    obtain ⟨d,h,l⟩ := f t ht
    exact ⟨_,(power_deriv hk (p.trans_le ht.1)).add h,by
      rw [neg_mul,neg_div];linarith [(abs_le.mp l).2]⟩)
  have pb := p.trans j
  have v : 0 ≤ B/b^k := by positivity
  exact abs_le.mpr ⟨by linarith [neg_abs_le (g b)],by linarith [le_abs_self (g b)]⟩

end
end LiYau.FormData
