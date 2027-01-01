/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Variation
public import LeanPool.LiYau.Form.EntropyTaylor

/-! # Quadratic expansion of the variance pairing -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section

theorem variance_taylor {M u z : ℝ} (hu : |u| ≤ M) (hz : |z| ≤ 1) (v w : ℝ) :
    |z*v^2 - z*u^2 - 2*(w*u)*(v-u)| ≤ (M+1)*((z-w)^2+(v-u)^2) := by
  rw [show z*v^2 - z*u^2 - 2*(w*u)*(v-u) = z*(v-u)^2+u*(2*(z-w)*(v-u)) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_pow,sq_abs]
  have e : |2*(z-w)*(v-u)| ≤ (z-w)^2+(v-u)^2 := by
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg ((z-w)+(v-u))],
      by nlinarith [sq_nonneg ((z-w)-(v-u))]⟩
  apply (add_le_add (mul_le_mul_of_nonneg_right hz (sq_nonneg _))
    (mul_le_mul hu e (abs_nonneg _) ((abs_nonneg u).trans hu))).trans
  linarith [sq_nonneg (z-w)]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {u b : ℝ → Lp ℝ 2 μ} {u' b' A B : Lp ℝ 2 μ}
  {v z : ℝ → X → ℝ} {M s : ℝ}

theorem variance_pair_L2 (hu : HasDerivAt u u' s) (hb : HasDerivAt b b' s)
    (j : ∀ᶠ r in 𝓝 s, ⇑(u r) =ᵐ[μ] v r ∧ ⇑(b r) =ᵐ[μ] z r ∧
      (∀ x, |z r x| ≤ 1) ∧ ∃ c : Lp ℝ 2 μ, ⇑c =ᵐ[μ] fun x => (v r x) ^ 2)
    (m : 0 ≤ M) (p : ∀ x, |v s x| ≤ M)
    (ea : ⇑A =ᵐ[μ] fun x => (v s x) ^ 2)
    (eb : ⇑B =ᵐ[μ] fun x => 2 * (z s x * v s x)) :
    HasDerivAt (fun r => ∫ x, z r x * (v r x)^2 ∂μ) (inner ℝ A b' + inner ℝ B u') s := by
  have f := ((hasDerivAt_const s A).inner ℝ hb).add ((hasDerivAt_const s B).inner ℝ hu)
  simp only [inner_zero_left,add_zero] at f
  refine quadratic_deriv hu hb f (C := M+1) (by positivity) ?_
  obtain ⟨eu,ew,_⟩ := j.self_of_nhds
  filter_upwards [j] with r hr
  obtain ⟨ev,ez,hz,c,ec⟩ := hr
  exact variation_estimate (fun x => variance_taylor (p x) (hz x) (v r x) (z s x))
    eu ev ew ez ea eb ec

end
end LiYau.FormData.IsDirichlet
