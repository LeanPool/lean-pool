/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.CurvaturePower.Extremals
public import LeanPool.CurvaturePower.LocalMaximum
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The rectangular elastica

The curve `dx = y² dy/√(c⁴ - y⁴)` is Euler's curve for `m = -2`. It gives `∫ ds/r²` the value
`4 (b - a)/c²`, the least among all the graphs over the same interval with the same end tangents.
-/

@[expose] public section

namespace CurvaturePower

open Real MeasureTheory Set

variable {a b : ℝ}

/-- The elastica: `dx = y² dy/√(c⁴ − y⁴)`. -/
def IsElastica (c : ℝ) (γ : Curve a b) : Prop :=
  ∀ x ∈ Icc a b, 0 < γ.y x ∧ γ.y x < c ∧ γ.p x = √(c ^ 4 - γ.y x ^ 4) / γ.y x ^ 2

/-- The second derivative on the elastica. -/
theorem IsElastica.second_eq (hab : a < b) {c : ℝ} {γ : Curve a b} (h : IsElastica c γ) :
    ∀ x ∈ Icc a b, γ.q x = -(2 * c ^ 4 / γ.y x ^ 5) := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h x hx
  have hc : 0 < c ^ 4 - γ.y x ^ 4 := sub_pos.2 (pow_lt_pow_left₀ h2 h1.le (by norm_num))
  have hs := sqrt_pos.2 hc
  have d1 := (((γ.dy x hx).pow 4).const_sub (c ^ 4)).sqrt hc.ne'
  have d2 := d1.div ((γ.dy x hx).pow 2) (by simp only [Pi.pow_apply]; positivity)
  have d3 := (γ.dp x hx).congr_of_eventuallyEq_of_mem
    (f₁ := fun x ↦ √(c ^ 4 - γ.y x ^ 4) / γ.y x ^ 2)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ((h z hz).2.2).symm) hx
  have e := (uniqueDiffOn_Icc hab x hx).eq_deriv _ d3 d2
  rw [e, h3]
  have hsq := sq_sqrt hc.le
  simp only [Pi.pow_apply]
  generalize √(c ^ 4 - γ.y x ^ 4) = S at *
  rw [show c ^ 4 = S ^ 2 + γ.y x ^ 4 by linarith]
  field_simp
  push_cast
  ring

/-- On the elastica `∫ ds/r²` is `4 (b - a)/c²`. -/
theorem IsElastica.energy_eq (hab : a < b) {c : ℝ} {γ : Curve a b} (h : IsElastica c γ) :
    energy (-2) γ = 4 * (b - a) / c ^ 2 := by
  have hZ : ∀ x ∈ uIcc a b, density (-2) (γ.p x) (γ.q x) = 4 / c ^ 2 := by
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    obtain ⟨h1, h2, h3⟩ := h x hx
    have hc0 : 0 < c := h1.trans h2
    have hc : 0 ≤ c ^ 4 - γ.y x ^ 4 := (sub_pos.2 (pow_lt_pow_left₀ h2 h1.le (by norm_num))).le
    have h4 : 1 + γ.p x ^ 2 = (c / γ.y x) ^ 4 := by
      rw [h3, div_pow, sq_sqrt hc]
      field_simp
      ring
    rw [density, h4, IsElastica.second_eq hab h x hx, abs_neg, abs_of_pos (by positivity),
      show -(-2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, ← rpow_natCast (c / γ.y x),
      ← rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * ((3 * -2 + 1) / 2) = -((10 : ℕ) : ℝ) by norm_num,
      rpow_neg (by positivity), rpow_natCast]
    field_simp
    ring
  rw [energy, intervalIntegral.integral_congr hZ, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- The elastica does not make `∫ ds/r²` a maximum, not even among the curves near to it with
the same ends and end tangents. -/
theorem IsElastica.exists_near_energy_gt (hab : a < b) {c : ℝ} {γ : Curve a b}
    (h : IsElastica c γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ γ' : Curve a b, SameEnds γ γ' ∧ (∀ x ∈ Icc a b, |γ'.y x - γ.y x| ≤ δ ∧
      |γ'.p x - γ.p x| ≤ δ ∧ |γ'.q x - γ.q x| ≤ δ) ∧
      4 * (b - a) / c ^ 2 < energy (-2) γ' := by
  rw [← IsElastica.energy_eq hab h]
  refine exists_near_energy_gt_of_ne_zero hab (by norm_num) γ (fun x hx ↦ ?_) hδ
  obtain ⟨h1, h2, -⟩ := h x hx
  have hc0 : 0 < c := h1.trans h2
  rw [IsElastica.second_eq hab h x hx]
  exact neg_ne_zero.2 (by positivity)


/-- The elastica is Euler's curve for `m = −2`, with `A = −c/2`. -/
theorem IsElastica.isExtremal (hab : a < b) {c : ℝ} {γ : Curve a b} (h : IsElastica c γ) :
    IsExtremal (-2) (-(c / 2)) γ := by
  intro x hx
  obtain ⟨h1, h2, h3⟩ := h x hx
  have hc0 : 0 < c := h1.trans h2
  have hc : 0 ≤ c ^ 4 - γ.y x ^ 4 := (sub_pos.2 (pow_lt_pow_left₀ h2 h1.le (by norm_num))).le
  have h4 : 1 + γ.p x ^ 2 = (c / γ.y x) ^ 4 := by
    rw [h3, div_pow, sq_sqrt hc]
    field_simp
    ring
  rw [h4, IsElastica.second_eq hab h x hx, ← rpow_natCast (c / γ.y x), ← rpow_mul (by positivity),
    show ((4 : ℕ) : ℝ) * ((3 * -2 + 1) / (2 * -2)) = ((5 : ℕ) : ℝ) by norm_num, rpow_natCast]
  field_simp

/-- The elastica gives the least `∫ ds/r²`, not the greatest, among all the curves over the
same abscissae with the same end tangents. -/
theorem IsElastica.le_energy (hab : a < b) {c : ℝ} {γ γ' : Curve a b} (h : IsElastica c γ)
    (ht : SameTangents γ γ') : 4 * (b - a) / c ^ 2 ≤ energy (-2) γ' := by
  rw [← IsElastica.energy_eq hab h]
  exact ((h.isExtremal hab).minimum hab (by norm_num) ht).1

end CurvaturePower
