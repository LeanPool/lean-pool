/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ExpGrid

/-! # Cold Gaussian weights from finite rational parameter enclosures
Only approximations to the physical parameters enter the executable evaluator.
No oracle for a Gaussian probability or likelihood table is used. -/

@[expose] public section

namespace C200.Coding.Resource
/-- Nonnegative exponential tails are 1-Lipschitz in their positive exponent. -/
theorem expneg_lip {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.exp (-x) - Real.exp (-y) ≤ y - x := by
  let h := y - x
  have eq : -y = -x + (-h) := by dsimp [h]; ring
  rw [eq, Real.exp_add]
  have e1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have e2 : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp [h]; linarith)
  have e3 := Real.add_one_le_exp (-h)
  nlinarith [mul_nonneg (sub_nonneg.mpr e1) (sub_nonneg.mpr e2)]
/-- Lower/upper possible distances from z to the closed parameter cell. -/
def distEnds (z : ℤ) (l u : ℚ) : ℚ×ℚ :=
  (max 0 (max (l - z) (z - u)), max |(z : ℚ) - l| |(z : ℚ) - u|)
theorem dist_ends {l u : ℚ} (hu : l ≤ u) (z : ℤ) :
    0 ≤ (distEnds z l u).1 ∧ (distEnds z l u).2 - (distEnds z l u).1 ≤ u - l := by
  constructor
  · exact le_max_left ..
  dsimp [distEnds]
  rcases le_total (z : ℚ) l with h|h
  · rw [abs_of_nonpos (by linarith : (z : ℚ) - l ≤ 0), abs_of_nonpos (by
    linarith : (z : ℚ) - u ≤ 0)]
    have := le_max_right (0 : ℚ) (max (l - z) (z - u))
    have := le_max_left (l - z) (z - u)
    rcases max_cases (-((z : ℚ) - l)) (-((z : ℚ) - u)) with h|h <;> rw [h.1] <;> linarith
  rcases le_total (z : ℚ) u with h'|h'
  · rw [abs_of_nonneg (by linarith : (0 : ℚ) ≤ z - l), abs_of_nonpos (by
    linarith : (z : ℚ) - u ≤ 0)]
    have := le_max_left (0 : ℚ) (max (l - z) (z - u))
    rcases max_cases ((z : ℚ) - l) (-((z : ℚ) - u)) with k|k <;> rw [k.1] <;> linarith
  · rw [abs_of_nonneg (by linarith : (0 : ℚ) ≤ z - l), abs_of_nonneg (by
    linarith : (0 : ℚ) ≤ z - u)]
    have := le_max_right (0 : ℚ) (max (l - z) (z - u))
    have := le_max_right (l - z) (z - u)
    rcases max_cases ((z : ℚ) - l) ((z : ℚ) - u) with k|k <;> rw [k.1] <;> linarith
theorem dist_true {l u : ℚ} {v : ℝ} (hl : (l : ℝ) ≤ v) (hu : v ≤ u) (z : ℤ) :
    ((distEnds z l u).1 : ℝ) ≤ |(z : ℝ) - v| ∧ |(z : ℝ) - v| ≤ ((distEnds z l u).2 : ℝ) := by
  dsimp [distEnds]; push_cast
  refine ⟨max_le (abs_nonneg _) (max_le ?_ ?_), ?_⟩
  · linarith [neg_le_abs ((z : ℝ) - v)]
  · linarith [le_abs_self ((z : ℝ) - v)]
  · apply abs_le.mpr
    have := le_max_right |(z : ℝ) - (l : ℝ)| |(z : ℝ) - (u : ℝ)|
    have := le_max_left |(z : ℝ) - (l : ℝ)| |(z : ℝ) - (u : ℝ)|
    constructor <;> linarith [le_abs_self ((z : ℝ) - (l : ℝ)), neg_le_abs ((z : ℝ) - (u : ℝ))]
/-- Compute enclosed endpoints for exp(-(z-u)^2/(2T)). -/
def weightEnds (z : ℤ) (l u tl tu : ℚ) (p : ℕ) : ℚ×ℚ :=
  let s := distEnds z l u
  ((expEnclose (s.2 ^ 2 / (2 * tl)) p).1, (expEnclose (s.1 ^ 2 / (2 * tu)) p).2)
/-- Every actual parameter in the two supplied rational cells shares the same
computed enclosure, even when the parameter cell straddles the integer z. -/
theorem weight_true (z : ℤ) {v T : ℝ} {l u tl tu : ℚ} (hl : (l : ℝ) ≤ v) (hu : v ≤ u)
    (hT : 0 < tl) (ht : (tl : ℝ) ≤ T) (ht' : T ≤ tu) (p : ℕ) :
    ((weightEnds z l u tl tu p).1 : ℝ) ≤ Real.exp (-((z : ℝ) - v) ^ 2 / (2 * T)) ∧
    Real.exp (-((z : ℝ) - v) ^ 2 / (2 * T)) ≤ ((weightEnds z l u tl tu p).2 : ℝ) := by
  have htl : (0 : ℝ) < tl := by exact_mod_cast hT
  have tp := htl.trans_le ht
  have tu' : 0 < tu := by exact_mod_cast tp.trans_le ht'
  obtain ⟨a, b⟩ := dist_true hl hu z
  have dd := dist_ends (by exact_mod_cast hl.trans hu) z
  have dn : (0 : ℝ) ≤ (distEnds z l u).1 := by exact_mod_cast dd.1
  have alo := expEnclose_spec (div_nonneg (sq_nonneg (distEnds z l u).2) (by
    positivity : (0 : ℚ) ≤ 2 * tl)) p
  have ahi := expEnclose_spec (div_nonneg (sq_nonneg (distEnds z l u).1) (by
    positivity : (0 : ℚ) ≤ 2 * tu)) p
  refine ⟨alo.1.trans (Real.exp_le_exp.mpr ?_), (Real.exp_le_exp.mpr ?_).trans ahi.2.1⟩
  · push_cast
    rw [neg_div, neg_le_neg_iff]
    apply div_le_div₀ (sq_nonneg _) _ (by positivity) (by linarith)
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
  · push_cast
    rw [neg_div, neg_le_neg_iff]
    apply div_le_div₀ (sq_nonneg _) _ (by positivity) (by linarith)
    simpa [sq_abs] using pow_le_pow_left₀ dn a 2
end C200.Coding.Resource
