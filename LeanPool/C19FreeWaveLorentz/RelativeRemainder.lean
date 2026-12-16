/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19FreeWaveLorentz.PairedCalibration
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Second-order splitting between two centered branches

A pointwise remainder on each dispersion law would swamp the difference
when the spatial symbols coalesce. Bounding the derivative of the remainder
first gives an error proportional to the symbol gap itself.
-/

@[expose] public section

namespace LeanLorentz

private theorem sine_quintic (x : ℝ) (hx : x ∈ Set.Icc 0 1) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f (z : ℝ) := z - z ^ 3 / 6 + z ^ 5 / 120 - Real.sin z
  have hd (z : ℝ) : HasDerivAt f
      (1 - 3 * z ^ 2 / 6 + 5 * z ^ 4 / 120 - Real.cos z) z := by
    have h := hasDerivAt_id' z
    convert (((h.sub ((h.pow 3).div_const 6)).add ((h.pow 5).div_const 120)).sub
      (Real.hasDerivAt_sin z)) using 1
    ring
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hd z).deriv]
    have hz' : z ∈ Set.Icc (0 : ℝ) 1 := interior_subset hz
    have h0 : 0 ≤ z / 2 := by linarith [hz'.1]
    have h1 : z / 2 ≤ 1 := by linarith [hz'.2]
    have hpos : 0 ≤ z / 2 - (z / 2) ^ 3 / 6 := by
      nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) h0, h0]
    have he : Real.cos z = 1 - 2 * Real.sin (z / 2) ^ 2 := by
      rw [← Real.cos_two_mul_eq_one_sub, show 2 * (z / 2) = z by ring]
    rw [he]
    nlinarith only [pow_le_pow_left₀ hpos (Real.sin_ge_sub_cube h0) 2, sq_nonneg (z ^ 3)]
  have h := hm (show 0 ∈ Set.Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩) hx hx.1
  simpa [f, sub_nonneg] using h

/-- A fourth-order remainder relative to the squared-phase gap, even if
the endpoints of the interval approach one another arbitrarily fast. -/
theorem centered_relative_remainder (a b : ℝ) (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) (hab : a ≤ b) :
    let G := b ^ 2 - a ^ 2
    let R := 2 * (Real.cos a - Real.cos b) - G + (a ^ 2 + b ^ 2) / 12 * G
    0 ≤ R ∧ R ≤ b ^ 4 / 120 * G := by
  let f (z : ℝ) := -2 * Real.cos z - z ^ 2 + z ^ 4 / 12
  let g (z : ℝ) := b ^ 4 / 120 * z ^ 2 - f z
  have hd (z : ℝ) : HasDerivAt f (2 * Real.sin z - 2 * z + z ^ 3 / 3) z := by
    have h := hasDerivAt_id' z
    convert ((((Real.hasDerivAt_cos z).const_mul (-2)).sub (h.pow 2)).add
      ((h.pow 4).div_const 12)) using 1
    ring
  have hd' (z : ℝ) : HasDerivAt g
      (b ^ 4 / 120 * (2 * z) - (2 * Real.sin z - 2 * z + z ^ 3 / 3)) z := by
    convert ((((hasDerivAt_id' z).pow 2).const_mul (b ^ 4 / 120)).sub (hd z)) using 1
    ring
  have hf : MonotoneOn f (Set.Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hd z).deriv]
    have hz' : z ∈ Set.Icc (0 : ℝ) b := interior_subset hz
    linarith only [Real.sin_ge_sub_cube hz'.1]
  have hg : MonotoneOn g (Set.Icc 0 b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z _ => (hd' z).continuousAt.continuousWithinAt)
      (fun z _ => (hd' z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hd' z).deriv]
    have hz' : z ∈ Set.Icc (0 : ℝ) b := interior_subset hz
    have hs := sine_quintic z ⟨hz'.1, hz'.2.trans hb.2⟩
    linarith only [hs, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz'.1 hz'.2 4) hz'.1]
  have hl := hf ⟨ha.1, hab⟩ ⟨hb.1, le_rfl⟩ hab
  have hu := hg ⟨ha.1, hab⟩ ⟨hb.1, le_rfl⟩ hab
  dsimp only [g, f] at hl hu ⊢
  constructor <;> linarith only [hl, hu]

private theorem algebraic_secant_error {A B x y G D : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hD : 0 ≤ D)
    (ha : x ≤ A) (ha' : A ≤ (1 + x) * x)
    (hb : y ≤ B) (hb' : B ≤ (1 + y) * y) (hb'' : B ≤ 3 / 2 * y)
    (hg : D ≤ G) (hg' : G ≤ (1 + y) * D) (hg'' : G ≤ 3 / 2 * D)
    (hl : 0 ≤ D - G + (A + B) / 12 * G)
    (hu : D - G + (A + B) / 12 * G ≤ B ^ 2 / 120 * G) :
    |G - (1 + (x + y) / 12) * D| ≤ y ^ 2 * D := by
  have hy := hx.trans hxy
  have hG := hD.trans hg
  have hpos := mul_nonneg (sq_nonneg y) hD
  have hxy' : A + B - (x + y) ≤ 2 * y ^ 2 := by
    linarith only [ha', hb', pow_le_pow_left₀ hx hxy 2]
  have h₁ := mul_le_mul_of_nonneg_right hxy' hG
  have h₂ := mul_le_mul_of_nonneg_left hg'' (sq_nonneg y)
  have h₃ := mul_le_mul (show x + y ≤ 2 * y by linarith) (show G - D ≤ y * D by
    linarith only [hg']) (sub_nonneg.mpr hg) (by positivity)
  have h₄ := mul_le_mul (pow_le_pow_left₀ (hy.trans hb) hb'' 2) hg'' hG (by positivity)
  have h₅ := mul_le_mul (add_le_add ha hb) hg hD (by linarith)
  rw [abs_le]
  constructor
  · linarith only [hu, h₄, h₅, hpos]
  · linarith only [hl, h₁, h₂, h₃, hpos]

/-- Uniform two-point expansion for the inverse centered law. -/
theorem LowCentered.relative_error {dt X Y a b : ℝ}
    (ha : LowCentered dt X a) (hb : LowCentered dt Y b)
    (hx : 0 ≤ X) (hxy : X ≤ Y) :
    let D := dt ^ 2 * (Y - X)
    |(b ^ 2 - a ^ 2) - (1 + (dt ^ 2 * X + dt ^ 2 * Y) / 12) * D| ≤
      (dt ^ 2 * Y) ^ 2 * D := by
  have h0 : LowCentered dt 0 0 := ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
  have h₁ := (h0.difference ha le_rfl hx).2
  have h₂ := (h0.difference hb le_rfl (hx.trans hxy)).2
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at h₁ h₂
  have hab := ha.ordered hb hxy
  have he : 2 * (Real.cos a - Real.cos b) = dt ^ 2 * (Y - X) := by
    linarith only [ha.2, hb.2]
  have hh := centered_relative_remainder a b ha.1 hb.1 hab
  have h := centered_secant_bounds a b ha.1 hb.1 hab
  rw [he] at hh h
  have hg := sub_nonneg.mpr (pow_le_pow_left₀ ha.1.1 hab 2)
  have hd := sq_nonneg dt
  apply algebraic_secant_error (mul_nonneg hd hx) (mul_le_mul_of_nonneg_left hxy hd)
    (mul_nonneg hd (sub_nonneg.mpr hxy)) ha.square_bounds.1 h₁ hb.square_bounds.1 h₂
    hb.square_bounds.2 _ (ha.difference hb hx hxy).2 _ hh.1
  · rw [show (b ^ 2) ^ 2 = b ^ 4 by ring]
    exact hh.2
  · linarith only [h.2, mul_nonneg (sq_nonneg a) hg]
  · have hsq : b ^ 2 ≤ 1 := by nlinarith [hb.1.1, hb.1.2]
    linarith only [h.1, mul_le_mul_of_nonneg_right hsq hg]

end LeanLorentz
