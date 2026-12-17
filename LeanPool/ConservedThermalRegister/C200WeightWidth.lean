/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WeightEnvelope

/-! # Quantitative precision of cold ordinate enclosures -/

@[expose] public section

namespace C200.Coding.Resource
private theorem quadratic_cell {a b tl tu e D : ℚ} (ap : 0 ≤ a) (ab : a ≤ b) (bd : b ≤ D)
    (sep : b - a ≤ e) (tp : 0 < tl) (tlu : tl ≤ tu) (tw : tu - tl ≤ e) :
    b ^ 2 / (2 * tl) - a ^ 2 / (2 * tu) ≤ e * (2 * D) / (2 * tl) + D ^ 2 * e / (2 * tl * tl) := by
  have tu0 := tp.trans_le tlu
  have e0 : 0 ≤ e := by linarith
  calc
    _ = ((b - a) * (b + a)) / (2 * tl) + a ^ 2 * (tu - tl) / (2 * tl * tu) := by field_simp; ring
    _ ≤ _ := by
      apply add_le_add
      · apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul sep (by linarith) (by linarith) e0
      · apply div_le_div₀ (by positivity) _ (by positivity) _
        · exact mul_le_mul (pow_le_pow_left₀ ap (ab.trans bd) _) tw (by linarith) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_left tlu (by positivity)
/-- Exponential plus parameter interval width: 2 grid epsilons and the displacement
of the squared-over-temperature exponent. The constants are explicit and polynomial
in a bound on the retained lattice coordinate. -/
theorem weight_width (z : ℤ) {l u tl tu e D : ℚ} (lu : l ≤ u) (de : u - l ≤ e)
    (tp : 0 < tl) (tlu : tl ≤ tu) (dt : tu - tl ≤ e) (bd : (distEnds z l u).2 ≤ D) (p : ℕ) :
    (weightEnds z l u tl tu p).2 - (weightEnds z l u tl tu p).1 ≤
      2 / (2 : ℚ) ^ p + e * (2 * D) / (2 * tl) + D ^ 2 * e / (2 * tl * tl) := by
  let a := (distEnds z l u).1; let b := (distEnds z l u).2
  have ap : 0 ≤ a := (dist_ends lu z).1
  have ab : a ≤ b := by
    have g := dist_true (v := (l : ℝ)) (le_refl _) (by exact_mod_cast lu) z
    exact_mod_cast g.1.trans g.2
  have sep : b - a ≤ e := (dist_ends lu z).2.trans de
  have tp' := tp.trans_le tlu
  let X := a ^ 2 / (2 * tu)
  let Y := b ^ 2 / (2 * tl)
  have xp : 0 ≤ X := by dsimp [X]; positivity
  have yp : 0 ≤ Y := by dsimp [Y]; positivity
  have xy : X ≤ Y := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ ap ab 2) (by positivity) (by
    linarith)
  have diff := quadratic_cell ap ab bd sep tp tlu dt
  obtain ⟨xlo, xhi, xw⟩ := expEnclose_spec xp p
  obtain ⟨ylo, yhi, yw⟩ := expEnclose_spec yp p
  have v := expneg_lip (by exact_mod_cast xp : (0 : ℝ) ≤ X) (by exact_mod_cast xy : (X : ℝ) ≤ Y)
  let eps : ℚ := 1 / 2 ^ p
  let A : ℚ := e * (2 * D) / (2 * tl) + D ^ 2 * e / (2 * tl * tl)
  have dx : ((expEnclose X p).2 : ℝ) - ((expEnclose X p).1 : ℝ) ≤ (eps : ℝ) := by
    rw [←Rat.cast_sub]; exact Rat.cast_le.mpr xw
  have dy : ((expEnclose Y p).2 : ℝ) - ((expEnclose Y p).1 : ℝ) ≤ (eps : ℝ) := by
    rw [←Rat.cast_sub]; exact Rat.cast_le.mpr yw
  have d : (Y : ℝ) - X ≤ (A : ℝ) := by rw [←Rat.cast_sub]; exact Rat.cast_le.mpr diff
  have fr : ((expEnclose X p).2 : ℝ) - (expEnclose Y p).1 ≤ 2 * (eps : ℝ) + (A : ℝ) := by
    linarith only [dx, dy, v, d, xlo, yhi]
  have fq : (expEnclose X p).2 - (expEnclose Y p).1 ≤ 2 * eps + A := by
    apply (Rat.cast_le (K := ℝ)).mp; simpa only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_ofNat] using fr
  change (expEnclose X p).2 - (expEnclose Y p).1 ≤ _
  trans 2 * eps + A
  · exact fq
  · dsimp only [eps, A]; ring_nf; exact le_rfl
end C200.Coding.Resource
