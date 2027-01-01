/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Band

/-! # Absorbing the mixed term in the logarithmic test -/

@[expose] public section

open Set Filter Topology Real
namespace LiYau.Tree
noncomputable section
namespace Band
variable (a ε δ : ℝ) {u : ℝ}


private theorem mixed {G B Z : ℝ} (g : 0 ≤ G) (b : 0 ≤ B)
    (e : |Z| ≤ √B * √G) (v : ℝ) : 2*v*Z ≤ v^2*G+B := by
  calc
    _ ≤ 2*|v| *|Z| := by simpa [abs_mul] using le_abs_self (2*v*Z)
    _ ≤ 2*|v| *(√B * √G) := mul_le_mul_of_nonneg_left e (by positivity)
    _ ≤ _ := by
      have z := sq_nonneg (|v| * √G - √B)
      rw [sub_sq,mul_pow,sq_abs,sq_sqrt g,sq_sqrt b] at z
      linarith

theorem estimate (p : 0 < δ) (c : ℝ) {G B Z : ℝ}
    (g : 0 ≤ G) (b : 0 ≤ B) (e : |Z| ≤ √B * √G) :
    δ*c^2*((angleD a ε δ u)^2 * G) ≤
      test a ε δ u * (2*c*Z) + c^2 * testD a ε δ u * G + 4*B := by
  have r : 0 < rate a ε δ u := by unfold rate; positivity
  have l : δ * rate a ε δ u ≤ 1 := by
    unfold rate
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg p.le (sq_nonneg ((log (u+ε)-a)/δ))]
  obtain ⟨j,k⟩ := weight_bounds a ε δ u
  let v := c/(u+ε)
  have m := mul_le_mul_of_nonneg_left (mixed g b e v) j
  have n := mul_le_mul_of_nonneg_right l (show 0 ≤ v^2*rate a ε δ u*G by positivity)
  have y := mul_le_mul_of_nonneg_right k b
  have z : δ*v^2*(rate a ε δ u)^2*G ≤
      -weight a ε δ u*(2*v*Z)+v^2*(rate a ε δ u+weight a ε δ u)*G+4*B := by
    linarith
  unfold angleD test testD
  unfold v at z
  simp only [div_eq_mul_inv,← inv_pow] at z ⊢
  linarith

end Band
end
end LiYau.Tree
