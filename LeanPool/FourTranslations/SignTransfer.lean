/-
Copyright (c) 2026 k.a.256 and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: k.a.256 and contributors
-/
module

/-
Adapted from version 1.1.0 of * A four - piece lower bound for dissections between noncongruent
regular polygons*, https://github.com / kanicoro0 / regular - polygon - dissection / tree/
757b4a18eea87584707afe09edc34cd3d36325cd, under Apache 2.0. The upstream port isolates the
cyclotomic sign argument and transports a square under the two embeddings.
-/

public import LeanPool.FourTranslations.Conjugates
public import LeanPool.FourTranslations.Conductor

/-! # Separating the side ratio by signs of conjugates

Keep a real number when its image by the second embedding is still
real. The cotangents transform with one common sign, coming from i.
After a square the side ratio cannot account for opposite signs.
-/
@[expose] public section

namespace FourTranslations
open scoped ComplexConjugate Real
noncomputable section
namespace Conjugates
open UnitSigns

variable {m n s : ℕ}

theorem unit_power (m s : ℕ) : ‖step m ^ s‖ = 1 := by
  classical
  rw [norm_pow, step, rot_norm, one_pow]

theorem slope_sign (hm : 3 ≤ m) (co : s.Coprime m) :
    (Upper m s ∧ 0 < slope (step m ^ s)) ∨
    (¬ Upper m s ∧ slope (step m ^ s) < 0) := by
  classical
  obtain ⟨h1, h2⟩ := reduced_not_zero hm co
  have hm' : 0 < (m : ℝ) := by positivity
  have ht : (s % m : ℕ) < m := Nat.mod_lt _ (by omega)
  have unit := unit_power m s
  rw [step_mod (by omega), step_pow] at unit ⊢
  let z := rot (2 * (↑(s % m) : ℝ) / m * π)
  rcases lt_or_gt_of_ne h2 with lo | hi
  · have h : (2 : ℝ) * ↑(s % m) / m < 1 := (div_lt_one hm').mpr (by exact_mod_cast lo)
    have im : 0 < z.im := by
      unfold z
      rw [im_rot]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_left Real.pi_pos h)
    exact .inl ⟨lo, div_pos (numerator_pos unit im.ne') im⟩
  have h : (1 : ℝ) < 2 * ↑(s % m) / m := (one_lt_div hm').mpr (by exact_mod_cast hi)
  have b : (2 : ℝ) * ↑(s % m) / m < 2 := (div_lt_iff₀ hm').mpr
    (mul_lt_mul_of_pos_left (by exact_mod_cast ht) (by norm_num))
  have im : z.im < 0 := by
    unfold z
    rw [im_rot]
    rw [← neg_pos,← Real.sin_two_pi_sub]
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (mul_lt_mul_of_pos_right b Real.pi_pos))
      (by linarith only [lt_mul_of_one_lt_left Real.pi_pos h])
  exact .inr ⟨not_lt.mpr hi.le, div_neg_of_pos_of_neg (numerator_pos unit im.ne) im⟩

variable {E : Type} [Field E] {i j : E →+* ℂ} {r t : ℝ}

theorem area_conjugate_sq {ε : ℝ} (sign : ε = 1 ∨ ε = -1)
    (hi : Links i j Complex.I ((ε : ℂ) * Complex.I))
    (a : Links i j (step m) (step m ^ s)) (b : Links i j (step n) (step n ^ s))
    (c : Links i j (↑(r ^ 2 : ℝ)) (↑(t ^ 2 : ℝ))) (area : m * slope (step m) = n * slope (step n) *
      r ^ 2) :
    m * slope (step m ^ s) = n * slope (step n ^ s) * t ^ 2 := by
  classical
  have p := (Links.nat m).mul (a.cot (rot_norm _) (unit_power _ _) sign hi)
  simp only [Complex.ofReal_pow] at c
  have q := ((Links.nat n).mul (b.cot (rot_norm _) (unit_power _ _) sign hi)).mul c
  have area' : (m : ℂ) * ↑(slope (step m)) = n * ↑(slope (step n)) * (r : ℂ) ^ 2 := by
    exact_mod_cast area
  have e := (p.congr area' rfl).unique q
  have d : m * (ε * slope (step m ^ s)) = n * (ε * slope (step n ^ s)) * t ^ 2 := by
    exact_mod_cast e
  rcases sign with rfl | rfl <;> simpa using d

theorem opposite (hm : 3 ≤ m) (hn : 3 ≤ n) (cm : s.Coprime m) (cn : s.Coprime n)
    (diff : ¬(Upper m s ↔ Upper n s)) (t : ℝ) :
    m * slope (step m ^ s) ≠ n * slope (step n ^ s) * t ^ 2 := by
  classical
  have p : 0 < (m : ℝ) := by positivity
  have q : 0 < (n : ℝ) := by positivity
  rcases slope_sign hm cm with ⟨u, x⟩|⟨u, x⟩ <;> rcases slope_sign hn cn with ⟨v, y⟩|⟨v, y⟩
  · exact (diff (iff_of_true u v)).elim
  · exact ((mul_nonpos_of_nonpos_of_nonneg
      (mul_neg_of_pos_of_neg q y).le (sq_nonneg t)).trans_lt (mul_pos p x)).ne'
  · exact ((mul_neg_of_pos_of_neg p x).trans_le
      (mul_nonneg (mul_pos q y).le (sq_nonneg t))).ne
  exact (diff (iff_of_false u v)).elim

end Conjugates
end
end FourTranslations
