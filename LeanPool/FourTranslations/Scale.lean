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

public import LeanPool.FourTranslations.SignTransfer

/-! # Separation of the side lengths of distinct regular polygons

Among even orders (4, 12) is exceptional for the sign argument. Use
two embeddings of the 24th cyclotomic field which agree at order 12
and have opposite values at an eighth root. The real fixed field
contains √3 but not √2.
-/
@[expose] public section

namespace FourTranslations
open scoped ComplexConjugate Real
noncomputable section
namespace Conjugates
open UnitSigns

theorem eighth : step 8 ^ 13 = -step 8 := by
  classical
  rw [step_mod (by decide : 0 < 8)]
  have h : step 8 ^ 4 = -1 := by
    rw [step_pow]
    norm_num
  change step 8 ^ (4 + 1) = _
  rw [pow_succ, h, neg_one_mul]

theorem special :
    ∃ A : Subfield ℝ, (∀ d : ℕ, d ∣ 12 → 2 / (d : ℝ) ∈ allowed A) ∧
      Real.sqrt 3 ∈ A ∧ Real.sqrt 2 ∉ A := by
  classical
  have hn : 0 < 24 := by decide
  obtain ⟨E, inst, i, j, z⟩ := pair hn (by decide : Nat.Coprime 13 24)
  have h (d : ℕ) (hd : d ∣ 12) : Links i j (step d) (step d) := by
    have e := z.reduce hn (hd.trans (by decide : 12 ∣ 24))
    have pow := ((step_primitive (Nat.pos_of_dvd_of_pos hd (by decide))).pow_eq_one_iff_dvd
      12).mpr hd
    rw [show 13 = 12 + 1 by rfl, pow_succ, pow, one_mul] at e
    exact e
  let A := fixed i j
  have turn (d : ℕ) (hd : d ∣ 12) : 2 / (d : ℝ) ∈ allowed A :=
    (h d hd).fixed_turn (by simpa using h 4 (by decide))
  refine ⟨A, turn, ?_, ?_⟩
  · have c : (step 12).re ∈ A := (turn 12 (by decide)).1
    rw [step, re_rot, show 2 / (↑(12 : ℕ) : ℝ) * π = π / 6 by push_cast; ring,
      Real.cos_pi_div_six] at c
    simpa using A.add_mem c c
  intro bad
  have e := z.reduce hn (by decide : 8 ∣ 24)
  rw [eighth] at e
  have f := e.re (rot_norm _) (by rw [norm_neg]; exact rot_norm _)
  have c : (step 8).re ∈ A := by
    rw [step, re_rot, show 2 / (↑(8 : ℕ) : ℝ) * π = π / 4 by push_cast; ring, Real.cos_pi_div_four]
    exact A.div_mem bad (by simpa only [one_add_one_eq_two] using A.add_mem A.one_mem A.one_mem)
  have k := Complex.ofReal_injective (f.unique (mem_fixed.mp c))
  rw [Complex.neg_re, step, re_rot, show 2 / (↑(8 : ℕ) : ℝ) * π = π / 4 by push_cast; ring,
    Real.cos_pi_div_four] at k
  linarith [show 0 < Real.sqrt 2 by positivity]

theorem no_root_two {A : Subfield ℝ} (bad : Real.sqrt 2 ∉ A)
    {x : ℝ} (hx : x ∈ A) (sq : x ^ 2 = 2) : False := by
  classical
  have e := sq.trans (Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq | eq
  · exact bad (eq ▸ hx)
  exact bad (by simpa [eq] using A.neg_mem hx)

theorem four_twelve {r : ℝ}
    (area : (4 : ℝ) * slope (step 4) = 12 * slope (step 12) * r ^ 2) :
    ((3 + Real.sqrt 3) * r) ^ 2 = 2 := by
  classical
  have a : slope (step 4) = 1 := by simp [slope]
  have b : slope (step 12) = 2 + Real.sqrt 3 := by
    simp only [slope, step, re_rot, im_rot]
    push_cast
    rw [show 2 / (12 : ℝ) * π = π / 6 by ring, Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  have t : (3 + Real.sqrt 3) ^ 2 = 6 * (2 + Real.sqrt 3) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)]
  rw [mul_pow, t]
  rw [a, b] at area
  linarith

theorem normalize {a b L M : ℝ} (h : 0 < L) (e : a * L ^ 2 = b * M ^ 2) :
    a = b * (M / L) ^ 2 := by
  classical
  rw [div_pow,← mul_div_assoc,← e, mul_div_cancel_right₀ _ (by positivity)]

end Conjugates
end
end FourTranslations
