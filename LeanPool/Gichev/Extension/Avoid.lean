/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Quadratic
public import LeanPool.Gichev.Extension.ConeSection

/-!
# A point of a quadratic cone outside finitely many planes
-/

@[expose] public section

noncomputable section
namespace Niven
open MvPolynomial Conic Finset
/-- Exchange the first two spatial coordinates. -/
def flip (z : Fin 3 → ℝ) : Fin 3 → ℝ := ![z 1, z 0, z 2]
/-- Exchange the first two coordinates of the plane normal and keep its offset. -/
def planeFlip (p : (Fin 3 → ℝ) × ℝ) := (flip p.1, p.2)

theorem twice (z : Fin 3 → ℝ) : flip (flip z) = z := by
  funext i; fin_cases i <;> rfl

theorem flip_nonzero {z : Fin 3 → ℝ} (h : z ≠ 0) : flip z ≠ 0 := by
  intro he
  apply h
  rw [← twice z, he]
  funext i; fin_cases i <;> rfl

theorem avoid_K {t r : ℝ} (hr : 0 < r) (ht : r < t) (h1 : t < 1)
    (P : Finset ((Fin 3 → ℝ) × ℝ)) (hP : ∀ p ∈ P, p.1 ≠ 0) :
    ∃ z, unit z ∧ eval z (K t r) = 0 ∧
        ∀ p ∈ P, p.1 0 * z 0 + p.1 1 * z 1 + p.1 2 * z 2 ≠ p.2 := by
  classical
  have ha : 1 < (r - 1) / (r - t) := (lt_div_iff_of_neg (sub_neg.mpr ht)).mpr (by linarith)
  have hb : (r - 1) / r < 0 := div_neg_of_neg_of_pos (by linarith) hr
  have hh : ∀ p ∈ P.image planeFlip, p.1 ≠ 0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    exact flip_nonzero (hP q hq)
  obtain ⟨z, hu, hc, h⟩ := avoid_planes ha hb _ hh
  refine ⟨flip z, ?_, ?_, ?_⟩
  · simp [unit, flip] at hu ⊢
    linarith
  · have hn := sub_ne_zero.mpr (ht.trans h1).ne
    apply (mul_eq_zero.mp (show (r - 1) * _ = 0 from ?_)).resolve_left hn
    simp only [K, Q, map_add, map_mul, map_pow, eval_C, eval_X]
    change (r - 1) * (1 / r * z 1 ^ 2 + 1 / (r - t) * z 0 ^ 2 + 1 / (r - 1) * z 2 ^ 2) = 0
    rw [mul_add, mul_add, ←mul_assoc, ←mul_assoc, ←mul_assoc, ←mul_div_assoc,
      ←mul_div_assoc, ←mul_div_assoc, mul_one, div_self hn, one_mul]
    unfold cone at hc
    linear_combination hc
  · intro p hp he
    apply h (planeFlip p) (mem_image_of_mem _ hp)
    simp [planeFlip, flip] at he ⊢
    linarith
end Niven
end
