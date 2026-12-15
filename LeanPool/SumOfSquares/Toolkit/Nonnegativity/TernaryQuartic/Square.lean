/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.Binary
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.NormalForm

/-!
# Ternary quartics: a square leading coefficient

* `SoS.TernaryQuartic.isSumSq_quad_of_eq_C_mul_perpForm_sq`: `quad u p q r` is a sum of squares
  when `p = α ℓ ^ 2` with `α ≥ 0` and `ℓ = perpForm v`, `r ≥ 0`, and `q ^ 2 ≤ p r` on `ℝ²`.

**Proof.** If `α = 0`, then `q = 0` and `quad u p q r = r`, a nonnegative binary form. Otherwise
`q` vanishes at `v`, so `q = ℓ m` (`SoS.TernaryQuartic.exists_eq_perpForm_mul`), and
`quad u p q r = (√α u ℓ + m / √α) ^ 2 + (α r - m ^ 2) / α`, where
`ℓ ^ 2 (α r - m ^ 2) = p r - q ^ 2` is nonnegative, so `α r - m ^ 2` is a nonnegative binary form
(`SoS.TernaryQuartic.nonneg_of_perpForm_sq_mul_nonneg`, `SoS.isSumSq_binary_form`).
-/

@[expose] public section

namespace SoS.TernaryQuartic

open MvPolynomial

/-- `quad u p q r` is a sum of squares when `p = α * perpForm v ^ 2` with `α ≥ 0`, `r ≥ 0`, and
`q ^ 2 ≤ p r` on `ℝ²`, for binary forms `q` and `r` of degrees `3` and `4`. -/
theorem isSumSq_quad_of_eq_C_mul_perpForm_sq (u : MvPolynomial (Fin 3) ℝ)
    {p q r : MvPolynomial (Fin 2) ℝ} (hq : q.IsHomogeneous 3) (hr : r.IsHomogeneous 4)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) {α : ℝ} (hα : 0 ≤ α) (hp : p = C α * perpForm v ^ 2)
    (hr0 : ∀ w, 0 ≤ eval w r) (hD : ∀ w, eval w q ^ 2 ≤ eval w p * eval w r) :
    IsSumSq (quad u p q r) := by
  subst hp
  rcases hα.eq_or_lt with rfl | hα
  · have hq0 : q = 0 := MvPolynomial.funext fun w ↦ by
      have h := hD w
      simp only [map_zero, zero_mul] at h ⊢
      exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h (sq_nonneg _))
    subst hq0
    simpa [quad] using (isSumSq_binary_form (d := 2) hr fun t ↦ hr0 _).map (rename Fin.succ)
  have hqv : eval v q = 0 := by
    have hℓ : eval v (perpForm v) = 0 := by rw [eval_perpForm]; ring
    have h := hD v
    rw [eval_mul, eval_pow, hℓ] at h
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (by simpa using h) (sq_nonneg _))
  obtain ⟨m, hm, rfl⟩ := exists_eq_perpForm_mul (d := 2) hq hv hqv
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = α :=
    ⟨√α, Real.sqrt_pos.2 hα, Real.sq_sqrt hα.le⟩
  have hGh : (C (s ^ 2) * r - m ^ 2).IsHomogeneous (2 * 2) := (hr.C_mul _).sub (hm.pow 2)
  have hG : ∀ w, 0 ≤ eval w (C (s ^ 2) * r - m ^ 2) :=
    nonneg_of_perpForm_sq_mul_nonneg hv fun w ↦ by
      have h : perpForm v ^ 2 * (C (s ^ 2) * r - m ^ 2) =
          C (s ^ 2) * perpForm v ^ 2 * r - (perpForm v * m) ^ 2 := by ring
      rw [h, eval_sub, eval_mul, eval_pow]
      exact sub_nonneg.2 (hD w)
  have h1 : C s * C s⁻¹ = (1 : MvPolynomial (Fin 3) ℝ) := by
    rw [← map_mul, mul_inv_cancel₀ hs.ne', map_one]
  have key : quad u (C (s ^ 2) * perpForm v ^ 2) (perpForm v * m) r =
      (C s * u * rename Fin.succ (perpForm v) + C s⁻¹ * rename Fin.succ m) ^ 2 +
        C s⁻¹ ^ 2 * rename Fin.succ (C (s ^ 2) * r - m ^ 2) := by
    simp only [quad, map_sub, map_mul, map_pow, rename_C]
    linear_combination (-(2 * u * rename Fin.succ (perpForm v) * rename Fin.succ m) -
      rename Fin.succ r * (1 + C s * C s⁻¹)) * h1
  rw [key]
  exact (IsSumSq.sq _).add ((IsSumSq.sq _).mul
    ((isSumSq_binary_form hGh fun t ↦ hG _).map (rename Fin.succ)))

end SoS.TernaryQuartic
