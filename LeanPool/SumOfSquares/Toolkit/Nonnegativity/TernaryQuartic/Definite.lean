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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.NormalForm
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.TwoZeros

/-!
# Ternary quartics: a definite leading coefficient

* `SoS.TernaryQuartic.isSumSq_quad_of_definite`: `quad u p q r` is a sum of squares when `p > 0`
  away from `0`, `q ^ 2 ≤ p r` on `ℝ²`, and `q(v) ^ 2 = p(v) r(v)` at some `v ≠ 0`. For `u = X 0`
  the form then has the second zero `(-q(v) / p(v), v)` ([XY17, Lemma 2, case (iii)]).

**Proof.** Shear: for a linear form `ℓ₁` with `ℓ₁(v) = q(v) / p(v)`,
`quad u p q r = quad (u + ℓ₁) p q' r'` with `q' = q - ℓ₁ p` and `r' = r - 2 ℓ₁ q + ℓ₁ ^ 2 p`, which
vanish at `v`, and `p r' - q' ^ 2 = p r - q ^ 2`. So `q' = ℓ Q` and `r' = ℓ ^ 2 R` for
`ℓ = perpForm v` (`SoS.TernaryQuartic.exists_eq_perpForm_mul`,
`SoS.TernaryQuartic.exists_eq_perpForm_sq_mul`, as `r' ≥ 0`), with `p R - Q ^ 2 ≥ 0`
(`SoS.TernaryQuartic.nonneg_of_perpForm_sq_mul_nonneg`), and
`SoS.TernaryQuartic.isSumSq_of_isHomogeneous_two` applies with `L = ℓ`.

## References

* [XY17] J. Xu and Y. Yao, *A proof of Hilbert's theorem on ternary quartic forms with the ladder
  technique*, arXiv:1701.08294 (2017).
-/

@[expose] public section

namespace SoS.TernaryQuartic

open MvPolynomial

/-- The shear `u ↦ u + ℓ₁` of `quad`. -/
private theorem quad_shear (u : MvPolynomial (Fin 3) ℝ) (ℓ₁ p q r : MvPolynomial (Fin 2) ℝ) :
    quad u p q r =
      quad (u + rename Fin.succ ℓ₁) p (q - ℓ₁ * p) (r - 2 * ℓ₁ * q + ℓ₁ ^ 2 * p) := by
  simp only [quad, map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring

/-- The case `q(v) = r(v) = 0`: then `q = ℓ Q` and `r = ℓ ^ 2 R` for `ℓ = perpForm v`. -/
private theorem isSumSq_quad_of_eval_eq_zero (u : MvPolynomial (Fin 3) ℝ)
    {p q r : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous 2) (hq : q.IsHomogeneous 3)
    (hr : r.IsHomogeneous 4) (hp0 : ∀ w, w ≠ 0 → 0 < eval w p)
    (hD : ∀ w, eval w q ^ 2 ≤ eval w p * eval w r) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hqv : eval v q = 0) (hrv : eval v r = 0) :
    IsSumSq (quad u p q r) := by
  have hr0 : ∀ w, 0 ≤ eval w r := by
    intro w
    by_cases hw : w = 0
    · simpa [hw] using (hr.eval_smul 0 w).ge
    · exact (mul_nonneg_iff_of_pos_left (hp0 w hw)).mp ((sq_nonneg _).trans (hD w))
  obtain ⟨Q, hQ, rfl⟩ := exists_eq_perpForm_mul (d := 2) hq hv hqv
  obtain ⟨R, hR, -, rfl⟩ := exists_eq_perpForm_sq_mul (d := 1) hr hr0 hv hrv
  have hQR (w : Fin 2 → ℝ) : eval w Q ^ 2 ≤ eval w p * eval w R := by
    have h := nonneg_of_perpForm_sq_mul_nonneg (g := p * R - Q ^ 2) hv (fun w ↦ ?_) w
    · simpa only [eval_sub, eval_mul, eval_pow, sub_nonneg] using h
    · have := hD w
      simp only [eval_sub, eval_mul, eval_pow] at this ⊢
      linear_combination this
  convert isSumSq_of_isHomogeneous_two u (rename Fin.succ (perpForm v)) hp hQ hR hp0 hQR using 1
  simp only [quad, map_mul, map_pow]
  ring

/-- `quad u p q r` is a sum of squares for binary forms `p`, `q`, `r` of degrees `2`, `3`, `4` with
`p > 0` away from `0`, `q ^ 2 ≤ p r` on `ℝ²`, and `q(v) ^ 2 = p(v) r(v)` at some `v ≠ 0`. -/
theorem isSumSq_quad_of_definite (u : MvPolynomial (Fin 3) ℝ) {p q r : MvPolynomial (Fin 2) ℝ}
    (hp : p.IsHomogeneous 2) (hq : q.IsHomogeneous 3) (hr : r.IsHomogeneous 4)
    (hp0 : ∀ w, w ≠ 0 → 0 < eval w p) (hD : ∀ w, eval w q ^ 2 ≤ eval w p * eval w r)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) (hv0 : eval v q ^ 2 = eval v p * eval v r) :
    IsSumSq (quad u p q r) := by
  have hpv := hp0 v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  set ℓ₁ : MvPolynomial (Fin 2) ℝ := C (eval v q / eval v p / v i) * X i
  have hc : eval v ℓ₁ * eval v p = eval v q := by
    simp only [ℓ₁, eval_mul, eval_C, eval_X, div_mul_cancel₀ _ hi, div_mul_cancel₀ _ hpv.ne']
  have hℓ : ℓ₁.IsHomogeneous 1 := isHomogeneous_C_mul_X _ i
  rw [quad_shear u ℓ₁]
  refine isSumSq_quad_of_eval_eq_zero _ hp (hq.sub (hℓ.mul hp)) ?_ hp0 (fun w ↦ ?_) hv ?_ ?_
  · rw [mul_assoc, two_mul]
    exact (hr.sub ((hℓ.mul hq).add (hℓ.mul hq))).add ((hℓ.pow 2).mul hp)
  · simp only [eval_add, eval_sub, eval_mul, eval_pow, map_ofNat]
    linear_combination hD w
  · simp only [eval_sub, eval_mul]
    linear_combination -hc
  · refine (mul_eq_zero.mp ?_).resolve_left hpv.ne'
    simp only [eval_add, eval_sub, eval_mul, eval_pow, map_ofNat]
    linear_combination -hv0 + (eval v ℓ₁ * eval v p - eval v q) * hc

end SoS.TernaryQuartic
