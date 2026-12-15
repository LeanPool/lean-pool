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
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.Minimum

/-!
# Ternary quartics: two zeros

* `SoS.TernaryQuartic.isSumSq_of_isHomogeneous_two`: for binary quadratic forms `p`, `Q`, `R`
  with `p > 0` away from `0` and `Q ^ 2 ≤ p R` on `ℝ²`, and any polynomials `u` and `L` in three
  indeterminates, `u ^ 2 p + 2 u L Q + L ^ 2 R` is a sum of squares. For a quartic with zeros
  `e₀` and `e₁` this is its form for `u = X 0` and `L = X 2` ([XY17, Lemma 3]).

**Proof** (after [XY17, Lemma 3]). Let `c ≥ 0` be least with `p R - Q ^ 2 ≥ c p ^ 2`, with
equality at `v₁ ≠ 0` (`SoS.TernaryQuartic.exists_mul_le_eq_of_isHomogeneous`), and
`R' = R - c p`: the rest `c L ^ 2 p` is a sum of squares. For `λ = -Q(v₁) / p(v₁)`, `Q₁ = Q + λ p`,
`R₁ = R' + 2 λ Q + λ ^ 2 p`, and `U = u - λ L`,
`u ^ 2 p + 2 u L Q + L ^ 2 R' = U ^ 2 p + 2 U L Q₁ + L ^ 2 R₁`, with `p R₁ - Q₁ ^ 2 = p R' - Q ^ 2`.
Then `R₁ ≥ 0` vanishes at `v₁`, so `R₁ = β ℓ ^ 2` and `Q₁ = ℓ n` for `ℓ = perpForm v₁`
(`SoS.TernaryQuartic.exists_eq_C_mul_perpForm_sq`, `SoS.TernaryQuartic.exists_eq_perpForm_mul`).
If `β = 0`, then `Q₁ = 0`; otherwise
`U ^ 2 p + 2 U L ℓ n + L ^ 2 β ℓ ^ 2 = (√β L ℓ + U n / √β) ^ 2 + U ^ 2 (β p - n ^ 2) / β`, where
`ℓ ^ 2 (β p - n ^ 2) = p R₁ - Q₁ ^ 2 ≥ 0`, so `β p - n ^ 2` is a nonnegative binary form.

## References

* [XY17] J. Xu and Y. Yao, *A proof of Hilbert's theorem on ternary quartic forms with the ladder
  technique*, arXiv:1701.08294 (2017).
-/

@[expose] public section

namespace SoS.TernaryQuartic

open MvPolynomial

/-- A binary quadratic form `p > 0` away from `0` is a sum of squares. -/
private theorem isSumSq_of_pos {p : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous 2)
    (hp0 : ∀ w, w ≠ 0 → 0 < eval w p) : IsSumSq p :=
  isSumSq_binary_form (d := 1) hp fun t ↦ (hp0 _ fun h ↦ by simpa using congr_fun h 1).le

/-- The case of `isSumSq_of_isHomogeneous_two` where `R` vanishes at some `v ≠ 0`. -/
private theorem isSumSq_of_eval_eq_zero (U L : MvPolynomial (Fin 3) ℝ)
    {p Q R : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous 2) (hQ : Q.IsHomogeneous 2)
    (hR : R.IsHomogeneous 2) (hp0 : ∀ w, w ≠ 0 → 0 < eval w p)
    (hD : ∀ w, eval w Q ^ 2 ≤ eval w p * eval w R) {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (hRv : eval v R = 0) :
    IsSumSq (U ^ 2 * rename Fin.succ p + 2 * U * L * rename Fin.succ Q +
      L ^ 2 * rename Fin.succ R) := by
  have hpS := (isSumSq_of_pos hp hp0).map (rename Fin.succ)
  have hR0 : ∀ w, 0 ≤ eval w R := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · simpa using (hR.eval_smul 0 0).ge
    · exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hD w)) (hp0 w hw)
  obtain ⟨β, hβ, rfl⟩ := exists_eq_C_mul_perpForm_sq hR hR0 hv hRv
  have hQv : eval v Q = 0 := by
    have h := hD v
    rw [hRv, mul_zero] at h
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h (sq_nonneg _))
  obtain ⟨n, hn, rfl⟩ := exists_eq_perpForm_mul (d := 1) hQ hv hQv
  rcases hβ.eq_or_lt with rfl | hβ
  · have hQ0 : perpForm v * n = 0 := MvPolynomial.funext fun w ↦ by
      have h := hD w
      simp only [map_zero, zero_mul, mul_zero] at h ⊢
      exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h (sq_nonneg _))
    simpa [hQ0] using (IsSumSq.sq U).mul hpS
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = β :=
    ⟨√β, Real.sqrt_pos.2 hβ, Real.sq_sqrt hβ.le⟩
  have hGh : (C (s ^ 2) * p - n ^ 2).IsHomogeneous (2 * 1) := (hp.C_mul _).sub (hn.pow 2)
  have hG : ∀ w, 0 ≤ eval w (C (s ^ 2) * p - n ^ 2) :=
    nonneg_of_perpForm_sq_mul_nonneg hv fun w ↦ by
      have h : perpForm v ^ 2 * (C (s ^ 2) * p - n ^ 2) =
          p * (C (s ^ 2) * perpForm v ^ 2) - (perpForm v * n) ^ 2 := by ring
      rw [h, eval_sub, eval_mul, eval_pow]
      exact sub_nonneg.2 (hD w)
  have h1 : C s * C s⁻¹ = (1 : MvPolynomial (Fin 3) ℝ) := by
    rw [← map_mul, mul_inv_cancel₀ hs.ne', map_one]
  have key : U ^ 2 * rename Fin.succ p + 2 * U * L * rename Fin.succ (perpForm v * n) +
      L ^ 2 * rename Fin.succ (C (s ^ 2) * perpForm v ^ 2) =
      (C s * L * rename Fin.succ (perpForm v) + C s⁻¹ * U * rename Fin.succ n) ^ 2 +
        (C s⁻¹ * U) ^ 2 * rename Fin.succ (C (s ^ 2) * p - n ^ 2) := by
    simp only [map_sub, map_mul, map_pow, rename_C]
    linear_combination (-(2 * U * L * rename Fin.succ (perpForm v) * rename Fin.succ n) -
      U ^ 2 * rename Fin.succ p * (1 + C s * C s⁻¹)) * h1
  rw [key]
  exact (IsSumSq.sq _).add ((IsSumSq.sq _).mul
    ((isSumSq_binary_form hGh fun t ↦ hG _).map (rename Fin.succ)))

/-- For binary quadratic forms `p`, `Q`, `R` with `p > 0` away from `0` and `Q ^ 2 ≤ p R` on
`ℝ²`, and any polynomials `u`, `L` in three indeterminates, `u ^ 2 p + 2 u L Q + L ^ 2 R` is a sum
of squares. -/
theorem isSumSq_of_isHomogeneous_two (u L : MvPolynomial (Fin 3) ℝ)
    {p Q R : MvPolynomial (Fin 2) ℝ} (hp : p.IsHomogeneous 2) (hQ : Q.IsHomogeneous 2)
    (hR : R.IsHomogeneous 2) (hp0 : ∀ w, w ≠ 0 → 0 < eval w p)
    (hD : ∀ w, eval w Q ^ 2 ≤ eval w p * eval w R) :
    IsSumSq (u ^ 2 * rename Fin.succ p + 2 * u * L * rename Fin.succ Q +
      L ^ 2 * rename Fin.succ R) := by
  obtain ⟨c, hc, hcle, v, hv, hceq⟩ := exists_mul_le_eq_of_isHomogeneous
    ((hp.mul hR).sub (hQ.pow 2)) (hp.pow 2)
    (fun w ↦ by simpa only [eval_sub, eval_mul, eval_pow, sub_nonneg] using hD w)
    (fun w hw ↦ by simpa only [eval_pow] using pow_pos (hp0 w hw) 2)
  simp only [eval_sub, eval_mul, eval_pow] at hcle hceq
  have hpv := hp0 v hv
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k * eval v p = -eval v Q := ⟨-eval v Q / eval v p, by field_simp⟩
  have key : u ^ 2 * rename Fin.succ p + 2 * u * L * rename Fin.succ Q +
      L ^ 2 * rename Fin.succ R =
      ((u - C k * L) ^ 2 * rename Fin.succ p + 2 * (u - C k * L) * L *
          rename Fin.succ (Q + C k * p) +
        L ^ 2 * rename Fin.succ (R - C c * p + C (2 * k) * Q + C (k ^ 2) * p)) +
      C c * L ^ 2 * rename Fin.succ p := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, rename_C]
    ring
  rw [key]
  refine IsSumSq.add (isSumSq_of_eval_eq_zero _ L hp (hQ.add (hp.C_mul k))
    (((hR.sub (hp.C_mul c)).add (hQ.C_mul _)).add (hp.C_mul _)) hp0 (fun w ↦ ?_) hv ?_) ?_
  · simp only [eval_add, eval_sub, eval_mul, eval_C]
    linear_combination hcle w
  · refine mul_left_cancel₀ hpv.ne' ?_
    simp only [eval_add, eval_sub, eval_mul, eval_C]
    linear_combination hceq + (k * eval v p + eval v Q) * hk
  · exact (((Real.isSquare_iff.2 hc).isSumSq.map C).mul (IsSumSq.sq L)).mul
      ((isSumSq_of_pos hp hp0).map (rename Fin.succ))

end SoS.TernaryQuartic
