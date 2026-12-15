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

public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.Square
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.Definite
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.TernaryQuartic.Substitution

/-!
# Nonnegative ternary quartics

* **Hilbert** (`SoS.isSumSq_ternary_quartic`): a form `f` of degree `4` in three indeterminates
  with `f ≥ 0` on `ℝ³` is a sum of squares. So `f ≥ 0` from no hypotheses, in degree `4` and size
  `‖f‖₁` (`SoS.Derives.ternary_quartic`).

**Proof** (the ladder of [XY17, Lemmas 1–3], a constructive account of the proof of Choi and Lam
[CL77]; each case ends as soon as what is left is a nonnegative binary form, or a square times
one, so their Lemma 4 is not needed). Let `c ≥ 0` be the least value of `f` on the unit sphere
(`SoS.TernaryQuartic.exists_mul_le_eq_of_isHomogeneous`): `f - c ‖x‖ ^ 4 ≥ 0` vanishes at some
`v ≠ 0`, and a linear substitution (`SoS.TernaryQuartic.linearSubst`) moves `v` to `e₀`. A
nonnegative quartic vanishing at `e₀` is `x ^ 2 p + 2 x q + r` for binary forms `p`, `q`, `r`
in `y`, `z` with `p, r ≥ 0` and `q ^ 2 ≤ p r` (`SoS.TernaryQuartic.exists_eq_quad`). If `p`
vanishes at some `w ≠ 0`, then `p = α ℓ ^ 2` for a linear form `ℓ`, and
`SoS.TernaryQuartic.isSumSq_quad_of_eq_C_mul_perpForm_sq` applies. Otherwise let `c ≥ 0` be
least with `p r - q ^ 2 ≥ c p ^ 3`, with equality at some `w ≠ 0`: `f - c p ^ 2` is
`x ^ 2 p + 2 x q + (r - c p ^ 2)`, and `SoS.TernaryQuartic.isSumSq_quad_of_definite` applies.

## References

* [CL77] M. D. Choi and T. Y. Lam, *Extremal positive semidefinite forms*, Math. Ann. 231
  (1977).
* [Hil88] D. Hilbert, *Ueber die Darstellung definiter Formen als Summe von Formenquadraten*,
  Math. Ann. 32 (1888).
* [XY17] J. Xu and Y. Yao, *A proof of Hilbert's theorem on ternary quartic forms with the ladder
  technique*, arXiv:1701.08294 (2017).
-/

@[expose] public section

namespace SoS

open MvPolynomial

/-- `quad (X 0) p q r` is a sum of squares when `p > 0` away from `0` and `q ^ 2 ≤ p r` on `ℝ²`:
for the least `c ≥ 0` with `p r - q ^ 2 ≥ c p ^ 3`, `quad (X 0) p q (r - c p ^ 2)` is one by
`SoS.TernaryQuartic.isSumSq_quad_of_definite`, and the rest `c p ^ 2` is a square. -/
private theorem TernaryQuartic.isSumSq_quad_of_pos {p q r : MvPolynomial (Fin 2) ℝ}
    (hp : p.IsHomogeneous 2) (hq : q.IsHomogeneous 3) (hr : r.IsHomogeneous 4)
    (hp0 : ∀ w, w ≠ 0 → 0 < eval w p) (hD : ∀ w, eval w q ^ 2 ≤ eval w p * eval w r) :
    IsSumSq (quad (X 0) p q r) := by
  obtain ⟨c, hc, hle, v, hv, hveq⟩ := exists_mul_le_eq_of_isHomogeneous (k := 6)
    ((hp.mul hr).sub (hq.pow 2)) (hp.pow 3) (fun w ↦ by simpa using hD w)
    fun w hw ↦ by simpa using pow_pos (hp0 w hw) 3
  simp only [map_sub, map_mul, map_pow] at hle hveq
  have key : quad (X 0) p q r =
      quad (X 0) p q (r - C c * p ^ 2) + (C √c * rename Fin.succ p) ^ 2 := by
    rw [mul_pow, ← map_pow, Real.sq_sqrt hc]
    simp only [quad, map_sub, map_mul, map_pow, rename_C]
    ring
  rw [key]
  refine (isSumSq_quad_of_definite (X 0) hp hq (hr.sub ((isHomogeneous_C _ c).mul (hp.pow 2)))
    hp0 (fun w ↦ ?_) hv ?_).add (.sq _)
  · simp only [map_sub, map_mul, map_pow, eval_C]
    linarith [hle w]
  · simp only [map_sub, map_mul, map_pow, eval_C]
    linear_combination -hveq

/-- A ternary quartic form, nonnegative on `ℝ³` and vanishing at `e₀`, is a sum of squares. -/
theorem TernaryQuartic.isSumSq_of_eval_single_eq_zero {f : MvPolynomial (Fin 3) ℝ}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x, 0 ≤ eval x f) (h0 : eval (Pi.single 0 1) f = 0) :
    IsSumSq f := by
  obtain ⟨p, q, r, hp, hq, hr, rfl⟩ := exists_eq_quad hf hnn h0
  have h := nonneg_of_quad_nonneg hnn
  by_cases hz : ∃ w, w ≠ 0 ∧ eval w p = 0
  · obtain ⟨w, hw, hpw⟩ := hz
    obtain ⟨α, hα, hpα⟩ := exists_eq_C_mul_perpForm_sq hp (fun v ↦ (h v).1) hw hpw
    exact isSumSq_quad_of_eq_C_mul_perpForm_sq (X 0) hq hr hw hα hpα (fun v ↦ (h v).2.1)
      fun v ↦ (h v).2.2
  · push Not at hz
    exact isSumSq_quad_of_pos hp hq hr (fun w hw ↦ (h w).1.lt_of_ne (hz w hw).symm)
      fun v ↦ (h v).2.2

/-- A ternary quartic form, nonnegative on `ℝ³` and vanishing at some `v ≠ 0`, is a sum of
squares: an invertible substitution moves `v` to `e₀`. -/
private theorem TernaryQuartic.isSumSq_of_eval_eq_zero {f : MvPolynomial (Fin 3) ℝ}
    (hf : f.IsHomogeneous 4) (hnn : ∀ x, 0 ≤ eval x f) {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (h0 : eval v f = 0) : IsSumSq f := by
  obtain ⟨M, hM, hMv⟩ := exists_isUnit_det_mulVec_single_eq 0 hv
  refine isSumSq_of_isSumSq_linearSubst hM (isSumSq_of_eval_single_eq_zero
    (isHomogeneous_linearSubst M hf) (fun x ↦ ?_) ?_)
  · rw [eval_linearSubst]
    exact hnn _
  · rw [eval_linearSubst, hMv, h0]

/-- **Hilbert's theorem on ternary quartics**: a form of degree `4` in three indeterminates that
is nonnegative on `ℝ³` is a sum of squares.

Known; [Hil88], with the elementary proof of [CL77, §6] in the constructive form of [XY17, Theorem
1]. -/
theorem isSumSq_ternary_quartic {f : MvPolynomial (Fin 3) ℝ} (hf : f.IsHomogeneous 4)
    (hnn : ∀ x, 0 ≤ eval x f) : IsSumSq f := by
  have hP0 (x : Fin 3 → ℝ) (hx : x ≠ 0) : 0 < eval x ((∑ i, X i ^ 2) ^ 2) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    simp only [map_pow, map_sum, eval_X]
    exact pow_pos (Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j))
      ⟨i, Finset.mem_univ _, (sq_nonneg _).lt_of_ne (pow_ne_zero 2 hi).symm⟩) 2
  obtain ⟨c, hc, hle, v, hv, hveq⟩ :=
    TernaryQuartic.exists_mul_le_eq_of_isHomogeneous hf (isHomogeneous_sum_X_sq.pow 2) hnn hP0
  have hg := TernaryQuartic.isSumSq_of_eval_eq_zero
    (hf.sub ((isHomogeneous_C _ c).mul (isHomogeneous_sum_X_sq.pow 2)))
    (fun x ↦ by simpa using hle x) hv (by simp only [map_sub, map_mul, eval_C, hveq, sub_self])
  convert hg.add (.sq (C √c * ∑ i, X i ^ 2)) using 1
  rw [mul_pow, ← map_pow, Real.sq_sqrt hc]
  ring

namespace Derives

/-- **Hilbert's theorem on ternary quartics**: a form `f` of degree `4` in three indeterminates
with `f ≥ 0` on `ℝ³` is nonnegative from no hypotheses, in degree `4` and size `‖f‖₁`.

Known; [Hil88], with the elementary proof of [CL77, §6] in the constructive form of [XY17, Theorem
1]. -/
theorem ternary_quartic {f : MvPolynomial (Fin 3) ℝ} (hf : f.IsHomogeneous 4)
    (hnn : ∀ x, 0 ≤ eval x f) : Derives (∅ : System (Fin 3)) 4 0 (coeffNorm1 f) f :=
  of_isSumSq ∅ (isSumSq_ternary_quartic hf hnn) hf.totalDegree_le le_rfl

end Derives

end SoS
