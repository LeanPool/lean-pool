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

public import LeanPool.SumOfSquares.Toolkit.Inequalities.AMGM

/-!
# Hölder's inequality

For `p` vectors of indeterminates `x_k = (x_{k,i})_{i ∈ s}`, `x_{k,i} = X (k, i)`, `k : Fin p`,
and `n = |s|`:

  `(∑ᵢ ∏ₖ x_{k,i})^p ≤ ∏ₖ ∑ᵢ x_{k,i}^p`,

for even `p` from no hypotheses, in degree `p²` and size `2 (p - 1) n^p` (`SoS.Derives.holder`),
and for every `p` from the hypotheses `x_{k,i} ≥ 0`, in degree `p²`, with at most `p` hypotheses
in each term of the proof, and size `4 (p - 1) n^p` (`SoS.Derives.holder_of_nonneg`). For odd `p`
this
count is optimal (not formalized here): the polynomial has odd degree `p` in each row `x_k`, so
some product needs an odd number of hypotheses from each of the `p` rows.

Other forms are substitutions (`SoS.Derives.subst`): `x₀ = f` and `x_k = g` for `k ≥ 1` give
`(∑ᵢ fᵢ gᵢ^{p-1})^p ≤ (∑ᵢ fᵢ^p)(∑ᵢ gᵢ^p)^{p-1}`; repeating factors gives unequal exponents,
`(∑ᵢ ∏ₖ yₖᵢ^{αₖ})^p ≤ ∏ₖ (∑ᵢ yₖᵢ^p)^{αₖ}` for `∑ₖ αₖ = p`; and `x_{k,i} ↦ wᵢ^{1/p} x_{k,i}` gives
weights `wᵢ ≥ 0`. For `p = 2` it is the Cauchy–Schwarz inequality (`SoS.Derives.cauchy_schwarz`,
of the same size `2 n²`).

**Proof.** Expand over tuples `t : Fin p → s`: `(∑ᵢ ∏ₖ x_{k,i})^p = ∑ₜ ∏ⱼ zⱼ` for the cyclic
shifts `zⱼ = ∏ₖ x_{k, t(j+k)}`, `j + k` mod `p`, while `∑ₜ zⱼ^p = ∏ₖ ∑ᵢ x_{k,i}^p` for each `j`.
So `p` times the difference is `∑ₜ (∑ⱼ zⱼ^p - p ∏ⱼ zⱼ)`, a sum of instances of AM–GM:
`SoS.Derives.amgm_pow` for even `p`, and `SoS.Derives.amgm_pow_of_nonneg` for nonnegative
variables, with at most one hypothesis in each term of the proof, where each hypothesis `zⱼ ≥ 0` is
a product
of `p` hypotheses `x_{k,i} ≥ 0`, one from each row (`SoS.Derives.apply`).

## References

* [A. Bakshi and P. K. Kothari, *Outlier-robust clustering of non-spherical mixtures*][BK20]
* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {ι : Type*}

/-- The expansion over cyclic shifts: `∑ₜ (∑ⱼ zⱼ^p - p ∏ⱼ zⱼ) = p (∏ₖ ∑ᵢ f_{k,i}^p -
(∑ᵢ ∏ₖ f_{k,i})^p)`, for `zⱼ = ∏ₖ f_{k, t(j+k)}` and the tuples `t : Fin p → s`. -/
private theorem sum_amgm_shift {R : Type*} [CommRing R] {p : ℕ} [NeZero p] (s : Finset ι)
    (f : Fin p → ι → R) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin p ↦ s),
        (∑ j, (∏ k, f k (t (j + k))) ^ p - (p : R) * ∏ j, ∏ k, f k (t (j + k))) =
      (p : R) * (∏ k, ∑ i ∈ s, f k i ^ p - (∑ i ∈ s, ∏ k, f k i) ^ p) := by
  rw [sum_sub_distrib, mul_sub, ← mul_sum]
  congr 1
  · rw [sum_comm]
    have h : ∀ j : Fin p, ∑ t ∈ Fintype.piFinset (fun _ : Fin p ↦ s), (∏ k, f k (t (j + k))) ^ p =
        ∏ k, ∑ i ∈ s, f k i ^ p := fun j ↦ by
      calc ∑ t ∈ Fintype.piFinset (fun _ : Fin p ↦ s), (∏ k, f k (t (j + k))) ^ p
          = ∑ t ∈ Fintype.piFinset (fun _ : Fin p ↦ s), ∏ k, f (k - j) (t k) ^ p := by
            refine sum_congr rfl fun t _ ↦ ?_
            rw [← prod_pow]
            refine Eq.trans ?_ (Equiv.prod_comp (Equiv.addLeft j) fun k ↦ f (k - j) (t k) ^ p)
            simp only [Equiv.coe_addLeft, add_sub_cancel_left]
        _ = ∏ k, ∑ i ∈ s, f (k - j) i ^ p :=
            (prod_univ_sum (fun _ ↦ s) fun k i ↦ f (k - j) i ^ p).symm
        _ = ∏ k, ∑ i ∈ s, f k i ^ p :=
            Equiv.prod_comp (Equiv.subRight j) fun k ↦ ∑ i ∈ s, f k i ^ p
    rw [sum_congr rfl fun j _ ↦ h j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · congr 1
    rw [← Fin.prod_const p (∑ i ∈ s, ∏ k, f k i), prod_univ_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    calc ∏ j, ∏ k, f k (t (j + k)) = ∏ k, ∏ j, f k (t (j + k)) := prod_comm
      _ = ∏ k, ∏ j, f k (t j) :=
          prod_congr rfl fun k _ ↦ Equiv.prod_comp (Equiv.addRight k) fun j ↦ f k (t j)
      _ = ∏ j, ∏ k, f k (t j) := prod_comm

namespace Derives

/-- Hölder from AM–GM on the cyclic shifts `zⱼ = ∏ₖ x_{k, t(j+k)}` of every tuple `t : Fin p → s`:
proofs of `∑ⱼ zⱼ^p - p ∏ⱼ zⱼ ≥ 0` in degree `p²` and size `c p (p - 1)` give Hölder in size
`c (p - 1) n^p`. -/
private theorem holder_of_shifts {p : ℕ} [NeZero p] {A : System (Fin p × ι)} {q : ℕ} {c : ℝ}
    (s : Finset ι)
    (hT : ∀ t ∈ Fintype.piFinset (fun _ : Fin p ↦ s), Derives A (p * p) q (c * p * (p - 1))
      (∑ j, (∏ k, X (k, t (j + k))) ^ p -
        (p : MvPolynomial (Fin p × ι) ℝ) * ∏ j, ∏ k, X (k, t (j + k)))) :
    Derives A (p ^ 2) q (c * (p - 1 : ℕ) * (s.card : ℝ) ^ p)
      (∏ k, ∑ i ∈ s, X (k, i) ^ p - (∑ i ∈ s, ∏ k, X (k, i)) ^ p) := by
  have hp0 : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  refine (((sum _ hT).C_mul (one_div_nonneg.2 hp'.le)).mono (le_of_eq (sq p).symm)
    (le_of_eq ?_)).congr ?_
  · rw [sum_const, Fintype.card_piFinset_const, nsmul_eq_mul, Nat.cast_pred hp0]
    push_cast
    field_simp
  · rw [sum_amgm_shift s fun k i ↦ (X (k, i) : MvPolynomial (Fin p × ι) ℝ), ← mul_assoc,
      ← map_natCast C, ← C_mul, one_div_mul_cancel hp'.ne', C_1, one_mul]

/-- **Hölder's inequality** `(∑ᵢ ∏ₖ x_{k,i})^p ≤ ∏ₖ ∑ᵢ x_{k,i}^p`, for an even number `p` of
vectors `x_k`, `k : Fin p`, of indeterminates `x_{k,i} = X (k, i)`, `i ∈ s`: from no hypotheses,
in degree `p²` and size `2 (p - 1) n^p`, `n = |s|`.

Extends [BK20, Fact 3.17] (all sequences but the first equal, in the same degree, stated without
proof): any sequences. [BBHKSZ12, Corollary A.5] proves a pseudo-expectation form for two sequences
and the exponent `4`, which does not follow from the statement here. -/
theorem holder (s : Finset ι) {p : ℕ} (hp : Even p) :
    Derives (∅ : System (Fin p × ι)) (p ^ 2) 0 (2 * (p - 1 : ℕ) * (s.card : ℝ) ^ p)
      (∏ k, ∑ i ∈ s, X (k, i) ^ p - (∑ i ∈ s, ∏ k, X (k, i)) ^ p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · exact (zero _ _ _ (by simp)).congr (by simp)
  have : NeZero p := ⟨hp0.ne'⟩
  have hH := amgm_pow (univ : Finset (Fin p)) (by rwa [card_univ, Fintype.card_fin])
  rw [card_univ, Fintype.card_fin] at hH
  refine holder_of_shifts s fun t _ ↦ ?_
  have h := hH.subst (fun j ↦ ∏ k, (X (k, t (j + k)) : MvPolynomial (Fin p × ι) ℝ)) (e := p)
    (fun j ↦ (totalDegree_prod_X _ _).trans_le (by simp)) le_rfl
    (fun j ↦ (coeffNorm1_prod_X _ _).le)
  simpa only [System.map_empty, one_pow, one_mul, map_sub, map_sum, map_mul, map_pow, map_prod,
    aeval_X, aeval_C, algebraMap_eq, map_natCast] using h

/-- **Hölder's inequality for nonnegative variables** `(∑ᵢ ∏ₖ x_{k,i})^p ≤ ∏ₖ ∑ᵢ x_{k,i}^p`, for
`p` vectors `x_k`, `k : Fin p`, of indeterminates `x_{k,i} = X (k, i)`, `i ∈ s`, and every `p`:
from the hypotheses `x_{k,i} ≥ 0`, in degree `p²`, with at most `p` hypotheses in each term of the
proof
(optimal for odd `p`), and size `4 (p - 1) n^p`, `n = |s|`.

No SoS source found; [BK20, Fact 3.17] (all sequences but the first equal, in the same degree,
stated without proof) is for even exponents and no hypotheses, and [BBHKSZ12, Corollary A.5]
proves a pseudo-expectation form for two sequences and the exponent `4`, which does not follow from
the statement here. -/
theorem holder_of_nonneg (s : Finset ι) (p : ℕ) :
    Derives (System.ineqs (X '' ((univ ×ˢ s) : Set _)) : System (Fin p × ι)) (p ^ 2) p
      (4 * (p - 1 : ℕ) * (s.card : ℝ) ^ p)
      (∏ k, ∑ i ∈ s, X (k, i) ^ p - (∑ i ∈ s, ∏ k, X (k, i)) ^ p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · exact (zero _ _ _ (by simp)).congr (by simp)
  have : NeZero p := ⟨hp0.ne'⟩
  have hH := amgm_pow_of_nonneg (univ : Finset (Fin p))
  rw [card_univ, Fintype.card_fin] at hH
  refine holder_of_shifts s fun t ht ↦ ?_
  have h := hH.apply (A := (System.ineqs (X '' ((univ ×ˢ s) : Set _)) : System (Fin p × ι)))
    (fun j ↦ ∏ k, (X (k, t (j + k)) : MvPolynomial (Fin p × ι) ℝ)) (e := p) (L := 1) (c := 1)
    (d := 0) (q' := p) (fun j ↦ (totalDegree_prod_X _ _).trans_le (by simp)) le_rfl
    (fun j ↦ (coeffNorm1_prod_X _ _).le) le_rfl
    (fun b hb ↦ by
      obtain ⟨j, -, rfl⟩ := hb
      rw [aeval_X, add_zero, one_mul, totalDegree_prod_X, card_univ, Fintype.card_fin,
        coeffNorm1_prod_X]
      have := prod univ fun k (_ : k ∈ univ) ↦
        of_mem (A := System.ineqs (X '' ((univ ×ˢ s) : Set _))) (k := 1) (q := 1)
          (p := X (k, t (j + k)))
        (Set.mem_image_of_mem X ⟨Finset.mem_coe.2 (mem_univ k),
          Finset.mem_coe.2 (Fintype.mem_piFinset.1 ht (j + k))⟩)
        (totalDegree_X _).le
      simpa [coeffNorm1_X] using this)
    (fun b hb ↦ by simp at hb)
  simpa only [mul_zero, add_zero, one_pow, one_mul, map_sub, map_sum, map_mul, map_pow,
    map_prod, aeval_X, aeval_C, algebraMap_eq, map_natCast] using h

end Derives

end SoS
