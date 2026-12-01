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

public import LeanPool.SumOfSquares.Toolkit.Basic

/-!
# Cancellation and root bounds

All three facts come from one sum of squares, the tangent line inequality for `y ↦ y^{2n}`,
`n ≥ 1` (`SoS.isSumSq_pow_tangent`):

  `x^{2n} - 2n c^{2n-1} x + (2n-1) c^{2n}
    = ∑_{i=1}^{n-1} i c^{2i-2} (x^{n-1-i} (x² - c²))² + n c^{2n-2} (x - c)²`,

a sum of squares in both `x` and `c`. It says `x^{2n} ≥ c^{2n} + 2n c^{2n-1} (x - c)`, or
equivalently `2n x c^{2n-1} ≤ x^{2n} + (2n-1) c^{2n}`, the inequality of arithmetic and geometric
means for `x^{2n}` and `2n - 1` copies of `c^{2n}`.

* **Cancellation** (`SoS.Derives.cancel`): `{a^{2n} ≤ y a^{2n-1}} ⊢ a^{2n} ≤ y^{2n}`, with no sign
  condition, in degree `2n`, with at most one hypothesis in each term of the proof, and size `8n`:
  `y^{2n} - a^{2n} = (y^{2n} - 2n a^{2n-1} y + (2n-1) a^{2n}) + 2n (y a^{2n-1} - a^{2n})`.
* **Cancellation of a nonnegative variable** (`SoS.Derives.cancel_of_nonneg`):
  `{a ≥ 0, a^t ≤ y a^{t-1}} ⊢ a^{2t} ≤ y^{2t}` for `t ≥ 1`, in degree `2t` and size `8t`, with
  at most two hypotheses in each term of the proof: multiply the hypothesis by `a^t ≥ 0`, then
  cancel. For
  odd `t` two are necessary: with at most one, a term with a hypothesis has degree below `2t`
  (sums of squares have even degree, and both hypotheses have odd degree), so the part of degree
  `2t` is a sum of squares, but `y^{2t} - a^{2t}` is negative at `a = 1`, `y = 0`. For
  even `t`, `a ≥ 0` is not needed: cancellation gives `a^t ≤ y^t` with at most one hypothesis in
  each term of the proof, and `y^{2t} - a^{2t} = (y^t - a^t)² + 2 (a^{t/2})² (y^t - a^t)`.
* **Root bound** (`SoS.Derives.le_of_pow_le_pow`): `{x^{2n} ≤ c^{2n}} ⊢ x ≤ c` for a constant
  `c > 0`, in degree `2n`, with at most one hypothesis in each term of the proof, and size
  `1 + c + 1 / (n c^{2n-1})`:
  `2n c^{2n-1} (c - x) = (x^{2n} - 2n c^{2n-1} x + (2n-1) c^{2n}) + (c^{2n} - x^{2n})`. The
  bound `c` must be a constant: the certificate divides by `c^{2n-1}`.

## References

* [A. Bakshi and P. K. Kothari, *Outlier-robust clustering of non-spherical mixtures*][BK20]
* [R. O'Donnell and Y. Zhou, *Approximability and proof complexity*][OZ13]
* [P. K. Kothari and D. Steurer, *Outlier-robust moment-estimation via sum-of-squares*][KS17a]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {σ : Type*}

/-! ### The tangent line inequality -/

/-- The degree of the tangent line polynomial, for `x` and `c` of degree at most `1`. -/
private theorem totalDegree_pow_tangent_le {x c : MvPolynomial σ ℝ} (hx : x.totalDegree ≤ 1)
    (hc : c.totalDegree ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ (2 * n) - C (2 * n : ℝ) * c ^ (2 * n - 1) * x +
      C (2 * n - 1 : ℝ) * c ^ (2 * n)).totalDegree ≤ 2 * n := by
  have h₁ := totalDegree_pow_le_of_le (2 * n) hx
  have h₂ := totalDegree_mul_le_of_le
    ((totalDegree_C_mul_le (2 * n : ℝ) _).trans (totalDegree_pow_le_of_le (2 * n - 1) hc)) hx
  have h₃ := (totalDegree_C_mul_le (2 * n - 1 : ℝ) _).trans (totalDegree_pow_le_of_le (2 * n) hc)
  refine (totalDegree_add_le_of_le (totalDegree_sub_le_of_le h₁ h₂) h₃).trans ?_
  omega

/-- The size of the tangent line polynomial, for `‖x‖₁ ≤ 1` and `‖c‖₁ ≤ γ`. -/
private theorem coeffNorm1_pow_tangent_le {x c : MvPolynomial σ ℝ} (hx : coeffNorm1 x ≤ 1)
    {γ : ℝ} (hc : coeffNorm1 c ≤ γ) {n : ℕ} (hn : 1 ≤ n) :
    coeffNorm1 (x ^ (2 * n) - C (2 * n : ℝ) * c ^ (2 * n - 1) * x +
      C (2 * n - 1 : ℝ) * c ^ (2 * n)) ≤
      1 + 2 * n * γ ^ (2 * n - 1) + (2 * n - 1) * γ ^ (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : coeffNorm1 (x ^ (2 * n)) ≤ 1 := (coeffNorm1_pow_le_of_le hx _).trans_eq (one_pow _)
  have h₂ : coeffNorm1 (C (2 * n : ℝ) * c ^ (2 * n - 1) * x) ≤ 2 * n * γ ^ (2 * n - 1) * 1 := by
    refine coeffNorm1_mul_le_of_le ?_ hx
    rw [coeffNorm1_C_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (coeffNorm1_pow_le_of_le hc _) (by positivity)
  have h₃ : coeffNorm1 (C (2 * n - 1 : ℝ) * c ^ (2 * n)) ≤ (2 * n - 1) * γ ^ (2 * n) := by
    rw [coeffNorm1_C_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (coeffNorm1_pow_le_of_le hc _) (by linarith)
  linarith [coeffNorm1_add_le_of_le (coeffNorm1_sub_le_of_le h₁ h₂) h₃]

/-! ### The toolkit facts -/

namespace Derives

/-- **Cancellation** `{a^{2n} ≤ y a^{2n-1}} ⊢ a^{2n} ≤ y^{2n}`, for `n ≥ 1`, with `a = X 0` and
`y = X 1`, and no sign condition: in degree `2n`, with at most one hypothesis in each term of the
proof, and
size `8n`.

Extends [BK20, Lemma 9.3] (with `a ≥ 0`, and a conclusion of twice the degree of the hypothesis): no
sign condition, and a conclusion of the same degree as the hypothesis, with at most one hypothesis
in each term of the proof. -/
theorem cancel {n : ℕ} (hn : 1 ≤ n) :
    Derives (System.ineqs {X 1 * X 0 ^ (2 * n - 1) - X 0 ^ (2 * n)} : System (Fin 2)) (2 * n) 1
      (8 * n)
      (X 1 ^ (2 * n) - X 0 ^ (2 * n)) := by
  set h : MvPolynomial (Fin 2) ℝ := X 1 * X 0 ^ (2 * n - 1) - X 0 ^ (2 * n)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdeg : h.totalDegree ≤ 2 * n := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X, totalDegree_X_pow]
      omega
    · rw [totalDegree_X_pow]
  have hnorm : coeffNorm1 h ≤ 2 :=
    (coeffNorm1_sub_le_of_le (by simp) (by simp)).trans_eq one_add_one_eq_two
  have hF := of_isSumSq (q := 1) (System.ineqs {h}) (isSumSq_pow_tangent (X 1) (X 0) hn)
    (totalDegree_pow_tangent_le (totalDegree_X 1).le (totalDegree_X 0).le hn)
    (coeffNorm1_pow_tangent_le (coeffNorm1_X 1).le (coeffNorm1_X 0).le hn)
  have hh := (of_mem (A := System.ineqs {h}) (q := 1) (Set.mem_singleton h) hdeg).C_mul
    (by positivity : (0 : ℝ) ≤ 2 * n)
  refine ((hF.add hh).mono_size ?_).congr ?_
  · simp only [one_pow, mul_one]
    nlinarith
  · simp only [h, map_mul, map_sub, map_natCast, map_ofNat, map_one]
    ring

/-- **Cancellation of a nonnegative variable** `{a ≥ 0, a^t ≤ y a^{t-1}} ⊢ a^{2t} ≤ y^{2t}`, for
`t ≥ 1`, with `a = X 0` and `y = X 1`: in degree `2t`, with at most two hypotheses in each term of
the proof,
and size `8t`.

Known; SoS proof in [BK20, Lemma 9.3]. -/
theorem cancel_of_nonneg {t : ℕ} (ht : 1 ≤ t) :
    Derives (System.ineqs {X 0, X 1 * X 0 ^ (t - 1) - X 0 ^ t} : System (Fin 2)) (2 * t) 2
      (8 * t)
      (X 1 ^ (2 * t) - X 0 ^ (2 * t)) := by
  set h : MvPolynomial (Fin 2) ℝ := X 1 * X 0 ^ (t - 1) - X 0 ^ t
  set A : System (Fin 2) := System.ineqs {X 0, h}
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hdeg : h.totalDegree ≤ t := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) ?_)
    · rw [totalDegree_X, totalDegree_X_pow]
      omega
    · rw [totalDegree_X_pow]
  have hnorm : coeffNorm1 h ≤ 2 :=
    (coeffNorm1_sub_le_of_le (by simp) (by simp)).trans_eq one_add_one_eq_two
  -- `a^t (y a^{t-1} - a^t) ≥ 0`: `a^t` is a square times at most one `a ≥ 0`.
  have hprod := ((of_mem (A := A) (k := 1) (q := 1) (by simp [A]) (totalDegree_X 0).le).pow t).mul
    (of_mem (A := A) (q := 1) (by simp [A]) hdeg)
  have hF := of_isSumSq (q := 2) A (isSumSq_pow_tangent (X 1) (X 0) ht)
    (totalDegree_pow_tangent_le (totalDegree_X 1).le (totalDegree_X 0).le ht)
    (coeffNorm1_pow_tangent_le (coeffNorm1_X 1).le (coeffNorm1_X 0).le ht)
  have hP := ((hprod.C_mul (by positivity : (0 : ℝ) ≤ 2 * t)).mono_degree (k' := 2 * t)
    (by omega)).mono_width (q' := 2) (by omega)
  refine ((hF.add hP).mono_size ?_).congr ?_
  · simp only [coeffNorm1_X, one_pow, one_mul, mul_one]
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    simp only [h, map_mul, map_sub, map_natCast, map_ofNat, map_one]
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show m + 1 - 1 = m by omega]
    ring

/-- **Root bound** `{x^{2n} ≤ c^{2n}} ⊢ x ≤ c`, for a constant `c > 0` and `n ≥ 1`, with
`x = X 0`: in degree `2n`, with at most one hypothesis in each term of the proof, and size
`1 + c + 1 / (n c^{2n-1})`.

Known; SoS proofs in [OZ13, Fact 3.3] (exponent `2`) and [KS17a, Lemma A.3] (every even
exponent). -/
theorem le_of_pow_le_pow {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    Derives (System.ineqs {C (c ^ (2 * n)) - X 0 ^ (2 * n)} : System (Fin 1)) (2 * n) 1
      (1 + c + 1 / (n * c ^ (2 * n - 1))) (C c - X 0) := by
  set h : MvPolynomial (Fin 1) ℝ := C (c ^ (2 * n)) - X 0 ^ (2 * n)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : (0 : ℝ) < 2 * n * c ^ (2 * n - 1) := by positivity
  have hdeg : h.totalDegree ≤ 2 * n :=
    (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_C]; omega) (by rw [totalDegree_X_pow]))
  have hnorm : coeffNorm1 h ≤ c ^ (2 * n) + 1 := by
    refine (coeffNorm1_sub_le _ _).trans ?_
    rw [coeffNorm1_C, abs_of_pos (by positivity), coeffNorm1_X_pow]
  have hF := of_isSumSq (q := 1) (System.ineqs {h}) (isSumSq_pow_tangent (X 0) (C c) hn)
    (totalDegree_pow_tangent_le (totalDegree_X 0).le (by rw [totalDegree_C]; omega) hn)
    (coeffNorm1_pow_tangent_le (coeffNorm1_X 0).le (by rw [coeffNorm1_C, abs_of_pos hc])
      hn)
  have hh := of_mem (A := System.ineqs {h}) (q := 1) (Set.mem_singleton h) hdeg
  have key : (X 0 ^ (2 * n) - C (2 * n : ℝ) * C c ^ (2 * n - 1) * X 0 +
      C (2 * n - 1 : ℝ) * C c ^ (2 * n)) + h = C (2 * n * c ^ (2 * n - 1)) * (C c - X 0) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [h, map_mul, map_pow, map_sub, map_natCast, map_ofNat, map_one]
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring
  refine (((hF.add hh).C_mul (one_div_pos.2 ha).le).mono_size ?_).congr
    (by rw [key, ← mul_assoc, ← C_mul, one_div_mul_cancel ha.ne', C_1, one_mul])
  have hc2 : c ^ (2 * n) = c * c ^ (2 * n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hc2] at hnorm ⊢
  set a := c ^ (2 * n - 1)
  have ha0 : 0 < a := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  have e : (1 + c + 1 / (n * a)) * (2 * n * a) = 2 * n * a + 2 * n * c * a + 2 := by
    field_simp
  rw [e]
  linarith

end Derives

end SoS
