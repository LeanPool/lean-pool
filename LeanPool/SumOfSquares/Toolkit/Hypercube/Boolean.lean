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
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# Boolean variables

Facts from the equality `x² = x`, for `x = X 0` (the system `System.eqs {x² - x}`):

* `x ≥ 0` (`SoS.Derives.boolean_nonneg`): `x = x² - (x² - x)`, in degree `2` and size `3`;
* `x ≤ 1` (`SoS.Derives.boolean_le_one`): `1 - x = (1 - x)² - (x² - x)`, in degree `2` and
  size `6`;
* `x^a = x` for `a ≥ 1` (`SoS.DerivesEq.boolean_pow`): `x^a - x = ∑_{j < a-1} x^j (x² - x)`,
  in degree `a` and size `2 (a - 1)`; for a variable of any system that contains `x² = x`,
  `SoS.DerivesEq.boolean_pow_of_mem`.

They use the equality only through the ideal part, with no hypotheses in any term of the proof
(`q = 0`), so
products of them keep `q = 0`. For a variable `xᵢ` of a system that contains the equality
`xᵢ² = xᵢ`, substitute `xᵢ` for `x` (`SoS.Derives.apply`), with the same degree and size.
Products of literals `∏ᵢ xᵢ ∏ⱼ (1 - xⱼ) ≥ 0` and sums such as `∑_{i ∈ S} xᵢ ≤ |S|` then follow
by `SoS.Derives.prod` and `SoS.Derives.sum`.

For several variables, `SoS.booleanSystem s v` is the system of the equalities `xᵢ² = xᵢ`,
`xᵢ = X (v i)`, `i ∈ s`.

* **The power mean with Boolean weights** (`SoS.Derives.pow_mean_boolean`):
  `(∑ⱼ wⱼ xⱼ)^{2t} ≤ (∑ⱼ wⱼ)^{2t-1} ∑ⱼ wⱼ xⱼ^{2t}` for Boolean `wⱼ`, any `xⱼ`, and every `t ≥ 1`,
  in degree `4t + 2` and size `10 t² r^{2t}`, `r = |s|`. The inequality has degree `4t`; the
  extra `2` lifts the products of weights `wᵢ wⱼ` (below).
* **Products of weights** (`SoS.Derives.mul_mul_of_mem`): `wᵢ wⱼ p ≥ 0` for Boolean `wᵢ, wⱼ`
  and a sum of squares `p`, in degree `deg p + 4`:
  `wᵢ wⱼ p = p (wᵢ wⱼ)² - p wⱼ² (wᵢ² - wᵢ) - p wᵢ (wⱼ² - wⱼ)`. Hence Chebyshev's sum inequality
  with Boolean weights (`SoS.Derives.chebyshev_of_mem`).
* **The multilinear part** (`SoS.DerivesEq.sub_multilinearPart`): a polynomial `p` equals its
  multilinear part (`SoS.multilinearPart`, every exponent capped at `1`) modulo
  `SoS.booleanSystem univ id`, a derived equality in degree `deg p` and size `2 deg p ‖p‖₁`; for
  any system that contains every `xᵢ² = xᵢ`, `SoS.DerivesEq.sub_multilinearPart_of_mem`. A
  polynomial that vanishes on `{0, 1}^n` has multilinear part `0` (`SoS.multilinearPart_eq_zero`).
  Completeness on the cube (`SumOfSquares.Toolkit.Hypercube.Completeness`) rests on these.

**The power mean with Boolean weights: proof.** Write `W = ∑ⱼ wⱼ`, `z = ∑ⱼ wⱼ xⱼ`,
`M_a = ∑ⱼ wⱼ xⱼ^a`, and `U₀ = z^{2t}`, `U_k = z^{2t-2k} W^{2k-1} M_{2k}` for `1 ≤ k ≤ t`, all of
degree `4t`. The inequality is `U_t - U₀ ≥ 0`, and telescoping twice,

  `U_t - U₀ = t (U₁ - U₀) + ∑_{k=2}^t (t - k + 1) (U_k - 2 U_{k-1} + U_{k-2})`.

Up to one square, each difference is `∑_{i,j} wᵢ wⱼ pᵢⱼ` for sums of squares `pᵢⱼ` of degree at
most `4t - 2`; this is an identity of polynomials, which does not use `wⱼ² = wⱼ`.

* The covariance identity
  `W ∑ⱼ wⱼ uⱼ vⱼ - (∑ⱼ wⱼ uⱼ)(∑ⱼ wⱼ vⱼ) = ∑_{i<j} wᵢ wⱼ (uᵢ - uⱼ)(vᵢ - vⱼ)`
  (`Finset.two_mul_chebyshev`, as half a sum over ordered pairs) gives the first difference
  `U₁ - U₀ = z^{2t-2} (W M₂ - z²)`, with `uⱼ = vⱼ = z^{t-1} xⱼ`, and the second difference
  `U₂ - 2 U₁ + U₀ = A² + W ∑ⱼ wⱼ aⱼ² - (∑ⱼ wⱼ aⱼ)²`, with `A = z^{t-2} (W M₂ - z²)` and
  `uⱼ = vⱼ = aⱼ = z^{t-2} W xⱼ²`.
* For `k ≥ 3`, `U_k - 2 U_{k-1} + U_{k-2} = W ∑ⱼ wⱼ aⱼ² = ∑_{i,j} wᵢ wⱼ aⱼ²`, with
  `aⱼ = z^{t-k} W^{k-3} xⱼ^{k-2} (W² xⱼ² - z²)`.

Lifting each `wᵢ wⱼ pᵢⱼ` (`SoS.Derives.mul_mul_of_mem`) gives squares of degree `4t + 2` and
multipliers of the equalities of degree `4t`.

The degree is optimal (not formalized): once `|s| ≥ 2t`, there is no proof of degree `4t + 1`, so
`4t + 2` is the least degree that works for every `s`. At `t = 1` this is `6`.

## References

* [B. Barak, F. G. S. L. Brandão, A. W. Harrow, J. A. Kelner, D. Steurer, and Y. Zhou,
  *Hypercontractivity, sum-of-squares proofs, and their applications*][BBHKSZ12]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODo14]
* [S. B. Hopkins and J. Li, *Mixture models, robustness, and sum of squares proofs*][HL18]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

theorem totalDegree_X_sq_sub_X_le {σ : Type*} (i : σ) :
    (X i ^ 2 - X i : MvPolynomial σ ℝ).totalDegree ≤ 2 :=
  (totalDegree_sub _ _).trans
    (max_le (totalDegree_X_pow i 2).le ((totalDegree_X i).trans_le one_le_two))

theorem coeffNorm1_X_sq_sub_X_le {σ : Type*} (i : σ) :
    coeffNorm1 (X i ^ 2 - X i : MvPolynomial σ ℝ) ≤ 2 :=
  (coeffNorm1_sub_le_of_le (coeffNorm1_X_pow i 2).le (coeffNorm1_X i).le).trans_eq
    one_add_one_eq_two

/-- The equality `x² = x`, `x = X 0`. -/
private theorem boolean_mem :
    (X 0 ^ 2 - X 0) ∈ (System.eqs {X 0 ^ 2 - X 0} : System (Fin 1)).eq :=
  Set.mem_singleton _

variable {τ ι : Type*}

/-- The Boolean equalities `xᵢ² = xᵢ` for the variables `xᵢ = X (v i)`, `i ∈ s`. -/
noncomputable def booleanSystem (s : Finset ι) (v : ι → τ) : System τ :=
  System.eqs ((fun i ↦ X (v i) ^ 2 - X (v i)) '' (s : Set ι))

@[simp] theorem ineq_booleanSystem (s : Finset ι) (v : ι → τ) : (booleanSystem s v).ineq = ∅ := rfl

@[simp] theorem mem_booleanSystem {s : Finset ι} {v : ι → τ} {f : MvPolynomial τ ℝ} :
    f ∈ (booleanSystem s v).eq ↔ ∃ i ∈ s, X (v i) ^ 2 - X (v i) = f := by
  simp [booleanSystem]

theorem X_sq_sub_X_mem_booleanSystem {s : Finset ι} {v : ι → τ} {i : ι} (hi : i ∈ s) :
    X (v i) ^ 2 - X (v i) ∈ (booleanSystem s v).eq :=
  mem_booleanSystem.2 ⟨i, hi, rfl⟩

namespace Derives

/-- **A Boolean variable is nonnegative**: `{x² = x} ⊢ x ≥ 0`, with `x = X 0`, in degree `2`, with
no hypotheses in any term of the proof, and size `3`.

Known; SoS proof in [BBHKSZ12, Lemma A.1]. -/
theorem boolean_nonneg :
    Derives (System.eqs {X 0 ^ 2 - X 0} : System (Fin 1)) 2 0 3 (X 0) := by
  have h₁ := of_isSumSq (k := 2) (q := 0) (System.eqs {X 0 ^ 2 - X 0})
    (IsSumSq.sq (X 0 : MvPolynomial (Fin 1) ℝ)) (by rw [totalDegree_X_pow])
    (coeffNorm1_X_pow 0 2).le
  have h₂ := ideal (q := 0) boolean_mem (-1) (by simpa using totalDegree_X_sq_sub_X_le 0)
  refine ((h₁.add h₂).mono_size ?_).congr (by ring)
  rw [coeffNorm1_neg, coeffNorm1_one, one_mul]
  linarith [coeffNorm1_X_sq_sub_X_le (0 : Fin 1)]

/-- **A Boolean variable is at most `1`**: `{x² = x} ⊢ 1 - x ≥ 0`, with `x = X 0`, in degree `2`,
with no hypotheses in any term of the proof, and size `6`.

Known; SoS proof in [BBHKSZ12, Lemma A.1]. -/
theorem boolean_le_one :
    Derives (System.eqs {X 0 ^ 2 - X 0} : System (Fin 1)) 2 0 6 (1 - X 0) := by
  have hd : (1 - X 0 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) (by rw [totalDegree_X]))
  have h₁ := of_isSumSq (k := 2) (q := 0) (System.eqs {X 0 ^ 2 - X 0})
    (IsSumSq.sq (1 - X 0 : MvPolynomial (Fin 1) ℝ)) (totalDegree_pow_le_of_le 2 hd)
    (coeffNorm1_pow_le_of_le (coeffNorm1_one_sub_X_le 0) 2)
  have h₂ := ideal (q := 0) boolean_mem (-1) (by simpa using totalDegree_X_sq_sub_X_le 0)
  refine ((h₁.add h₂).mono_size ?_).congr (by ring)
  rw [coeffNorm1_neg, coeffNorm1_one, one_mul]
  linarith [coeffNorm1_X_sq_sub_X_le (0 : Fin 1)]

end Derives

namespace DerivesEq

/-- **Powers of a Boolean variable** `x = X a` of `A`: `x^k = x` for `k ≥ 1`, a derived equality in
degree `k` and size `2 (k - 1)`.

No SoS source found; by telescoping, `x^{j+2} - x^{j+1} = x^j (x² - x)`. -/
theorem boolean_pow_of_mem {A : System τ} {a : τ} (hh : (X a ^ 2 - X a) ∈ A.eq) {k : ℕ}
    (hk : 1 ≤ k) : DerivesEq A k (2 * (k - 1)) (X a ^ k - X a) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hj : ∀ j ∈ range m, DerivesEq A (m + 1) 2 (X a ^ j * (X a ^ 2 - X a)) := by
    intro j hj
    rw [mem_range] at hj
    refine ((of_mem hh (totalDegree_X_sq_sub_X_le a)).mul_left (X a ^ j)).mono
      (by rw [totalDegree_X_pow]; omega) ?_
    rw [coeffNorm1_X_pow, one_mul]
    exact coeffNorm1_X_sq_sub_X_le a
  refine ((sum (range m) hj).mono_size (by simp [mul_comm])).congr ?_
  have e : ∀ j, (X a ^ j * (X a ^ 2 - X a) : MvPolynomial τ ℝ) =
      X a ^ (j + 1 + 1) - X a ^ (j + 1) := fun j ↦ by ring
  simp only [e]
  rw [sum_range_sub (fun j ↦ (X a : MvPolynomial τ ℝ) ^ (j + 1)), zero_add, pow_one]

/-- **Powers of a Boolean variable**: `{x² = x} ⊢ x^a = x` for `a ≥ 1`, with `x = X 0`, a derived
equality in degree `a` and size `2 (a - 1)`.

No SoS source found; by telescoping, `x^{j+2} - x^{j+1} = x^j (x² - x)`. -/
theorem boolean_pow {a : ℕ} (ha : 1 ≤ a) :
    DerivesEq (System.eqs {X 0 ^ 2 - X 0} : System (Fin 1)) a (2 * (a - 1))
      (X 0 ^ a - X 0) :=
  boolean_pow_of_mem boolean_mem ha

end DerivesEq


/-! ### The power mean with Boolean weights -/

/-- The sum of the weights `W = ∑ⱼ wⱼ`, `wⱼ = X (inl j)`. -/
private noncomputable def bwW (s : Finset ι) : MvPolynomial (ι ⊕ ι) ℝ := ∑ j ∈ s, X (Sum.inl j)

/-- The weighted moment `M_a = ∑ⱼ wⱼ xⱼ^a`, `wⱼ = X (inl j)`, `xⱼ = X (inr j)`; `z = M₁`. -/
private noncomputable def bwM (s : Finset ι) (a : ℕ) : MvPolynomial (ι ⊕ ι) ℝ :=
  ∑ j ∈ s, X (Sum.inl j) * X (Sum.inr j) ^ a

namespace Derives

/-- **Two Boolean variables times a sum of squares**: `xₐ x_b p ≥ 0` for Boolean variables
`xₐ = X a`, `x_b = X b` of `A` and a sum of squares `p`, in degree `deg p + 4`, with no hypotheses
in
any term of the proof, and size `5 ‖p‖₁`. -/
theorem mul_mul_of_mem {A : System τ} {a b : τ} (ha : (X a ^ 2 - X a) ∈ A.eq)
    (hb : (X b ^ 2 - X b) ∈ A.eq) {p : MvPolynomial τ ℝ} (hp : IsSumSq p) :
    Derives A (p.totalDegree + 4) 0 (5 * coeffNorm1 p) (X a * X b * p) := by
  have hn : coeffNorm1 (X a * X b : MvPolynomial τ ℝ) ≤ 1 := by simp
  have hp0 := coeffNorm1_nonneg p
  have h₁ := of_isSumSq (k := p.totalDegree + 4) (q := 0) (Z := coeffNorm1 p) A
    (hp.mul (IsSumSq.sq (X a * X b)))
    ((totalDegree_mul_le_of_le le_rfl (totalDegree_pow_le_of_le 2
      (totalDegree_mul_le_of_le (totalDegree_X a).le (totalDegree_X b).le))).trans (by omega))
    ((coeffNorm1_mul_le_of_le le_rfl (coeffNorm1_pow_le_of_le hn 2)).trans_eq (by ring))
  have h₂ := ideal (k := p.totalDegree + 4) (q := 0) ha (-(p * X b ^ 2)) (by
    rw [totalDegree_neg]
    have := totalDegree_mul p (X b ^ 2)
    rw [totalDegree_X_pow] at this
    have := totalDegree_X_sq_sub_X_le a
    omega)
  have h₃ := ideal (k := p.totalDegree + 4) (q := 0) hb (-(p * X a)) (by
    rw [totalDegree_neg]
    have := totalDegree_mul p (X a)
    rw [totalDegree_X] at this
    have := totalDegree_X_sq_sub_X_le b
    omega)
  refine (((h₁.add h₂).add h₃).mono_size ?_).congr (by ring)
  rw [coeffNorm1_neg, coeffNorm1_neg]
  have e₁ : coeffNorm1 (p * X b ^ 2) ≤ coeffNorm1 p :=
    (coeffNorm1_mul_le_of_le le_rfl (coeffNorm1_X_pow b 2).le).trans_eq (mul_one _)
  have e₂ : coeffNorm1 (p * X a) ≤ coeffNorm1 p := by rw [mul_comm, coeffNorm1_X_mul]
  have f₁ := mul_le_mul e₁ (coeffNorm1_X_sq_sub_X_le a) (coeffNorm1_nonneg _) hp0
  have f₂ := mul_le_mul e₂ (coeffNorm1_X_sq_sub_X_le b) (coeffNorm1_nonneg _) hp0
  linarith

/-- **Chebyshev's sum inequality with Boolean weights**: for Boolean variables `xⱼ = X (v j)` of
`A`, `j ∈ s`, if every `σⱼₖ = (aⱼ - aₖ)(bⱼ - bₖ)` is a sum of squares of degree at most `e` and
`‖σⱼₖ‖₁ ≤ γ`, then `(∑ⱼ xⱼ)(∑ⱼ xⱼ aⱼ bⱼ) - (∑ⱼ xⱼ aⱼ)(∑ⱼ xⱼ bⱼ) ≥ 0`, in degree `e + 4`, with no
hypotheses in any term of the proof, and size `(5/2) γ r²`, `r = |s|`. -/
theorem chebyshev_of_mem {A : System τ} (s : Finset ι) {v : ι → τ}
    (hv : ∀ j ∈ s, (X (v j) ^ 2 - X (v j)) ∈ A.eq) (a b : ι → MvPolynomial τ ℝ) {e : ℕ} {γ : ℝ}
    (hab : ∀ j ∈ s, ∀ k ∈ s, IsSumSq ((a j - a k) * (b j - b k)))
    (hd : ∀ j ∈ s, ∀ k ∈ s, ((a j - a k) * (b j - b k)).totalDegree ≤ e)
    (hn : ∀ j ∈ s, ∀ k ∈ s, coeffNorm1 ((a j - a k) * (b j - b k)) ≤ γ) :
    Derives A (e + 4) 0 (5 / 2 * γ * (s.card : ℝ) ^ 2)
      ((∑ j ∈ s, X (v j)) * (∑ j ∈ s, X (v j) * (a j * b j)) -
        (∑ j ∈ s, X (v j) * a j) * ∑ j ∈ s, X (v j) * b j) := by
  have hterm : ∀ j ∈ s, ∀ k ∈ s, Derives A (e + 4) 0 (5 * γ)
      (X (v j) * X (v k) * ((a j - a k) * (b j - b k))) := fun j hj k hk ↦
    (mul_mul_of_mem (hv j hj) (hv k hk) (hab j hj k hk)).mono
      (by have := hd j hj k hk; omega) (by have := hn j hj k hk; linarith)
  have h := (sum s fun j hj ↦ sum s fun k hk ↦ hterm j hj k hk).C_mul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have e₂ : 2 * ((∑ j ∈ s, X (v j)) * (∑ j ∈ s, X (v j) * (a j * b j)) -
      (∑ j ∈ s, X (v j) * a j) * ∑ j ∈ s, X (v j) * b j) =
      ∑ j ∈ s, ∑ k ∈ s, X (v j) * X (v k) * ((a j - a k) * (b j - b k)) :=
    two_mul_chebyshev s (fun j ↦ X (v j)) a b
  refine (h.mono_size (le_of_eq ?_)).congr ?_
  · simp only [sum_const, nsmul_eq_mul]
    ring
  · rw [← e₂, ← mul_assoc, C_half_mul_two, one_mul]

/-- **Lagrange's identity with Boolean weights**: for Boolean variables `wⱼ = X (v j)` of `A`,
`j ∈ s`, and polynomials `aⱼ` of degree at most `d` with `‖aⱼ‖₁ ≤ c`,
`(∑ⱼ wⱼ)(∑ⱼ wⱼ aⱼ²) - (∑ⱼ wⱼ aⱼ)² ≥ 0`, in degree `2d + 4`, with no hypotheses in any term of the
proof, and
size `10 c² r²`, `r = |s|`. The case `a = b` of `SoS.Derives.chebyshev_of_mem`. -/
private theorem lagrange_of_mem {A : System τ} (s : Finset ι) {v : ι → τ}
    (hv : ∀ j ∈ s, (X (v j) ^ 2 - X (v j)) ∈ A.eq) (a : ι → MvPolynomial τ ℝ) {d : ℕ} {c : ℝ}
    (hd : ∀ j ∈ s, (a j).totalDegree ≤ d) (hn : ∀ j ∈ s, coeffNorm1 (a j) ≤ c) :
    Derives A (2 * d + 4) 0 (10 * c ^ 2 * (s.card : ℝ) ^ 2)
      ((∑ j ∈ s, X (v j)) * (∑ j ∈ s, X (v j) * a j ^ 2) - (∑ j ∈ s, X (v j) * a j) ^ 2) := by
  have h := chebyshev_of_mem s hv a a (e := 2 * d) (γ := 4 * c ^ 2)
    (fun j _ k _ ↦ by rw [← sq]; exact IsSumSq.sq _)
    (fun j hj k hk ↦ (totalDegree_mul_le_of_le (totalDegree_sub_le_of_le (hd j hj) (hd k hk))
      (totalDegree_sub_le_of_le (hd j hj) (hd k hk))).trans (by omega))
    (fun j hj k hk ↦ (coeffNorm1_mul_le_of_le (coeffNorm1_sub_le_of_le (hn j hj) (hn k hk))
      (coeffNorm1_sub_le_of_le (hn j hj) (hn k hk))).trans (le_of_eq (by ring)))
  refine (h.mono_size (le_of_eq (by ring))).congr ?_
  simp only [sq]

/-- **Boolean weights times squares**: for Boolean variables `wⱼ = X (v j)` of `A`, `j ∈ s`, and
polynomials `aⱼ` of degree at most `d` with `‖aⱼ‖₁ ≤ c`,
`(∑ⱼ wⱼ)(∑ⱼ wⱼ aⱼ²) = ∑ⱼ ∑ₖ wⱼ wₖ aₖ² ≥ 0`, in degree `2d + 4`, with no hypotheses in any term of
the proof,
and size `5 c² r²`, `r = |s|`. -/
private theorem sum_mul_sum_sq_of_mem {A : System τ} (s : Finset ι) {v : ι → τ}
    (hv : ∀ j ∈ s, (X (v j) ^ 2 - X (v j)) ∈ A.eq) (a : ι → MvPolynomial τ ℝ) {d : ℕ} {c : ℝ}
    (hd : ∀ j ∈ s, (a j).totalDegree ≤ d) (hn : ∀ j ∈ s, coeffNorm1 (a j) ≤ c) :
    Derives A (2 * d + 4) 0 (5 * c ^ 2 * (s.card : ℝ) ^ 2)
      ((∑ j ∈ s, X (v j)) * ∑ j ∈ s, X (v j) * a j ^ 2) := by
  have h := sum s fun j hj ↦ sum s fun k hk ↦
    ((mul_mul_of_mem (hv j hj) (hv k hk) (IsSumSq.sq (a k))).mono (k' := 2 * d + 4)
      (by have := totalDegree_pow_le_of_le 2 (hd k hk); omega)
      (mul_le_mul_of_nonneg_left (coeffNorm1_pow_le_of_le (hn k hk) 2) (by norm_num)))
  refine (h.mono_size (le_of_eq ?_)).congr ?_
  · simp only [sum_const, nsmul_eq_mul]
    ring
  · rw [sum_mul_sum]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring

section PowMeanBoolean

variable (s : Finset ι)

private theorem bwW_bounds : (bwW s).totalDegree ≤ 1 ∧ coeffNorm1 (bwW s) ≤ s.card :=
  ⟨totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_X _).le,
    (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun _ _ ↦ (coeffNorm1_X _).le).trans_eq (mul_one _)⟩

private theorem bwM_bounds (a : ℕ) :
    (bwM s a).totalDegree ≤ a + 1 ∧ coeffNorm1 (bwM s a) ≤ s.card :=
  ⟨totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_mul_le_of_le (totalDegree_X _).le
      (totalDegree_X_pow _ _).le).trans_eq (add_comm 1 a),
    (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun _ _ ↦ by simp).trans_eq (mul_one _)⟩

private theorem sum_mul_bwM (c : MvPolynomial (ι ⊕ ι) ℝ) (a : ℕ) :
    ∑ j ∈ s, X (Sum.inl j) * (c * X (Sum.inr j) ^ a) = c * bwM s a := by
  rw [bwM, mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The first difference `U₁ - U₀ = z^{2l} (W M₂ - z²)` (for `t = l + 1`): Lagrange's identity
for `aⱼ = z^l xⱼ`. -/
private theorem pow_mean_boolean_one (l : ℕ) :
    Derives (booleanSystem s (Sum.inl : ι → ι ⊕ ι)) (4 * l + 6) 0
      (10 * (s.card : ℝ) ^ (2 * l + 2)) (bwM s 1 ^ (2 * l) * (bwW s * bwM s 2 - bwM s 1 ^ 2)) := by
  obtain ⟨hzd, hzn⟩ := bwM_bounds s 1
  have h := lagrange_of_mem s (v := Sum.inl) (fun j hj ↦ X_sq_sub_X_mem_booleanSystem hj)
    (fun j ↦ bwM s 1 ^ l * X (Sum.inr j)) (d := 2 * l + 1) (c := (s.card : ℝ) ^ l)
    (fun j _ ↦ (totalDegree_mul_le_of_le (totalDegree_pow_le_of_le l hzd)
      (totalDegree_X _).le).trans (by omega))
    (fun j _ ↦ (coeffNorm1_mul_le_of_le (coeffNorm1_pow_le_of_le hzn l) (coeffNorm1_X _).le).trans
      (le_of_eq (mul_one _)))
  refine (h.mono (by omega) (le_of_eq (by ring))).congr ?_
  have e₁ : ∑ j ∈ s, X (Sum.inl j) * (bwM s 1 ^ l * X (Sum.inr j)) ^ 2 =
      bwM s 1 ^ (2 * l) * bwM s 2 := by
    rw [← sum_mul_bwM s _ 2]
    exact sum_congr rfl fun j _ ↦ by ring
  have e₂ : ∑ j ∈ s, X (Sum.inl j) * (bwM s 1 ^ l * X (Sum.inr j)) = bwM s 1 ^ l * bwM s 1 := by
    rw [← sum_mul_bwM s _ 1]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [e₁, e₂, ← bwW]
  ring

/-- The second difference `U₂ - 2 U₁ + U₀ = z^{2l} (W³ M₄ - 2 z² W M₂ + z⁴)` (for `t = l + 2`):
the square of `z^l (W M₂ - z²)` plus Lagrange's identity for `aⱼ = z^l W xⱼ²`. -/
private theorem pow_mean_boolean_two (l : ℕ) :
    Derives (booleanSystem s (Sum.inl : ι → ι ⊕ ι)) (4 * l + 10) 0
      (14 * (s.card : ℝ) ^ (2 * l + 4))
      (bwM s 1 ^ (2 * l) * (bwW s ^ 3 * bwM s 4 - 2 * bwM s 1 ^ 2 * bwW s * bwM s 2 +
        bwM s 1 ^ 4)) := by
  obtain ⟨hWd, hWn⟩ := bwW_bounds s
  obtain ⟨hzd, hzn⟩ := bwM_bounds s 1
  obtain ⟨hMd, hMn⟩ := bwM_bounds s 2
  have h₁ := lagrange_of_mem s (v := Sum.inl) (fun j hj ↦ X_sq_sub_X_mem_booleanSystem hj)
    (fun j ↦ bwM s 1 ^ l * bwW s * X (Sum.inr j) ^ 2) (d := 2 * l + 3)
    (c := (s.card : ℝ) ^ (l + 1))
    (fun j _ ↦ (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le
      (totalDegree_pow_le_of_le l hzd) hWd) (totalDegree_X_pow _ _).le).trans (by omega))
    (fun j _ ↦ (coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le
      (coeffNorm1_pow_le_of_le hzn l) hWn) (coeffNorm1_X_pow _ 2).le).trans (le_of_eq (by ring)))
  have hA : (bwM s 1 ^ l * (bwW s * bwM s 2 - bwM s 1 ^ 2)).totalDegree ≤ 2 * l + 4 :=
    (totalDegree_mul_le_of_le (totalDegree_pow_le_of_le l hzd) (totalDegree_sub_le_of_le
      (totalDegree_mul_le_of_le hWd hMd) (totalDegree_pow_le_of_le 2 hzd))).trans (by omega)
  have hAn : coeffNorm1 (bwM s 1 ^ l * (bwW s * bwM s 2 - bwM s 1 ^ 2)) ≤
      2 * (s.card : ℝ) ^ (l + 2) :=
    (coeffNorm1_mul_le_of_le (coeffNorm1_pow_le_of_le hzn l) (coeffNorm1_sub_le_of_le
      (coeffNorm1_mul_le_of_le hWn hMn) (coeffNorm1_pow_le_of_le hzn 2))).trans
      (le_of_eq (by ring))
  have h₂ := of_isSumSq (k := 4 * l + 10) (q := 0) (booleanSystem s (Sum.inl : ι → ι ⊕ ι))
    (IsSumSq.sq (bwM s 1 ^ l * (bwW s * bwM s 2 - bwM s 1 ^ 2)))
    ((totalDegree_pow_le_of_le 2 hA).trans (by omega)) (coeffNorm1_pow_le_of_le hAn 2)
  refine (((h₁.mono_degree (k' := 4 * l + 10) (by omega)).add h₂).mono_size
    (le_of_eq (by ring))).congr ?_
  have e₁ : ∑ j ∈ s, X (Sum.inl j) * (bwM s 1 ^ l * bwW s * X (Sum.inr j) ^ 2) ^ 2 =
      bwM s 1 ^ (2 * l) * bwW s ^ 2 * bwM s 4 := by
    rw [← sum_mul_bwM s _ 4]
    exact sum_congr rfl fun j _ ↦ by ring
  have e₂ : ∑ j ∈ s, X (Sum.inl j) * (bwM s 1 ^ l * bwW s * X (Sum.inr j) ^ 2) =
      bwM s 1 ^ l * bwW s * bwM s 2 := by
    rw [← sum_mul_bwM s _ 2]
  rw [e₁, e₂, ← bwW]
  ring

/-- The second difference `U_k - 2 U_{k-1} + U_{k-2}` for `k = n + 3` (and `t = l + n + 3`),
`z^{2l} (W^{2n+5} M_{2n+6} - 2 z² W^{2n+3} M_{2n+4} + z⁴ W^{2n+1} M_{2n+2})`: it is
`W ∑ⱼ wⱼ aⱼ²` for `aⱼ = z^l W^n xⱼ^{n+1} (W² xⱼ² - z²)`. -/
private theorem pow_mean_boolean_three (l n : ℕ) :
    Derives (booleanSystem s (Sum.inl : ι → ι ⊕ ι)) (4 * l + 4 * n + 14) 0
      (20 * (s.card : ℝ) ^ (2 * l + 2 * n + 6))
      (bwM s 1 ^ (2 * l) * (bwW s ^ (2 * n + 5) * bwM s (2 * n + 6) -
        2 * bwM s 1 ^ 2 * bwW s ^ (2 * n + 3) * bwM s (2 * n + 4) +
        bwM s 1 ^ 4 * bwW s ^ (2 * n + 1) * bwM s (2 * n + 2))) := by
  obtain ⟨hWd, hWn⟩ := bwW_bounds s
  obtain ⟨hzd, hzn⟩ := bwM_bounds s 1
  have h := sum_mul_sum_sq_of_mem s (v := Sum.inl) (fun j hj ↦ X_sq_sub_X_mem_booleanSystem hj)
    (fun j ↦ bwM s 1 ^ l * bwW s ^ n * X (Sum.inr j) ^ (n + 1) *
      (bwW s ^ 2 * X (Sum.inr j) ^ 2 - bwM s 1 ^ 2)) (d := 2 * l + 2 * n + 5)
    (c := 2 * (s.card : ℝ) ^ (l + n + 2))
    (fun j _ ↦ (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le (totalDegree_mul_le_of_le
      (totalDegree_pow_le_of_le l hzd) (totalDegree_pow_le_of_le n hWd))
      (totalDegree_X_pow _ _).le) (totalDegree_sub_le_of_le (totalDegree_mul_le_of_le
        (totalDegree_pow_le_of_le 2 hWd) (totalDegree_X_pow _ _).le)
        (totalDegree_pow_le_of_le 2 hzd))).trans (by omega))
    (fun j _ ↦ (coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le (coeffNorm1_mul_le_of_le
      (coeffNorm1_pow_le_of_le hzn l) (coeffNorm1_pow_le_of_le hWn n))
      (coeffNorm1_X_pow _ (n + 1)).le) (coeffNorm1_sub_le_of_le (coeffNorm1_mul_le_of_le
        (coeffNorm1_pow_le_of_le hWn 2) (coeffNorm1_X_pow _ 2).le)
        (coeffNorm1_pow_le_of_le hzn 2))).trans (le_of_eq (by ring)))
  refine (h.mono (by omega) (le_of_eq (by ring))).congr ?_
  have e : ∑ j ∈ s, X (Sum.inl j) * (bwM s 1 ^ l * bwW s ^ n * X (Sum.inr j) ^ (n + 1) *
      (bwW s ^ 2 * X (Sum.inr j) ^ 2 - bwM s 1 ^ 2)) ^ 2 =
      bwM s 1 ^ (2 * l) * bwW s ^ (2 * n + 4) * bwM s (2 * n + 6) -
        2 * bwM s 1 ^ (2 * l + 2) * bwW s ^ (2 * n + 2) * bwM s (2 * n + 4) +
        bwM s 1 ^ (2 * l + 4) * bwW s ^ (2 * n) * bwM s (2 * n + 2) := by
    rw [← sum_mul_bwM s _ (2 * n + 6), ← sum_mul_bwM s _ (2 * n + 4),
      ← sum_mul_bwM s _ (2 * n + 2), ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [e, ← bwW]
  ring

/-- The first differences `U_k - U_{k-1}` for `k = n + 2` (and `t = l + n + 2`),
`z^{2l} (W^{2n+3} M_{2n+4} - z² W^{2n+1} M_{2n+2})`: the first difference plus the second
differences up to `k`. -/
private theorem pow_mean_boolean_diff (n : ℕ) : ∀ l : ℕ,
    Derives (booleanSystem s (Sum.inl : ι → ι ⊕ ι)) (4 * l + 4 * n + 10) 0
      ((20 * n + 24) * (s.card : ℝ) ^ (2 * l + 2 * n + 4))
      (bwM s 1 ^ (2 * l) * (bwW s ^ (2 * n + 3) * bwM s (2 * n + 4) -
        bwM s 1 ^ 2 * bwW s ^ (2 * n + 1) * bwM s (2 * n + 2))) := by
  induction n with
  | zero =>
    intro l
    refine ((((pow_mean_boolean_one s (l + 1)).mono_degree (k' := 4 * l + 10) (by omega)).add
      (pow_mean_boolean_two s l)).mono (by omega) (le_of_eq ?_)).congr ?_
    · push_cast
      ring
    · simp only [mul_zero, zero_add]
      ring
  | succ n ih =>
    intro l
    refine ((((ih (l + 1)).mono_degree (k' := 4 * l + 4 * n + 14) (by omega)).add
      (pow_mean_boolean_three s l n)).mono (by omega) (le_of_eq ?_)).congr ?_
    · push_cast
      ring
    · rw [show 2 * (n + 1) + 4 = 2 * n + 6 by ring, show 2 * (n + 1) + 2 = 2 * n + 4 by ring]
      ring

/-- The power mean times `z^{2l}`, `z^{2l} (U_t - U₀) = z^{2l} (W^{2n+1} M_{2n+2} - z^{2n+2})` for
`t = n + 1`: the sum of the first differences. -/
private theorem pow_mean_boolean_aux (n : ℕ) : ∀ l : ℕ,
    Derives (booleanSystem s (Sum.inl : ι → ι ⊕ ι)) (4 * l + 4 * n + 6) 0
      (10 * ((n : ℝ) + 1) ^ 2 * (s.card : ℝ) ^ (2 * l + 2 * n + 2))
      (bwM s 1 ^ (2 * l) * (bwW s ^ (2 * n + 1) * bwM s (2 * n + 2) - bwM s 1 ^ (2 * n + 2))) := by
  induction n with
  | zero =>
    intro l
    refine ((pow_mean_boolean_one s l).mono (by omega) (le_of_eq ?_)).congr ?_
    · push_cast
      ring
    · simp only [mul_zero, zero_add, pow_one]
  | succ n ih =>
    intro l
    have hr := pow_nonneg (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card) (2 * l + 2 * n + 4)
    refine ((((pow_mean_boolean_diff s n l).mono_degree (k' := 4 * l + 4 * n + 10)
      (by omega)).add ((ih (l + 1)).mono_degree (by omega))).mono (by omega) ?_).congr ?_
    · rw [show 2 * (l + 1) + 2 * n + 2 = 2 * l + 2 * n + 4 by ring,
        show 2 * l + 2 * (n + 1) + 2 = 2 * l + 2 * n + 4 by ring]
      push_cast
      linarith
    · rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring]
      ring

end PowMeanBoolean

/-- **The power mean with Boolean weights** `(∑ⱼ wⱼ xⱼ)^{2t} ≤ (∑ⱼ wⱼ)^{2t-1} ∑ⱼ wⱼ xⱼ^{2t}`, for
Boolean variables `wⱼ = X (inl j)`, any `xⱼ = X (inr j)`, `j ∈ s`, and every `t ≥ 1`: from the
equalities `wⱼ² = wⱼ`, in degree `4t + 2`, with no hypotheses in any term of the proof, and size
`10 t² r^{2t}`, `r = |s|`.

Extends the second inequality of [HL18, Fact A.6] (exponents a power of `2`, in a degree linear in
the exponent with an unspecified constant): every even exponent `2t`, in the explicit degree `4t +
2`. -/
theorem pow_mean_boolean (s : Finset ι) {t : ℕ} (ht : 1 ≤ t) :
    Derives (booleanSystem s (Sum.inl : ι → ι ⊕ ι)) (4 * t + 2) 0
      (10 * (t : ℝ) ^ 2 * (s.card : ℝ) ^ (2 * t))
      ((∑ j ∈ s, X (Sum.inl j)) ^ (2 * t - 1) * ∑ j ∈ s, X (Sum.inl j) * X (Sum.inr j) ^ (2 * t) -
        (∑ j ∈ s, X (Sum.inl j) * X (Sum.inr j)) ^ (2 * t)) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  refine ((pow_mean_boolean_aux s n 0).mono (by omega) (le_of_eq ?_)).congr ?_
  · push_cast
    ring
  · rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show 2 * (n + 1) = 2 * n + 2 by ring]
    simp only [bwW, bwM, pow_one, mul_zero, pow_zero, one_mul]

end Derives


/-! ### Multilinear parts -/

/-- An exponent vector with every exponent capped at `1`. -/
noncomputable def capExp (m : τ →₀ ℕ) : τ →₀ ℕ :=
  Finsupp.mapRange (fun e ↦ min e 1) (by simp) m

theorem capExp_apply (m : τ →₀ ℕ) (i : τ) : capExp m i = min (m i) 1 :=
  Finsupp.mapRange_apply ..

/-- A monomial with every exponent capped at `1` is `c ∏_{i ∈ supp m} xᵢ`. -/
theorem monomial_capExp (m : τ →₀ ℕ) (c : ℝ) :
    monomial (capExp m) c = C c * ∏ i ∈ m.support, X i := by
  classical
  rw [prod_X_eq_monomial m.support fun i ↦ i, C_mul_monomial, mul_one]
  refine congrArg (monomial · c) (Finsupp.ext fun i ↦ ?_)
  rw [capExp_apply, Finsupp.finset_sum_single_one_apply]
  by_cases h : i ∈ m.support
  · rw [ite_eq_left h]
    have := Finsupp.mem_support_iff.1 h
    omega
  · rw [ite_eq_right h, Finsupp.notMem_support_iff.1 h]
    rfl

private theorem capExp_degree_le (m : τ →₀ ℕ) : (capExp m).degree ≤ m.degree := by
  have hle : capExp m ≤ m := fun i ↦ by rw [capExp_apply]; exact min_le_left _ _
  have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add] at this
  omega

private theorem capExp_single_add {a : τ} {b : ℕ} {f : τ →₀ ℕ} (ha : a ∉ f.support) (hb : b ≠ 0) :
    capExp (Finsupp.single a b + f) = Finsupp.single a 1 + capExp f := by
  classical
  ext i
  rw [Finsupp.mem_support_iff, not_not] at ha
  simp only [capExp_apply, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h
    rw [ha]
    omega
  · simp

/-- The multilinear part of a polynomial: every exponent capped at `1`. On `{0, 1}^τ` it takes the
values of the polynomial (`SoS.eval_multilinearPart`). -/
noncomputable def multilinearPart (p : MvPolynomial τ ℝ) : MvPolynomial τ ℝ :=
  ∑ m ∈ p.support, monomial (capExp m) (p.coeff m)

/-- On `{0, 1}^τ`, the multilinear part takes the values of the polynomial. -/
theorem eval_multilinearPart (p : MvPolynomial τ ℝ) {x : τ → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    eval x (multilinearPart p) = eval x p := by
  conv_rhs => rw [p.as_sum]
  simp only [multilinearPart, map_sum, eval_monomial, capExp]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [Finsupp.prod_mapRange_index (fun i ↦ pow_zero _)]
  congr 1
  refine Finsupp.prod_congr fun i hi ↦ ?_
  have hm : m i ≠ 0 := Finsupp.mem_support_iff.1 hi
  rw [show min (m i) 1 = 1 by omega, pow_one]
  rcases hx i with h | h
  · rw [h, zero_pow hm]
  · rw [h, one_pow]

/-- The multilinear part has degree at most `1` in every variable. -/
private theorem degreeOf_multilinearPart_lt (p : MvPolynomial τ ℝ) (i : τ) :
    (multilinearPart p).degreeOf i < 2 := by
  classical
  refine (degreeOf_lt_iff (by norm_num)).2 fun m' hm' ↦ ?_
  obtain ⟨m, -, hm⟩ := mem_biUnion.1 (support_sum hm')
  rw [mem_singleton.1 (support_monomial_subset hm), capExp_apply]
  omega

/-- A polynomial that vanishes on `{0, 1}^τ` has multilinear part `0`. -/
theorem multilinearPart_eq_zero [Finite τ] {p : MvPolynomial τ ℝ}
    (hp : ∀ x : τ → ℝ, (∀ i, x i = 0 ∨ x i = 1) → eval x p = 0) : multilinearPart p = 0 := by
  refine eq_zero_of_eval_zero_at_prod_finset _ (fun _ ↦ {0, 1})
    (fun i ↦ by simpa using degreeOf_multilinearPart_lt p i) fun x hx ↦ ?_
  have hx' : ∀ i, x i = 0 ∨ x i = 1 := fun i ↦ by simpa using hx i
  rw [eval_multilinearPart p hx', hp x hx']

namespace DerivesEq

/-- A monomial `x^m` of Boolean variables equals its multilinear part, in degree `|m|` and size
`2 |m|`. -/
private theorem monomial_sub_capExp {A : System τ} (hA : ∀ i, (X i ^ 2 - X i) ∈ A.eq)
    (m : τ →₀ ℕ) :
    DerivesEq A m.degree (2 * m.degree) (monomial m 1 - monomial (capExp m) 1) := by
  induction m using Finsupp.induction with
  | zero => simpa [capExp] using zero A 0 le_rfl
  | single_add a b f ha hb ih =>
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 hb
    have hd : (Finsupp.single a b + f).degree = b + f.degree := by
      rw [map_add, Finsupp.degree_single]
    have hcd : (monomial (capExp f) (1 : ℝ)).totalDegree ≤ f.degree :=
      (totalDegree_monomial_le _ _).trans (capExp_degree_le f)
    have hcn : coeffNorm1 (monomial (capExp f) (1 : ℝ)) = 1 := by
      rw [coeffNorm1_monomial, abs_one]
    have t₁ := (ih.mul_left (X a ^ b)).mono (k' := b + f.degree)
      (by rw [totalDegree_X_pow]) (le_of_eq (by rw [coeffNorm1_X_pow, one_mul]))
    have t₂ := ((boolean_pow_of_mem (hA a) hb1).mul_left (monomial (capExp f) 1)).mono
      (k' := b + f.degree) (by omega) (le_of_eq (by rw [hcn, one_mul]))
    rw [hd]
    refine ((t₁.add t₂).mono_size ?_).congr ?_
    · push_cast
      linarith
    · rw [capExp_single_add ha hb, monomial_single_add, monomial_single_add, pow_one]
      ring

/-- **The multilinear part**: for a system `A` that contains every `xᵢ² = xᵢ`, `p` equals its
multilinear part (every exponent capped at `1`), a derived equality in degree `deg p` and size
`2 deg p ‖p‖₁`.

No SoS source found; classical, the unique multilinear representation, see [ODo14,
Theorem 1.1]. -/
theorem sub_multilinearPart_of_mem {A : System τ} (hA : ∀ i, (X i ^ 2 - X i) ∈ A.eq)
    (p : MvPolynomial τ ℝ) :
    DerivesEq A p.totalDegree (2 * p.totalDegree * coeffNorm1 p) (p - multilinearPart p) := by
  have hm : ∀ m ∈ p.support, DerivesEq A p.totalDegree
      (|p.coeff m| * (2 * p.totalDegree))
      (C (p.coeff m) * (monomial m 1 - monomial (capExp m) 1)) := fun m hm ↦ by
    have hdeg : m.degree ≤ p.totalDegree := le_totalDegree hm
    exact ((monomial_sub_capExp hA m).C_mul (p.coeff m)).mono hdeg
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul_left 2 hdeg) (abs_nonneg _))
  refine ((sum p.support hm).mono_size (le_of_eq ?_)).congr ?_
  · rw [coeffNorm1, mul_sum]
    exact sum_congr rfl fun m _ ↦ by ring
  · calc _ = ∑ m ∈ p.support, (monomial m (p.coeff m) - monomial (capExp m) (p.coeff m)) :=
          sum_congr rfl fun m _ ↦ by rw [mul_sub, C_mul_monomial, C_mul_monomial, mul_one]
      _ = p - multilinearPart p := by rw [sum_sub_distrib, ← p.as_sum, multilinearPart]

/-- **The multilinear part**: modulo the equalities `xᵢ² = xᵢ` of all the variables, `p` equals
its multilinear part (every exponent capped at `1`), a derived equality in degree `deg p` and size
`2 deg p ‖p‖₁`.

No SoS source found; classical, the unique multilinear representation, see [ODo14,
Theorem 1.1]. -/
theorem sub_multilinearPart [Fintype τ] (p : MvPolynomial τ ℝ) :
    DerivesEq (booleanSystem univ id) p.totalDegree (2 * p.totalDegree * coeffNorm1 p)
      (p - multilinearPart p) :=
  sub_multilinearPart_of_mem (A := booleanSystem univ id)
    (fun i ↦ X_sq_sub_X_mem_booleanSystem (v := id) (mem_univ i)) p

end DerivesEq

end SoS
