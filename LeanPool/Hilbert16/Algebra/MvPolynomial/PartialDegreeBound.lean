/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic

/-!
# Total degree of a formal partial derivative

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, line 209.
This is the elementary degree estimate used for the components of `BC J∇A`,
`AC J∇B`, and `AB J∇C` in the source's polynomial host construction.

The degree and formal partial derivative are Mathlib's `MvPolynomial.totalDegree`
and `MvPolynomial.pderiv`. In particular, the zero polynomial has total degree zero,
and subtraction in the bound is natural-number subtraction.
-/

@[expose] public section

namespace Hilbert16

/-- A formal partial derivative has total degree at most the original total degree minus one.
The second conclusion gives the corresponding estimate for any positive degree budget.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, line 209;
DAG node `G03_PartialDegreeBound` expands the elementary calculation omitted there.

Proof: for an exponent vector `m` in the support of `pderiv k P`, its coefficient is
nonzero. By `MvPolynomial.coeff_pderiv`, that coefficient equals the coefficient of
`P` at `m + Finsupp.single k 1`, multiplied by `m k + 1`. Thus the coefficient of
`P` at `m + Finsupp.single k 1` is nonzero, so this exponent belongs to the support
of `P`. Its exponent sum is the exponent sum of `m` plus one. The definition of total
degree as the supremum of support exponent sums therefore gives
`sum(m) + 1 ≤ P.totalDegree`, and hence `sum(m) ≤ P.totalDegree - 1` in the naturals.
Taking the supremum over the derivative's support proves the first conclusion.
If this support is empty, its supremum is zero and the same inequality still holds.
For the second conclusion, use monotonicity of natural subtraction on
`P.totalDegree ≤ d` and then transitivity with the first bound. In fact, this argument
also works for `d = 0`; the stated positive-budget form is the one used by the host.

Edge cases: zero polynomials and constants have zero derivative and total degree zero.
A polynomial independent of `k` also has zero derivative. Linear terms in `k` give
constant derivatives of total degree zero. No finiteness or decidable equality assumption
on the variable type is needed, since each polynomial has finite support.
-/
theorem partialDegreeBound {σ : Type*} (P : MvPolynomial σ ℝ) (k : σ) :
    (MvPolynomial.pderiv k P).totalDegree ≤ P.totalDegree - 1 ∧
      ∀ d : ℕ, P.totalDegree ≤ d → 1 ≤ d →
        (MvPolynomial.pderiv k P).totalDegree ≤ d - 1 := by
  classical
  have hdegree : (MvPolynomial.pderiv k P).totalDegree ≤ P.totalDegree - 1 := by
    apply Finset.sup_le
    intro m hm
    have hcoeff : P.coeff (m + Finsupp.single k 1) ≠ 0 := by
      have h := MvPolynomial.mem_support_iff.mp hm
      rw [MvPolynomial.coeff_pderiv] at h
      exact (mul_ne_zero_iff.mp h).1
    have hsum := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index (by rfl)] at hsum
    exact Nat.le_sub_of_add_le hsum
  exact ⟨hdegree, fun d hd _ ↦ hdegree.trans (Nat.sub_le_sub_right hd 1)⟩

end Hilbert16
