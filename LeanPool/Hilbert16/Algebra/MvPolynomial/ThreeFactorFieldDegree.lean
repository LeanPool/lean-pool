/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Algebra.MvPolynomial.PartialDegreeBound
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Degree of the three-factor weighted rotated-gradient field

Source: §2.2, lines 207–209 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`.
DAG: `G03_ThreeFactorFieldDegree`.
-/

@[expose] public section

namespace Hilbert16

/-- Three factors of degrees at most n,n,1 and weights of degrees at most d give
the source rotated-gradient field degree at most d+2n in both coordinates.

Source: §2.2, lines 207–209; DAG `G03_ThreeFactorFieldDegree`.
Proof: Partial differentiation lowers the degree bound n to n-1, while the
derivative of the degree-one third factor is constant. Negation does not change
degree. Multiplication adds upper degree bounds, giving d+n+1+(n-1)=d+2n for the
first two summands and d+n+n+0 for the third. Addition preserves their common
upper bound. The assumption n>=1 justifies natural-number subtraction. Zero
polynomials and cancellation satisfy the same inequalities.
-/
theorem threeFactorFieldDegree (A B C : MvPolynomial (Fin 2) ℝ)
    (w : Fin 3 → MvPolynomial (Fin 2) ℝ) (n d : ℕ) (hn : 1 ≤ n)
    (hA : A.totalDegree ≤ n) (hB : B.totalDegree ≤ n) (hC : C.totalDegree ≤ 1)
    (hw : ∀ i, (w i).totalDegree ≤ d) (k : Fin 2) :
    ((w 0 * B * C * ![-MvPolynomial.pderiv 1 A, MvPolynomial.pderiv 0 A] k +
      w 1 * A * C * ![-MvPolynomial.pderiv 1 B, MvPolynomial.pderiv 0 B] k) +
      w 2 * A * B * ![-MvPolynomial.pderiv 1 C, MvPolynomial.pderiv 0 C] k).totalDegree
        ≤ d + 2 * n := by
  have hrot (P : MvPolynomial (Fin 2) ℝ) (m : ℕ) (hm : P.totalDegree ≤ m) :
      (![-MvPolynomial.pderiv 1 P, MvPolynomial.pderiv 0 P] k).totalDegree ≤ m - 1 := by
    fin_cases k
    · simpa using (partialDegreeBound P 1).1.trans (Nat.sub_le_sub_right hm 1)
    · exact (partialDegreeBound P 0).1.trans (Nat.sub_le_sub_right hm 1)
  have hterm (W P Q R : MvPolynomial (Fin 2) ℝ) (a b c e : ℕ)
      (hW : W.totalDegree ≤ a) (hP : P.totalDegree ≤ b)
      (hQ : Q.totalDegree ≤ c) (hR : R.totalDegree ≤ e) :
      (W * P * Q * R).totalDegree ≤ a + b + c + e :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add ((MvPolynomial.totalDegree_mul _ _).trans
          (Nat.add_le_add hW hP)) hQ)) hR)
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact (hterm _ _ _ _ _ _ _ _ (hw 0) hB hC (hrot A n hA)).trans (by omega)
    · exact (hterm _ _ _ _ _ _ _ _ (hw 1) hA hC (hrot B n hB)).trans (by omega)
  · exact (hterm _ _ _ _ _ _ _ _ (hw 2) hA hB (hrot C 1 hC)).trans (by omega)

end Hilbert16
