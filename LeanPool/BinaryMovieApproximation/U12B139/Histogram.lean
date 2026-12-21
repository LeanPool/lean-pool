/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Algebra.MvPolynomial.Coeff

/-! The conditional law of the counts of an iid finite marked word is
obtained by exact coefficient extraction, with no positivity of cell weights. -/

@[expose] public section
namespace U12B139
open Finset
noncomputable section
variable {I : Type*}

/-- Finitely supported multiplicities of the values taken by a finite word. -/
def counts {n : ℕ} (f : Fin n → I) : I →₀ ℕ :=
  ∑ j, Finsupp.single (f j) 1

open Classical in
theorem counts_apply {n : ℕ} (f : Fin n → I) (i : I) :
    counts f i=(univ.filter (fun j=>f j=i)).card := by
  simp only [counts,Finsupp.finsetSum_apply,Finsupp.single_apply]
  exact Finset.sum_boole _ _

theorem counts_total [Fintype I] {n : ℕ} (f : Fin n → I) : ∑ i,counts f i=n := by
  classical
  simp only [counts,Finsupp.finsetSum_apply]
  rw [Finset.sum_comm]
  simp [Finsupp.single_apply]

theorem word_monomial {R : Type*} [CommSemiring R] {n : ℕ} (f : Fin n → I) :
    (∏ j, MvPolynomial.X (f j) : MvPolynomial I R)=MvPolynomial.monomial (counts f) 1 := by
  classical
  calc
    _=∏ j, (MvPolynomial.monomial (Finsupp.single (f j) 1) 1 : MvPolynomial I R) := rfl
    _=_ := by
      unfold counts
      generalize (univ : Finset (Fin n))=A
      induction A using Finset.induction with
      | empty => simp
      | insert j A hj ih =>
        rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,
          MvPolynomial.monomial_mul_monomial,one_mul]

open Classical in
theorem weighted_histogram {R : Type*} [CommSemiring R] [Fintype I]
    (p : I → R) (d : I →₀ ℕ) (n : ℕ) :
    (∑ f : Fin n → I, if counts f=d then (∏ j,p (f j)) else 0) =
      if ∑ i,d i=n then (d.multinomial:R)*∏ i,p i^(d i) else 0 := by
  have poly := congrArg (fun q : MvPolynomial I R=>q.coeff d)
    (Fintype.sum_pow (fun i=>p i • (MvPolynomial.X i : MvPolynomial I R)) n)
  rw [MvPolynomial.coeff_linearCombination_X_pow_of_fintype] at poly
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ d.support) _ (by simp),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (by simp)] at poly
  rw [poly, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp only [MvPolynomial.smul_eq_C_mul, Finset.prod_mul_distrib, ← map_prod, word_monomial,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero, eq_comm]

end
end U12B139
