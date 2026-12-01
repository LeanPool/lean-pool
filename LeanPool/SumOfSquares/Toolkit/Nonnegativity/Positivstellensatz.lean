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

public import LeanPool.SumOfSquares.Preordering
public import LeanPool.SumOfSquares.RealAlgebra.Ordering
public import LeanPool.SumOfSquares.RealAlgebra.Transfer
public import Mathlib.FieldTheory.IsRealClosed.Real

/-!
# The Positivstellensatz

* **The Krivine–Stengle Positivstellensatz** (`SoS.Derives.exists_neg_one_of_forall_not`): a
  system in finitely many indeterminates, with finitely many inequality constraints and no real
  solution, has a refutation, a proof of `-1 ≥ 0`, in some degree, with at most as many
  hypotheses in each term of the proof as there are inequality constraints.

There is no bound on the degree.

**Proof.** If `-1` has no such proof, it is not in the preordering of the system
(`SoS.Derives.exists_of_mem_preordering`), which is then a preordering in the sense of ordered
algebra. A ring homomorphism `ψ` from `ℝ[σ]` to a real closed ordered field `R` is nonnegative on
it (`Subsemiring.IsPreordering.exists_isRealClosed_ringHom`), so the point `(ψ Xᵢ)ᵢ` of `Rⁿ`
satisfies the system, and by Tarski's transfer principle
(`IsRealClosed.exists_eval_of_exists_eval₂`) so does a point of `ℝⁿ`. Finitely many equality
constraints generate the ideal of all of them (Hilbert's basis theorem).

## References

* [Lau09] M. Laurent, *Sums of squares, moment matrices and optimization over polynomials*, in
  Emerging Applications of Algebraic Geometry, IMA Vol. Math. Appl. 149, Springer (2009).
* [FKP19] N. Fleming, P. Kothari, T. Pitassi, *Semialgebraic proofs and efficient algorithm
  design*, Found. Trends Theor. Comput. Sci. 14 (2019).
* [Ste74] G. Stengle, *A Nullstellensatz and a Positivstellensatz in semialgebraic geometry*,
  Math. Ann. 207 (1974).
* [Kri64] J.-L. Krivine, *Anneaux préordonnés*, J. Analyse Math. 12 (1964).
-/

@[expose] public section

namespace SoS

open MvPolynomial

variable {σ : Type*} {A : System σ}

namespace Derives

/-- **The Krivine–Stengle Positivstellensatz**: a system with finitely many inequality
constraints and no real solution has a refutation in some degree, with at most as many
hypotheses in each term of the proof as there are inequality constraints.

Known; the Positivstellensatz of [Kri64] and [Ste74] in its refutation form, [Lau09, Theorem 3.15]
(there also with constraints `f ≠ 0`) and [FKP19, Theorem 3.73] (inequality constraints only). -/
theorem exists_neg_one_of_forall_not [Finite σ] (hA : A.ineq.Finite)
    (h : ∀ y : σ → ℝ, (∀ p ∈ A.ineq, 0 ≤ eval y p) → ¬ ∀ e ∈ A.eq, eval y e = 0) :
    ∃ k Z, Derives A k hA.toFinset.card Z (-1) := by
  by_contra hneg
  have hT : A.preordering.IsPreordering :=
    { mem_of_isSquare := by
        rintro _ ⟨r, rfl⟩
        exact System.isSumSq_mem_preordering (IsSumSq.mul_self r)
      neg_one_notMem := fun hm ↦ hneg (exists_of_mem_preordering hA hm) }
  obtain ⟨R, _, _, _, _, ψ, hψ⟩ := hT.exists_isRealClosed_ringHom
  have heq : ∀ e ∈ A.eq, ψ e = 0 := fun e he ↦ by
    have h₁ := hψ _ (System.mul_mem_preordering_of_mem_eq he 1)
    have h₂ := hψ _ (System.mul_mem_preordering_of_mem_eq he (-1))
    simp only [one_mul, neg_one_mul, map_neg] at h₁ h₂
    linarith
  have hψe : ∀ g, ψ g = eval₂ (ψ.comp C) (fun i ↦ ψ (X i)) g := fun g ↦ by
    rw [← coe_eval₂Hom]
    exact congrArg (· g) (MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp) :
      ψ = eval₂Hom (ψ.comp C) fun i ↦ ψ (X i))
  obtain ⟨E, hEA, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := MvPolynomial σ ℝ) A.eq).1
      (IsNoetherian.noetherian _)
  obtain ⟨y, hy₁, hy₂⟩ := IsRealClosed.exists_eval_of_exists_eval₂ (ψ.comp C)
    (P := hA.toFinset) (Q := E) ⟨fun i ↦ ψ (X i),
      fun p hp ↦ hψe p ▸ hψ _ (System.mem_preordering_of_mem_ineq (hA.mem_toFinset.1 hp)),
      fun q hq ↦ hψe q ▸ heq q (hEA hq)⟩
  have hle : Ideal.span (E : Set (MvPolynomial σ ℝ)) ≤ RingHom.ker (eval y) :=
    Ideal.span_le.2 fun q hq ↦ RingHom.mem_ker.2 (hy₂ q hq)
  refine h y (fun p hp ↦ hy₁ p (hA.mem_toFinset.2 hp)) fun e he ↦ ?_
  have he' : e ∈ Ideal.span (E : Set (MvPolynomial σ ℝ)) := by
    rw [Ideal.span, ← hspan]
    exact Submodule.subset_span he
  exact RingHom.mem_ker.1 (hle he')

end Derives

end SoS
