/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Reed–Solomon hard-error correction for the C200 block code
No independence is asserted for hard symbol decisions. -/

@[expose] public section

namespace C200.Coding
open Finset Polynomial
variable {F : Type*} [Field F] {n t k : ℕ}

/-- The raw blocks certified as potentially wrong. Decisions outside this set must
be right; decisions inside the set may depend on the entire specimen. -/
def correctOutside (a y : Fin n → F) (p : F[X]) (S : Finset (Fin n)) : Prop :=
  ∀ i, i ∉ S → y i = p.eval (a i)

/-- The Welch–Berlekamp linear constraints for the received symbols; the
denominator is nonzero and the numerator uses fewer than k+t coefficients. -/
structure Locator (a y : Fin n → F) (k t : ℕ) (E Q : F[X]) : Prop where
  nonzero : E ≠ 0
  denominator : E.natDegree ≤ t
  numerator : Q.natDegree < k + t
  equations : ∀ i, Q.eval (a i) = y i * E.eval (a i)

/-- Explicit feasible pair: put one simple locator factor at every marked site,
including false positives, then multiply the transmitted polynomial by it. -/
theorem locator_feasible (a y : Fin n → F) (p : F[X]) (hp : p.natDegree < k)
    (S : Finset (Fin n)) (hs : S.card ≤ t) (h : correctOutside a y p S) :
    ∃ E Q : F[X], Locator a y k t E Q := by
  let E : F[X] := ∏ i ∈ S, (X - C (a i))
  have dne : E ≠ 0 := (monic_prod_X_sub_C a S).ne_zero
  have deg : E.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S a
  refine ⟨E, p * E, dne, deg.le.trans hs, ?_, ?_⟩
  · have b : (p * E).natDegree ≤ p.natDegree + E.natDegree := natDegree_mul_le
    omega
  · intro i
    rw [eval_mul]
    by_cases hi : i ∈ S
    · have ez : E.eval (a i) = 0 := by
        dsimp [E]; rw [eval_prod]
        exact prod_eq_zero hi (by simp)
      simp [ez]
    · rw [h i hi]

/-- Every solution of the linear locator equations, not only the planted one,
recovers the sent polynomial by division; no messages or error sets are enumerated. -/
theorem locator_div_recovers (a y : Fin n → F) (inj : Function.Injective a)
    (p : F[X]) (hp : p.natDegree < k) (S : Finset (Fin n)) (hs : S.card ≤ t)
    (h : correctOutside a y p S) (radius : k + 2 * t ≤ n)
    {E Q : F[X]} (L : Locator a y k t E Q) : Q / E = p := by
  classical
  have eq : Q = p * E := by
    by_contra different
    have ne : Q - p * E ≠ 0 := sub_ne_zero.mpr different
    have sub : ((Sᶜ.image a).val) ⊆ (Q - p * E).roots := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (show z ∈ Sᶜ.image a from hz)
      apply (mem_roots ne).2
      change (Q - p * E).eval (a i) = 0
      rw [eval_sub, eval_mul, L.equations, h i (mem_compl.mp hi), sub_self]
    have root_bound := card_le_degree_of_subset_roots sub
    rw [card_image_of_injective _ inj, card_compl, Fintype.card_fin] at root_bound
    have nd := natDegree_sub_le Q (p * E)
    have product_bound : (p * E).natDegree ≤ p.natDegree + E.natDegree := natDegree_mul_le
    have e := L.denominator
    have q := L.numerator
    omega
  rw [eq, mul_div_cancel_right₀ _ L.nonzero]

end C200.Coding
