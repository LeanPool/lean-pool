/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots

/-! # Polynomial identities from a grid of integer evaluations -/

@[expose] public section

namespace SmoothedOctagon.PolynomialGrid

variable {R : Type*} [CommRing R]

/-- The function is evaluation of a polynomial of degree strictly below the bound. -/
def HasDegreeBelow (bound : ℕ) (f : R → R) : Prop :=
  ∃ p : Polynomial R, p.natDegree < bound ∧ ∀ x, p.eval x = f x

variable [IsDomain R] [CharZero R]

/-- Two polynomials below the bound agree if they agree at the first `bound` natural numbers. -/
theorem eq_of_nat_points {bound : ℕ} {f g : R → R}
    (hf : HasDegreeBelow bound f) (hg : HasDegreeBelow bound g)
    (h : ∀ i : Fin bound, f i.val = g i.val) (x : R) : f x = g x := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  have hinjective : Function.Injective (fun i : Fin bound ↦ (i.val : R)) :=
    fun _ _ h ↦ Fin.ext (Nat.cast_injective h)
  have hpq := Polynomial.eq_of_natDegree_lt_card_of_eval_eq p q hinjective
    (fun i ↦ (ep _).trans ((h i).trans (eq _).symm))
    (by simpa only [Fintype.card_fin] using max_lt hp hq)
  rw [← ep, ← eq, hpq]

/-- Apply the univariate criterion in each coordinate of an integer grid. -/
theorem eq_of_nat_grid {first second : ℕ} {f g : R → R → R}
    (hf : ∀ b, HasDegreeBelow first (fun a ↦ f a b))
    (hg : ∀ b, HasDegreeBelow first (fun a ↦ g a b))
    (hf' : ∀ a, HasDegreeBelow second (f a))
    (hg' : ∀ a, HasDegreeBelow second (g a))
    (h : ∀ (i : Fin first) (j : Fin second), f i.val j.val = g i.val j.val)
    (a b : R) : f a b = g a b :=
  eq_of_nat_points (hf b) (hg b)
    (fun i ↦ eq_of_nat_points (hf' _) (hg' _) (h i) b) a

end SmoothedOctagon.PolynomialGrid
