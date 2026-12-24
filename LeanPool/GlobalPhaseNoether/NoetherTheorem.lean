/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.GlobalPhaseNoether.Definitions
public import LeanPool.GlobalPhaseNoether.Symmetry

/-! Action-level global phase contraction and conservation statements. -/

@[expose] public section

namespace LeanNoether

open BigOperators
noncomputable section

variable {I : Type} [Fintype I]

/-! ### Generic finite-coordinate Noether identity

This is the calculus core of the theorem.  It does not guess a current from a
name: `p` is the canonical momentum and `xi` is the infinitesimal symmetry
generator.  The symmetry identity is the contraction of the Euler--Lagrange
force with `xi` plus the momentum pairing with the generator derivative.
-/

/-- The canonical momentum paired with a symmetry generator. -/
def canonicalPair (p xi : Coordinate I) : ℝ := dot p xi

theorem hasDerivAt_canonicalPair
    (p xi pDot xiDot : ℝ → Coordinate I) (t : ℝ)
    (hp : ∀ i, HasDerivAt (fun s => p s i) (pDot t i) t)
    (hxi : ∀ i, HasDerivAt (fun s => xi s i) (xiDot t i) t) :
    HasDerivAt (fun s => canonicalPair (p s) (xi s))
      (canonicalPair (pDot t) (xi t) + canonicalPair (p t) (xiDot t)) t := by
  have hsum := HasDerivAt.sum (u := Finset.univ) (fun i hi =>
    (hp i).mul (hxi i))
  have hfun : (∑ i, (fun s => p s i) * (fun s => xi s i)) =
      (fun s => ∑ i, p s i * xi s i) := by
    funext s
    simp
  rw [hfun] at hsum
  convert hsum using 1 <;>
    unfold canonicalPair dot <;>
    simp [Finset.sum_add_distrib, add_comm]

theorem noether_current_derivative
    (p xi pDot xiDot : ℝ → Coordinate I) (t : ℝ)
    (hp : ∀ i, HasDerivAt (fun s => p s i) (pDot t i) t)
    (hxi : ∀ i, HasDerivAt (fun s => xi s i) (xiDot t i) t)
    (hsym : canonicalPair (pDot t) (xi t) +
      canonicalPair (p t) (xiDot t) = 0) :
    HasDerivAt (fun s => canonicalPair (p s) (xi s)) 0 t := by
  have h := hasDerivAt_canonicalPair p xi pDot xiDot t hp hxi
  rw [hsym] at h
  exact h

theorem noether_current_conserved
    (p xi : ℝ → Coordinate I)
    (hderiv : ∀ t, HasDerivAt (fun s => canonicalPair (p s) (xi s)) 0 t) :
    ∀ s t, canonicalPair (p s) (xi s) = canonicalPair (p t) (xi t) := by
  intro s t
  apply is_const_of_deriv_eq_zero (fun u => (hderiv u).differentiableAt)
  intro u
  exact (hderiv u).deriv

end
end LeanNoether
