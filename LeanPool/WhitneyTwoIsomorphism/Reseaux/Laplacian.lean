/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.Incidence
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.Energy

/-! # Laplacian matrices of directed networks with unit resistances -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- The vertex Laplacian of a unit-resistance network. -/
noncomputable def Network.laplacian [Fintype E] (G : Network V E)
    (R : Type*) [Ring R] : Matrix V V R :=
  G.incidence R * (G.incidence R)ᵀ

/-- The Laplacian is symmetric over a commutative coefficient ring. -/
theorem Network.laplacian_transpose [Fintype E] (G : Network V E)
    (R : Type*) [CommRing R] : (G.laplacian R)ᵀ = G.laplacian R := by
  simp [Network.laplacian]

/-- Symmetry of the Laplacian pairing over a commutative ring. -/
theorem Network.laplacian_dot_symm [Fintype V] [Fintype E]
    (G : Network V E) {R : Type*} [CommRing R] (f h : V → R) :
    dotProduct f (G.laplacian R *ᵥ h) = dotProduct h (G.laplacian R *ᵥ f) := by
  calc
    dotProduct f (G.laplacian R *ᵥ h) = dotProduct (f ᵥ* G.laplacian R) h :=
      Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (G.laplacian R *ᵥ f) h := by
      rw [← Matrix.vecMul_transpose, G.laplacian_transpose]
    _ = dotProduct h (G.laplacian R *ᵥ f) := dotProduct_comm _ _

/-- The Laplacian maps constant potentials to zero. -/
theorem Network.laplacian_mulVec_const [Fintype V] [Fintype E]
    (G : Network V E) {R : Type*} [Ring R] (c : R) :
    G.laplacian R *ᵥ (fun _ : V => c) = 0 := by
  have h : (G.incidence R)ᵀ *ᵥ (fun _ : V => c) = 0 := by
    funext e
    rw [G.transpose_incidence_mulVec]
    exact sub_self c
  rw [Network.laplacian, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- The real Laplacian maps a potential to its divergence. -/
theorem Network.laplacian_mulVec_divergence [Fintype V] [Fintype E]
    (G : Network V E) (u : V → ℝ) :
    G.laplacian ℝ *ᵥ u = G.divergence u := by
  rw [Network.laplacian, ← Matrix.mulVec_mulVec,
    G.transpose_incidence_current, G.incidence_current_divergence]

/-- The quadratic form of the Laplacian equals network energy. -/
theorem Network.laplacian_quadratic_eq_energy [Fintype V] [Fintype E]
    (G : Network V E) (u : V → ℝ) :
    (∑ v : V, u v * (G.laplacian ℝ *ᵥ u) v) = G.energy u := by
  rw [G.laplacian_mulVec_divergence]
  exact (G.energy_eq_sum_mul_divergence u).symm

/-- The real Laplacian has a nonnegative quadratic form. -/
theorem Network.laplacian_quadratic_nonneg [Fintype V] [Fintype E]
    (G : Network V E) (u : V → ℝ) :
    0 ≤ ∑ v : V, u v * (G.laplacian ℝ *ᵥ u) v := by
  rw [G.laplacian_quadratic_eq_energy]
  exact G.energy_nonneg u

end Theorie.Reseaux
