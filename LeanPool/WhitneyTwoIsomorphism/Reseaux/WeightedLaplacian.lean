/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import LeanPool.WhitneyTwoIsomorphism.Graphes.Incidence
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.RestrictedNetworks
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.EdgeReorientation

/-! # Weighted Laplacian and its algebraic identities — IX.J.1 -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

variable {V E : Type*}

/-- A1. Weighted vertex Laplacian over a commutative ring. -/
noncomputable def Network.weightedLaplacian
    [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K] (c : E → K) :
    Matrix V V K := by
  classical
  exact G.incidence K * Matrix.diagonal c *
    (G.incidence K)ᵀ

/-- A2. Entrywise expression of the weighted Laplacian. -/
theorem Network.weightedLaplacian_apply
    [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K] (c : E → K)
    (u v : V) :
    G.weightedLaplacian c u v =
      ∑ e : E, G.incidence K u e * c e *
        G.incidence K v e := by
  classical
  rw [Network.weightedLaplacian, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- A3. Symmetry of the weighted Laplacian. -/
theorem Network.weightedLaplacian_transpose
    [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K] (c : E → K) :
    (G.weightedLaplacian c)ᵀ =
      G.weightedLaplacian c := by
  ext u v
  simp only [Matrix.transpose_apply, Network.weightedLaplacian_apply]
  apply Finset.sum_congr rfl
  intro e _
  ac_rfl

/-- A4. Every row of the weighted Laplacian sums to zero. -/
theorem Network.weightedLaplacian_row_sum
    [Fintype V] [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K] (c : E → K)
    (u : V) :
    (∑ v : V, G.weightedLaplacian c u v) = 0 := by
  classical
  simp only [Network.weightedLaplacian_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, G.incidence_column_sum K, mul_zero, Finset.sum_const_zero]

/-- A4. Every column of the weighted Laplacian sums to zero. -/
theorem Network.weightedLaplacian_column_sum
    [Fintype V] [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K] (c : E → K)
    (v : V) :
    (∑ u : V, G.weightedLaplacian c u v) = 0 := by
  calc
    (∑ u : V, G.weightedLaplacian c u v) =
        ∑ u : V, G.weightedLaplacian c v u := by
      apply Finset.sum_congr rfl
      intro u _
      exact congrArg (fun M : Matrix V V K => M v u)
        (G.weightedLaplacian_transpose c)
    _ = 0 := G.weightedLaplacian_row_sum c v

/-- A5. The weighted Laplacian annihilates constant potentials. -/
theorem Network.weightedLaplacian_mulVec_const
    [Fintype V] [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K] (c : E → K)
    (a : K) :
    G.weightedLaplacian c *ᵥ (fun _ : V => a) = 0 := by
  have h : (G.incidence K)ᵀ *ᵥ (fun _ : V => a) = 0 := by
    funext e
    rw [G.transpose_incidence_mulVec]
    exact sub_self a
  rw [Network.weightedLaplacian, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- A6. Additivity with respect to edge weights. -/
theorem Network.weightedLaplacian_add
    [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K] (c d : E → K) :
    G.weightedLaplacian (c + d) =
      G.weightedLaplacian c + G.weightedLaplacian d := by
  ext u v
  simp only [Matrix.add_apply, Network.weightedLaplacian_apply, Pi.add_apply,
    mul_add, add_mul, Finset.sum_add_distrib]

/-- A6. Homogeneity with respect to edge weights. -/
theorem Network.weightedLaplacian_smul
    [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K] (a : K) (c : E → K) :
    G.weightedLaplacian (a • c) =
      a • G.weightedLaplacian c := by
  ext u v
  simp only [Matrix.smul_apply, Network.weightedLaplacian_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- A7. The weighted Laplacian is independent of loop weights. -/
theorem Network.weightedLaplacian_eq_of_eq_on_nonloops
    [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K] (c d : E → K)
    (h : ∀ e : E, G.tail e ≠ G.head e → c e = d e) :
    G.weightedLaplacian c = G.weightedLaplacian d := by
  ext u v
  simp only [Network.weightedLaplacian_apply]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : G.tail e = G.head e
  · simp [G.incidence_loop K e he]
  · rw [h e he]

/-- A7. Independent edge reversals preserve the weighted Laplacian. -/
theorem Network.weightedLaplacian_reorient
    [Fintype E] (G : Network V E)
    {K : Type*} [CommRing K] (c : E → K)
    (m : E → Bool) :
    (G.reorient m).weightedLaplacian c =
      G.weightedLaplacian c := by
  ext u v
  simp only [Network.weightedLaplacian_apply, Network.reorient_incidence]
  apply Finset.sum_congr rfl
  intro e _
  cases he : m e <;> simp

/-- A8. Compatibility with change of coefficient ring. -/
theorem Network.weightedLaplacian_map
    [Fintype E] (G : Network V E)
    {K S : Type*} [CommRing K] [CommRing S]
    (f : K →+* S) (c : E → K) :
    (G.weightedLaplacian c).map f =
      G.weightedLaplacian (fun e => f (c e)) := by
  ext u v
  change f (G.weightedLaplacian c u v) = _
  simp only [Network.weightedLaplacian_apply, map_sum, map_mul,
    Network.incidence_map]

/-- A9. Unit weights recover the existing unit Laplacian. -/
theorem Network.weightedLaplacian_one
    [Fintype E] (G : Network V E)
    (K : Type*) [CommRing K] :
    G.weightedLaplacian (fun _ : E => (1 : K)) =
      G.laplacian K := by
  classical
  simp [Network.weightedLaplacian, Network.laplacian, Matrix.diagonal_one]

/-- A10. Principal submatrix on vertices outside the boundary. -/
noncomputable def Network.weightedReducedLaplacian
    [Fintype E] (G : Network V E) (S : Finset V)
    {K : Type*} [CommRing K] (c : E → K) :
    Matrix {v : V // v ∉ S} {v : V // v ∉ S} K :=
  (G.weightedLaplacian c).submatrix Subtype.val Subtype.val

/-- A10. Factorization through the reduced incidence matrix. -/
theorem Network.weightedReducedLaplacian_eq_gram
    [Fintype E] (G : Network V E) (S : Finset V)
    {K : Type*} [CommRing K] [DecidableEq E]
    (c : E → K) :
    G.weightedReducedLaplacian S c =
      G.reducedIncidence S K * Matrix.diagonal c *
        (G.reducedIncidence S K)ᵀ := by
  ext u v
  change G.weightedLaplacian c u.val v.val = _
  rw [Network.weightedLaplacian_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply,
    Network.reducedIncidence, Matrix.submatrix_apply, id_eq]

section UnitReduced

variable [Fintype E]

/-- H1. Unit weights recover the existing reduced Laplacian. -/
theorem Network.weightedReducedLaplacian_one
    (G : Network V E) (S : Finset V) (K : Type*) [CommRing K] :
    G.weightedReducedLaplacian S (fun _ : E => (1 : K)) =
      G.reducedLaplacian S K := by
  unfold Network.weightedReducedLaplacian Network.reducedLaplacian
  rw [G.weightedLaplacian_one K]

end UnitReduced

/-- H2. Reorientation preserves the weighted reduced Laplacian. -/
theorem Network.weightedReducedLaplacian_reorient
    [Fintype E] (G : Network V E) (S : Finset V)
    {K : Type*} [CommRing K] (c : E → K) (m : E → Bool) :
    (G.reorient m).weightedReducedLaplacian S c = G.weightedReducedLaplacian S c := by
  unfold Network.weightedReducedLaplacian
  rw [G.weightedLaplacian_reorient c m]

section Scaling

variable [Fintype V] [Fintype E]

/-- Dividing a potential by a scalar divides its weighted Laplacian injection. -/
theorem Network.weightedLaplacian_mulVec_div (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (k : ℝ) (v : V) :
    (G.weightedLaplacian c *ᵥ (fun w => p w / k)) v =
      (G.weightedLaplacian c *ᵥ p) v / k := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- Scaling conductances scales every Laplacian injection. -/
theorem Network.weightedLaplacian_smul_mulVec_apply (G : Network V E)
    (c : E → ℝ) (p : V → ℝ) (k : ℝ) (v : V) :
    (G.weightedLaplacian (k • c) *ᵥ p) v =
      k * (G.weightedLaplacian c *ᵥ p) v := by
  rw [G.weightedLaplacian_smul]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change (k * G.weightedLaplacian c v w) * p w = k * (G.weightedLaplacian c v w * p w)
  ring

end Scaling

end Theorie.Reseaux
